(ns provenfix.diff
  "Use case B (DESIGN §2.B): gate a change by comparing two revisions.

  Analysis loads the target namespaces, so each revision is analysed in its own
  JVM: the base revision in a temporary `git worktree`, the head in the working
  tree (or another worktree). Both sides analyse the same relative paths with
  the same spec files, so scope cannot masquerade as a fixed or new finding."
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.java.shell :as sh]
            [clojure.set :as set]
            [clojure.string :as str]
            [provenfix.core :as core]
            [provenfix.re :as re]))

(defn- git [dir & args]
  (let [{:keys [exit out err]} (apply sh/sh "git" "-C" (str dir) args)]
    (when-not (zero? exit) (throw (ex-info (str "git " (str/join " " args) ": " err) {})))
    (str/trim out)))

(def launcher
  "bin/provenfix of this checkout: set by the launcher, else the cwd (tests)."
  (delay (str (.getCanonicalPath (io/file (or (System/getProperty "provenfix.home") ".")
                                           "bin" "provenfix")))))

(defn- read-raw [s]
  (edn/read-string {:default tagged-literal} s))

(defn analyse-dir
  "Runs `provenfix check --format raw` in dir; returns {:findings :summaries :errors}."
  [dir paths spec-files mode]
  (let [args (concat [@launcher "check" "--format" "raw" "--no-cache" "--fail-on" "none"]
                     (mapcat (fn [f] ["--specs" f]) spec-files)
                     (when (= :verify mode) ["--verify"])
                     paths)
        {:keys [exit out err]} (apply sh/sh (concat args [:dir (str dir)]))
        line (last (str/split-lines out))]
    (if (and line (str/starts-with? line "{"))
      (read-raw line)
      (throw (ex-info (str "analysis failed in " dir " (exit " exit "):\n" err) {})))))

(defn with-worktree
  "Checks `rev` out into a temporary worktree of the repository containing cwd
  and calls (f dir) with the directory corresponding to cwd inside it."
  [cwd rev f]
  (let [root (git cwd "rev-parse" "--show-toplevel")
        rel (str (.relativize (.toPath (io/file root)) (.toPath (.getCanonicalFile (io/file cwd)))))
        tmp (.toFile (java.nio.file.Files/createTempDirectory "provenfix-wt" (make-array java.nio.file.attribute.FileAttribute 0)))
        wt (io/file tmp "wt")]
    (git root "worktree" "add" "--detach" "--quiet" (str wt) rev)
    (try (f (if (str/blank? rel) wt (io/file wt rel)))
         (finally
           (try (git root "worktree" "remove" "--force" (str wt)) (catch Exception _ nil))
           (.delete tmp)))))

;; ---------------------------------------------------------------- comparison

(defn compare-findings
  "Multiset difference on line-shift-stable identities."
  [base head]
  {:new (core/subtract-findings (:findings head) (map core/finding-key (:findings base)))
   :fixed (core/subtract-findings (:findings base) (map core/finding-key (:findings head)))})

(defn- obligations [summary]
  (set (for [c (:cases summary)
             fu (:future c)
             :when (not (re/nullable? (:f fu)))]
         [(boolean (:thrown? c)) (re/show (:f fu)) (:rule fu)])))

(defn- preconditions [summary]
  (set (for [p (:pre summary)] [(pr-str (:when p)) (re/show (:req p)) (pr-str (:alias-eq p))])))

(defn contract-drift
  "Vars whose inferred contract changed in a way callers must act on."
  [base head]
  (vec
   (for [[k hs] (:summaries head)
         :let [bs (get-in base [:summaries k])]
         :when bs
         :let [new-obl (set/difference (obligations hs) (obligations bs))
               gone-obl (set/difference (obligations bs) (obligations hs))
               new-pre (set/difference (preconditions hs) (preconditions bs))
               gone-pre (set/difference (preconditions bs) (preconditions hs))]
         :when (or (seq new-obl) (seq gone-obl) (seq new-pre) (seq gone-pre))]
     {:var (first k) :arity (second k) :private? (contains? (:private head) (first k))
      :new-obligations new-obl :removed-obligations gone-obl
      :new-preconditions new-pre :removed-preconditions gone-pre
      :before (core/format-summary (first k) bs)
      :after (core/format-summary (first k) hs)})))

(defn- unloaded
  "Files whose namespace failed to load on either side: absent findings there
  are not evidence of a fix (or of a regression)."
  [b h]
  (into (sorted-set) (for [e (concat (:errors b) (:errors h))
                           :when (str/starts-with? (str (:msg e)) "load failed")]
                       (:file e))))

(defn- drop-files [r files]
  (update r :findings #(remove (comp files :file :loc) %)))

(defn diff
  "Compares base revision against head (a revision, or nil for the working tree)."
  [{:keys [cwd base head paths spec-files mode] :or {cwd "." mode :bugs}}]
  (let [spec-files (mapv #(.getCanonicalPath (io/file cwd %)) spec-files)
        b (with-worktree cwd base #(analyse-dir % paths spec-files mode))
        h (if head
            (with-worktree cwd head #(analyse-dir % paths spec-files mode))
            (analyse-dir cwd paths spec-files mode))]
    (merge (compare-findings (drop-files b (unloaded b h)) (drop-files h (unloaded b h)))
           {:drift (contract-drift b h)
            :incomparable (unloaded b h)
            :base-errors (:errors b) :head-errors (:errors h)})))

(defn- print-drift [{:keys [var arity new-obligations removed-obligations new-preconditions removed-preconditions]}]
  (println (format "contract drift: %s/%s" var arity))
  (doseq [[thrown? f rule] new-obligations]
    (println (format "  + callers must now satisfy %s%s [%s]" f (if thrown? " (after it throws)" "") rule)))
  (doseq [[thrown? f rule] removed-obligations]
    (println (format "  - no longer requires %s%s [%s]" f (if thrown? " (after it throws)" "") rule)))
  (doseq [[w r a] new-preconditions] (println (format "  + new precondition %s ⇒ %s %s" w r (if (= a "nil") "" a))))
  (doseq [[w r a] removed-preconditions] (println (format "  - dropped precondition %s ⇒ %s %s" w r (if (= a "nil") "" a)))))

(defn run-diff
  "CLI: provenfix diff [--base REV] [--head REV] PATH..."
  [opts paths]
  (let [spec-files ((requiring-resolve 'provenfix.main/spec-files*) opts)
        r (diff {:cwd "." :base (:base opts) :head (:head opts) :paths paths
                 :spec-files spec-files :mode (if (:verify opts) :verify :bugs)})
        gating-drift (filter (fn [d] (and (not (:private? d))
                                          (or (seq (:new-obligations d)) (seq (:new-preconditions d)))))
                             (:drift r))]
    (case (:format opts)
      "edn" (prn (update r :drift #(mapv (fn [d] (dissoc d :before :after)) %)))
      "sarif" (println ((requiring-resolve 'clojure.data.json/write-str)
                        ((requiring-resolve 'provenfix.main/sarif) (:new r))))
      (do
        (doseq [f (:new r)] (println "NEW" (core/format-finding f)) (println))
        (doseq [f (:fixed r)] (println "FIXED" (core/format-finding f)) (println))
        (run! print-drift (:drift r))
        (binding [*out* *err*]
          (doseq [[side es] [["base" (:base-errors r)] ["head" (:head-errors r)]], e es]
            (println (str side " analysis error: " (:file e) " " (:form e) " - " (:msg e))))
          (doseq [f (:incomparable r)] (println "not compared (does not load on one side):" f)))
        (println (format "%d new, %d fixed, %d contract change(s)"
                         (count (:new r)) (count (:fixed r)) (count (:drift r))))))
    (if (or (seq (:new r)) (seq (:incomparable r)) (and (:fail-on-drift opts) (seq gating-drift))) 1 0)))
