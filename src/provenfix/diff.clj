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
            [clojure.walk :as walk]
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

(defn- positional
  "Renames parameters to their positions so that renaming a parameter is not
  drift; conjunctions/disjunctions compare as sets (their order follows names)."
  [summary x]
  (let [smap (zipmap (:args summary) (map #(symbol (str "$" %)) (range)))]
    (walk/postwalk (fn [y]
                     (cond (symbol? y) (get smap y y)
                           (and (vector? y) (#{:and :or} (first y))) [(first y) (set (rest y))]
                           :else y))
                   x)))

(defn- obligations [summary]
  (set (for [c (:cases summary)
             fu (:future c)
             :when (not (re/nullable? (:f fu)))]
         [(boolean (:thrown? c)) (positional summary (:f fu)) (:rule fu)])))

(defn- deferred
  "Events a lazy return value performs when the caller realises it: a new one
  obliges callers to realise it before, say, closing the reader it reads."
  [summary]
  (set (for [c (:cases summary), ev (:deferred c)]
         (positional summary ev))))

(defn- preconditions [summary]
  (set (for [p (:pre summary)]
         (positional summary [(:when p) (:req p) (:alias-eq p)]))))

(defn contract-drift
  "Vars whose inferred contract changed in a way callers must act on."
  [base head]
  (vec
   (for [[k hs] (sort-by (comp str key) (:summaries head))
         :let [bs (get-in base [:summaries k])]
         :when bs
         :let [new-obl (set/difference (obligations hs) (obligations bs))
               gone-obl (set/difference (obligations bs) (obligations hs))
               new-pre (set/difference (preconditions hs) (preconditions bs))
               gone-pre (set/difference (preconditions bs) (preconditions hs))
               new-def (set/difference (deferred hs) (deferred bs))
               gone-def (set/difference (deferred bs) (deferred hs))]
         :when (or (seq new-obl) (seq gone-obl) (seq new-pre) (seq gone-pre) (seq new-def) (seq gone-def))]
     {:var (first k) :arity (second k) :private? (contains? (:private head) (first k))
      :args (:args hs)
      :new-obligations new-obl :removed-obligations gone-obl
      :new-preconditions new-pre :removed-preconditions gone-pre
      :new-deferred new-def :removed-deferred gone-def})))

;; ---------------------------------------------------------------- analysis loss

(defn- load-failure? [e] (str/starts-with? (str (:msg e)) "load failed"))

(defn- losses
  "What one side could not analyse: {:files #{..} :vars {var #{reason}}}."
  [r]
  (reduce (fn [acc e]
            (cond (load-failure? e) (update acc :files conj (:file e))
                  (:var e) (update-in acc [:vars (:var e)] (fnil conj #{}) (:msg e))
                  :else (update acc :files conj (:file e))))
          {:files #{}
           :vars (reduce (fn [m w] (update m (:fn w) (fnil conj #{}) (:msg w))) {} (:warnings r))}
          (:errors r)))

(defn incomparable
  "Files and vars whose findings cannot be compared. Head-side loss the base
  did not have hides findings (they would read as fixed); loss on both sides
  is comparable only when both sides report the same findings for the var."
  [b h]
  (let [lb (losses b) lh (losses h)
        ;; a base file that does not load would make all its head findings "new"
        file-loss (into (sorted-set)
                        (concat (set/difference (:files lh) (:files lb))
                                (keep #(when (load-failure? %) (:file %)) (:errors b))))
        keys-of (fn [r v] (frequencies (map core/finding-key (filter #(= v (:fn %)) (:findings r)))))
        var-loss (into (sorted-map)
                       (for [[v reasons] (:vars lh)
                             :when (or (not= reasons (get-in lb [:vars v]))
                                       (not= (keys-of b v) (keys-of h v)))]
                         [v reasons]))]
    {:files file-loss :vars var-loss}))

(defn- drop-incomparable [r {:keys [files vars]}]
  (-> r
      (update :findings #(remove (fn [f] (or (files (-> f :loc :file)) (contains? vars (:fn f)))) %))
      (update :summaries #(into {} (remove (fn [[k _]] (contains? vars (first k)))) %))))

;; ---------------------------------------------------------------- spec changes

(defn- git-show [root rev rel]
  (let [{:keys [exit out]} (sh/sh "git" "-C" (str root) "show" (str rev ":" rel))]
    (when (zero? exit) out)))

(defn spec-changes
  "Spec files under the repository whose contents differ between base and head
  (the working tree when head is nil). A patch must not edit its own judge."
  [cwd base head spec-files]
  (let [root (.getCanonicalFile (io/file (git cwd "rev-parse" "--show-toplevel")))
        root-path (.toPath root)]
    (vec (for [f spec-files
               :let [p (.toPath (.getCanonicalFile (io/file f)))]
               :when (.startsWith p root-path)
               :let [rel (str (.relativize root-path p))
                     before (git-show root base rel)
                     after (if head (git-show root head rel) (when (.exists (io/file f)) (slurp f)))]
               :when (not= before after)]
           {:file rel :change (cond (nil? before) :added (nil? after) :removed :else :modified)}))))

;; ---------------------------------------------------------------- driver

(defn diff
  "Compares base revision against head (a revision, or nil for the working tree)."
  [{:keys [cwd base head paths spec-files mode] :or {cwd "." mode :bugs}}]
  (let [spec-files (mapv #(.getCanonicalPath (io/file cwd %)) spec-files)
        b (with-worktree cwd base #(analyse-dir % paths spec-files mode))
        h (if head
            (with-worktree cwd head #(analyse-dir % paths spec-files mode))
            (analyse-dir cwd paths spec-files mode))
        inc* (incomparable b h)
        b' (drop-incomparable b inc*)
        h' (drop-incomparable h inc*)]
    (merge (compare-findings b' h')
           {:drift (contract-drift b' h')
            :incomparable inc*
            :spec-changes (spec-changes cwd base head spec-files)
            :base-errors (:errors b) :head-errors (:errors h)})))

(defn- show-positional [args x]
  (walk/postwalk-replace (zipmap (map #(symbol (str "$" %)) (range)) args) x))

(defn- print-drift [{:keys [var arity args new-obligations removed-obligations new-preconditions removed-preconditions
                            new-deferred removed-deferred]}]
  (let [named #(show-positional args %)
        show-pre (fn [[w r a]] (str (pr-str (named w)) " ⇒ " (re/show (named r)) (when a (str " " (pr-str (named a))))))]
    (println (format "contract drift: %s/%s" var arity))
    (doseq [[thrown? f rule] new-obligations]
      (println (format "  + callers must now satisfy %s%s [%s]" (re/show (named f)) (if thrown? " (after it throws)" "") rule)))
    (doseq [[thrown? f rule] removed-obligations]
      (println (format "  - no longer requires %s%s [%s]" (re/show (named f)) (if thrown? " (after it throws)" "") rule)))
    (doseq [p new-preconditions] (println "  + new precondition" (show-pre p)))
    (doseq [p removed-preconditions] (println "  - dropped precondition" (show-pre p)))
    (doseq [e new-deferred] (println "  + result is lazy: realising it performs" (re/show-event (named e))))
    (doseq [e removed-deferred] (println "  - result no longer defers" (re/show-event (named e))))))

(defn gate
  "Exit code: 1 when the change introduces findings, hides analysis, edits the
  specs that judge it (unless allowed), or adds obligations/preconditions to
  public vars under --fail-on-drift."
  [r opts]
  (let [gating-drift (filter (fn [d] (and (not (:private? d))
                                          (or (seq (:new-obligations d)) (seq (:new-preconditions d))
                                              (seq (:new-deferred d)))))
                             (:drift r))]
    (if (or (seq (:new r))
            (seq (-> r :incomparable :files))
            (seq (-> r :incomparable :vars))
            (and (seq (:spec-changes r)) (not (:allow-spec-changes opts)))
            (and (:fail-on-drift opts) (seq gating-drift)))
      1 0)))

(defn run-diff
  "CLI: provenfix diff [--base REV] [--head REV] PATH..."
  [opts paths]
  (let [spec-files ((requiring-resolve 'provenfix.main/spec-files*) opts)
        r (diff {:cwd "." :base (:base opts) :head (:head opts) :paths paths
                 :spec-files spec-files :mode (if (:verify opts) :verify :bugs)})]
    (case (:format opts)
      "edn" (prn r)
      "sarif" (println ((requiring-resolve 'jsonista.core/write-value-as-string)
                        ((requiring-resolve 'provenfix.main/sarif) (:new r))))
      (do
        (doseq [f (:new r)] (println "NEW" (core/format-finding f)) (println))
        (doseq [f (:fixed r)] (println "FIXED" (core/format-finding f)) (println))
        (run! print-drift (:drift r))
        (println (format "%d new, %d fixed, %d contract change(s)"
                         (count (:new r)) (count (:fixed r)) (count (:drift r))))))
    (binding [*out* *err*]
      (doseq [[side es] [["base" (:base-errors r)] ["head" (:head-errors r)]], e es]
        (println (str side " analysis error: " (:file e) " " (:form e) " - " (:msg e))))
      (doseq [f (-> r :incomparable :files)] (println "not compared (not analysable on one side):" f))
      (doseq [[v why] (-> r :incomparable :vars)] (println "not compared:" v "-" (str/join "; " why)))
      (doseq [{:keys [file change]} (:spec-changes r)]
        (println (format "spec file %s %s by this change%s" file (name change)
                         (if (:allow-spec-changes opts) "" "; pass --allow-spec-changes to accept")))))
    (gate r opts)))
