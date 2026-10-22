(ns provenfix.diff-test
  "AC6: `diff` reports only what a change introduces. Runs the real launcher
  against a throwaway git repository, one subprocess per revision."
  (:require [clojure.java.io :as io]
            [clojure.java.shell :as sh]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [provenfix.diff :as diff]))

(def common-src
  "Identical in every revision unless a test edits it."
  "
(defn exec [tx x]
  (db/execute! tx x))

(defn leaky [ds x]
  (let [tx (db/begin-transaction! ds)]
    (db/execute! tx x)
    (db/commit! tx)))
")

(def base-src
  (str "(ns app.core
  (:require [corpus.db :as db]))

(defn save! [ds x]
  (let [tx (db/begin-transaction! ds)]
    (try (db/execute! tx x)
         (db/commit! tx)
         (catch Exception e (db/rollback! tx) (throw e)))))

(defn probe [ds]
  (let [tx (db/begin-transaction! ds)]
    (db/rollback! tx)
    nil))
" common-src))

(def reformatted-src
  (str "(ns app.core
  \"Only whitespace and a docstring differ from base.\"
  (:require [corpus.db :as db]))


(defn save!
  [ds x]
  (let [tx (db/begin-transaction! ds)]
    (try
      (db/execute! tx x)
      (db/commit! tx)
      (catch Exception e
        (db/rollback! tx)
        (throw e)))))

(defn probe
  [ds]
  (let [tx (db/begin-transaction! ds)]
    (db/rollback! tx)
    nil))
" common-src))

(def regressed-src (str/replace reformatted-src "(db/rollback! tx)\n        (throw e)" "(throw e)"))

(def drifted-src
  ;; probe now hands its transaction to callers, who must close it
  (str/replace regressed-src "(db/rollback! tx)\n    nil" "tx"))

(def renamed-src
  (str/replace drifted-src "(defn exec [tx x]\n  (db/execute! tx x))" "(defn exec [t x]\n  (db/execute! t x))"))

(def capped-src
  ;; 2^9 histories (each conditional execute! is a distinct event location) exceed
  ;; the path cap: leaky's analysis on this revision is partial
  (str/replace renamed-src
               "(defn leaky [ds x]\n  (let [tx (db/begin-transaction! ds)]\n    (db/execute! tx x)"
               (str "(defn leaky [ds x]\n  (let [tx (db/begin-transaction! ds)]\n    "
                    (str/join "\n    " (for [i (range 1 10)] (format "(if (:k%d x) (db/execute! tx %d) nil)" i i))))))

(defn- git! [dir & args]
  (let [{:keys [exit err]} (apply sh/sh "git" "-C" (str dir)
                                  "-c" "user.email=ac6@provenfix" "-c" "user.name=ac6" args)]
    (assert (zero? exit) err)))

(def specs (slurp "test-resources/corpus/specs.edn"))

(def repo
  (delay
    (let [dir (.toFile (java.nio.file.Files/createTempDirectory "provenfix-ac6" (make-array java.nio.file.attribute.FileAttribute 0)))
          put (fn [rel text] (let [f (io/file dir rel)] (io/make-parents f) (spit f text)))
          commit (fn [tag src]
                   (put "src/app/core.clj" src)
                   (git! dir "add" "-A") (git! dir "commit" "-qm" tag) (git! dir "tag" tag))]
      (put "deps.edn" "{:paths [\"src\"]}")
      (put "src/corpus/db.clj" (slurp "test-resources/corpus/db.clj"))
      (put ".provenfix/specs.edn" specs)
      (git! dir "init" "-q")
      (commit "base" base-src)
      (commit "reformat" reformatted-src)
      (commit "regress" regressed-src)
      (commit "drift" drifted-src)
      (commit "rename" renamed-src)
      (commit "capped" capped-src)
      ;; the patch weakens its own judge: commit! no longer closes a transaction
      (put ".provenfix/specs.edn" (str/replace specs "corpus.db/commit!   {:handle 0 :throws true}\n" ""))
      (commit "weaken-spec" renamed-src)
      ;; lines reads a caller-owned reader; lazy-lines defers the reads to the caller
      (put "src/app/lines.clj" "(ns app.lines)\n\n(defn lines [r]\n  (mapv count (line-seq r)))\n")
      (commit "eager" renamed-src)
      (put "src/app/lines.clj" "(ns app.lines)\n\n(defn lines [r]\n  (map count (line-seq r)))\n")
      (commit "lazy" renamed-src)
      ;; the working tree (default head, source of spec files) stays on the original specs
      (git! dir "checkout" "-q" "rename")
      dir)))

(defn- run [base head]
  (diff/diff {:cwd (str @repo) :base base :head head :paths ["src"]
              :spec-files [".provenfix/specs.edn"]}))

(deftest reformat-only-is-silent
  (let [r (run "base" "reformat")]
    (is (empty? (:new r)))
    (is (empty? (:fixed r)))
    (is (empty? (:drift r)))))

(deftest dropped-rollback-is-one-new-leak
  (let [r (run "reformat" "regress")]
    (is (= [['app.core/save! :pg.tx/must-close :leak :throw]]
           (map (juxt :fn :rule :kind :path-kind) (:new r))))
    (is (empty? (:fixed r)))
    (testing "and it is reported as fixed in the reverse direction"
      (is (= 1 (count (:fixed (run "regress" "reformat"))))))))

(deftest new-obligation-on-public-var-is-drift
  (let [r (run "regress" "drift")
        d (first (filter #(= 'app.core/probe (:var %)) (:drift r)))]
    (is d)
    (is (seq (:new-obligations d)))
    (is (not (:private? d)))))

(deftest worktrees-are-removed
  (run "regress" "drift")
  (let [{:keys [out]} (sh/sh "git" "-C" (str @repo) "worktree" "list" "--porcelain")]
    (is (= 1 (count (re-seq #"(?m)^worktree " out))))))

(deftest working-tree-is-the-default-head
  (let [f (io/file @repo "src/app/core.clj")]
    (git! @repo "checkout" "-q" "reformat")
    (try (spit f regressed-src)
         (is (= 1 (count (:new (run "reformat" nil)))))
         (finally (git! @repo "checkout" "-q" "--" ".") (git! @repo "checkout" "-q" "rename")))))

(deftest renaming-a-parameter-is-not-drift
  (let [r (run "drift" "rename")]
    (is (seq (get-in (diff/with-worktree (str @repo) "rename"
                       #(diff/analyse-dir % ["src"] [(str (io/file @repo ".provenfix/specs.edn"))] :bugs))
                     [:summaries '[app.core/exec 2] :pre]))
        "exec has an inferred precondition naming its renamed parameter")
    (is (empty? (:drift r)))
    (is (empty? (:new r)))
    (is (zero? (diff/gate r {:fail-on-drift true})))))

(deftest partial-head-analysis-is-not-a-fix
  (let [r (run "rename" "capped")]
    (is (contains? (-> r :incomparable :vars) 'app.core/leaky))
    (is (not-any? #(= 'app.core/leaky (:fn %)) (:fixed r)))
    (is (= 1 (diff/gate r {})))))

(deftest editing-the-specs-fails-the-gate
  (let [r (run "rename" "weaken-spec")]
    (is (= [{:file ".provenfix/specs.edn" :change :modified}] (:spec-changes r)))
    (is (= 1 (diff/gate r {})))
    (is (= (if (seq (:new r)) 1 0) (diff/gate r {:allow-spec-changes true})))))

(deftest head-only-form-errors-are-incomparable
  (let [f {:fn 'a/f :rule :r/x :kind :leak :path-kind :normal :id ['a/f :r/x :leak :normal nil 'c 0]}
        b {:findings [f] :errors [] :warnings []}
        h {:findings [] :errors [{:file "src/a.clj" :form "(defn f)" :msg "boom" :var 'a/f}] :warnings []}
        shared {:findings [] :errors [{:file "src/a.clj" :form "(extend-type X)" :msg "boom"}] :warnings []}]
    (is (= {:files #{} :vars {'a/f #{"boom"}}} (diff/incomparable b h)))
    (is (= {:files #{"src/a.clj"} :vars {}} (diff/incomparable {:findings [] :errors [] :warnings []} shared)))
    (is (= {:files #{} :vars {}} (diff/incomparable shared shared)))))

(deftest returning-a-lazy-read-is-drift
  (let [r (run "eager" "lazy")
        d (first (filter #(= 'app.lines/lines (:var %)) (:drift r)))]
    (is (= #{[:java.closeable/use '$0]} (:new-deferred d)))
    (is (empty? (:new r)))
    (is (= 1 (diff/gate r {:fail-on-drift true})))
    (is (= 0 (diff/gate r {})))))
