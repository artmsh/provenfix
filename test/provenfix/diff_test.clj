(ns provenfix.diff-test
  "AC6: `diff` reports only what a change introduces. Runs the real launcher
  against a throwaway git repository, one subprocess per revision."
  (:require [clojure.java.io :as io]
            [clojure.java.shell :as sh]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [provenfix.diff :as diff]))

(def base-src
  "(ns app.core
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
")

(def reformatted-src
  "(ns app.core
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
")

(def regressed-src (str/replace reformatted-src "(db/rollback! tx)\n        (throw e)" "(throw e)"))

(def drifted-src
  ;; probe now hands its transaction to callers, who must close it
  (str/replace regressed-src "(db/rollback! tx)\n    nil" "tx"))

(defn- git! [dir & args]
  (let [{:keys [exit err]} (apply sh/sh "git" "-C" (str dir)
                                  "-c" "user.email=ac6@provenfix" "-c" "user.name=ac6" args)]
    (assert (zero? exit) err)))

(def repo
  (delay
    (let [dir (.toFile (java.nio.file.Files/createTempDirectory "provenfix-ac6" (make-array java.nio.file.attribute.FileAttribute 0)))
          put (fn [rel text] (let [f (io/file dir rel)] (io/make-parents f) (spit f text)))
          commit (fn [msg src] (put "src/app/core.clj" src) (git! dir "add" "-A") (git! dir "commit" "-qm" msg))]
      (put "deps.edn" "{:paths [\"src\"]}")
      (put "src/corpus/db.clj" (slurp "test-resources/corpus/db.clj"))
      (put ".provenfix/specs.edn" (slurp "test-resources/corpus/specs.edn"))
      (git! dir "init" "-q")
      (commit "base" base-src)
      (commit "reformat" reformatted-src)
      (commit "drop rollback" regressed-src)
      (commit "second tx" drifted-src)
      dir)))

(defn- run [base head]
  (diff/diff {:cwd (str @repo) :base base :head head :paths ["src"]
              :spec-files [".provenfix/specs.edn"]}))

(deftest reformat-only-is-silent
  (let [r (run "HEAD~3" "HEAD~2")]
    (is (empty? (:new r)))
    (is (empty? (:fixed r)))
    (is (empty? (:drift r)))))

(deftest dropped-rollback-is-one-new-leak
  (let [r (run "HEAD~2" "HEAD~1")]
    (is (= [['app.core/save! :pg.tx/must-close :leak :throw]]
           (map (juxt :fn :rule :kind :path-kind) (:new r))))
    (is (empty? (:fixed r)))
    (testing "and it is reported as fixed in the reverse direction"
      (is (= 1 (count (:fixed (run "HEAD~1" "HEAD~2"))))))))

(deftest new-obligation-on-public-var-is-drift
  (let [r (run "HEAD~1" "HEAD")
        d (first (filter #(= 'app.core/probe (:var %)) (:drift r)))]
    (is d)
    (is (seq (:new-obligations d)))
    (is (not (:private? d)))))

(deftest worktrees-are-removed
  (run "HEAD~1" "HEAD")
  (let [{:keys [out]} (sh/sh "git" "-C" (str @repo) "worktree" "list" "--porcelain")]
    (is (= 1 (count (re-seq #"(?m)^worktree " out))))))

(deftest working-tree-is-the-default-head
  (let [f (io/file @repo "src/app/core.clj")]
    (try (spit f regressed-src)
         (is (= 1 (count (:new (run "HEAD~2" nil)))))
         (finally (git! @repo "checkout" "-q" "--" "src/app/core.clj")))))
