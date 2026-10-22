(ns provenfix.corpus-test
  "AC3/AC4: exact finding sets on the lifecycle and wrapper corpus, in the
  default bug-finding mode. Expectations live in var metadata."
  (:require [clojure.edn]
            [clojure.test :refer [deftest is testing]]
            [provenfix.core :as core]))

(def corpus-dir "test-resources/corpus")

(defn run-corpus [& {:keys [mode] :or {mode :bugs}}]
  (core/check {:paths [corpus-dir]
               :mode mode
               :specs (core/load-specs [(str corpus-dir "/specs.edn")
                                        (str corpus-dir "/paper-specs.edn")])}))

(defn expectations [nss]
  (into {} (for [n nss
                 [_ v] (ns-publics n)
                 :let [e (:provenfix/expect (meta v))]
                 :when e]
             [(symbol v) e])))

(deftest lifecycle-corpus
  (let [{:keys [findings errors]} (run-corpus)
        actual (reduce (fn [m f] (update m (:fn f) (fnil conj #{}) [(:rule f) (:kind f) (:path-kind f)]))
                       {} findings)
        expected (expectations '[corpus.lifecycle corpus.wrappers corpus.paper corpus.dispatch corpus.lazy corpus.bags corpus.realworld])]
    (is (empty? errors))
    (doseq [[sym exp] (sort-by key expected)]
      (testing (str sym)
        (is (= exp (get actual sym #{})))))
    (testing "no findings outside annotated functions"
      (is (empty? (remove (comp expected :fn) findings))))))

(deftest alias-precondition-inferred
  (let [{:keys [summaries]} (run-corpus)
        pre (get-in summaries ['[corpus.lifecycle/commit-then-use 2] :pre])]
    (is (some #(= #{'a__#0 'b__#0} (set (rest (:alias-eq %)))) pre)
        "commit-then-use requires a ≠ b")))

(deftest verify-mode-is-a-superset
  (let [ids #(set (map (juxt :fn :rule :kind :path-kind (comp :line :loc)) (:findings %)))
        bugs (run-corpus)
        verify (run-corpus :mode :verify)]
    (is (every? (ids verify) (ids bugs)))
    (testing "the latent alias violation appears only under --verify"
      (is (some #(and (= 'corpus.lifecycle/commit-then-use (:fn %)) (:assumed %)) (:findings verify)))
      (is (not-any? :assumed (:findings bugs))))))

(deftest cache-round-trips-through-edn
  (let [specs (core/load-specs [(str corpus-dir "/specs.edn") (str corpus-dir "/paper-specs.edn")])
        cold (core/check {:paths [corpus-dir] :specs specs :cache {}})
        cache (clojure.edn/read-string {:default tagged-literal}
                                       (binding [*print-length* nil *print-level* nil] (pr-str (:cache cold))))
        warm (core/check {:paths [corpus-dir] :specs specs :cache cache})]
    (is (seq cache))
    (is (= (:cache cold) cache) "cache entries survive pr-str/edn")
    (is (= (:summaries cold) (:summaries warm)))
    (is (= (map #(dissoc % :witness) (:findings cold))
           (map #(dissoc % :witness) (:findings warm))))))

(deftest baseline-suppresses-one-occurrence-per-entry
  (let [{:keys [findings]} (run-corpus)
        f (java.io.File/createTempFile "baseline" ".edn")]
    (core/write-baseline! (str f) findings)
    (is (empty? (core/subtract-findings findings (core/read-baseline (str f)))))
    (let [dropped (first findings)
          partial (remove #{(core/finding-key dropped)} (core/read-baseline (str f)))]
      (is (= (filter #(= (core/finding-key dropped) (core/finding-key %)) findings)
             (core/subtract-findings findings partial))))))
