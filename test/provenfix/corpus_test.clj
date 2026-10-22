(ns provenfix.corpus-test
  "AC3/AC4: exact finding sets on the lifecycle and wrapper corpus, in the
  default bug-finding mode. Expectations live in var metadata."
  (:require [clojure.test :refer [deftest is testing]]
            [provenfix.core :as core]))

(def corpus-dir "test-resources/corpus")

(defn run-corpus []
  (core/check {:paths [corpus-dir]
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
        expected (expectations '[corpus.lifecycle corpus.wrappers corpus.paper])]
    (is (empty? errors))
    (doseq [[sym exp] (sort-by key expected)]
      (testing (str sym)
        (is (= exp (get actual sym #{})))))
    (testing "no findings outside annotated functions"
      (is (empty? (remove (comp expected :fn) findings))))))
