(ns provenfix.repair-test
  "AC5: every emitted patch removes its target, introduces no finding, and the
  patched namespaces load in a fresh JVM."
  (:require [clojure.java.io :as io]
            [clojure.java.shell :as sh]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [provenfix.core :as core]
            [provenfix.repair :as repair]))

(def corpus "test-resources/corpus")

(def expected-repairs
  {"lifecycle.clj" #{['corpus.lifecycle/leak-normal :branch]
                     ['corpus.lifecycle/leak-on-throw :catch-rethrow]
                     ['corpus.lifecycle/stream-leak :with-open]
                     ['corpus.lifecycle/unchecked-conn :nil-guard]
                     ['corpus.lifecycle/two-txs :catch-rethrow]}
   "paper.clj" #{['corpus.paper/wrap-malloc-IV :finally]
                 ['corpus.paper/fig3-main :alias-guard]
                 ['corpus.paper/reuse-port :branch]
                 ['corpus.paper/host-lookup :nil-guard]}
   "wrappers.clj" #{['corpus.wrappers/leaky-user :finally]}
   "realworld.clj" #{['corpus.realworld/first-byte-inline :bind-inline]
                     ['corpus.realworld/first-line-threaded :bind-inline]
                     ['corpus.realworld/wrapper-leaked :with-open]
                     ['corpus.realworld/scoped-from-stream :bind-inline]
                     ['corpus.realworld/body-in-request-map :bind-inline]
                     ['corpus.realworld/conn-under-statement :hoist-binding]}})

(def results
  (delay
    (let [specs (core/load-specs [(str corpus "/specs.edn") (str corpus "/paper-specs.edn")])
          base (core/check {:paths [corpus] :specs specs})]
      {:base base
       :specs specs
       :fixed (into {} (for [f (:files base)
                             :when (expected-repairs (.getName (io/file f)))]
                         [f (repair/fix-file specs base f)]))})))

(deftest expected-repairs-applied
  (doseq [[f {:keys [applied]}] (:fixed @results)]
    (testing f
      (is (= (expected-repairs (.getName (io/file f)))
             (set (map (juxt (comp :fn :finding) :template) applied)))))))

(deftest patched-sources-are-clean-for-their-targets
  (let [{:keys [specs base fixed]} @results]
    (doseq [[f {:keys [text applied]}] fixed]
      (let [parsed (assoc (:parsed base) f ((requiring-resolve 'provenfix.frontend/analyze-source)
                                            f text (get-in base [:parsed f :ns])))
            r (core/analyze-parsed specs parsed :bugs)
            k (juxt :fn :rule :kind :path-kind)
            before (frequencies (map k (:findings base)))
            remaining (frequencies (map k (:findings r)))]
        (doseq [[t n] (frequencies (map (comp k :finding) applied))]
          (is (<= (get remaining t 0) (- (get before t 0) n))
              (str "still reported after repair: " t)))
        (is (<= (count (filter #(= f (-> % :loc :file)) (:findings r)))
                (count (filter #(= f (-> % :loc :file)) (:findings base)))))))))

(deftest patched-sources-load-in-a-fresh-jvm
  (let [{:keys [fixed]} @results
        dir (.toFile (java.nio.file.Files/createTempDirectory "provenfix-ac5" (make-array java.nio.file.attribute.FileAttribute 0)))]
    (doseq [[f {:keys [text]}] fixed]
      (let [out (io/file dir "corpus" (.getName (io/file f)))]
        (io/make-parents out)
        (spit out text)))
    (let [cp (str dir java.io.File/pathSeparator (System/getProperty "java.class.path"))
          {:keys [exit err]} (sh/sh "java" "-cp" cp "clojure.main" "-e"
                                    "(require 'corpus.lifecycle 'corpus.paper 'corpus.wrappers) (println :loaded)")]
      (is (zero? exit) err))))
