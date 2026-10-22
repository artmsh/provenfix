(ns provenfix.paper-test
  "AC2: inferred specifications for the paper's worked examples (FSE'24 Fig. 2, 4)."
  (:require [clojure.test :refer [deftest is testing]]
            [provenfix.corpus-test :as corpus]
            [provenfix.pure :as pure]
            [provenfix.re :as re]))

(def result (delay (corpus/run-corpus)))

(defn- summary [sym] (get-in @result [:summaries [sym 0]] (get-in @result [:summaries [sym 1]])))

(defn- normal-cases [sym] (remove :thrown? (:cases (summary sym))))

(defn- has-case? [sym pi-formula future]
  (some (fn [{:keys [pi] :as c}]
          (and (pure/entails? pi pi-formula)
               (if (= :none future)
                 (empty? (:future c))
                 (some #(re/equivalent? (:f %) (re/desugar future)) (:future c)))))
        (normal-cases sym)))

(deftest fig2-wrappers
  (testing "wrap_malloc_II: ret=null ∧ G(!_(ret)) ∨ ret≠null ∧ F(free(ret))"
    (is (has-case? 'corpus.paper/wrap-malloc-II [:nil? 'ret] [:G [:not-any 'ret]]))
    (is (has-case? 'corpus.paper/wrap-malloc-II [:some? 'ret] [:F [:ev :mem/free 'ret]])))
  (testing "wrap_malloc_I: the same future, attached to the returned field"
    (let [p [:get 'ret :ptr]]
      (is (has-case? 'corpus.paper/wrap-malloc-I [:nil? p] [:G [:not-any p]]))
      (is (has-case? 'corpus.paper/wrap-malloc-I [:some? p] [:F [:ev :mem/free p]]))))
  (testing "wrap_malloc_III: only F(free(ret)) on normal return; the null case throws"
    (is (= 1 (count (normal-cases 'corpus.paper/wrap-malloc-III))))
    (is (has-case? 'corpus.paper/wrap-malloc-III [:some? 'ret] [:F [:ev :mem/free 'ret]]))
    (is (some :thrown? (:cases (summary 'corpus.paper/wrap-malloc-III)))))
  (testing "wrap_malloc_IV: no obligation reaches the caller"
    (is (not-any? (fn [c] (some #(not (re/nullable? (:f %))) (:future c)))
                  (normal-cases 'corpus.paper/wrap-malloc-IV)))))

(deftest fig4-obligation-moves-to-caller
  (is (has-case? 'corpus.paper/reuse-port [:>= [:get 'ret :sock] 0]
                 [:F [:ev :net/close [:get 'ret :sock]]])))

(deftest fig3-foo-summary
  (testing "foo returns p.f on the !flag path, which is what exposes the alias"
    (is (some #(pure/entails? (:pi %) [:= 'ret [:get 'p__#0 :f]]) (normal-cases 'corpus.paper/foo)))))
