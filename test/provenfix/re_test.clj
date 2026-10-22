(ns provenfix.re-test
  "AC1: the derivative-based inclusion checker against an independent oracle.
  The oracle is a backtracking matcher over a concrete alphabet that is larger
  than the representative one (labels and values that no formula mentions), so
  it does not rely on the representative-alphabet argument it is checking."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.test.check :as tc]
            [clojure.test.check.clojure-test :refer [defspec]]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop]
            [provenfix.re :as re]))

;; ---------------------------------------------------------------- oracle

(def labels [:a :b])
(def vals* ['x 'y])
(def concrete-labels [:a :b :c1])
(def concrete-values ['x 'y 'z1 'z2])

(defn- ev-holds? [p [l v] canon]
  (cond
    (= p :any) true
    :else (case (first p)
            :ev (and (or (= :_ (nth p 1)) (= l (nth p 1)))
                     (or (= :_ (nth p 2)) (= (canon v) (canon (nth p 2)))))
            :not (not (ev-holds? (assoc p 0 :ev) [l v] canon))
            :not-any (not= (canon v) (canon (second p)))
            :and (every? #(ev-holds? % [l v] canon) (rest p)))))

(defn- ends
  "Set of j such that w[i..j) is in the language of t."
  [t w i canon]
  (cond
    (= t :eps) #{i}
    (= t :bot) #{}
    (re/event? t) (if (and (< i (count w)) (ev-holds? t (w i) canon)) #{(inc i)} #{})
    :else
    (case (first t)
      :cat (reduce (fn [is part] (into #{} (mapcat #(ends part w % canon)) is)) #{i} (rest t))
      :alt (into #{} (mapcat #(ends % w i canon)) (second t))
      :inter (apply clojure.set/intersection (map #(ends % w i canon) (second t)))
      :star (loop [acc #{i} frontier #{i}]
              (let [nxt (into #{} (comp (mapcat #(ends (second t) w % canon)) (remove acc)) frontier)]
                (if (empty? nxt) acc (recur (into acc nxt) nxt)))))))

(defn- in? [t w canon] (contains? (ends t w 0 canon) (count w)))

(defn- words [n]
  (let [sigma (vec (for [l concrete-labels v concrete-values] [l v]))]
    (mapcat (fn [k] (reduce (fn [ws _] (for [w ws e sigma] (conj w e))) [[]] (range k)))
            (range (inc n)))))

(def words-3 (vec (words 3)))

;; ---------------------------------------------------------------- generators

(def gen-value (gen/elements (conj vals* :_)))
(def gen-label (gen/elements (conj labels :_)))

(def gen-atom
  (gen/one-of [(gen/return :any)
               (gen/fmap (fn [[l v]] [:ev l v]) (gen/tuple gen-label gen-value))
               (gen/fmap (fn [[l v]] [:not l v]) (gen/tuple gen-label gen-value))
               (gen/fmap (fn [v] [:not-any v]) (gen/elements vals*))]))

(def gen-event
  (gen/frequency [[5 gen-atom]
                  [1 (gen/fmap (fn [[a b]] [:and a b]) (gen/tuple gen-atom gen-atom))]]))

(def gen-trace
  (gen/recursive-gen
   (fn [inner]
     (gen/frequency [[3 (gen/fmap #(apply re/cat %) (gen/vector inner 2 3))]
                     [2 (gen/fmap #(apply re/alt %) (gen/vector inner 2))]
                     [2 (gen/fmap re/star inner)]
                     [1 (gen/fmap #(apply re/inter %) (gen/vector inner 2))]]))
   (gen/frequency [[6 gen-event] [1 (gen/return :eps)] [1 (gen/return :bot)]])))

(def gen-canon
  (gen/elements [identity (fn [v] (if (= v 'y) 'x v))]))

;; ---------------------------------------------------------------- properties

(defn- agrees? [t1 t2 canon]
  (let [{:keys [holds? witness]} (re/inclusion t1 t2 canon)]
    (if holds?
      ;; no bounded counterexample may exist
      (not-any? #(and (in? t1 % canon) (not (in? t2 % canon))) words-3)
      ;; the witness must be a genuine counterexample
      (and (in? t1 witness canon) (not (in? t2 witness canon))))))

(defspec inclusion-matches-oracle 10000
  (prop/for-all [t1 gen-trace t2 gen-trace canon gen-canon]
    (agrees? t1 t2 canon)))

(defspec inclusion-against-own-union 500
  (prop/for-all [t1 gen-trace t2 gen-trace canon gen-canon]
    (and (re/included? t1 (re/alt t1 t2) canon)
         (re/included? (re/inter t1 t2) t1 canon))))

(defspec residual-matches-membership 1000
  (prop/for-all [t gen-trace canon gen-canon w (gen/elements words-3)]
    ;; residual ≠ ⊥ <=> some extension w·u is in t ; w ∈ t <=> nullable residual
    (let [r (re/residual-word t w canon)]
      (and (if (= r :bot)
             (not-any? #(in? t (into w %) canon) words-3)
             (let [{u :witness} (re/inclusion r :bot canon)]
               (in? t (into w u) canon)))
           (= (in? t w canon) (and (not= r :bot) (re/nullable? r)))))))

(defspec right-quotient-correct 800
  (prop/for-all [t gen-trace canon gen-canon w (gen/elements (take 200 words-3))
                 x (gen/elements (take 200 words-3))]
    (= (in? (re/right-quotient t w canon) x canon)
       (in? t (into x w) canon))))

;; ---------------------------------------------------------------- examples

(deftest paper-false-failure
  (testing "_·a ⊑ (!close(x)·a) ∨ (close(x)·a): per-predicate derivatives refute this, minterms must not"
    (let [a [:ev :a :_]
          t1 (re/cat :any a)
          t2 (re/alt (re/cat [:not :close 'x] a) (re/cat [:ev :close 'x] a))]
      (is (re/included? t1 t2)))))

(deftest sugar
  (let [open [:ev :open 'h] close [:ev :close 'h]
        must-close (re/desugar [:F close])
        no-use (re/desugar [:G [:not-any 'h]])]
    (is (re/member? [[:close 'h]] must-close identity))
    (is (re/member? [[:use 'h] [:close 'h] [:log 'z]] must-close identity))
    (is (not (re/member? [[:use 'h]] must-close identity)))
    (is (= :bot (re/residual no-use [:use 'h] identity)))
    (is (not= :bot (re/residual no-use [:use 'k] identity)))
    (testing "aliasing decided by canon"
      (is (= :bot (re/residual no-use [:use 'k] (fn [v] (if (= v 'k) 'h v))))))
    (testing "precondition frame"
      (let [pre (re/desugar [:P open])]
        (is (re/nullable? (re/right-quotient pre [[:open 'h] [:use 'h]] identity)))
        (is (not (re/nullable? (re/right-quotient pre [[:use 'h]] identity))))))))
