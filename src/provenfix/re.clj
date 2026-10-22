(ns provenfix.re
  "IntRE trace formulae (FSE'24 Fig. 10) as EDN, with Brzozowski derivatives over
  a finite representative alphabet.

  Events (letters):  :any | [:ev label v] | [:not label v] | [:not-any v] | [:and p ...]
                     label may be :_ (any label), v may be :_ (any argument).
  Traces:            :eps | :bot | <event> | [:cat t ...] | [:alt #{t ...}]
                     | [:star t] | [:inter #{t ...}]

  Event predicates overlap (`_` vs `!close(x)`), so derivatives are never taken
  per predicate. Every check enumerates concrete representative events: each
  label mentioned plus one unmentioned label, crossed with each value class
  mentioned plus one unmentioned value. Within that alphabet every predicate
  evaluates to a definite boolean, which makes inclusion exact (DESIGN §1).

  Value identity is supplied by `canon` (value -> class representative); the
  analyzer decides aliasing before calling into this namespace."
  (:refer-clojure :exclude [cat])
  (:require [clojure.set :as set]
            [clojure.string :as str]))

(def other-label ::other-label)
(def other-value ::other-value)
(def universe [:star :any])

;; ---------------------------------------------------------------- shape

(defn event? [t]
  (or (= t :any)
      (and (vector? t) (#{:ev :not :not-any :and} (first t)))))

(defn op [t] (if (keyword? t) t (first t)))

;; ---------------------------------------------------------------- smart constructors

(declare cat alt star inter)

(defn cat [& ts]
  (let [ts (mapcat #(if (= :cat (op %)) (rest %) [%]) ts)]
    (cond (some #{:bot} ts) :bot
          :else (let [ts (remove #{:eps} ts)]
                  (case (count ts)
                    0 :eps
                    1 (first ts)
                    (into [:cat] ts))))))

(defn alt [& ts]
  (let [ts (into #{} (comp (mapcat #(if (= :alt (op %)) (second %) [%]))
                           (remove #{:bot}))
                 ts)]
    (cond (contains? ts universe) universe
          :else (case (count ts)
                  0 :bot
                  1 (first ts)
                  [:alt ts]))))

(defn star [t]
  (cond (#{:eps :bot} t) :eps
        (= :star (op t)) t
        :else [:star t]))

(defn inter [& ts]
  (let [ts (into #{} (comp (mapcat #(if (= :inter (op %)) (second %) [%]))
                           (remove #{universe}))
                 ts)]
    (cond (contains? ts :bot) :bot
          :else (case (count ts)
                  0 universe
                  1 (first ts)
                  [:inter ts]))))

(defn word
  "A trace consisting of exactly the given events."
  [events]
  (apply cat events))

;; ---------------------------------------------------------------- user syntax

(defn desugar
  "Expands LTL-style sugar into core constructors (TR Appendix A). Future
  operators read the remainder of an execution; past operators read the history
  that precedes a call. Vectors are used for :alt/:inter in user syntax."
  [t]
  (if (keyword? t)
    (case t
      (:eps :bot :any) t
      (throw (ex-info "unknown trace keyword" {:trace t})))
    (let [[o & xs] t
          d (fn [x] (desugar x))]
      (case o
        (:ev :not :not-any) t
        :and   (into [:and] (map d xs))
        :cat   (apply cat (map d xs))
        (:alt :or) (apply alt (map d (if (set? (first xs)) (first xs) xs)))
        :inter (apply inter (map d (if (set? (first xs)) (first xs) xs)))
        :star  (star (d (first xs)))
        ;; future-time
        :F     (cat universe (d (first xs)) universe)
        :G     (star (d (first xs)))
        :X     (cat :any (d (first xs)))
        :U     (cat (star (d (first xs))) (d (second xs)) universe)
        ;; past-time, used in preconditions over the history
        :P     (cat universe (d (first xs)) universe)
        :S     (cat universe (d (second xs)) (star (d (first xs))))
        (throw (ex-info "unknown trace operator" {:trace t}))))))

;; ---------------------------------------------------------------- traversal

(defn- children [t]
  (case (op t)
    (:cat) (rest t)
    (:alt :inter) (second t)
    :star [(second t)]
    :and (rest t)
    []))

(defn events-in [t]
  (if (event? t)
    (if (= :and (op t)) (cons t (mapcat events-in (rest t))) [t])
    (mapcat events-in (children t))))

(defn- atom-label [e] (case (op e) (:ev :not) (nth e 1) nil))
(defn- atom-value [e] (case (op e) (:ev :not) (nth e 2) :not-any (nth e 1) nil))

(defn labels [t]
  (into #{} (comp (keep atom-label) (remove #{:_})) (events-in t)))

(defn values [t]
  (into #{} (comp (keep atom-value) (remove #{:_})) (events-in t)))

(defn map-values
  "Rewrites every event argument v to (f v)."
  [t f]
  (letfn [(ev [e]
            (case (op e)
              :any e
              (:ev :not) (let [[o l v] e] [o l (if (= :_ v) v (f v))])
              :not-any [:not-any (f (second e))]
              :and (into [:and] (map ev (rest e)))))
          (go [t]
            (cond (event? t) (ev t)
                  (keyword? t) t
                  :else (case (op t)
                          :cat (apply cat (map go (rest t)))
                          :alt (apply alt (map go (second t)))
                          :inter (apply inter (map go (second t)))
                          :star (star (go (second t))))))]
    (go t)))

(defn subst [t m] (map-values t #(get m % %)))

;; ---------------------------------------------------------------- semantics

(defn matches?
  "Does predicate `p` hold for the concrete event [label value]?"
  [p [l v] canon]
  (case (op p)
    :any true
    :ev (let [[_ pl pv] p]
          (and (or (= :_ pl) (= pl l))
               (or (= :_ pv) (= (canon pv) (canon v)))))
    :not (not (matches? (assoc p 0 :ev) [l v] canon))
    :not-any (not= (canon (second p)) (canon v))
    :and (every? #(matches? % [l v] canon) (rest p))))

(defn nullable? [t]
  (case (op t)
    :eps true
    (:bot :any :ev :not :not-any :and) false
    :cat (every? nullable? (rest t))
    :alt (boolean (some nullable? (second t)))
    :inter (every? nullable? (second t))
    :star true))

(defn deriv
  "Brzozowski derivative of `t` by the concrete event `e` = [label value]."
  [t e canon]
  (letfn [(d [t]
            (if (event? t)
              (if (matches? t e canon) :eps :bot)
              (case (op t)
                (:eps :bot) :bot
                :cat (let [[h & r] (rest t)
                           rt (apply cat r)]
                       (if (nullable? h)
                         (alt (cat (d h) rt) (d rt))
                         (cat (d h) rt)))
                :alt (apply alt (map d (second t)))
                :inter (apply inter (map d (second t)))
                :star (cat (d (second t)) t))))]
    (d t)))

(defn reverse-trace [t]
  (cond (or (keyword? t) (event? t)) t
        :else (case (op t)
                :cat (apply cat (map reverse-trace (reverse (rest t))))
                :alt (apply alt (map reverse-trace (second t)))
                :inter (apply inter (map reverse-trace (second t)))
                :star (star (reverse-trace (second t))))))

;; ---------------------------------------------------------------- alphabet

(defn alphabet
  "Representative concrete events for deciding properties of `ts`."
  [ts canon]
  (let [ls (conj (apply set/union (map labels ts)) other-label)
        vs (conj (into #{} (map canon) (apply set/union (map values ts))) other-value)]
    (vec (for [l ls v vs] [l v]))))

(defn- canon-fn [canon] (fn [v] (if (= v other-value) v (canon v))))

;; ---------------------------------------------------------------- decisions

(defn inclusion
  "Decides L(t1) ⊆ L(t2) by bisimulation up to ACI over derivatives (the paper's
  [Unfold] with Γ as the visited set). Returns {:holds? true} or
  {:holds? false :witness [events ...]} with a shortest trace in t1 \\ t2."
  ([t1 t2] (inclusion t1 t2 identity))
  ([t1 t2 canon]
   (let [canon (canon-fn canon)
         sigma (alphabet [t1 t2] canon)]
     (loop [queue (conj clojure.lang.PersistentQueue/EMPTY [t1 t2 []])
            seen #{}]
       (if-let [[a b path] (peek queue)]
         (let [queue (pop queue)]
           (cond
             (or (contains? seen [a b]) (= a :bot) (= b universe))
             (recur queue seen)

             (and (nullable? a) (not (nullable? b)))
             {:holds? false :witness path}

             :else
             (recur (into queue (for [e sigma
                                      :let [a' (deriv a e canon)]
                                      :when (not= a' :bot)]
                                  [a' (deriv b e canon) (conj path e)]))
                    (conj seen [a b]))))
         {:holds? true})))))

(defn included? [t1 t2 & [canon]] (:holds? (inclusion t1 t2 (or canon identity))))

(defn empty-lang? [t & [canon]] (included? t :bot (or canon identity)))

(defn equivalent? [t1 t2 & [canon]]
  (and (included? t1 t2 (or canon identity)) (included? t2 t1 (or canon identity))))

(def ^:private residual-cache (atom {}))

(defn residual
  "Subtracts the concrete event `e` from obligation `t` (SAS'25 trace
  subtraction). Returns :bot when no continuation can satisfy `t` any more.
  Memoised on the value classes that matter to t and e."
  [t e canon]
  (let [m (into {} (map (fn [u] [u (canon u)])) (conj (values t) (second e)))
        k [t e m]]
    (if-let [hit (get @residual-cache k)]
      hit
      (let [c (fn [x] (get m x (canon x)))
            t' (deriv t e (canon-fn c))
            r (if (empty-lang? t' c) :bot t')]
        (when (> (count @residual-cache) 100000) (reset! residual-cache {}))
        (swap! residual-cache assoc k r)
        r))))

(defn residual-word [t events canon]
  (if (seq events)
    (reduce (fn [t e] (if (= t :bot) (reduced :bot) (residual t e canon))) t events)
    (if (empty-lang? t canon) :bot t)))

(defn right-quotient
  "The set of prefixes x such that x·w ∈ t, for the word `w` (used for
  precondition frames: what the caller's history must look like)."
  [t w canon]
  (let [canon* (canon-fn canon)]
    (reverse-trace (reduce (fn [r e] (deriv r e canon*))
                           (reverse-trace t)
                           (reverse w)))))

(defn member? [w t canon]
  (nullable? (reduce (fn [r e] (deriv r e (canon-fn canon))) t w)))

;; ---------------------------------------------------------------- printing

(defn- show-v [v] (cond (= v :_) "_" (= v other-value) "?" :else (pr-str v)))
(defn- show-l [l] (cond (= l :_) "_" (= l other-label) "?" (keyword? l) (subs (str l) 1) :else (str l)))

(defn show
  "Paper-style rendering, e.g. `_*·open(tx)·(!close(tx))*`."
  [t]
  (cond
    (= t :eps) "ε"
    (= t :bot) "⊥"
    (= t :any) "_"
    (event? t) (case (op t)
                 :ev (str (show-l (nth t 1)) "(" (show-v (nth t 2)) ")")
                 :not (str "!" (show-l (nth t 1)) "(" (show-v (nth t 2)) ")")
                 :not-any (str "!_(" (show-v (second t)) ")")
                 :and (str/join "∧" (map show (rest t))))
    :else (case (op t)
            :cat (str/join "·" (map #(if (= :alt (op %)) (str "(" (show %) ")") (show %)) (rest t)))
            :alt (str/join " ∨ " (sort (map show (second t))))
            :inter (str/join " ∩ " (sort (map #(str "(" (show %) ")") (second t))))
            :star (let [s (show (second t))]
                    (str (if (or (event? (second t)) (keyword? (second t))) s (str "(" s ")")) "*")))))

(defn show-event [[l v]] (str (show-l l) "(" (show-v v) ")"))
