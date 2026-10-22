(ns provenfix.pure
  "Path constraints (the paper's π) restricted to what Clojure guards express:
  equality and disequality between terms, nil/truthiness, and integer bounds
  against constants.

  Terms:    symbol (symbolic value) | constant | [:get term key] (access path)
            Symbols whose name starts with `%` are fresh values produced inside
            the analysed body; they are assumed distinct from every other
            non-constant term unless an equality says otherwise.
  Formulae: true | false | [:= a b] | [:not= a b] | [:nil? a] | [:some? a]
            | [:truthy a] | [:falsy a] | [:< a n] | [:<= a n] | [:> a n] | [:>= a n]
            | [:and f ...] | [:or f ...] | [:not f]

  A conjunction is a vector of atoms: [:= a b], [:not= a b], [:cmp op a n]."
  (:require [clojure.set :as set]))

(defn path? [t] (and (vector? t) (= :get (first t))))
(defn fresh? [t] (and (symbol? t) (nil? (namespace t)) (.startsWith (name t) "%")))
(defn opaque?
  "Fresh values produced by code the analysis cannot see (`%?n`)."
  [t] (and (fresh? t) (.startsWith (name t) "%?")))
(defn constant? [t] (not (or (symbol? t) (path? t))))

(defn root [t] (if (path? t) (recur (second t)) t))

;; ---------------------------------------------------------------- normal forms

(def ^:private flip {:< :>=, :<= :>, :> :<=, :>= :<})

(defn- nnf [f neg?]
  (cond
    (true? f) (if neg? false true)
    (false? f) (if neg? true false)
    :else
    (let [[o & xs] f]
      (case o
        :and (into [(if neg? :or :and)] (map #(nnf % neg?) xs))
        :or  (into [(if neg? :and :or)] (map #(nnf % neg?) xs))
        :not (nnf (first xs) (not neg?))
        :=   [(if neg? :not= :=) (first xs) (second xs)]
        :not= [(if neg? := :not=) (first xs) (second xs)]
        :nil?  (nnf [:= (first xs) nil] neg?)
        :some? (nnf [:not= (first xs) nil] neg?)
        :truthy (nnf [:and [:not= (first xs) nil] [:not= (first xs) false]] neg?)
        :falsy  (nnf [:or [:= (first xs) nil] [:= (first xs) false]] neg?)
        (:< :<= :> :>=) [:cmp (if neg? (flip o) o) (first xs) (second xs)]
        (throw (ex-info "unknown pure formula" {:formula f}))))))

(defn- dnf* [f]
  (cond
    (true? f) [[]]
    (false? f) []
    :else (case (first f)
            :and (reduce (fn [acc g] (for [a acc b (dnf* g)] (into a b))) [[]] (rest f))
            :or (mapcat dnf* (rest f))
            [[f]])))

(defn dnf
  "Disjunctive normal form: a seq of conjunctions (vectors of atoms)."
  [f]
  (dnf* (nnf f false)))

;; ---------------------------------------------------------------- closure

(defn- subterms [t] (if (path? t) (cons t (subterms (second t))) [t]))

(defn- atom-terms [a]
  (case (first a)
    (:= :not=) [(nth a 1) (nth a 2)]
    :cmp [(nth a 2)]))

(defn- find* [parent t]
  (let [p (get parent t t)] (if (= p t) t (recur parent p))))

(defn- union [parent a b]
  (let [ra (find* parent a) rb (find* parent b)]
    (if (= ra rb) parent (assoc parent ra rb))))

(defn- congruence
  "Union-find closed under a=b ⇒ a.k=b.k."
  [cs]
  (let [terms (into #{} (comp (mapcat atom-terms) (mapcat subterms)) cs)
        parent (reduce (fn [p [o a b]] (if (= o :=) (union p a b) p)) {} cs)]
    (loop [parent parent]
      (let [canon (fn canon [t] (if (path? t) [:get (canon (second t)) (nth t 2)] (find* parent t)))
            groups (vals (group-by (fn [t] (if (path? t) [:get (find* parent (canon (second t))) (nth t 2)] ::none))
                                   (filter path? terms)))
            parent' (reduce (fn [p g] (reduce #(union %1 (first g) %2) p (rest g))) parent groups)]
        (if (= parent parent') {:parent parent :terms terms} (recur parent'))))))

(defn- classes [{:keys [parent terms]}]
  (group-by #(find* parent %) terms))

;; ---------------------------------------------------------------- satisfiability

(defn sat?
  "Is the conjunction satisfiable?"
  [cs]
  (let [cc (congruence cs)
        rep #(find* (:parent cc) %)
        cls (classes cc)
        const-of (into {} (for [[r ts] cls
                                :let [cs (distinct (filter constant? ts))]]
                            [r cs]))]
    (and
     ;; at most one constant per class
     (every? #(<= (count %) 1) (vals const-of))
     ;; disequalities
     (every? (fn [[o a b]] (or (not= o :not=) (not= (rep a) (rep b)))) cs)
     ;; bounds: a class with a comparison holds a number, and the bounds must leave room
     (every? (fn [[r cmps]]
               (let [c (first (get const-of r))
                     lo (reduce max Double/NEGATIVE_INFINITY
                                (for [[_ o _ n] cmps :when (#{:> :>=} o)] (if (= o :>) (+ n 0.5) n)))
                     hi (reduce min Double/POSITIVE_INFINITY
                                (for [[_ o _ n] cmps :when (#{:< :<=} o)] (if (= o :<) (- n 0.5) n)))]
                 (and (or (nil? c) (number? c))
                      (if (number? c) (<= lo c hi) (<= lo hi)))))
             (group-by #(rep (nth % 2)) (filter #(= :cmp (first %)) cs))))))

(defn add
  "Conjoins formula `f` to conjunction `conj`; returns the satisfiable results
  (one per DNF disjunct)."
  [cs f]
  (filter sat? (map #(vec (distinct (into cs %))) (dnf f))))

(defn entails? [cs f]
  (empty? (add cs [:not f])))

(defn feasible? [cs f] (boolean (seq (add cs f))))

;; ---------------------------------------------------------------- identity

(defn canon-fn
  "Returns a function mapping each term to the representative of its class,
  choosing the representative with the lowest (rank term). Path members are
  ranked by their canonical form, so a class containing [:get %m :k] where %m
  = ret is represented by [:get ret :k]."
  ([cs] (canon-fn cs (constantly 0)))
  ([cs rank]
   (let [cc (congruence cs)
         cls (classes cc)
         memo (atom {})
         key-of (fn [t] [(if (constant? t) -1 (rank t)) (pr-str t)])]
     (letfn [(best [r seen]
               (if (contains? @memo r)
                 (@memo r)
                 (let [ms (get cls r)
                       forms (for [t ms
                                   :let [br (when (path? t) (find* (:parent cc) (second t)))]
                                   :when (not (and (path? t) (seen br)))]
                               (if (path? t) [:get (best br (conj seen r)) (nth t 2)] t))
                       b (if (seq forms) (first (sort-by key-of forms)) r)]
                   (swap! memo assoc r b)
                   b)))
             (canon [t]
               (let [t' (if (path? t) [:get (canon (second t)) (nth t 2)] t)
                     r (find* (:parent cc) t')]
                 (if (contains? cls r) (best r #{}) t')))]
       canon))))

(def ^:private canon-cache (atom {}))

(defn canon-of
  "Memoised (canon-fn cs) with the default ranking."
  [cs]
  (or (get @canon-cache cs)
      (let [f (canon-fn cs)]
        (when (> (count @canon-cache) 20000) (reset! canon-cache {}))
        (swap! canon-cache assoc cs f)
        f)))

(defn eq-status
  "Is a = b under conj? :eq, :neq or :unknown. Fresh values are distinct from
  every other non-constant term unless an equality says otherwise."
  [cs a b]
  (cond
    (= a b) :eq
    (not (sat? (conj cs [:= a b]))) :neq
    (not (sat? (conj cs [:not= a b]))) :eq
    (and (or (fresh? a) (fresh? b)) (not (constant? a)) (not (constant? b))) :neq
    :else :unknown))

;; ---------------------------------------------------------------- projection

(defn project
  "Keeps the information in `cs` about terms satisfying `keep?` (paths are
  kept when their canonical root is). Equalities through dropped terms are
  preserved by rewriting members into canonical forms first."
  [cs keep?]
  (let [keep* #(or (constant? %) (keep? (root %)))
        rank #(if (keep* %) 0 1)
        canon (canon-fn cs rank)
        cc (congruence cs)
        member (fn [t] (if (path? t) [:get (canon (second t)) (nth t 2)] t))
        eqs (for [[_ ts] (classes cc)
                  :let [ks (sort-by (juxt #(if (constant? %) -1 0) pr-str)
                                    (distinct (filter keep* (map member ts))))]
                  t (rest ks)]
              [:= (first ks) t])
        others (for [[o a b :as at] cs
                     :when (not= o :=)
                     :let [at' (case o
                                 :not= [:not= (canon a) (canon b)]
                                 :cmp [:cmp a (canon b) (nth at 3)])]
                     :when (every? keep* (atom-terms at'))]
                 at')]
    (vec (distinct (remove #(every? constant? (atom-terms %)) (concat eqs others))))))

(defn terms-of [cs] (into #{} (mapcat atom-terms) cs))

(defn ->formula [cs]
  (case (count cs)
    0 true
    1 (let [[o a b n] (first cs)] (if (= o :cmp) [a b n] [o a b]))
    (into [:and] (map (fn [[o a b n]] (if (= o :cmp) [a b n] [o a b])) cs))))

(defn subst
  "Rewrites terms (and path roots) by map m."
  [cs m]
  (letfn [(st [t] (if (path? t) [:get (st (second t)) (nth t 2)] (get m t t)))]
    (mapv (fn [[o a b n]]
            (case o
              (:= :not=) [o (st a) (st b)]
              :cmp [o a (st b) n]))
          cs)))

(defn subst-formula
  "Rewrites terms inside a (non-normalised) formula."
  [f m]
  (letfn [(st [t] (if (path? t) [:get (st (second t)) (nth t 2)] (if (map? m) (get m t t) (m t))))]
    (cond (boolean? f) f
          :else (let [[o & xs] f]
                  (case o
                    (:and :or :not) (into [o] (map #(subst-formula % m) xs))
                    (:= :not=) [o (st (first xs)) (st (second xs))]
                    (:nil? :some? :truthy :falsy) [o (st (first xs))]
                    (:< :<= :> :>=) [o (st (first xs)) (second xs)])))))
