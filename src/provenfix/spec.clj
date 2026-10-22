(ns provenfix.spec
  "Spec language (DESIGN §3): user EDN -> internal summaries.

  Internal summary, shared by primitive and inferred specs:

    {:args    [a0 a1 ...]                       ; formal value names
     :pre     [{:when π :req θ :rule kw}]       ; each: π ⇒ history ∈ θ
     :cases   [{:pi π                           ; disjunctive post-states
                :trace [step ...]               ; [label value] | [:consume v]
                                                ; | {:invoke i :args [v ..] :times :once|:many}
                :ret term-or-nil
                :thrown? bool
                :future [{:f θ :rule kw :on-throw :must|:ignore}]}]
     :source  :primitive | :inferred}

  `ret` names the return value. Values in user formulae are the formal names,
  `ret`, or constants."
  (:require [clojure.walk :as walk]
            [provenfix.pure :as pure]
            [provenfix.re :as re]))

(defn formals [n] (mapv #(symbol (str "a" %)) (range n)))

(def default-throw-policy {:interop false :unknown false})

;; ---------------------------------------------------------------- core triplets

(defn- trace->steps
  "A post-condition trace must be a word: ε, one event, or a :cat of events."
  [t]
  (let [t (re/desugar t)]
    (cond
      (= t :eps) []
      (and (vector? t) (= :ev (first t))) [[(nth t 1) (nth t 2)]]
      (and (vector? t) (= :cat (first t)) (every? #(= :ev (first %)) (rest t)))
      (mapv (fn [[_ l v]] [l v]) (rest t))
      :else (throw (ex-info "post-condition traces must be words of concrete events" {:trace t})))))

(defn- normalise-cases
  "Cases are written as [[π θ] ...] or [[π θ {:rule ..}] ...]."
  [x]
  (or x []))

(defn- distribute-futures
  "Attaches each conditional future to the post cases where its condition holds,
  splitting a case when the condition is undecided."
  [cases futures]
  (reduce
   (fn [cases {cnd :when :as fu}]
     (vec (mapcat (fn [{:keys [pi] :as c}]
                    (let [with (pure/add pi cnd)
                          without (pure/add pi [:not cnd])]
                      (concat (map #(-> c (assoc :pi %) (update :future conj (dissoc fu :when))) with)
                              (map #(assoc c :pi %) without))))
                  cases)))
   cases futures))

(defn compile-core
  "One user triplet spec -> internal summary."
  [k {:keys [args pre post future throws rule on-throw consumes] :as spec}]
  (let [args (or args (formals (or (:arity spec) 1)))
        rule (or rule (keyword (str k) "future"))
        pre* (vec (for [[π θ opts] (normalise-cases pre)]
                    {:when π :req (re/desugar θ) :rule (or (:rule opts) (keyword (str k) "pre"))}))
        cases (vec (for [[π θ] (or (not-empty (normalise-cases post)) [[true :eps]])
                         pi (pure/add [] π)]
                     ;; :consumes — ownership of these arguments passes to the result
                     ;; (io/reader over a stream: closing the reader closes the stream)
                     {:pi pi
                      :trace (into (mapv (fn [i] [:consume (nth args i)]) consumes) (trace->steps θ))
                      :ret nil :thrown? false :future []}))
        fut (for [[π θ opts] (normalise-cases future)]
              {:when π :f (re/desugar θ) :rule (or (:rule opts) rule)
               :on-throw (or (:on-throw opts) on-throw :must)})
        cases (distribute-futures cases fut)]
    {:key k
     :args args
     :lazy (boolean (:lazy spec))
     :pre pre*
     :cases (cond-> cases
              ;; :throws-post — what has happened when it throws (slurp closes even then)
              throws (conj {:pi [] :trace (trace->steps (or (:throws-post spec) :eps))
                            :ret nil :thrown? true :future []}))
     :source :primitive}))

;; ---------------------------------------------------------------- lifecycles

(defn- label-base [lc]
  (if (namespace lc) (str (namespace lc) "." (name lc)) (name lc)))

(defn lifecycle-labels [lc]
  (let [b (label-base lc)]
    {:open (keyword b "open") :close (keyword b "close") :use (keyword b "use")
     :must-close (keyword b "must-close") :after-close (keyword b "use-after-close")
     :not-open (keyword b "not-open") :unchecked (keyword b "unchecked-failure")}))

(defn- handle-value [args handle]
  (if (= handle :ret) 'ret (nth args handle)))

(defn- subst-ret [f h] (pure/subst-formula f {:ret h 'ret h}))

(defn compile-lifecycle
  "Lifecycle shorthand -> {fn-key core-spec}."
  [lc {:keys [open close use on-throw reopen? idempotent-close?] :or {on-throw :must-close}}]
  (let [L (lifecycle-labels lc)
        on-throw* (if (= on-throw :ignore) :ignore :must)
        after-close (cond
                      ;; java.io.Closeable: closing again has no effect
                      idempotent-close? [:G [:not (:use L) 'h]]
                      reopen?
                      [:alt [:G [:and [:not (:use L) 'h] [:not (:close L) 'h]]]
                            [:U [:and [:not (:use L) 'h] [:not (:close L) 'h]] [:ev (:open L) 'h]]]
                      :else [:G [:not-any 'h]])
        spec-of (fn [opts n]
                  (let [args (or (:args opts) (formals (max n (or (:arity opts) 0))))]
                    args))
        arity-for (fn [{:keys [handle arity consumes]}]
                    (apply max (or arity 0) (if (number? handle) (inc handle) 0) (map inc consumes)))]
    (merge
     (into {} (for [[k {:keys [handle fails-when] :as o}] open
                    :let [args (spec-of o (arity-for o))
                          h (handle-value args (or handle :ret))
                          fails (some-> fails-when (subst-ret h))]]
                [k {:args args
                    :throws (:throws o)
                    :consumes (:consumes o)
                    ;; a successfully opened handle is never a boolean
                    :post (if fails
                            [[fails :eps] [[:and [:not fails] [:not= h false]] [:ev (:open L) h]]]
                            [[[:not= h false] [:ev (:open L) h]]])
                    :future (cond-> [[(if fails [:not fails] true) [:F [:ev (:close L) h]]
                                      {:rule (:must-close L) :on-throw on-throw*}]]
                              fails (conj [fails [:G [:not-any h]] {:rule (:unchecked L)}]))}]))
     (into {} (for [[k {:keys [handle requires-open] :or {requires-open true} :as o}] close
                    :let [args (spec-of o (arity-for o))
                          h (handle-value args handle)]]
                [k {:args args
                    :throws (boolean (:throws o))
                    :throws-post (when (= :closed (:throws o)) [:ev (:close L) h])
                    :pre (if requires-open [[true [:P [:ev (:open L) h]] {:rule (:not-open L)}]] [])
                    :post [[true [:ev (:close L) h]]]
                    :future [[true (walk/postwalk-replace {'h h} after-close)
                              {:rule (:after-close L)}]]}]))
     (into {} (for [[k {:keys [handle requires-open] :or {requires-open true} :as o}] use
                    :let [args (spec-of o (arity-for o))
                          h (handle-value args handle)]]
                [k {:args args
                    :throws (:throws o)
                    :lazy (:lazy o)
                    :pre (if requires-open [[true [:P [:ev (:open L) h]] {:rule (:not-open L)}]] [])
                    :post [[true [:ev (:use L) h]]]}])))))

;; ---------------------------------------------------------------- brackets, escapes, HOFs

(defn compile-bracket
  "A function that opens a fresh handle, passes it to the callback in argument
  `invokes`, and closes it afterwards (next.jdbc/transact, with-open style APIs)."
  [k {:keys [invokes lifecycle arity times] :or {times :once}}]
  (let [L (lifecycle-labels lifecycle)
        args (formals (max (or arity 0) (inc invokes)))
        h '%h]
    {:key k
     :args args
     :pre []
     :fresh [h]
     :cases [{:pi [] :ret nil :thrown? false
              :trace [[(:open L) h]
                      {:invoke invokes :args [h] :times times}
                      [(:close L) h]]
              :future [{:f (re/desugar [:G [:not-any h]]) :rule (:after-close L) :on-throw :must}]}]
     :source :primitive}))

(defn compile-hof
  "Higher-order functions that call a function argument: {:invokes i :times t
  :arity n}. A :many HOF traverses the collection in argument :over (default:
  the one after the callback) and passes its element; :collect says what the
  result's elements are (:ret the callback results, :input the traversed
  elements) and :same-size that it is empty iff the input is."
  [k {:keys [invokes times arity pass lazy over collect same-size] :or {times :many}}]
  (let [n (max (or arity 0) (inc invokes))
        args (formals n)
        over (or over (when (and (= :many times) (< (inc invokes) n)) (inc invokes)))]
    {:key k :args args :pre [] :lazy (boolean lazy)
     :cases [{:pi [] :ret nil :thrown? false :future []
              :trace [(cond-> {:invoke invokes :args (or pass (if over [:elem] [:fresh])) :times times}
                        over (assoc :over over)
                        collect (assoc :collect collect)
                        same-size (assoc :same-size true))]}]
     :source :primitive}))

(defn compile-escape [k positions arity]
  (let [args (formals (max (or arity 0) (inc (apply max positions))))]
    {:key k :args args :pre []
     :cases [{:pi [] :ret nil :thrown? false :future []
              :trace (mapv (fn [i] [:consume (nth args i)]) (sort positions))}]
     :source :primitive}))

;; ---------------------------------------------------------------- entry point

(defn- interop-key
  "java.sql.Connection/.close -> {:class \"java.sql.Connection\" :method \"close\"}"
  [k]
  (when (and (symbol? k) (namespace k))
    (cond (.startsWith (name k) ".") {:class (namespace k) :method (subs (name k) 1)}
          (and (= "new" (name k)) (re-find #"\.[A-Z]" (namespace k))) {:class (namespace k) :method "new"})))

(defn compile-specs
  "User spec map -> {:fns {sym summary} :interop [{:class :method :summary}] :config ..}.
  `:specs` entries may also be keyed by Class/.method or Class/new symbols."
  [{:keys [specs lifecycles brackets hofs escapes throw-policy] :as user}]
  (let [core (merge (into {} (mapcat (fn [[lc m]] (compile-lifecycle lc m)) lifecycles))
                    specs)
        sums (merge (into {} (for [[k s] core] [k (compile-core k s)]))
                    (into {} (for [[k b] brackets] [k (compile-bracket k b)]))
                    (into {} (for [[k h] hofs] [k (compile-hof k h)]))
                    (into {} (for [[k ps] escapes] [k (compile-escape k ps nil)])))]
    {:fns (into {} (remove (comp interop-key key)) sums)
     :interop (vec (for [[k s] sums :let [ik (interop-key k)] :when ik] (assoc ik :summary s)))
     :throw-policy (merge default-throw-policy throw-policy)
     :never-throws (set (:never-throws user))}))

(defn- lifecycle-fns [m]
  (set (for [[_ lc] (:lifecycles m) role [:open :close :use] k (keys (get lc role))] k)))

(defn- shadow
  "Removes from earlier lifecycles every function a later source models, so a
  project spec for java.io.FileInputStream/new replaces the shipped one instead
  of producing two competing summaries."
  [earlier later]
  (let [ks (into (lifecycle-fns later) (keys (:specs later)))]
    (update earlier :lifecycles
            (fn [lcs] (into {} (for [[n lc] lcs]
                                 [n (reduce (fn [lc role] (update lc role #(apply dissoc % ks))) lc [:open :close :use])]))))))

(defn merge-user-specs
  "Combines several user spec maps (built-ins, libraries, project); later wins."
  [& ms]
  (reduce (fn [acc m]
            (merge-with (fn [a b] (if (map? a) (merge a b) (into (vec a) b))) (shadow acc m) m))
          {} ms))
