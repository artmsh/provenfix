(ns provenfix.analyze
  "Forward reasoning over the IR (DESIGN §4–5).

  A state is one path through the function body:
    {:pi    pure conjunction (path constraint)
     :hist  [{:l :v :loc}]   events emitted since function entry (the paper's θ)
     :obls  [{:f θ :rule :on-throw :origin}]  pending future obligations (SAS'25 F)
     :k     :normal | :throw | :recur
     :val   term of the last evaluated expression
     :env   {local -> term}  :closures {term -> closure}  :bools {term -> formula}
     :reqs  inferred precondition frames}

  Every event is subtracted from every pending obligation; ⊥ is a violation at
  that event. At function exit an obligation that is not nullable becomes part
  of the inferred future when it mentions only parameters/ret, and is a leak
  otherwise. Values whose identity cannot be decided are assumed distinct."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [provenfix.pure :as pure]
            [provenfix.re :as re]))

(def ^:dynamic *max-states* 256)
(def ^:dynamic *max-inline-depth* 4)
(def ^:dynamic *fn-budget-steps*
  "Work budget for one arity, in evaluation steps (one per state per IR node).
  Exceeding it makes the var unknown to its callers (no summary) and warns,
  like the path cap: `diff` treats it as analysis loss. Counted in steps, not
  time, so the same code gets the same verdict on a busy CI runner."
  (or (some-> (System/getenv "PROVENFIX_FN_BUDGET_STEPS") Long/parseLong) 1000000))

(def ^:dynamic *fn-budget-ms*
  "Wall-clock backstop for one arity, against a step that never returns
  (solver blowup); far above what the step budget allows on normal hardware.
  Hitting it is nondeterministic and says so in the warning."
  (or (some-> (System/getenv "PROVENFIX_FN_BUDGET_MS") Long/parseLong) 600000))

;; ---------------------------------------------------------------- context

(defn make-ctx
  "specs: output of provenfix.spec/compile-specs. mode: :bugs (default) or :verify."
  [specs mode]
  {:specs specs
   :mode mode
   :summaries (atom {})          ; [sym arity] -> summary ; [sym :variadic n] too
   :findings (atom [])
   :warnings (atom [])
   :counter (atom 0)
   :fn nil})

(defn- fresh [ctx] (symbol (str "%" (swap! (:counter ctx) inc))))
(defn- opaque [ctx] (symbol (str "%?" (swap! (:counter ctx) inc))))

(defn- abrupt? [st] (not= :normal (:k st)))

(defn- term? [v] (or (symbol? v) (pure/path? v) (pure/constant? v)))

(defn pretty-value [v]
  (cond (symbol? v) (str/replace (str v) #"__#\d+$" "")
        (pure/path? v) (str "(" (nth v 2) " " (pretty-value (second v)) ")")
        :else (pr-str v)))

(defn- show-trace [t] (re/show (re/map-values t #(symbol (pretty-value %)))))

;; ---------------------------------------------------------------- findings

(defn namer
  "Renders values with the source names of the locals bound to them."
  [st]
  (let [c (pure/canon-of (:pi st))
        names (reduce (fn [m [local v]]
                        (let [k (c v)]
                          (if (contains? m k) m (assoc m k (symbol (pretty-value local))))))
                      {} (sort-by (comp str key) (:env st)))]
    (fn pv [v]
      (let [k (c v)]
        (cond (contains? names k) (names k)
              (pure/path? k) (symbol (str "(" (nth k 2) " " (pv (second k)) ")"))
              :else (symbol (pretty-value k)))))))

(defn- report!
  "finding :msg may be a function of the value namer."
  [ctx st finding]
  (let [pv (namer st)]
    (swap! (:findings ctx) conj
           (assoc finding
                  :msg (let [m (:msg finding)] (if (fn? m) (m pv) m))
                  :handle-src (some->> (:obligation finding) re/values (remove pure/constant?) (sort-by str) first pv str)
                  :event-src (some-> finding :event :v pv str)
                  :fn (:fn ctx)
                  :path-kind (if (= :throw (:k st)) :throw :normal)
                  :witness (mapv (fn [e] (assoc (select-keys e [:l :v :loc]) :name (str (pv (:v e))))) (:hist st))))))

(defn- canon [st] (pure/canon-of (:pi st)))

;; ---------------------------------------------------------------- events

(defn- alias-hazards
  "Values u in obligation o whose identity with event value v is undecided and
  whose identification would make the event a violation (DESIGN §5)."
  [st o [l v] c]
  (for [u (re/values (:f o))
        :when (= :unknown (pure/eq-status (:pi st) v u))
        :let [cv (c v) cu (c u)
              c' (fn [x] (let [y (c x)] (if (= y cv) cu y)))]
        :when (= :bot (re/residual (:f o) [l v] c'))]
    [:= v u]))

(defn- violation-msg [o l v]
  (fn [pv]
    (format "%s violates %s, required by %s at line %s"
            (re/show-event [l (pv v)])
            (re/show (re/map-values (:f o) pv))
            (-> o :origin :callee)
            (-> o :origin :loc :line))))

(declare emit*)

(defn- born-after?
  "Is v (rooted at) a fresh or opaque value numbered after counter value n?"
  [n v]
  (let [r (pure/root v)]
    (boolean (and (symbol? r)
                  (when-let [[_ k] (re-matches #"%\??(\d+)" (name r))]
                    (> (Long/parseLong k) n))))))

(defn- emit
  "Appends event [l v] at loc and subtracts it from every pending obligation.
  Undecided aliasing is assumed distinct; when identifying the values would
  violate an obligation, the assumption becomes a precondition of the current
  function ({:when v=u :req ⊥}), and in --verify mode also a latent finding."
  [ctx st [l v] loc]
  (if (and (:capture ctx) (not (born-after? (:capture ctx) v)))
    ;; inside a lazy producer: an event on a value from outside happens when the
    ;; value is realised; a handle created by the producer itself lives entirely
    ;; inside it, so its events keep their order with its own obligations
    (update st :captured (fnil conj []) [l v loc])
    (emit* ctx st [l v] loc)))

(defn- emit*
  [ctx st [l v] loc]
  (let [c (canon st)
        ev {:l l :v v :loc loc}
        st' (update st :hist conj ev)
        [obls reqs]
        (reduce
         (fn [[acc reqs] o]
           (let [r (re/residual (:f o) [l v] c)
                 hz (alias-hazards st o [l v] c)]
             (doseq [eq hz :when (= :verify (:mode ctx))]
               (report! ctx st' {:kind :violation :rule (:rule o) :loc loc :origin (:origin o)
                                 :event {:l l :v v} :assumed eq :msg (violation-msg o l v)}))
             (let [reqs (into reqs (for [eq hz]
                                     {:alias-eq eq :req :bot :rule (:rule o)
                                      :callee (-> o :origin :callee) :loc loc}))]
               (cond
                 (= r :bot)
                 (do (report! ctx st' {:kind :violation :rule (:rule o) :loc loc :origin (:origin o)
                                       :event {:l l :v v} :msg (violation-msg o l v)
                                       :decisions (:decisions st) :obligation (:f o)})
                     [acc reqs])
                 (= r re/universe) [acc reqs]
                 :else [(conj acc (assoc o :f r)) reqs]))))
         [[] []] (:obls st))]
    (-> st' (assoc :obls obls) (update :reqs into reqs))))

(declare consume*)

(defn- locals-in
  "Local names referenced anywhere inside an IR subtree."
  [ir]
  (let [acc (transient #{})]
    (letfn [(walk [x]
              (cond (map? x) (do (when (= :local (:op x)) (conj! acc (:name x)))
                                 (when (= :local (-> x :target :kind)) (conj! acc (-> x :target :name)))
                                 (run! walk (vals x)))
                    (sequential? x) (run! walk x)
                    :else nil))]
      (walk ir))
    (persistent! acc)))

(defn- consume
  "Fig. 13 consume(v): the value escapes, every obligation mentioning it is
  treated as discharged. A closure escapes together with what it captured."
  [st v loc]
  (if-let [cl (get-in st [:closures v])]
    (reduce #(consume %1 %2 loc) st
            (if (= :fn (:kind cl)) (vals (select-keys (:env cl) (locals-in (:arities cl)))) []))
    (consume* st v loc)))

(defn- owned-by
  "Predicate on canonical terms: v itself and what it holds. Owning a map owns
  its fields, so (reset! a {:connection c}) hands c over too."
  [st v]
  (let [c (canon st)
        cv (c v)
        fields (into #{} (comp (filter #(and (pure/path? %) (= cv (c (second %))))) (map c))
                     (tree-seq coll? seq (:pi st)))]
    (fn [x] (or (= cv x) (= cv (pure/root x)) (contains? fields x)))))

(defn- consume*
  [st v loc]
  (let [c (canon st)
        owned? (owned-by st v)]
    (-> st
        (update :hist conj {:l ::consume :v v :loc loc})
        (update :obls (fn [os] (filterv (fn [o] (not-any? #(owned? (c %)) (re/values (:f o)))) os))))))

(declare elem assume)

(defn- owned-terms
  "Canonical terms of pending obligations that v holds (v itself or its fields)."
  [st v]
  (let [c (canon st) owned? (owned-by st v)]
    (into #{} (comp (mapcat (comp re/values :f)) (map c) (filter owned?)) (:obls st))))

(defn- collect-into
  "merge/into/concat/conj build r out of `froms` (and `items`, added as
  elements): when exactly one obligated handle moves, it becomes r's
  representative element. The original binding still names it, so closing
  either discharges the obligation. With several handles the representative
  cannot stand for all of them and nothing is recorded (closing through r
  then goes unseen)."
  [st r froms items]
  (let [c (canon st)
        mentioned (into #{} (comp (mapcat (comp re/values :f)) (map c)) (:obls st))
        moved (into (set (mapcat #(owned-terms st %) froms))
                    (comp (map c) (filter mentioned)) items)]
    (if (= 1 (count moved))
      (or (first (assume st [:= (elem r) (first moved)])) st)
      st)))

;; ---------------------------------------------------------------- pure helpers

(defn- assume [st f]
  (map #(assoc st :pi %) (pure/add (:pi st) f)))

(defn- set-val [st v] (assoc st :val v))

(defn- bool-val
  "A fresh boolean term standing for formula f (used by `if`)."
  [ctx st f]
  (let [b (fresh ctx)]
    (-> st (assoc-in [:bools b] f) (set-val b))))

(defn- test-formula [st v]
  (if-let [f (get (:bools st) v)]
    f
    [:truthy v]))

;; ---------------------------------------------------------------- summaries

(defn lookup-summary
  "Primitive specs win over inferred summaries: a spec is a deliberate model of
  the function, its body is not."
  [ctx sym n]
  (or (get-in ctx [:specs :fns sym])
      (let [sums @(:summaries ctx)]
        (or (get sums [sym n])
            (some (fn [[[s k] v]] (when (and (= s sym) (vector? k) (<= (second k) n)) v)) sums)))))

(defn- interop-summary [ctx {:keys [kind class method]} nargs]
  (let [method (if (= kind :new) "new" method)]
    (some (fn [{c :class m :method s :summary}]
            (when (and (= m method)
                       (or (nil? class)
                           (= c class)
                           (try (.isAssignableFrom (Class/forName c) (Class/forName class))
                                (catch Throwable _ false))))
              s))
          (get-in ctx [:specs :interop]))))

(declare ev call-closure)

(defn- pre-frame
  "What the caller's history must look like for `req` to hold after the local
  history; nil when the local history already satisfies it, :bot when nothing can.
  In bug-finding mode a requirement about opaque values is not reported."
  [ctx st theta]
  (let [c (canon st)
        h (mapv (juxt :l :v) (remove #(= ::consume (:l %)) (:hist st)))
        r (re/right-quotient theta h c)
        locals (filter pure/fresh? (map c (re/values r)))
        u (if (seq locals)
            (re/star (into [:and] (map (fn [v] [:not-any v]) locals)))
            re/universe)
        r' (re/inter r u)
        consts (filter pure/constant? (map c (re/values theta)))]
    (cond (some nil? consts) nil   ; nil handles are the unchecked-failure rule's concern
          (and (re/empty-lang? r' c) (some pure/opaque? locals) (not= :verify (:mode ctx))) nil
          (re/empty-lang? r' c) :bot
          (re/included? u r' c) nil
          :else r')))

(defn- decide-when
  "Splits st on a requirement's path condition, then decides its alias equality
  (if any) with eq-status, so separately created values are never assumed
  equal. Returns [[state applies?] ...] with applies? true, false or :unknown."
  [st cnd alias-eq]
  (for [[st ok] (concat (map (fn [pi] [(assoc st :pi pi) false]) (pure/add (:pi st) [:not cnd]))
                        (map (fn [pi] [(assoc st :pi pi) true]) (pure/add (:pi st) cnd)))]
    (if (and ok alias-eq)
      [st (case (pure/eq-status (:pi st) (nth alias-eq 1) (nth alias-eq 2))
            :eq true :neq false :unknown :unknown)]
      [st ok])))

(defn- check-pre [ctx loc callee st {cnd :when req :req rule :rule eq :alias-eq}]
  (for [[st applies?] (decide-when st cnd eq)]
    (cond
      (false? applies?) st
      ;; undecided alias condition: becomes our own precondition
      (= :unknown applies?) (update st :reqs conj {:alias-eq eq :req req :rule rule
                                                   :callee callee :loc loc})
      :else
      (let [fr (pre-frame ctx st req)]
        (cond
          (nil? fr) st
          (= :bot fr)
          (do (report! ctx st {:kind :pre :rule rule :loc loc
                               :origin {:callee callee :loc loc}
                               :msg (if eq
                                      (fn [pv] (format "%s requires distinct arguments: %s and %s are the same value"
                                                       callee (pv (nth eq 1)) (pv (nth eq 2))))
                                      (fn [pv] (format "%s requires history %s" callee
                                                       (re/show (re/map-values req pv)))))})
              st)
          :else (update st :reqs conj {:req fr :rule rule :callee callee :loc loc}))))))

(def ^:private elem-key :provenfix/elem)
(def ^:private empty-key :provenfix/empty)

(defn- elem
  "The representative element of collection c (bag predicates, DESIGN §5)."
  [c] [:get c elem-key])

(defn- inst
  "Instantiates summary values via map m (formals, ret, fresh)."
  [m v] (if (pure/path? v) [:get (inst m (second v)) (nth v 2)] (get m v v)))

(defn- run-steps [ctx st steps m loc callee]
  (reduce
   (fn [states step]
     (mapcat
      (fn [st]
        (cond
          (abrupt? st) [st]
          (map? step)
          (let [{i :invoke args :args times :times} step
                f (inst m (nth (:args-formals m) i nil))
                coll (some->> (:over step) (nth (:args-formals m)) (inst m))
                coll (when (and coll (not (pure/constant? coll))) coll)
                ret (get m 'ret)
                argv (mapv #(cond (= :fresh %) (fresh ctx)
                                  (= :elem %) (if coll (elem coll) (fresh ctx))
                                  :else (inst m %))
                           args)
                ;; bag predicates (DESIGN §5): zero iterations only over an empty collection
                with (fn [st f] (for [pi (pure/add (:pi st) f)] (assoc st :pi pi)))
                size (if (and coll (:same-size step)) [:= [:get ret empty-key] [:get coll empty-key]] [:and])
                zero (if (and coll (= :many times))
                       (with st [:and size [:= [:get coll empty-key] true]])
                       [st])
                some-iter (if coll (with st [:and size [:= [:get coll empty-key] false]]) [st])
                called (for [st some-iter
                             st' (call-closure ctx st f argv loc)
                             st' (cond
                                   (abrupt? st') [st']
                                   (and (= :ret (:collect step)) (term? (:val st')))
                                   (with st' [:= (elem ret) (:val st')])
                                   ;; reduce: the result is the last accumulator
                                   (and (= :value (:collect step)) (term? (:val st')))
                                   (with st' [:= ret (:val st')])
                                   (and (= :input (:collect step)) coll)
                                   (with st' [:= (elem ret) (elem coll)])
                                   :else [st'])]
                         st')]
            (if (= :many times) (concat zero called) called))
          (= :consume (first step)) [(consume st (inst m (second step)) loc)]
          :else [(emit ctx st [(first step) (inst m (second step))] loc)]))
      states))
   [st] steps))

(defn- deferred-of [st vs]
  (vec (mapcat #(get-in st [:deferred %]) (distinct (filter term? vs)))))

(defn realize
  "Emits the deferred events carried by lazy values in `vs` (DESIGN §5,
  laziness): a non-lazy consumer forces them here."
  [ctx st vs loc]
  (let [vs (distinct (filter #(get-in st [:deferred %]) (filter term? vs)))]
    (reduce (fn [st v]
              (reduce (fn [st [l x eloc]] (if (abrupt? st) st (emit ctx st [l x] (or eloc loc))))
                      (update st :deferred dissoc v)
                      (get-in st [:deferred v])))
            st vs)))

(declare apply-summary*)

(defn apply-summary
  "[FR-Call]: precondition, then each post case with its future obligations.
  A :lazy summary (line-seq, map, LazySeq) does not run its events: they are
  attached to the result, together with those of lazy arguments."
  [ctx st summ args loc callee]
  (if-not (:lazy summ)
    (apply-summary* ctx st summ args loc callee)
    (let [outer (:captured st)
          carried (deferred-of st args)]
      (for [st' (apply-summary* (assoc ctx :capture @(:counter ctx)) (assoc st :captured []) summ args loc callee)]
        (if (abrupt? st')
          (assoc st' :captured outer)
          (let [d (into carried (:captured st'))]
            (cond-> (assoc st' :captured outer)
              (seq d) (assoc-in [:deferred (:val st')] d))))))))

(defn- apply-summary*
  [ctx st summ args loc callee]
  (let [r (fresh ctx)
        formals (:args summ)
        m (merge (zipmap formals (concat args (repeatedly #(fresh ctx))))
                 (zipmap (:fresh summ) (repeatedly #(fresh ctx)))
                 {'ret r :args-formals formals})
        states (reduce (fn [sts p]
                         (mapcat #(check-pre ctx loc callee %
                                             {:when (pure/subst-formula (:when p) m)
                                              :req (re/map-values (:req p) (partial inst m))
                                              :rule (:rule p)
                                              :alias-eq (some-> (:alias-eq p) (pure/subst-formula m))})
                                 sts))
                       [st] (:pre summ))]
    (vec
     (for [st states
           c (:cases summ)
           pi (pure/add (:pi st) (pure/->formula (pure/subst (:pi c) m)))
           st' (run-steps ctx (assoc st :pi pi) (:trace c) m loc callee)]
       (if (abrupt? st')
         st'
         (-> st'
             (update :obls into (for [fu (:future c)]
                                  {:f (re/map-values (:f fu) (partial inst m))
                                   :rule (:rule fu)
                                   :on-throw (:on-throw fu :must)
                                   :origin {:callee callee :loc loc}}))
             (assoc :k (if (:thrown? c) :throw :normal))
             (cond-> (:thrown? c) (assoc :throw-loc loc))
             (cond-> (:ret-class c) (assoc-in [:types r] (:ret-class c)))
             (cond-> (seq (:deferred c))
               (assoc-in [:deferred r] (mapv (fn [[l v]] [l (inst m v) loc]) (:deferred c))))
             (set-val r)))))))

;; ---------------------------------------------------------------- built-in value semantics

(def ^:private cmp-ops
  {"lt" :< "lte" :<= "gt" :> "gte" :>=})

(defn- static-bool
  "Formula for inlined predicates (clojure.lang.Util/Numbers static calls)."
  [{:keys [class method]} [a b]]
  (case class
    "clojure.lang.Util" (case method
                          ("identical" "equiv") [:= a b]
                          nil)
    "clojure.lang.Numbers" (cond
                             (and (cmp-ops method) (number? b)) [(cmp-ops method) a b]
                             (and (cmp-ops method) (number? a)) [({:< :> :<= :>= :> :< :>= :<=} (cmp-ops method)) b a]
                             (= method "isZero") [:= a 0]
                             (= method "isPos") [:> a 0]
                             (= method "isNeg") [:< a 0]
                             :else nil)
    nil))

(defn- count-of
  "(count c): zero exactly when c is empty (bag predicates)."
  [ctx st c]
  (let [n (fresh ctx)]
    (if (and (term? c) (not (pure/constant? c)))
      (concat (for [pi (pure/add (:pi st) [:and [:= [:get c empty-key] true] [:= n 0]])]
                (-> st (assoc :pi pi) (set-val n)))
              (for [pi (pure/add (:pi st) [:and [:= [:get c empty-key] false] [:> n 0]])]
                (-> st (assoc :pi pi) (set-val n))))
      [(set-val st n)])))

(defn- core-call
  "Semantics for clojure.core functions that matter to value tracking.
  Returns states or nil when not handled."
  [ctx st sym args]
  (let [[a b] args]
    (case sym
      clojure.core/nil? [(bool-val ctx st [:= a nil])]
      clojure.core/some? [(bool-val ctx st [:not= a nil])]
      clojure.core/true? [(bool-val ctx st [:= a true])]
      clojure.core/false? [(bool-val ctx st [:= a false])]
      clojure.core/not [(bool-val ctx st [:not (test-formula st a)])]
      (clojure.core/= clojure.core/identical?) (when (= 2 (count args)) [(bool-val ctx st [:= a b])])
      clojure.core/not= (when (= 2 (count args)) [(bool-val ctx st [:not= a b])])
      clojure.core/get (when (and (keyword? b) (= 2 (count args)) (term? a)) [(set-val st [:get a b])])
      clojure.core/assoc (when (and (odd? (count args))
                                    (<= (count (remove keyword? (take-nth 2 (rest args)))) 1))
                           ;; keyword keys are fields; one computed key stores the map's
                           ;; representative element (bag predicates), so ownership of what
                           ;; (reduce (fn [m k] (assoc m k (open k))) {} ks) builds stays with the map
                           (let [m (fresh ctx)]
                             (for [pi (pure/add (:pi st)
                                                (into [:and] (for [[k v] (partition 2 (rest args))
                                                                   :when (term? v)]
                                                               (if (keyword? k) [:= [:get m k] v] [:= (elem m) v]))))]
                               (-> st (assoc :pi pi) (set-val m)))))
      (clojure.core/identity clojure.core/doall clojure.core/dorun) (when (= 1 (count args)) [(set-val st a)])
      ;; destructuring tests seq? to support kwargs; tracked values are maps
      clojure.core/seq? [(set-val st false)]
      ;; bag predicates: doseq/loop traversals see the collection's element;
      ;; (seq c) is nil exactly when c is empty
      clojure.core/seq (when (and (= 1 (count args)) (term? a) (not (pure/constant? a)))
                         (let [s (fresh ctx)]
                           (concat
                            (for [pi (pure/add (:pi st) [:= [:get a empty-key] true])]
                              (-> st (assoc :pi pi) (set-val nil)))
                            (for [pi (pure/add (:pi st) [:and [:= [:get a empty-key] false]
                                                         [:not= s nil] [:not= s false]
                                                         [:= [:get s empty-key] false]
                                                         [:= (elem s) (elem a)]])]
                              (-> st (assoc :pi pi) (set-val s))))))
      clojure.core/first (when (and (= 1 (count args)) (term? a) (not (pure/constant? a)))
                           [(set-val st (elem a))])
      clojure.core/count (when (= 1 (count args)) (count-of ctx st a))
      (clojure.core/merge clojure.core/into clojure.core/concat clojure.core/vec clojure.core/set)
      (let [r (fresh ctx)]
        [(set-val (collect-into st r (filter #(and (term? %) (not (pure/constant? %))) args) []) r)])
      clojure.core/conj
      (when (seq args)
        (let [r (fresh ctx)
              objs? #(and (term? %) (not (pure/constant? %)))
              st (collect-into st r (filter objs? [a]) (filter objs? (rest args)))]
          (for [pi (pure/add (:pi st) (if (next args) [:= [:get r empty-key] false] [:and]))]
            (-> st (assoc :pi pi) (set-val r)))))
      clojure.core/chunk-first (when (and (= 1 (count args)) (term? a) (not (pure/constant? a)))
                                 (let [c (fresh ctx)]
                                   (for [pi (pure/add (:pi st) [:and [:= (elem c) (elem a)] [:= [:get c empty-key] false]])]
                                     (-> st (assoc :pi pi) (set-val c)))))
      ;; the rest of a traversal has its own representative: a loop's second
      ;; unfolding must not replay events on the first element
      (clojure.core/next clojure.core/rest clojure.core/chunk-rest)
      (when (= 1 (count args)) [(set-val st (fresh ctx))])
      nil)))

;; ---------------------------------------------------------------- calls

(defn- unknown-call [ctx st kind]
  (let [policy (get-in ctx [:specs :throw-policy kind])
        st' (set-val st (opaque ctx))]
    (if policy [st' (assoc st :k :throw)] [st'])))

(defn- dispatch-guard
  "For keyword-dispatched multimethods: the path constraint selecting `impl`
  (the :default method excludes every other constant dispatch value)."
  [ctx sym impl impls args]
  (let [k (get-in ctx [:multis sym :dispatch-key])
        a (first args)]
    (when (and k (term? a) (:dispatch-const? impl))
      (if (= :default (:dispatch impl))
        (into [:and true] (for [i impls :when (and (:dispatch-const? i) (not= :default (:dispatch i)))
                                :let [v (:dispatch i)] :when (pure/constant? v)]
                            [:not= [:get a k] v]))
        (when (pure/constant? (:dispatch impl)) [:= [:get a k] (:dispatch impl)])))))

(def ^:private closeable-class?
  (memoize (fn [cname]
             (boolean (try (.isAssignableFrom java.lang.AutoCloseable (Class/forName cname)) (catch Throwable _ false))))))

(defn- assignable? [to from]
  (or (= to from)
      (try (.isAssignableFrom (Class/forName to) (Class/forName from)) (catch Throwable _ false))))

(defn- protocol-candidates
  "Protocol impls that can receive `a`: when the class of `a` is known, those
  extended to it (or a supertype); otherwise all of them. Multimethod impls
  (no :impl-type) are returned unchanged."
  [st impls a]
  (let [cls (get-in st [:types a])]
    (if (and cls (some :impl-type impls))
      (let [exact (filter #(= cls (:impl-type %)) impls)
            super (filter #(and (:impl-type %) (assignable? (:impl-type %) cls)) impls)]
        (cond (seq exact) exact (seq super) super :else impls))
      impls)))

(defn- call-dispatch
  "Protocol method or multimethod: the union (disjunction) of the triplets of
  the implementations visible to the analysis (DESIGN §5, dynamic dispatch).
  Nil when none has a summary, so the call stays unknown."
  [ctx st sym args loc]
  (let [impls (protocol-candidates st (get-in ctx [:impls sym]) (first args))
        live (for [i impls :let [summ (lookup-summary ctx (:sym i) (count args))] :when summ] [i summ])]
    (when (seq live)
      (vec (for [[i summ] live
                 st' (if-let [g (dispatch-guard ctx sym i impls args)] (assume st g) [st])
                 out (apply-summary ctx st' summ args loc sym)]
             out)))))

(defn- call-var [ctx st sym args loc]
  (if-let [summ (lookup-summary ctx sym (count args))]
    (apply-summary ctx st summ args loc sym)
    (or (core-call ctx st sym args)
        (call-dispatch ctx st sym args loc)
        (if-let [cl (get-in ctx [:defs sym])]
          ;; analysed var without a summary yet (same SCC, first iteration): prune
          (if (:in-scc? cl) [] (unknown-call ctx st :unknown))
          (unknown-call ctx st :unknown)))))

(defn call-closure
  "Calls the function value f (closure or var reference) with argument terms."
  [ctx st f args loc]
  (let [cl (get-in st [:closures f])]
    (cond
      (nil? cl) [(set-val st (opaque ctx))]
      (= :var (:kind cl)) (call-var ctx st (:sym cl) args loc)
      (>= (:depth ctx 0) *max-inline-depth*) [(set-val st (fresh ctx))]
      :else
      (let [ar (or (some #(when (and (not (:variadic? %)) (= (count (:params %)) (count args))) %) (:arities cl))
                   (some #(when (:variadic? %) %) (:arities cl)))]
        (if-not ar
          [(set-val st (fresh ctx))]
          (let [caller-env (:env st)
                env (merge (:env cl)
                           (zipmap (:params ar) (concat args (repeatedly #(fresh ctx))))
                           (when (:self cl) {(:self cl) f}))
                ctx' (update ctx :depth (fnil inc 0))]
            (->> (ev ctx' (assoc st :env env) (:body ar))
                 (map #(assoc % :env caller-env)))))))))

(def ^:private record-basis
  "Field keywords of a defrecord class, nil for other classes."
  (memoize (fn [cname]
             (try (let [c (Class/forName cname)]
                    (when (.isAssignableFrom clojure.lang.IRecord c)
                      (mapv keyword (.invoke (.getMethod c "getBasis" (make-array Class 0)) nil (object-array 0)))))
                  (catch Throwable _ nil)))))

(defn- lazy-target?
  "Is the callee a lazy producer, whose arguments stay unrealised?"
  [ctx st target args]
  (case (:kind target)
    :var (boolean (:lazy (lookup-summary ctx (:sym target) (count args))))
    (:static :instance :new) (boolean (:lazy (interop-summary ctx target (count args))))
    false))

(defn- passes-through?
  "Inline closures receive lazy values unrealised; their body forces them."
  [st target]
  (and (= :local (:kind target))
       (= :fn (:kind (get-in st [:closures (get (:env st) (:name target))])))))

(defn- dispatch-call [ctx st {:keys [target]} args loc]
  (case (:kind target)
    :var (call-var ctx st (:sym target) args loc)
    :local (call-closure ctx st (get (:env st) (:name target)) args loc)
    :expr [st]    ; callee value already evaluated into :val by caller
    (:static :instance :new)
    (cond
      (and (= :static (:kind target)) (= "clojure.lang.RT" (:class target)) (= "get" (:method target))
           (= 2 (count args)) (keyword? (second args)) (term? (first args)))
      [(set-val st [:get (first args) (second args)])]

      (and (= :static (:kind target)) (= "clojure.lang.RT" (:class target))
           (#{"intCast" "longCast" "uncheckedIntCast" "uncheckedLongCast"} (:method target)) (= 1 (count args)))
      [(set-val st (first args))]

      (and (= :static (:kind target)) (= "clojure.lang.RT" (:class target)) (= "count" (:method target))
           (= 1 (count args)))
      (count-of ctx st (first args))

      (and (= :static (:kind target)) (static-bool target args))
      [(bool-val ctx st (static-bool target args))]

      ;; (new R a b ..) of a record: a map whose basis fields are the arguments
      (and (= :new (:kind target)) (record-basis (:class target)))
      (let [m (fresh ctx)
            basis (record-basis (:class target))]
        (for [pi (pure/add (:pi st) (into [:and true] (for [[f a] (map vector basis args) :when (term? a)]
                                                        [:= [:get m f] a])))]
          (-> st (assoc :pi pi) (assoc-in [:types m] (:class target)) (set-val m))))

      :else
      (if-let [summ (interop-summary ctx target (count args))]
        (apply-summary ctx st summ args loc
                       (symbol (or (:class target) "?") (str (if (= :new (:kind target)) "new" (str "." (:method target))))))
        (let [st (if (and (= :new (:kind target)) (closeable-class? (:class target)))
                   ;; an unspecified Closeable wrapper (decorator convention) owns what it wraps
                   (reduce #(consume %1 %2 loc) st (filter #(and (term? %) (not (pure/constant? %))) args))
                   st)]
          (unknown-call ctx st :interop))))))

;; ---------------------------------------------------------------- evaluation

(defn- ev-seq
  "Evaluates nodes left to right; returns [[state [vals]] ...] (abrupt states
  carry whatever values were produced so far)."
  [ctx st nodes]
  (reduce (fn [acc n]
            (mapcat (fn [[st vs]]
                      (if (abrupt? st)
                        [[st vs]]
                        (map (fn [st'] [st' (conj vs (:val st'))]) (ev ctx st n))))
                    acc))
          [[st []]] nodes))

(defn- merge-key [st]
  [(:k st) (:obls st) (:hist st) (:reqs st) (:env st) (:recur-vals st) (:loop-id st) (:deferred st)])

(defn- merge-states
  "Joins paths that agree on everything a finding or a later event can observe
  (obligations, history, requirements, bindings). The path constraint becomes
  the literals common to all of them and differing values become fresh."
  [ctx states]
  (if (< (count states) 2)
    states
    (vec (for [[_ group] (group-by merge-key states)]
           (if (= 1 (count group))
             (first group)
             (let [s0 (first group)
                   common (reduce (fn [acc s] (filterv (set (:pi s)) acc)) (:pi s0) (rest group))
                   vals (set (map :val group))]
               (assoc s0
                      :pi common
                      :val (if (= 1 (count vals)) (first vals) (fresh ctx))
                      :closures (apply merge (map :closures group))
                      :types (apply merge (map :types group))
                      :bools (apply merge (map :bools group)))))))))

(defn- mentioned?
  "Does any pending obligation or requirement of st name value v?"
  [st v]
  (let [c (canon st) cv (c v)]
    (boolean (some (fn [t] (some #(= cv (c %)) (re/values t)))
                   (concat (map :f (:obls st)) (map :req (:reqs st)))))))

(defn- cap [ctx states]
  (if (> (count states) *max-states*)
    (do (swap! (:warnings ctx) conj {:fn (:fn ctx) :msg (str "path cap " *max-states* " reached")})
        (vec (take *max-states* states)))
    states))

(defn- definite-catch? [cls]
  (contains? #{"java.lang.Throwable" "java.lang.Exception" "Throwable" "Exception"} cls))

(defn- run-loop [ctx st bindings-names body loop-id]
  ;; iteration 1 and one unfolding (FSE'24: loops unrolled once)
  (let [step (fn [states]
               (let [out (mapcat #(ev ctx % body) states)]
                 {:done (remove #(and (= :recur (:k %)) (= loop-id (:loop-id %))) out)
                  :again (for [s out :when (and (= :recur (:k s)) (= loop-id (:loop-id s)))]
                           (-> s (assoc :k :normal)
                               (update :env merge (zipmap bindings-names (:recur-vals s)))
                               (dissoc :recur-vals :loop-id)))}))
        r1 (step [st])
        r2 (step (:again r1))]
    (concat (:done r1) (:done r2))))

(def ^:private leaf-ops #{:const :local :var-ref :get :map :coll :fn :call :opaque})

(declare ev*)

(defn ev
  "Evaluates IR node n from state st; returns a seq of states. Each state
  remembers the location of the expression that produced its value (:val-loc),
  the branch decisions taken (:decisions) and where it started throwing
  (:throw-loc); repair uses these to place patches on the right path."
  [ctx st n]
  (when-let [steps (:steps ctx)]
    (when (> (vswap! steps inc) *fn-budget-steps*)
      (throw (ex-info "budget" {::budget (str "work budget " *fn-budget-steps* " steps exceeded")})))
    (when (> (System/nanoTime) (:deadline ctx))
      (throw (ex-info "budget" {::budget (str "wall-clock backstop " *fn-budget-ms* " ms exceeded (machine-dependent)")}))))
  (if (abrupt? st)
    [st]
    (let [out (ev* ctx st n)
          out (if (#{:if :choice :try :loop :call :let :do} (:op n)) (merge-states ctx out) out)]
      (if (leaf-ops (:op n))
        (map (fn [s] (cond (= :normal (:k s)) (assoc s :val-loc (:loc n))
                           (and (= :throw (:k s)) (nil? (:throw-loc s))) (assoc s :throw-loc (:loc n))
                           :else s))
             out)
        out))))

(defn- ev*
  [ctx st n]
  (if (abrupt? st)
    [st]
    (cap ctx
     (case (:op n)
       :const [(set-val st (let [v (:val n)]
                             (if (pure/constant? v)
                               (if (or (nil? v) (boolean? v) (number? v) (string? v) (keyword? v) (char? v)) v (fresh ctx))
                               (fresh ctx))))]
       :local [(set-val st (get (:env st) (:name n) (:name n)))]
       :var-ref (let [f (fresh ctx)]
                  [(-> st (assoc-in [:closures f] {:kind :var :sym (:sym n)}) (set-val f))])
       :do (reduce (fn [sts x] (mapcat #(ev ctx % x) sts)) [st] (conj (:stmts n) (:ret n)))
       :let (let [states (reduce (fn [sts [nm init]]
                                   (mapcat (fn [s] (map (fn [s'] (if (abrupt? s') s' (assoc-in s' [:env nm] (:val s'))))
                                                        (ev ctx s init)))
                                           sts))
                                 [st] (:bindings n))]
              (mapcat #(ev ctx % (:body n)) states))
       :loop (let [names (mapv first (:bindings n))]
               (mapcat (fn [[s vs]] (if (abrupt? s) [s]
                                        (run-loop ctx (update s :env merge (zipmap names vs)) names (:body n) (:loop-id n))))
                       (ev-seq ctx st (mapv second (:bindings n)))))
       :recur (for [[s vs] (ev-seq ctx st (:args n))]
                (if (abrupt? s) s (assoc s :k :recur :recur-vals vs :loop-id (:loop-id n))))
       :if (mapcat (fn [s]
                     (if (abrupt? s) [s]
                         (let [f (test-formula s (:val s))
                               dec (fn [s b] (update s :decisions (fnil conj []) {:loc (:loc n) :branch b}))
                               else-sts (assume s [:not f])
                               ;; falsy = nil ∨ false splits every else branch in two; a chain of
                               ;; n such tests would run its tail 2^n times. Keep the split only
                               ;; when the tested value is one an obligation or requirement is about.
                               else-sts (if (and (next else-sts) (= :truthy (first f))
                                                 (not (mentioned? s (second f))))
                                          (merge-states ctx else-sts)
                                          else-sts)]
                           (concat (mapcat #(ev ctx (dec % :then) (:then n)) (assume s f))
                                   (mapcat #(ev ctx (dec % :else) (:else n)) else-sts)))))
                   (ev ctx st (:test n)))
       :choice (mapcat (fn [s] (if (abrupt? s) [s] (mapcat #(ev ctx s %) (:branches n))))
                       (ev ctx st (:test n)))
       :get (for [s (ev ctx st (:target n))]
              (if (abrupt? s) s (set-val s (if (term? (:val s)) [:get (:val s) (:key n)] (fresh ctx)))))
       :map (let [m (fresh ctx)]
              (for [[s vs] (ev-seq ctx st (mapcat identity (:entries n)))
                    s' (if (abrupt? s) [s]
                           (assume s (let [kvs (partition 2 vs)
                                           computed (remove (comp keyword? first) kvs)]
                                       (into [:and true]
                                             (concat
                                              (for [[k v] kvs :when (and (keyword? k) (term? v))]
                                                [:= [:get m k] v])
                                              ;; one computed key: the map's representative element
                                              (when (= 1 (count computed))
                                                (let [[[_ v]] computed]
                                                  (when (term? v) [[:= (elem m) v]]))))))))]
                (if (abrupt? s') s'
                    (let [d (deferred-of s' vs)]
                      (cond-> (-> s' (assoc-in [:types m] "clojure.lang.PersistentArrayMap") (set-val m))
                        (seq d) (assoc-in [:deferred m] d))))))
       :coll (for [[s vs] (ev-seq ctx st (:items n))]
               (if (abrupt? s) s
                   (let [v (fresh ctx) d (deferred-of s vs)
                         ;; [x]: x is the representative element
                         s (or (when (and (= 1 (count vs)) (term? (first vs)))
                                 (first (assume s [:and [:= (elem v) (first vs)] [:= [:get v empty-key] false]])))
                               s)]
                     (cond-> (set-val s v) (seq d) (assoc-in [:deferred v] d)))))
       :fn (let [f (fresh ctx)]
             [(-> st (assoc-in [:closures f] {:kind :fn :arities (:arities n) :env (:env st) :self (:self n)})
                  (set-val f))])
       :call (let [t (:target n)
                   nodes (if (= :expr (:kind t)) (into [(:expr t)] (:args n)) (:args n))]
               (mapcat (fn [[s vs]]
                         (cond
                           (abrupt? s) [s]
                           (= :expr (:kind t)) (call-closure ctx s (first vs) (vec (rest vs)) (:loc n))
                           :else (let [s (if (or (lazy-target? ctx s t vs) (passes-through? s t))
                                           s
                                           (realize ctx s vs (:loc n)))]
                                   (if (abrupt? s) [s] (dispatch-call ctx s n vs (:loc n))))))
                       (ev-seq ctx st nodes)))
       :throw (for [s (ev ctx st (:ex n))] (if (abrupt? s) s (assoc s :k :throw :throw-loc (:loc n))))
       :try (let [body (ev ctx st (:body n))
                  caught (mapcat
                          (fn [s]
                            (if (and (= :throw (:k s)) (seq (:catches n)))
                              (let [handled (mapcat (fn [i {:keys [local body]}]
                                                      (ev ctx (-> s (assoc :k :normal) (dissoc :throw-loc)
                                                                  (update :decisions (fnil conj []) {:loc (:loc n) :branch [:catch i]})
                                                                  (assoc-in [:env local] (fresh ctx)))
                                                          body))
                                                    (range) (:catches n))]
                                (if (some (comp definite-catch? :class) (:catches n))
                                  handled
                                  (cons s handled)))
                              [s]))
                          body)]
              (if-let [fin (:finally n)]
                (mapcat (fn [s]
                          (if (= :recur (:k s)) [s]
                              (let [k (:k s) v (:val s)]
                                (for [s' (ev ctx (assoc s :k :normal) fin)]
                                  (if (= :throw (:k s')) s' (assoc s' :k k :val v))))))
                        caught)
                caught))
       :opaque (for [[s _] (ev-seq ctx st (:args n))]
                 (if (abrupt? s) s (set-val s (opaque ctx))))
       (throw (ex-info "unknown IR op" {:op (:op n)}))))))

;; ---------------------------------------------------------------- function summaries

(defn- rank-fn [params]
  (let [ps (set params)]
    (fn [t] (cond (= t 'ret) 0
                  (ps t) 1
                  (and (pure/path? t) (or (= 'ret (pure/root t)) (ps (pure/root t)))) 2
                  :else 3))))

(defn- canonical
  "Order-free parts of a summary (conjunctions, case/pre/future sets) in a
  fixed order: path exploration order depends on fresh-value numbering, which
  shifts when callee summaries come from the cache."
  [xs]
  (vec (sort-by pr-str (distinct xs))))

(defn- finish
  "Turns the final states of one arity into a summary and reports leaks."
  [ctx {:keys [params]} states]
  (let [keep? (conj (set params) 'ret)
        pre-keep? (set params)
        expressible? (fn [v] (or (pure/constant? v) (keep? (pure/root v))))
        ;; a lazy return value: events over params/ret travel to the caller in the
        ;; summary; events over locals happen after this body ended (after
        ;; with-open's close) — scenario A.7
        states (for [st states]
                 (let [d (get-in st [:deferred (:val st)])]
                   (if (and (seq d) (= :normal (:k st)))
                     (let [c (canon st)]
                       (if (every? (fn [[_ v _]] (let [cv (c v)] (or (pure/constant? cv) (pre-keep? (pure/root cv))))) d)
                         (assoc st ::ret-deferred d)
                         (realize ctx st [(:val st)] (:exit-loc ctx))))
                     st)))
        cases
        (for [st states
              :when (not= :recur (:k st))
              :let [pi (if (and (= :normal (:k st)) (term? (:val st)))
                         (or (first (pure/add (:pi st) [:= 'ret (:val st)])) (:pi st))
                         (:pi st))
                    c (pure/canon-fn pi (rank-fn params))
                    ;; obligations keep naming ret/params even when they are known constants
                    ;; (ret = nil ∧ G !_(ret) must reach the caller)
                    co (pure/canon-fn pi (let [r (rank-fn params)] (fn [t] (let [x (r t)] (if (< x 3) (- x 10) x)))))
                    st (assoc st :pi pi)
                    futures
                    (vec (keep (fn [o]
                                 (let [vs (map co (re/values (:f o)))]
                                   (cond
                                     ;; obligations on ret/params outlive the call, even when
                                     ;; they already hold (G !_(ret) still constrains the caller)
                                     (every? pure/constant? vs) nil
                                     (every? expressible? vs)
                                     {:f (re/map-values (:f o) co) :rule (:rule o) :on-throw (:on-throw o)}
                                     (re/nullable? (:f o)) nil
                                     (and (= :throw (:k st)) (= :ignore (:on-throw o))) nil
                                     :else
                                     (do (report! ctx st {:kind :leak :rule (:rule o)
                                                          :loc (or (-> o :origin :loc) (:exit-loc ctx))
                                                          :exit-loc (:exit-loc ctx)
                                                          :tail-loc (:val-loc st)
                                                          :throw-loc (:throw-loc st)
                                                          :decisions (:decisions st)
                                                          :obligation (:f o)
                                                          :origin (:origin o)
                                                          :msg (fn [pv]
                                                                 (format "obligation %s from %s at line %s is not met on %s exit"
                                                                         (re/show (re/map-values (:f o) pv))
                                                                         (-> o :origin :callee)
                                                                         (-> o :origin :loc :line)
                                                                         (if (= :throw (:k st)) "exceptional" "normal")))})
                                         nil))))
                               (:obls st)))
                    trace (vec (for [{:keys [l v]} (:hist st)
                                     :let [cv (c v)]
                                     :when (and (not (pure/constant? cv)) (expressible? cv))]
                                 (if (= ::consume l) [:consume cv] [l cv])))]]
          (cond-> {:pi (canonical (pure/project pi keep?))
                   :trace trace
                   :ret nil
                   :thrown? (= :throw (:k st))
                   :future (canonical futures)}
            (and (= :normal (:k st)) (get-in st [:types (:val st)]))
            (assoc :ret-class (get-in st [:types (:val st)]))
            (::ret-deferred st)
            (assoc :deferred (mapv (fn [[l v _]] [l (co v)]) (::ret-deferred st)))))
        pres (for [st states
                   r (:reqs st)
                   :let [c (pure/canon-fn (:pi st) (rank-fn params))
                         eq (when-let [[_ a b] (:alias-eq r)] [:= (c a) (c b)])
                         vs (concat (map c (re/values (:req r))) (rest eq))]
                   :when (every? #(or (pure/constant? %) (pre-keep? (pure/root %))) vs)]
               (cond-> {:when (pure/->formula (canonical (pure/project (:pi st) pre-keep?)))
                        :req (re/map-values (:req r) c)
                        :rule (:rule r)}
                 eq (assoc :alias-eq eq)))]
    {:args params
     :pre (canonical pres)
     :cases (canonical cases)
     :source :inferred}))

(defn analyze-arity
  "Analyses one arity of var `sym`; returns its summary. Findings go to ctx."
  [ctx sym {:keys [params body] :as ar} loc]
  (let [ctx (assoc ctx :fn sym :exit-loc loc
                   :steps (or (::steps ctx) (volatile! 0))
                   :deadline (+ (System/nanoTime) (* 1000000 *fn-budget-ms*)))
        st0 {:pi [] :hist [] :obls [] :k :normal :val nil
             :env (zipmap params params) :closures {} :bools {} :reqs []}
        states (ev ctx st0 body)
        ;; a recur to the fn itself: unfold once more, like loops
        again (for [s states :when (and (= :recur (:k s)) (= (:loop-id ar) (:loop-id s)))]
                (-> s (assoc :k :normal) (update :env merge (zipmap params (:recur-vals s)))))
        states (concat (remove #(= :recur (:k %)) states)
                       (remove #(= :recur (:k %)) (mapcat #(ev ctx % body) again)))]
    (finish ctx ar states)))

;; ---------------------------------------------------------------- whole program

(defn- calls-in [ir]
  (let [acc (transient #{})]
    (letfn [(walk [x]
              (cond
                (map? x) (do (when (and (= :call (:op x)) (= :var (-> x :target :kind)))
                               (conj! acc (-> x :target :sym)))
                             (when (= :var-ref (:op x)) (conj! acc (:sym x)))
                             (run! walk (vals x)))
                (sequential? x) (run! walk x)
                :else nil))]
      (walk ir))
    (persistent! acc)))

(defn- sccs
  "Tarjan; returns SCCs callees-first."
  [graph]
  (let [index (atom 0) stack (atom []) on (atom #{}) idx (atom {}) low (atom {}) out (atom [])]
    (letfn [(strong [v]
              (swap! idx assoc v @index) (swap! low assoc v @index) (swap! index inc)
              (swap! stack conj v) (swap! on conj v)
              (doseq [w (get graph v)]
                (cond (not (contains? @idx w)) (do (strong w) (swap! low update v min (@low w)))
                      (@on w) (swap! low update v min (@idx w))))
              (when (= (@low v) (@idx v))
                (loop [comp []]
                  (let [w (peek @stack)]
                    (swap! stack pop) (swap! on disj w)
                    (if (= w v) (swap! out conj (conj comp w)) (recur (conj comp w)))))))]
      (doseq [v (sort (keys graph))] (when-not (contains? @idx v) (strong v)))
      @out)))

(defn- arity-key [sym {:keys [params variadic?]}]
  (if variadic? [sym [:variadic (dec (count params))]] [sym (count params)]))

(def analyser-version
  "Fingerprint of the analyser's own source: a cached summary computed by an
  older analyser (say, before :deferred existed) must not be reused."
  (delay (hash (for [n ["analyze" "frontend" "pure" "re" "spec"]]
                 (some-> (io/resource (str "provenfix/" n ".clj")) slurp)))))

(defn analyze-program
  "fns: {var-sym {:arities [...] :loc ..}}. Returns {:summaries :findings :warnings :cache}.
  :cache maps [var hash] -> {:summaries :findings :warnings} for non-recursive vars; the
  hash covers the var's IR (with locations), its callees' summaries, the specs
  and the mode, so a hit is exactly what re-analysis would produce."
  [specs fns & {:keys [max-iterations mode cache multis] :or {max-iterations 4 mode :bugs cache {}}}]
  (let [fns (into {} (remove (fn [[s _]] (get-in specs [:fns s]))) fns)
        impls (reduce (fn [m [s e]] (if-let [t (:impl-of e)] (update m t (fnil conj []) (assoc (select-keys e [:dispatch :dispatch-const? :impl-type]) :sym s)) m))
                      {} (sort-by (comp str key) fns))
        ctx (assoc (make-ctx specs mode) :impls impls :multis (or multis {}))
        ;; a call to a dispatching var depends on every implementation: SCC order and cache keys
        calls (fn [arities] (let [cs (calls-in arities)] (into cs (mapcat #(map :sym (get impls %))) cs)))
        graph (into {} (for [[s {:keys [arities]}] fns]
                         [s (into #{} (filter fns) (calls arities))]))
        all-calls (into {} (for [[s {:keys [arities]}] fns] [s (calls arities)]))
        spec-fp (hash [@analyser-version specs])
        trace? (some? (System/getenv "PROVENFIX_TRACE"))
        new-cache (atom {})]
    (doseq [scc (sccs graph)]
      (let [in-scc (set scc)
            ctx* (assoc ctx :defs (into {} (for [s (keys fns)] [s {:in-scc? (contains? in-scc s)}])))
            recursive? (or (> (count scc) 1) (contains? (graph (first scc)) (first scc)))
            s0 (first scc)
            ckey (when-not recursive?
                   (let [sums @(:summaries ctx)]
                     [s0 (hash [spec-fp mode (get fns s0) (select-keys (:multis ctx) (all-calls s0))
                                (into (sorted-map-by #(compare (str %1) (str %2)))
                                      (for [c (all-calls s0)
                                            [k v] sums :when (= c (first k))]
                                        [k v]))])]))
            hit (when ckey (get cache ckey))]
        (if hit
          (do (swap! (:summaries ctx) merge (:summaries hit))
              (swap! (:findings ctx) into (:findings hit))
              (swap! (:warnings ctx) into (:warnings hit))
              (swap! new-cache assoc ckey hit))
          (let [findings-start (count @(:findings ctx))
                warnings-start (count @(:warnings ctx))]
            (loop [i 0]
              (let [before @(:summaries ctx)
                    findings-before @(:findings ctx)]
                (doseq [s scc
                        ar (get-in fns [s :arities])]
                  (let [t0 (System/nanoTime)
                        n-findings (count @(:findings ctx))
                        steps (volatile! 0)
                        summ (try (analyze-arity (assoc ctx* ::steps steps) s ar (get-in fns [s :loc]))
                                  (catch StackOverflowError _
                                    (swap! (:findings ctx) #(subvec % 0 n-findings))
                                    (swap! (:warnings ctx) conj {:fn s :msg "analysis stack overflow; treated as unknown"})
                                    nil)
                                  (catch clojure.lang.ExceptionInfo e
                                    (if (::budget (ex-data e))
                                      (do (swap! (:findings ctx) #(subvec % 0 n-findings))
                                          (swap! (:warnings ctx) conj
                                                 {:fn s :msg (str (::budget (ex-data e)) "; treated as unknown")})
                                          nil)
                                      (throw e))))]
                    (when trace?
                      (binding [*out* *err*]
                        (println "provenfix:" s (count (:params ar)) (quot (- (System/nanoTime) t0) 1000000) "ms" @steps "steps")))
                    (if summ
                      (swap! (:summaries ctx) assoc (arity-key s ar) summ)
                      (swap! (:summaries ctx) dissoc (arity-key s ar)))))
                (when (and recursive? (< (inc i) max-iterations) (not= before @(:summaries ctx)))
                  ;; discard this iteration's findings; the next one supersedes them
                  (reset! (:findings ctx) findings-before)
                  (recur (inc i)))))
            (when ckey
              (swap! new-cache assoc ckey
                     {:summaries (into {} (filter (fn [[k _]] (= s0 (first k)))) @(:summaries ctx))
                      :findings (subvec @(:findings ctx) findings-start)
                      :warnings (subvec @(:warnings ctx) warnings-start)}))))))
    {:summaries @(:summaries ctx)
     :findings (vec (distinct @(:findings ctx)))
     :warnings (vec (distinct @(:warnings ctx)))
     :cache @new-cache}))
