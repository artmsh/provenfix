(ns provenfix.frontend
  "F1 frontend (DESIGN §7): loads target namespaces, reads their source with
  positions, macroexpands and analyses every top-level form with
  tools.analyzer.jvm, and lowers the AST into the core IR.

  IR nodes are maps with :op and :loc ({:file :line :column :end-line :end-column}):
    :const {:val}            :local {:name}          :var-ref {:sym}
    :do {:stmts :ret}        :let {:bindings [[name ir]] :body}
    :loop {:bindings :body :loop-id}                 :recur {:args :loop-id}
    :if {:test :then :else}  :choice {:test :branches}
    :call {:target :args}    target: {:kind :var :sym} | {:kind :local :name}
                                     | {:kind :expr :expr} | {:kind :static :class :method}
                                     | {:kind :instance :class :method} | {:kind :new :class}
    :get {:target :key}      :map {:entries [[k v]]}  :coll {:items}
    :fn {:self :arities [{:params :variadic? :body :loop-id}]}
    :throw {:ex}             :try {:body :catches [{:class :local :body}] :finally}
    :opaque {:args}"
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.tools.analyzer.jvm :as ana]
            [clojure.tools.reader :as reader]
            [clojure.tools.reader.reader-types :as rt]
            [clojure.walk :as walk]))

(defn- class-name [c]
  (cond (class? c) (.getName ^Class c)
        (map? c) (class-name (or (:val c) (:class c)))
        (nil? c) nil
        :else (str c)))

(defn- loc-of [n file]
  (let [m (meta (:form n))
        env (:env n)]
    (cond-> {:file file
             :line (or (:line m) (:line env))
             :column (or (:column m) (:column env))}
      (:end-line m) (assoc :end-line (:end-line m) :end-column (:end-column m)))))

(declare lower)

(defn- lower-fn-method [m file]
  {:params (mapv :name (:params m))
   :variadic? (boolean (:variadic? m))
   :loop-id (:loop-id m)
   :body (lower (:body m) file)})

(defn lower
  "tools.analyzer AST -> IR."
  [n file]
  (let [L #(lower % file)
        loc (loc-of n file)
        mk (fn [m] (assoc m :loc loc))]
    (case (:op n)
      :with-meta (L (:expr n))
      (:const :quote) (mk {:op :const :val (if (= :quote (:op n)) (-> n :expr :val) (:val n))})
      :local (mk {:op :local :name (:name n)})
      (:var :the-var) (mk {:op :var-ref :sym (symbol (:var n))})
      :do (mk {:op :do :stmts (mapv L (:statements n)) :ret (L (:ret n))})
      (:let :loop) (mk (cond-> {:op (:op n)
                                :bindings (mapv (fn [b] [(:name b) (L (:init b))]) (:bindings n))
                                :body (L (:body n))}
                         (= :loop (:op n)) (assoc :loop-id (:loop-id n))))
      :letfn (mk {:op :let
                  :bindings (mapv (fn [b] [(:name b) (L (:init b))]) (:bindings n))
                  :body (L (:body n))})
      :recur (mk {:op :recur :args (mapv L (:exprs n)) :loop-id (:loop-id n)})
      :if (mk {:op :if :test (L (:test n)) :then (L (:then n)) :else (L (:else n))})
      :case (mk {:op :choice :test (L (:test n))
                 :branches (conj (mapv #(L (:then %)) (:thens n)) (L (:default n)))})
      (:invoke :prim-invoke)
      (let [f (:fn n)
            f (if (= :with-meta (:op f)) (:expr f) f)
            target (case (:op f)
                     (:var :the-var) {:kind :var :sym (symbol (:var f))}
                     :local {:kind :local :name (:name f)}
                     :const (if (keyword? (:val f))
                              {:kind :keyword :key (:val f)}
                              {:kind :expr :expr (L f)})
                     {:kind :expr :expr (L f)})]
        (if (= :keyword (:kind target))
          (mk {:op :get :target (L (first (:args n))) :key (:key target)})
          (mk {:op :call :target target :args (mapv L (:args n))})))
      :keyword-invoke (mk {:op :get :target (L (:target n)) :key (-> n :keyword :val)})
      :protocol-invoke (mk {:op :call :target {:kind :var :sym (symbol (-> n :protocol-fn :var))}
                            :args (into [(L (:target n))] (map L (:args n)))})
      :static-call (mk {:op :call :target {:kind :static :class (class-name (:class n)) :method (str (:method n))}
                        :args (mapv L (:args n))})
      :instance-call (mk {:op :call :target {:kind :instance :class (class-name (:class n)) :method (str (:method n))}
                          :args (into [(L (:instance n))] (map L (:args n)))})
      :host-interop (mk {:op :call :target {:kind :instance :class nil :method (str (:m-or-f n))}
                         :args [(L (:target n))]})
      :new (mk {:op :call :target {:kind :new :class (class-name (:class n))} :args (mapv L (:args n))})
      :fn (mk {:op :fn
               :self (some-> n :local :name)
               :arities (mapv #(lower-fn-method % file) (:methods n))})
      :throw (mk {:op :throw :ex (L (:exception n))})
      :try (mk {:op :try
                :body (L (:body n))
                :catches (mapv (fn [c] {:class (class-name (:class c))
                                        :local (-> c :local :name)
                                        :body (L (:body c))})
                               (:catches n))
                :finally (some-> (:finally n) L)})
      :map (mk {:op :map :entries (mapv (fn [k v] [(L k) (L v)]) (:keys n) (:vals n))})
      (:vector :set) (mk {:op :coll :items (mapv L (:items n))})
      ;; everything else: evaluate children for their effects, produce an opaque value
      (mk {:op :opaque
           :args (vec (for [c (:children n)
                            :let [x (get n c)]
                            x' (if (vector? x) x [x])
                            :when (map? x')
                            :when (not (#{:fn :reify :deftype} (:op x')))]
                        (L x')))}))))

;; ---------------------------------------------------------------- reading

(defn- read-forms
  "Reads all forms of source text with positions, in namespace `ns-sym`."
  [text label ns-sym]
  (binding [*ns* (the-ns ns-sym)
            reader/*read-eval* false
            ;; the project's data_readers.clj tags (#json ...) as the compiler sees them
            reader/*data-readers* (merge reader/*data-readers* *data-readers*)
            reader/*default-data-reader-fn* (or reader/*default-data-reader-fn* *default-data-reader-fn*)]
    (let [rdr (rt/indexing-push-back-reader (rt/string-push-back-reader text) 1 label)]
      (loop [acc []]
        (let [form (reader/read {:eof ::eof :read-cond :allow :features #{:clj}} rdr)]
          (if (= ::eof form) acc (recur (conj acc form))))))))

(defn- file-ns [file]
  (with-open [r (java.io.PushbackReader. (io/reader file))]
    (let [form (binding [*read-eval* false] (read {:eof nil :read-cond :allow} r))]
      (when (and (seq? form) (= 'ns (first form))) (second form)))))

(defn- def-node? [n] (= :def (:op n)))

(defn- fn-init [n]
  (let [i (:init n)
        i (if (= :with-meta (:op i)) (:expr i) i)]
    (when (= :fn (:op i)) i)))

(defn- normalise-gensyms
  "Renames compiler/macro gensyms (p__13186, loop_4521, ...) in a lowered
  definition to ordinals in creation order, so the IR of unchanged source is
  identical across JVMs (cache keys, `diff` summaries). Symbols that occur in
  the source text are user names and are left alone."
  [entry text]
  (let [gensym-re #"^(.*?_)(\d+)((?:__#\d+)?)$"
        found (for [x (tree-seq coll? seq entry)
                    :when (and (symbol? x) (nil? (namespace x)))
                    :let [[_ prefix n suffix] (re-find gensym-re (name x))]
                    :when (and n (not (str/includes? text (str prefix n))))]
                [x prefix (Long/parseLong n) suffix])
        ordinal (zipmap (sort (distinct (map #(nth % 2) found))) (range))
        smap (into {} (for [[x prefix n suffix] found]
                        [x (symbol (str prefix "g" (ordinal n) suffix))]))]
    (if (seq smap) (walk/postwalk-replace smap entry) entry)))

(def ^:private safe-name-re #"[^A-Za-z0-9.*+!?<>=_:'-]")

(defn- impl-sym
  "Deterministic, EDN-readable name for an implementation body:
  ns/mm$:dispatch for defmethod, ns/method$Type for protocol impls."
  [target tag]
  (symbol (namespace target)
          (str (name target) "$" (str/replace (str tag) safe-name-re "_"))))

(defn- protocol-of-interface
  "The protocol var whose generated interface is the class named `iface`."
  [iface]
  (let [i (.lastIndexOf ^String iface ".")
        pkg (when (pos? i) (subs iface 0 i))
        simple (subs iface (inc i))]
    (some (fn [ns]
            (when (= pkg (munge (str (ns-name ns))))
              (when-let [v (ns-resolve ns (symbol simple))]
                (when (and (var? v) (map? @v) (:on-interface @v)) v))))
          (all-ns))))

(defn- fn-entry [fn-node file extra]
  (merge {:arities (mapv #(lower-fn-method % file) (:methods fn-node))
          :loc (loc-of fn-node file)}
         extra))

(defn- method-entry
  "A deftype/defrecord inline method as a fn of [this & params]; fields are
  bound to (:field this), which is what a record's constructor makes them."
  [m fields file extra]
  (let [this (-> m :this :name)
        loc (loc-of m file)
        body (lower (:body m) file)]
    (merge {:arities [{:params (into [this] (map :name (:params m)))
                       :variadic? false
                       :loop-id (:loop-id m)
                       :body (if (seq fields)
                               {:op :let :loc loc
                                :bindings (vec (for [f fields]
                                                 [(:name f) {:op :get :loc loc :key (keyword (name (:form f)))
                                                             :target {:op :local :name this :loc loc}}]))
                                :body body}
                               body)}]
            :loc loc}
           extra)))

(defn- unwrap [n] (if (= :with-meta (:op n)) (:expr n) n))

(defn- implementations
  "Bodies reachable through dispatch rather than a var: defmethod, extend
  (extend-protocol/extend-type) and deftype/defrecord inline protocol methods.
  Returns {impl-sym entry}; each entry names the var it implements (:impl-of)."
  [ast file]
  (letfn [(walk [n]
            (case (:op n)
              (:do) (mapcat walk (conj (vec (:statements n)) (:ret n)))
              (:let :letfn) (concat (mapcat (comp walk :init) (:bindings n)) (walk (:body n)))
              :instance-call
              (let [mm (some-> n :instance :var symbol)
                    [dv f] (:args n)
                    f (some-> f unwrap)]
                (when (and mm (= 'addMethod (:method n)) (= :fn (:op f)))
                  (let [dispatch (when (#{:const :quote} (:op dv))
                                   (if (= :quote (:op dv)) (-> dv :expr :val) (:val dv)))]
                    [[(impl-sym mm (pr-str dispatch))
                      (fn-entry f file {:impl-of mm :dispatch dispatch
                                        :dispatch-const? (#{:const :quote} (:op dv))})]])))
              :invoke
              (let [[t proto m] (:args n)]
                (when (and (= 'clojure.core/extend (some-> n :fn :var symbol))
                           (= :var (:op proto)) (= :map (:op m)))
                  (let [tname (or (some-> t :val class-name) "nil")
                        pns (namespace (symbol (:var proto)))]
                    (for [[k f] (map vector (:keys m) (:vals m))
                          :let [f (unwrap f)]
                          :when (and (= :fn (:op f)) (keyword? (:val k)))
                          :let [method (symbol pns (name (:val k)))]]
                      [(impl-sym method tname) (fn-entry f file {:impl-of method :impl-type tname})]))))
              :deftype
              (let [tname (class-name (:class-name n))]
                (for [iface (:interfaces n)
                      :let [pv (protocol-of-interface (class-name iface))]
                      :when pv
                      :let [methods (set (map name (keys (:method-map @pv))))
                            pns (namespace (symbol pv))]
                      m (:methods n)
                      :when (methods (name (:name m)))
                      :let [method (symbol pns (name (:name m)))]]
                  [(impl-sym method (or tname (str (:name n)))) (method-entry m (remove #(str/starts-with? (name (:form %)) "__") (:fields n)) file {:impl-of method :impl-type tname})]))
              nil))]
    (into {} (walk ast))))

(defn- multi-dispatch
  "Keyword dispatch of a defmulti form, used to prune impossible methods."
  [form ns-sym]
  (when (and (seq? form) (= 'defmulti (first form)))
    (let [[_ nm & more] form
          more (drop-while #(or (string? %) (map? %)) more)
          d (first more)]
      (when (keyword? d) [(symbol (str ns-sym) (str nm)) {:dispatch-key d}]))))

(defn analyze-source
  "Analyses source `text` as the contents of `file` in the already loaded
  namespace `ns-sym` (no evaluation). Used for patched candidates."
  [file text ns-sym]
  (let [forms (read-forms text file ns-sym)]
    (binding [*ns* (the-ns ns-sym)]
      (reduce
       (fn [acc form]
         (if (and (seq? form) (#{'ns 'comment} (first form)))
           acc
           (try
             (let [ast (ana/analyze form (ana/empty-env))
                   defs (if (def-node? ast) [ast]
                            (filter def-node? (when (= :do (:op ast))
                                                (conj (vec (:statements ast)) (:ret ast)))))
                   acc (reduce (fn [acc [k e]]
                                 ;; same target and tag twice (non-constant dispatch): number them
                                 (let [k (first (remove #(contains? (:fns acc) %)
                                                        (cons k (map #(symbol (namespace k) (str (name k) "$" %)) (range 2 1000)))))]
                                   (assoc-in acc [:fns k] (normalise-gensyms e text))))
                               acc (implementations ast file))
                   acc (if-let [[mm info] (multi-dispatch form ns-sym)] (assoc-in acc [:multis mm] info) acc)]
               (reduce (fn [acc d]
                         (if-let [f (fn-init d)]
                           (assoc-in acc [:fns (symbol (str ns-sym) (str (:name d)))]
                                     (normalise-gensyms
                                      {:arities (mapv #(lower-fn-method % file) (:methods f))
                                       :loc (loc-of d file)}
                                      text))
                           acc))
                       acc defs))
             (catch Throwable t
               (update acc :errors conj
                       (cond-> {:form (pr-str (take 2 form)) :msg (.getMessage t)}
                         ;; the var whose analysis was lost, when the form names one
                         (and (seq? form) (symbol? (second form)))
                         (assoc :var (symbol (str ns-sym) (name (second form))))))))))
       {:ns ns-sym :file file :fns {} :multis {} :errors []}
       forms))))

(defn analyze-file
  "Loads the file's namespace, then analyses its source.
  Returns {:ns sym :file path :fns {var-sym {:arities [...] :loc ..}} :errors [..]}."
  [file]
  (let [file (str file)
        ns-sym (file-ns file)]
    (if-not ns-sym
      {:ns nil :file file :fns {} :errors [{:form "(no ns form)" :msg "not a namespace; not analysed"}]}
    (try (require ns-sym)
         (analyze-source file (slurp file) ns-sym)
         (catch Throwable t
           ;; a namespace that does not load has no analysable forms; keep the rest of the run
           {:ns ns-sym :file file :fns {}
            :errors [{:form (pr-str (list 'ns ns-sym))
                      :msg (str "load failed: " (.getMessage t)
                                (some->> (.getCause t) .getMessage (str " — ")))}]})))))

(defn source-files
  "Clojure source files under the given paths (files or directories)."
  [paths]
  (->> paths
       (mapcat #(file-seq (io/file %)))
       (filter #(re-find #"\.clj[c]?$" (.getName ^java.io.File %)))
       ;; reader-tag maps, not namespaces
       (remove #(re-find #"^data_readers\.cljc?$" (.getName ^java.io.File %)))
       (map str)
       sort))
