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
            [clojure.tools.analyzer.jvm :as ana]
            [clojure.tools.reader :as reader]
            [clojure.tools.reader.reader-types :as rt]))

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
            reader/*read-eval* false]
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
                                                (conj (vec (:statements ast)) (:ret ast)))))]
               (reduce (fn [acc d]
                         (if-let [f (fn-init d)]
                           (assoc-in acc [:fns (symbol (str ns-sym) (str (:name d)))]
                                     {:arities (mapv #(lower-fn-method % file) (:methods f))
                                      :loc (loc-of d file)})
                           acc))
                       acc defs))
             (catch Throwable t
               (update acc :errors conj {:form (pr-str (take 2 form))
                                         :msg (.getMessage t)})))))
       {:ns ns-sym :file file :fns {} :errors []}
       forms))))

(defn analyze-file
  "Loads the file's namespace, then analyses its source.
  Returns {:ns sym :file path :fns {var-sym {:arities [...] :loc ..}} :errors [..]}."
  [file]
  (let [file (str file)
        ns-sym (file-ns file)]
    (require ns-sym)
    (analyze-source file (slurp file) ns-sym)))

(defn source-files
  "Clojure source files under the given paths (files or directories)."
  [paths]
  (->> paths
       (mapcat #(file-seq (io/file %)))
       (filter #(re-find #"\.clj[c]?$" (.getName ^java.io.File %)))
       (map str)
       sort))
