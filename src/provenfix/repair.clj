(ns provenfix.repair
  "Proof-guided repair (DESIGN §6; FSE'24 §6).

  For each finding, the release/abort call is synthesised from the spec pool
  (the paper's Algorithm 1 restricted to single calls): any arity-1 primitive
  whose post-trace, applied to the handle, discharges the violated obligation.
  The call is placed by a Clojure template chosen from the finding kind and the
  path information the analyzer recorded. Every candidate is re-analysed; it is
  accepted only when the targeted finding disappears and no new finding
  appears, which the paper leaves as future work."
  (:require [cljfmt.core :as cljfmt]
            [clojure.java.io :as io]
            [clojure.java.shell :as sh]
            [clojure.string :as str]
            [provenfix.core :as core]
            [provenfix.frontend :as fe]
            [provenfix.re :as re]
            [rewrite-clj.node :as n]
            [rewrite-clj.parser :as p]
            [rewrite-clj.zip :as z]))

;; ---------------------------------------------------------------- synthesis

(defn- release-score
  "Prefer calls that cannot throw, then names that read like an abort/close."
  [path-kind {:keys [summary key]}]
  (let [nm (str key)
        throws? (some :thrown? (:cases summary))]
    [(if throws? 1 0)
     (cond (re-find #"rollback|abort|cancel" nm) (if (= :throw path-kind) 0 1)
           (re-find #"close|release|free|dispose|nack" nm) 1
           :else 2)
     nm]))

(defn release-candidates
  "Spec-pool calls that discharge obligation f on handle h: [{:key :interop? ..}]."
  [specs f h path-kind]
  (let [pool (concat (for [[k s] (:fns specs)] {:key k :summary s})
                     (for [{c :class m :method s :summary} (:interop specs)]
                       {:key (symbol c (if (= m "new") "new" (str "." m))) :summary s :interop? true}))]
    (->> pool
         (filter (fn [{:keys [summary]}]
                   (and (= 1 (count (:args summary)))
                        (let [a (first (:args summary))]
                          (some (fn [c]
                                  (and (not (:thrown? c))
                                       (seq (:trace c))
                                       (every? vector? (:trace c))
                                       (let [w (mapv (fn [[l v]] [l (if (= v a) h v)]) (:trace c))
                                             r (re/residual-word f w identity)]
                                         (and (not= r :bot) (re/nullable? r)))))
                                (:cases summary))))))
         (sort-by (partial release-score path-kind)))))

(defn- source-name
  "How `sym` is written inside namespace ns-sym (alias/refer aware)."
  [ns-sym sym]
  (let [the (the-ns ns-sym)
        target (some-> (namespace sym) symbol)]
    (or (when (= target ns-sym) (name sym))
        (some (fn [[a nsx]] (when (= (ns-name nsx) target) (str a "/" (name sym)))) (ns-aliases the))
        (when (= (resolve sym) (get (ns-refers the) (symbol (name sym)))) (name sym))
        (str sym))))

(defn call-text [ns-sym {:keys [key interop?]} handle-src]
  (if interop?
    (str "(" (name key) " " handle-src ")")
    (str "(" (source-name ns-sym key) " " handle-src ")")))

;; ---------------------------------------------------------------- source navigation

(defn- zip-of [text] (z/of-string text {:track-position? true}))

(defn- form-at
  "The list form that starts exactly at [line col]."
  [zloc {:keys [line column]}]
  (when (and line column)
    (loop [l (z/find-last-by-pos zloc [line column])]
      (cond (nil? l) nil
            (and (= [line column] (z/position l)) (= :list (z/tag l))) l
            :else (recur (z/up l))))))

(defn- children [l] (take-while some? (iterate z/right (z/down l))))

(defn- head-sym [l]
  (let [d (some-> l z/down)]
    (when (and d (= :token (z/tag d)))
      (let [x (z/sexpr d)] (when (symbol? x) x)))))

(defn- indent [s n] (str/replace s "\n" (str "\n" (apply str (repeat n " ")))))

(defn- col-of [l] (second (z/position l)))

(defn- binding-form
  "Climbs from the acquire call to the enclosing let-like form whose binding
  vector contains it. Returns {:let zloc :index i} where i is the binding pair."
  [call]
  (loop [l call]
    (let [up (z/up l)]
      (cond
        (nil? up) nil
        (and (= :vector (z/tag up))
             (some-> (z/up up) head-sym name #{"let" "when-let" "if-let" "when-some" "if-some" "loop" "binding" "with-open"}))
        (let [elems (children up)
              idx (count (take-while #(not= (z/position %) (z/position l)) elems))]
          {:let (z/up up) :vector up :index (quot idx 2) :pairs (quot (count elems) 2)})
        :else (recur up)))))

(defn- fresh-local [text base]
  (first (remove #(re-find (re-pattern (str "(?<![\\w-])" % "(?![\\w-])")) text)
                 (cons base (map #(str base %) (range 1 100))))))

;; ---------------------------------------------------------------- templates

(defn- wrap-let-body
  "Rewrites (let [.. h init .. rest..] body...) so that `wrap-fn` receives the
  body text evaluated after h is bound (splitting the binding vector when h is
  not the last binding)."
  [zloc {lf :let vf :vector index :index} wrap-fn]
  (let [kids (children lf)
        head (z/string (first kids))
        elems (children vf)
        [before after] (split-at (* 2 (inc index)) (map z/string elems))
        body (drop 2 kids)
        c (col-of lf)
        body-text (str/join (str "\n" (apply str (repeat (+ c 1) " "))) (map z/string body))
        inner (if (seq after)
                (str "(let [" (str/join "\n" (map #(str/join " " %) (partition-all 2 after))) "]\n"
                     (apply str (repeat (+ c 5) " "))
                     (indent body-text 4) ")")
                body-text)
        new (str "(" head " [" (str/join " " before) "]\n" (apply str (repeat (+ c 1) " "))
                 (wrap-fn inner (+ c 1)) ")")]
    (z/root-string (z/replace lf (p/parse-string new)))))

(defn- t-catch-rethrow [zloc bf release text]
  (let [e (fresh-local text "e")]
    (wrap-let-body zloc bf
                   (fn [body c]
                     (str "(try\n" (apply str (repeat (+ c 2) " ")) (indent body 2)
                          "\n" (apply str (repeat (+ c 2) " "))
                          "(catch Throwable " e " " release " (throw " e ")))")))))

(defn- t-finally [zloc bf release _text]
  (wrap-let-body zloc bf
                 (fn [body c]
                   (str "(try\n" (apply str (repeat (+ c 2) " ")) (indent body 2)
                        "\n" (apply str (repeat (+ c 2) " ")) "(finally " release "))"))))

(defn- t-tail [zloc bf release text]
  (let [r (fresh-local text "result")]
    (wrap-let-body zloc bf
                   (fn [body c]
                     (str "(let [" r " (do " (indent body 7) ")]\n"
                          (apply str (repeat (+ c 2) " ")) release "\n"
                          (apply str (repeat (+ c 2) " ")) r ")")))))

(defn- t-with-open [zloc {lf :let index :index pairs :pairs :as bf} _release _text]
  (when (and (= "let" (name (head-sym lf))) (= 0 index))
    (if (= 1 pairs)
      (z/root-string (z/replace (z/down lf) (n/token-node 'with-open)))
      (wrap-let-body zloc (assoc bf :index 0)
                     (fn [body _] body)))))

(def ^:private branch-index
  "Source position of the analyzer's :then/:else for each conditional macro."
  {"if" {:then [2] :else [3]} "if-not" {:then [2] :else [3]}
   "if-let" {:then [2] :else [3]} "if-some" {:then [2] :else [3]}
   "when" {:then :body :else :missing} "when-let" {:then :body :else :missing}
   "when-some" {:then :body :else :missing} "when-not" {:then :missing :else :body}})

(defn- t-branch
  "Inserts the release into the branch the leaking path took."
  [zloc decision release text]
  (when-let [cond-form (form-at zloc (:loc decision))]
    (let [hd (some-> (head-sym cond-form) name)
          spec (get-in branch-index [hd (:branch decision)])
          kids (vec (children cond-form))
          r (fresh-local text "result")
          wrap (fn [t] (if (re-find #"^[:\w\"\d\-\.\?!]+$" t)
                         (str "(do " release " " t ")")
                         (str "(let [" r " " t "] " release " " r ")")))]
      (cond
        (vector? spec)
        (let [i (first spec)]
          (if (< i (count kids))
            (z/root-string (z/replace (nth kids i) (p/parse-string (wrap (z/string (nth kids i))))))
            (z/root-string (z/append-child cond-form (p/parse-string (wrap "nil"))))))

        (= :body spec)
        (let [body (drop 2 kids)
              last-form (last body)]
          (when last-form
            (z/root-string (z/replace last-form (p/parse-string (wrap (z/string last-form)))))))

        (= :missing spec)
        ;; (when c body) leaking on the implicit nil branch → (if c (do body) (do release nil))
        (let [test (z/string (nth kids 1))
              body (str/join " " (map z/string (drop 2 kids)))
              new (case hd
                    "when" (str "(if " test " (do " body ") " (wrap "nil") ")")
                    "when-not" (str "(if " test " " (wrap "nil") " (do " body "))")
                    nil)]
          (when new (z/root-string (z/replace cond-form (p/parse-string new)))))))))

(defn- t-nil-guard
  "Unchecked failure result: fail loudly instead of using it."
  [zloc bf callee handle text]
  (wrap-let-body zloc bf
                 (fn [body c]
                   (str "(if (nil? " handle ")\n" (apply str (repeat (+ c 2) " "))
                        "(throw (ex-info \"" callee " failed\" {}))\n"
                        (apply str (repeat (+ c 2) " ")) (indent body 2) ")"))))

(defn- t-delete-call
  "Removes a redundant release in statement position."
  [zloc loc]
  (when-let [l (form-at zloc loc)]
    (let [up (z/up l)
          kids (some-> up children vec)
          idx (when kids (count (take-while #(not= (z/position %) (z/position l)) kids)))]
      (when (and kids (< (inc idx) (count kids))      ; not the tail of its parent
                 (#{"do" "let" "try" "when" "fn" "defn" "finally" "catch"} (some-> (head-sym up) name)))
        (z/root-string (z/remove l))))))

(defn- first-arg [l] (some-> l z/down z/right z/string))

(defn- t-alias-guard
  "FSE'24 Fig. 3: the earlier release aliases the later one on some path;
  guard it with non-identity of the two handle expressions."
  [zloc origin-loc later-loc]
  (let [l (form-at zloc origin-loc)
        earlier (some-> l first-arg)
        later (some-> (form-at zloc later-loc) first-arg)]
    (when (and l earlier later (not= earlier later))
      (z/root-string (z/replace l (p/parse-string (str "(when-not (identical? " earlier " " later ") "
                                                      (z/string l) ")")))))))

(defn- reformat-at
  "Re-indents the top-level form containing `line` with cljfmt."
  [text line]
  (try
    (let [zl (zip-of text)
          l (z/find-last-by-pos zl [line 1])
          top (loop [l (or l (z/find-last-by-pos zl [line 2]))]
                (cond (nil? l) nil
                      (nil? (z/up l)) l
                      (= :forms (z/tag (z/up l))) l
                      :else (recur (z/up l))))
          ;; find-last-by-pos at column 1 may land on whitespace between forms
          top (when top (if (#{:whitespace :newline :comment} (z/tag top)) (z/right top) top))]
      (if (and top (= :list (z/tag top)))
        (z/root-string (z/replace top (p/parse-string (cljfmt/reformat-string (z/string top) {:indent-line-comments? true}))))
        text))
    (catch Exception _ text)))

(defn- node-at
  "The form (list or token) that starts exactly at [line col]."
  [zloc {:keys [line column]}]
  (when (and line column)
    (loop [l (z/find-last-by-pos zloc [line column])]
      (cond (nil? l) nil
            (= [line column] (z/position l)) l
            :else (recur (z/up l))))))

(defn- handle-name [text callee]
  (fresh-local text (let [n (str/lower-case (str callee))]
                      (cond (re-find #"conn" n) "conn"
                            (re-find #"reader" n) "rdr"
                            (re-find #"writer" n) "w"
                            :else "in"))))

(defn- top-form [l]
  (loop [l l] (if (or (nil? (z/up l)) (= :forms (z/tag (z/up l)))) l (recur (z/up l)))))

(defn- children-with-comments
  "Child nodes of a list, comments included (z/right skips them)."
  [l]
  (->> (iterate z/right* (z/down* l))
       (take-while some?)
       (remove #(#{:whitespace :newline :comma} (z/tag %)))))

(defn- join-lines
  "Forms one per line; a trailing comment must not swallow the closing paren."
  [nodes]
  (let [strs (map #(str/trimr (z/string %)) nodes)]
    (str (str/join "\n" strs) (when (= :comment (z/tag (last nodes))) "\n"))))

(defn- thread-step
  "Applies one threading step to h as -> / ->> would."
  [hd h step]
  (cond (not= :list (z/tag step)) (str "(" (z/string step) " " h ")")
        (= "->" hd) (let [[f & args] (map z/string (children step))]
                      (str "(" (str/join " " (concat [f h] args)) ")"))
        :else (str "(" (str/join " " (concat (map z/string (children step)) [h])) ")")))

(defn- constructor?
  "(Foo. x) / (new Foo x) / a bare Foo. thread step: the wrapper may keep the
  handle after a binding around it closes."
  [l]
  (let [s (if (= :list (z/tag l)) (some-> (head-sym l) name) (z/string l))]
    (boolean (and s (or (= "new" s) (re-find #"^[\w.$]*[A-Z][\w$]*\.$" s))))))

(def ^:private data-builders
  "Forms that put a value into a data structure rather than consume it."
  #{"cond->" "cond->>" "assoc" "assoc-in" "merge" "hash-map" "array-map" "conj" "into"
    "update" "update-in" "list" "vector" "vec" "set" "hash-set" "doto"})

(defn- find-consumer
  "The call that consumes the value at `l`, looking through map/vector
  literals and data builders: {:consumer zloc :depth levels-up}. Nil when the
  value is a binding's init, a thread's head or inside a binding/fn form."
  [l]
  (loop [l l d 0]
    (let [up (z/up l)]
      (when up
        (case (z/tag up)
          (:map :set) (recur up (inc d))
          :vector (when-not (some-> (z/up up) head-sym name
                                    #{"let" "loop" "binding" "with-open" "when-let" "if-let"
                                      "when-some" "if-some" "fn" "defn" "defn-" "doseq" "for"})
                    (recur up (inc d)))
          :list (let [hd (some-> (head-sym up) name)]
                  (cond (nil? hd) nil
                        (= (z/position (z/down up)) (z/position l)) nil
                        (data-builders hd) (recur up (inc d))
                        (#{"let" "loop" "binding" "with-open" "fn" "defn" "defn-" "->" "->>" "if" "when"
                           "cond" "case" "do" "try"} hd) nil
                        :else {:consumer up :depth (inc d)}))
          nil)))))

(defn- opens?
  "Does the call at `l` return a handle with a pending obligation (per specs)?"
  [specs ns-sym l]
  (let [sym (some-> (head-sym l) (->> (ns-resolve (the-ns ns-sym))) symbol)]
    (boolean (and sym (some (comp seq :future) (:cases (get-in specs [:fns sym])))))))

(defn- t-bind-inline
  "A handle opened as an argument and never bound. Mode :bind binds it around
  its consumer; mode :hoist, when the consumer itself opens a handle that
  depends on it inside a with-open binding, adds it to that binding vector. Inside a -> / ->> thread, split the thread after the step that
  opens it: (-> x a (Open.) b c) => (with-open [h (-> x a (Open.))] (-> h b c))."
  [mode zloc origin-loc rel specs ns-sym]
  (when-let [open (node-at zloc origin-loc)]
    (let [up (z/up open)
          ;; names inside docstrings and string literals do not collide
          h (handle-name (str/replace (z/string (top-form open)) #"\"(\\.|[^\"\\])*\"" "\"\"") (:callee rel))
          bind (fn [init body]
                 (if (and (:interop? rel) (= ".close" (name (:key rel))))
                   (str "(with-open [" h " " init "]\n" body ")")
                   (str "(let [" h " " init "]\n(try " body "\n(finally " (call-text ns-sym rel h) ")))")))]
      (when up
        (let [kids (vec (children up))
              hd (some-> (head-sym up) name)
              idx (count (take-while #(not= (z/position %) (z/position open)) kids))]
          (cond
            (and (= :bind mode) (#{"->" "->>"} hd))
            (let [all (vec (children-with-comments up))
                  oi (count (take-while #(not= (z/position %) (z/position open)) all))
                  before (subvec all 1 (inc oi))
                  after (subvec all (inc oi))
                  after-forms (remove #(= :comment (z/tag %)) after)]
              (when (and (seq after-forms) (not (constructor? (last after-forms))))
                (z/root-string
                 (z/replace up (p/parse-string
                                (bind (if (= 1 (count before))
                                        (z/string (first before))
                                        (str "(" hd " " (join-lines before) ")"))
                                      (if (= 1 (count after))
                                        (thread-step hd h (first after))
                                        (str "(" hd " " h "\n" (join-lines after) ")"))))))))

            :else
            (when-let [{:keys [consumer depth]} (find-consumer open)]
              (let [swapped (z/replace open (n/token-node (symbol h)))
                    consumer' (nth (iterate z/up swapped) depth)
                    host (z/up consumer)]
                (cond
                  (constructor? consumer) nil

                  ;; (with-open [ps (prepare (get-connection ds) q)] ..): ps depends on the
                  ;; connection, so the connection joins the binding vector ahead of ps
                  (opens? specs ns-sym consumer)
                  (when (and (= :hoist mode) (= :vector (z/tag host))
                             (= "with-open" (some-> (z/up host) head-sym name)))
                    (let [elems (map z/string (children host))
                          i (count (take-while #(not= (z/position %) (z/position consumer)) (children host)))
                          [pre post] (split-at (* 2 (quot i 2)) elems)]
                      (z/root-string
                       (z/replace (z/up consumer')
                                  (p/parse-string
                                   (str "[" (str/join "\n" (map #(str/join " " %)
                                                                 (partition 2 (concat pre [h (z/string open)]
                                                                                      (assoc (vec post) (- i (count pre))
                                                                                             (z/string consumer'))))))
                                        "]"))))))

                  (= :bind mode)
                  (z/root-string (z/replace consumer' (p/parse-string (bind (z/string open) (z/string consumer'))))))))))))))

;; ---------------------------------------------------------------- candidates

(defn- same-file? [loc file] (= (str (:file loc)) (str file)))

(declare candidates*)

(defn candidates
  "Patched source texts for `finding` in `text`, best first."
  [specs ns-sym text finding]
  (for [c (candidates* specs ns-sym text finding)
        :when (:text c)]
    (update c :text reformat-at (-> finding :loc :line))))

(defn- candidates*
  [specs ns-sym text {:keys [kind rule path-kind origin obligation handle-src event-src decisions loc]
                      :as finding}]
  (let [zl (zip-of text)
        file (:file loc)]
    (remove (comp nil? :text)
     (case kind
       :leak
       (let [releases (release-candidates specs obligation (first (re/values obligation)) path-kind)
             call (form-at zl (:loc origin))
             bf (some-> call binding-form)
             branch (last (filter #(same-file? (:loc %) file) decisions))]
         (for [rel releases
               :let [release (call-text ns-sym rel handle-src)]
               [label f] (concat
                          (let [rel' (assoc rel :callee (:callee origin))]
                            [[:bind-inline #(t-bind-inline :bind zl (:loc origin) rel' specs ns-sym)]
                             [:hoist-binding #(t-bind-inline :hoist zl (:loc origin) rel' specs ns-sym)]])
                          (when (and branch (= :normal path-kind))
                            [[:branch #(t-branch zl branch release text)]])
                          (when bf
                            (concat
                             (when (= :throw path-kind) [[:catch-rethrow #(t-catch-rethrow zl bf release text)]])
                             (when (:interop? rel) [[:with-open #(t-with-open zl bf release text)]])
                             [[:finally #(t-finally zl bf release text)]]
                             (when (= :normal path-kind) [[:tail #(t-tail zl bf release text)]]))))]
           {:template label
            ;; bind-inline names the handle itself
            :release (when-not (#{:bind-inline :hoist-binding} label) release)
            :text (try (f) (catch Exception _ nil))}))

       :violation
       (let [unchecked? (re-find #"unchecked" (name rule))
             call (form-at zl (:loc origin))
             bf (some-> call binding-form)]
         (cond
           unchecked?
           (when bf [{:template :nil-guard
                      :text (try (t-nil-guard zl bf (-> origin :callee name) handle-src text)
                                 (catch Exception _ nil))}])
           ;; a second release of the same kind (double free / double close): the
           ;; paper's deletion and conditional patches apply; a *use* after release
           ;; has no semantics-preserving automatic repair
           (= (:l (:event finding)) (:l (first (filter #(= (:loc %) (:loc origin)) (:witness finding)))))
           [{:template :alias-guard
             :text (try (t-alias-guard zl (:loc origin) loc) (catch Exception _ nil))}
            {:template :delete-later
             :text (try (t-delete-call zl loc) (catch Exception _ nil))}]

           :else []))

       []))))

;; ---------------------------------------------------------------- verification

(defn- reanalyse [specs base file text mode]
  (let [p (:parsed base)
        ns-sym (get-in p [file :ns])
        parsed (assoc p file (fe/analyze-source file text ns-sym))]
    ;; summaries of vars the patch does not reach (directly or through callees)
    ;; come from the base run's cache: a candidate costs the changed vars, not
    ;; the whole program
    (core/analyze-parsed specs parsed mode :cache (:cache base))))

(defn- ids [r] (set (map :id (:findings r))))

(defn- ids-without-ordinal [r] (frequencies (map #(pop (:id %)) (:findings r))))

(defn verify
  "Accept when the target's identity loses an occurrence, nothing new appears,
  and the patched file still analyses without errors."
  [specs base file text target mode]
  (let [after (reanalyse specs base file text mode)
        before-f (ids-without-ordinal base)
        after-f (ids-without-ordinal after)
        k (pop (:id target))
        new-errors (remove (set (:errors base)) (:errors after))]
    {:ok? (and (empty? new-errors)
               (< (get after-f k 0) (get before-f k 0))
               (every? (fn [[id n]] (<= n (get before-f id 0))) after-f))
     :result after}))

(defn fix-file
  "Repairs findings in one file, re-verifying each step. Returns
  {:file :text :applied [{:finding :template :release}] :unfixed [finding ...]}."
  [specs base file & {:keys [mode max-steps] :or {mode :bugs max-steps 20}}]
  (let [ns-sym (get-in base [:parsed file :ns])]
    (loop [res base text (slurp file) applied [] skipped #{} steps 0]
      (let [todo (->> (:findings res)
                      (filter #(same-file? (:loc %) file))
                      (remove #(skipped (:id %)))
                      ;; a normal-path leak's `finally` usually fixes the exceptional one too
                      (sort-by (juxt (comp :line :loc) #(if (= :throw (:path-kind %)) 1 0))))]
        (if (or (empty? todo) (>= steps max-steps))
          {:file file :text text :applied applied
           :unfixed (filterv #(same-file? (:loc %) file) (:findings res))}
          (let [target (first todo)
                accepted (some (fn [c]
                                 (let [{:keys [ok? result]} (verify specs res file (:text c) target mode)]
                                   (when ok? (assoc c :result result))))
                               (candidates specs ns-sym text target))]
            (if accepted
              (recur (:result accepted) (:text accepted)
                     (conj applied {:finding (select-keys target [:id :rule :kind :fn :msg :path-kind])
                                    :template (:template accepted) :release (:release accepted)})
                     skipped (inc steps))
              (recur res text applied (conj skipped (:id target)) (inc steps)))))))))

(defn unified-diff [file old new]
  (let [tmp (java.io.File/createTempFile "provenfix" ".clj")]
    (spit tmp new)
    (try (:out (sh/sh "diff" "-u" "--label" (str "a/" file) "--label" (str "b/" file) file (str tmp)))
         (finally (.delete tmp)))))

(defn run-fix
  "CLI: provenfix fix [--apply] PATH..."
  [opts paths]
  (let [specs (core/load-specs ((requiring-resolve 'provenfix.main/spec-files*) opts))
        mode (if (:verify opts) :verify :bugs)
        base (core/check {:paths paths :specs specs :mode mode})
        files (distinct (map (comp :file :loc) (:findings base)))
        results (for [f files] (fix-file specs base f :mode mode))]
    (doseq [{:keys [file text applied unfixed]} results]
      (when (seq applied)
        (print (unified-diff file (slurp file) text))
        (doseq [{:keys [finding template release]} applied]
          (println (str (format ";; fixed %s %s in %s via %s" (name (:kind finding)) (:rule finding) (:fn finding)
                                (name template))
                        (when release (str " " release)))))
        (when (:apply opts) (spit file text)))
      (doseq [u unfixed]
        (println (format ";; no verified repair: %s" (core/format-finding (dissoc u :witness))))))
    (if (every? (comp empty? :unfixed) results) 0 1)))
