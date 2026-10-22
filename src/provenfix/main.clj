(ns provenfix.main
  "CLI. Runs inside the target project's classpath (see bin/provenfix)."
  (:gen-class)
  (:require [jsonista.core :as json]
            [clojure.java.io :as io]
            [clojure.pprint :as pp]
            [clojure.string :as str]
            [clojure.tools.cli :as cli]
            [provenfix.core :as core]))

(def cli-options
  [["-s" "--specs FILE" "Spec EDN file (repeatable). Default: .provenfix/specs.edn if present"
    :multi true :default [] :update-fn conj]
   ["-f" "--format FMT" "text | edn | json | sarif" :default "text"]
   [nil "--fn SYM" "infer: only print summaries of this var" :parse-fn symbol]
   [nil "--base REV" "diff: base git revision" :default "HEAD"]
   [nil "--head REV" "diff: head revision (default: working tree)"]
   [nil "--apply" "fix: write patches to the files"]
   [nil "--verify" "over-approximate: also report findings that rest on undecided aliasing or opaque values"]
   [nil "--no-cache" "ignore and do not write .provenfix/cache.edn"]
   [nil "--baseline FILE" "check: accepted findings to ignore" :default core/baseline-file]
   [nil "--write-baseline" "check: record the current findings as accepted, then exit 0"]
   [nil "--fail-on-drift" "diff: also fail when a public var acquires a new obligation or precondition"]
   [nil "--allow-spec-changes" "diff: do not fail when the change edits the spec files"]
   [nil "--fail-on KINDS" "comma-separated finding kinds that make check exit 1"
    :default #{:leak :violation :pre}
    :parse-fn #(set (map keyword (str/split % #",")))]
   ["-h" "--help"]])

(def usage
  (str "provenfix — temporal-contract analysis and repair for Clojure\n\n"
       "  provenfix check [opts] PATH...    report contract violations\n"
       "  provenfix infer [opts] PATH...    print inferred specifications\n"
       "  provenfix fix   [opts] PATH...    propose (or --apply) verified patches\n"
       "  provenfix diff  [opts] PATH...    new/fixed violations and contract drift vs --base\n"
       "  provenfix lsp                     language server on stdio (diagnostics, repair code actions)\n"))

(defn spec-files* [opts]
  (let [given (:specs opts)]
    (if (seq given) given
        (filter #(.exists (io/file %)) [".provenfix/specs.edn"]))))

(defn- jsonable [x]
  (cond (keyword? x) (subs (str x) 1)
        (symbol? x) (str x)
        (map? x) (into {} (map (fn [[k v]] [(jsonable k) (jsonable v)])) x)
        (coll? x) (mapv jsonable x)
        :else x))

(defn sarif [findings]
  {:version "2.1.0"
   :$schema "https://json.schemastore.org/sarif-2.1.0.json"
   :runs [{:tool {:driver {:name "provenfix" :informationUri "https://github.com/artmsh/provenfix"}}
           :results (for [{:keys [rule kind msg loc id]} findings]
                      {:ruleId (subs (str rule) 1)
                       :level (if (= kind :pre) "warning" "error")
                       :message {:text msg}
                       :partialFingerprints {"provenfix/v1" (pr-str id)}
                       :locations [{:physicalLocation
                                    {:artifactLocation {:uri (:file loc)}
                                     :region {:startLine (:line loc) :startColumn (:column loc)}}}]})}]})

(defn- emit-findings [fmt findings]
  (case fmt
    "edn" (pp/pprint (mapv #(dissoc % :witness) findings))
    "json" (println (json/write-value-as-string (jsonable findings)))
    "sarif" (println (json/write-value-as-string (sarif findings)))
    "raw" nil
    (do (doseq [f findings] (println (core/format-finding f)) (println))
        (println (count findings) "finding(s)"))))

(defn- report-check
  "Prints a check result in the requested format; returns the exit code."
  [opts r]
  (binding [*out* *err*]
    (doseq [e (:errors r)] (println "analysis error:" (:file e) (:form e) "-" (:msg e)))
    (doseq [w (:warnings r)] (println "warning:" (:fn w) (:msg w)))
    (println (format "analysed %d files, %d functions" (count (:files r)) (count (:summaries r)))))
  (if (= "raw" (:format opts))
    ;; machine protocol used by `diff`: one EDN map on stdout
    (binding [*print-length* nil *print-level* nil]
      (prn {:findings (mapv #(dissoc % :witness) (:findings r))
            :summaries (:summaries r)
            :private (set (for [[sym _] (keys (:summaries r))
                                :when (some-> (resolve sym) meta :private)]
                            sym))
            :errors (:errors r)
            :warnings (:warnings r)}))
    (emit-findings (:format opts) (:findings r)))
  (let [unloaded (filter #(str/starts-with? (str (:msg %)) "load failed") (:errors r))]
    (cond (empty? (:files r))
          (do (binding [*out* *err*] (println "no Clojure source files under the given paths")) 2)
          (seq unloaded)
          (do (binding [*out* *err*]
                (println (count unloaded) "file(s) did not load; their contracts are unchecked"))
              2)
          (some (comp (:fail-on opts) :kind) (:findings r)) 1
          :else 0)))

(defn- apply-baseline [opts r]
  (cond
    (:write-baseline opts)
    (do (core/write-baseline! (:baseline opts) (:findings r))
        (binding [*out* *err*] (println "wrote" (count (:findings r)) "finding(s) to" (:baseline opts)))
        (assoc r :findings []))
    ;; `diff` compares complete results; its base side is the baseline
    (= "raw" (:format opts)) r
    :else
    (let [kept (core/subtract-findings (:findings r) (core/read-baseline (:baseline opts)))]
      (when (< (count kept) (count (:findings r)))
        (binding [*out* *err*]
          (println (- (count (:findings r)) (count kept)) "baseline finding(s) suppressed")))
      (assoc r :findings kept))))

(defn run-check [opts paths]
  (let [r (core/check {:paths paths :specs (core/load-specs (spec-files* opts))
                       :mode (if (:verify opts) :verify :bugs)
                       :cache (when-not (:no-cache opts) (core/read-cache))})]
    (when-not (:no-cache opts) (core/write-cache! (:cache r)))
    (report-check opts (apply-baseline opts r))))

(defn run-infer [opts paths]
  (let [r (core/check {:paths paths :specs (core/load-specs (spec-files* opts))})]
    (doseq [[[sym _] s] (sort-by (comp str key) (:summaries r))
            :when (or (nil? (:fn opts)) (= sym (:fn opts)))]
      (println (core/format-summary sym s)))
    0))

(defn -main [& args]
  (let [{:keys [options arguments errors summary]} (cli/parse-opts args cli-options)
        [cmd & paths] arguments
        dispatch {"check" run-check
                  "infer" run-infer
                  "fix" (fn [o p] ((requiring-resolve 'provenfix.repair/run-fix) o p))
                  "diff" (fn [o p] ((requiring-resolve 'provenfix.diff/run-diff) o p))
                  "lsp" (fn [o p] ((requiring-resolve 'provenfix.lsp/run-lsp) o p))}]
    (cond
      (or (:help options) (nil? cmd)) (do (println usage) (println summary) (System/exit 0))
      errors (do (binding [*out* *err*] (run! println errors)) (System/exit 2))
      (not (dispatch cmd)) (do (binding [*out* *err*] (println "unknown command" cmd)) (System/exit 2))
      :else (let [code (try ((dispatch cmd) options (if (seq paths) paths ["src"]))
                            (catch clojure.lang.ExceptionInfo e
                              (binding [*out* *err*] (println "provenfix:" (ex-message e)))
                              2))]
              (shutdown-agents)
              (System/exit code)))))
