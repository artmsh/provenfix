(ns provenfix.core
  "Entry points: load specs, analyse source paths, render findings."
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [provenfix.analyze :as analyze]
            [provenfix.frontend :as fe]
            [provenfix.re :as re]
            [provenfix.spec :as spec]))

(defn read-edn [f] (edn/read-string {:default tagged-literal} (slurp f)))

(defn builtin-specs [] (read-edn (io/resource "provenfix/builtin.edn")))

(defn load-specs
  "Built-ins, then each spec file (later files win)."
  [spec-files]
  (spec/compile-specs (apply spec/merge-user-specs (builtin-specs) (map read-edn spec-files))))

(defn finding-id
  "Identity that survives line shifts (DESIGN §2.B)."
  [{:keys [fn rule kind path-kind event origin]}]
  [fn rule kind path-kind (:l event) (:callee origin)])

(defn- dedupe-findings [fs]
  (->> fs
       (group-by (juxt finding-id (comp :line :loc) (comp :line :loc :origin) :assumed))
       vals
       (map first)
       (sort-by (juxt (comp :file :loc) (comp :line :loc) (comp str :rule)))
       ;; ordinal among findings with the same identity
       (reduce (fn [[acc seen] f]
                 (let [id (finding-id f) n (get seen id 0)]
                   [(conj acc (assoc f :id (conj id n))) (assoc seen id (inc n))]))
               [[] {}])
       first))

(defn compile-user-specs [specs]
  (if (contains? specs :fns) specs (spec/compile-specs (spec/merge-user-specs (builtin-specs) specs))))

(defn analyze-parsed
  "Runs the analysis over already parsed files ({file parsed})."
  [specs parsed mode]
  (let [fns (apply merge (map :fns (vals parsed)))
        result (analyze/analyze-program specs fns :mode mode)]
    (assoc result
           :findings (dedupe-findings (:findings result))
           :errors (vec (mapcat (fn [p] (map #(assoc % :file (:file p)) (:errors p))) (vals parsed)))
           :files (vec (sort (keys parsed)))
           :parsed parsed)))

(defn check
  "Analyses `paths` (files or directories). Options:
     :specs  compiled specs (see load-specs) or a user spec map
     :mode   :bugs (default) or :verify"
  [{:keys [paths specs mode] :or {mode :bugs}}]
  (let [specs (compile-user-specs specs)
        parsed (into (sorted-map) (for [f (fe/source-files paths)] [f (fe/analyze-file f)]))]
    (assoc (analyze-parsed specs parsed mode) :specs specs)))

;; ---------------------------------------------------------------- rendering

(defn- rel [f] (let [cwd (str (System/getProperty "user.dir") "/")] (if (str/starts-with? (str f) cwd) (subs f (count cwd)) f)))

(defn format-finding [{:keys [loc rule kind path-kind msg fn witness]}]
  (str (rel (:file loc)) ":" (:line loc) ":" (:column loc) ": "
       (name kind) " [" (subs (str rule) 1) "] in " fn
       (when (= :throw path-kind) " (exceptional path)") "\n    " msg
       (when (seq witness)
         (str "\n    path: "
              (str/join " → " (for [{:keys [l name loc]} witness
                                    :when (not= l :provenfix.analyze/consume)]
                                (str (re/show-event [l name]) "@" (:line loc))))))))

(defn format-summary [sym {:keys [pre cases]}]
  (str sym "\n"
       (str/join "\n" (for [{w :when r :req} pre] (str "  pre:    " w " ⇒ " (re/show r))))
       (when (seq pre) "\n")
       (str/join "\n" (for [{:keys [pi trace thrown? future]} cases]
                        (str "  case:   " (if (seq pi) pi "true")
                             (when thrown? " THROWS")
                             " ; " (if (seq trace) (str/join "·" (map (fn [[l v]] (re/show-event [l v])) trace)) "ε")
                             " ; " (if (seq future) (str/join " ∧ " (map (comp re/show :f) future)) "_*"))))))
