(ns provenfix.lsp
  "Use case C (DESIGN §2.C): a diagnostics-and-code-actions language server that
  editors run next to clojure-lsp.

  Runs inside the target project's classpath (frontend F1 loads namespaces), so
  it adds no dependencies beyond data.json: the LSP base protocol is framed here
  rather than through lsp4clj, whose core.async/promesa/cheshire stack would be
  injected into every analysed project. Messages are handled one at a time;
  analysis is serial anyway and an edit must be analysed before the next code
  action reads its result.

  Buffers are analysed as text on every change (no evaluation); a save reloads
  the namespace so new macros and vars become visible."
  (:require [clojure.data.json :as json]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [provenfix.core :as core]
            [provenfix.frontend :as fe]
            [provenfix.re :as re]
            [provenfix.repair :as repair])
  (:import (java.io BufferedInputStream InputStream OutputStream)
           (java.net URI)
           (java.nio.charset StandardCharsets)))

;; ---------------------------------------------------------------- transport

(defn- read-line* [^InputStream in]
  (let [sb (StringBuilder.)]
    (loop []
      (let [b (.read in)]
        (cond (neg? b) (when (pos? (.length sb)) (str sb))
              (= b 10) (str/trimr (str sb))
              :else (do (.append sb (char b)) (recur)))))))

(defn- parse-long* [s] (Long/parseLong (str/trim s)))

(defn read-message
  "Reads one framed JSON-RPC message; nil at end of stream."
  [^InputStream in]
  (loop [headers {}]
    (when-let [line (read-line* in)]
      (if (str/blank? line)
        (when-let [n (some-> (get headers "content-length") parse-long*)]
          (let [buf (byte-array n)]
            (loop [off 0]
              (when (< off n)
                (let [k (.read in buf off (- n off))]
                  (when (neg? k) (throw (ex-info "truncated message" {})))
                  (recur (+ off k)))))
            (json/read-str (String. buf StandardCharsets/UTF_8) :key-fn keyword)))
        (let [[k v] (str/split line #":\s*" 2)]
          (recur (assoc headers (str/lower-case k) v)))))))

(defn write-message [^OutputStream out msg]
  (let [body (.getBytes ^String (json/write-str (assoc msg :jsonrpc "2.0")) StandardCharsets/UTF_8)]
    (locking out
      (.write out (.getBytes (str "Content-Length: " (alength body) "\r\n\r\n") StandardCharsets/US_ASCII))
      (.write out body)
      (.flush out))))

;; ---------------------------------------------------------------- positions

(defn uri->path [uri] (.getCanonicalPath (io/file (URI. uri))))
(defn path->uri [path] (str (.toURI (io/file path))))

(defn- lsp-pos [line col] {:line (max 0 (dec (or line 1))) :character (max 0 (dec (or col 1)))})

(defn- lsp-range [{:keys [line column end-line end-column]}]
  {:start (lsp-pos line column)
   :end (if end-line (lsp-pos end-line end-column) (lsp-pos line (inc (or column 1))))})

(defn- offset->pos
  "LSP positions count UTF-16 units, which is what Java string indices are."
  [^String text off]
  (let [before (subs text 0 off)
        line (count (re-seq #"\n" before))
        start (inc (.lastIndexOf before "\n"))]
    {:line line :character (- off start)}))

(defn minimal-edit
  "A single TextEdit turning `old` into `new`: the differing middle only, so
  the editor keeps the cursor and undo history around unchanged text."
  [^String old ^String new]
  (let [n (min (count old) (count new))
        p (loop [i 0] (if (and (< i n) (= (.charAt old i) (.charAt new i))) (recur (inc i)) i))
        s (loop [i 0] (if (and (< i (- n p))
                               (= (.charAt old (- (count old) 1 i)) (.charAt new (- (count new) 1 i))))
                        (recur (inc i)) i))]
    {:range {:start (offset->pos old p) :end (offset->pos old (- (count old) s))}
     :newText (subs new p (- (count new) s))}))

;; ---------------------------------------------------------------- analysis state

(defn- abs-path [root file]
  (let [f (io/file file)]
    (.getCanonicalPath (if (.isAbsolute f) f (io/file root file)))))

(defn- load-file* [path]
  (fe/analyze-file path))

(defn- analyse! [state]
  (let [{:keys [specs parsed mode cache]} @state
        r (core/analyze-parsed specs parsed mode :cache cache)]
    (swap! state assoc :result r :cache (:cache r))
    r))

(defn- finding->diagnostic [root f]
  {:range (lsp-range (:loc f))
   :severity (if (= :pre (:kind f)) 2 1)
   :source "provenfix"
   :code (subs (str (:rule f)) 1)
   :message (str (name (:kind f)) (when (= :throw (:path-kind f)) " (exceptional path)") ": " (:msg f))
   :data {:id (pr-str (:id f))}
   :relatedInformation
   (vec (for [{:keys [l name loc]} (:witness f)
              :when (and loc (not= l :provenfix.analyze/consume))]
          {:location {:uri (path->uri (abs-path root (:file loc))) :range (lsp-range loc)}
           :message (re/show-event [l name])}))})

(defn- error->diagnostic [e]
  {:range {:start {:line 0 :character 0} :end {:line 0 :character 1}}
   :severity (if (str/starts-with? (str (:msg e)) "load failed") 1 2)
   :source "provenfix"
   :message (str "not analysed: " (:form e) " - " (:msg e))})


(defn- publish! [state send!]
  (let [{:keys [root result published]} @state
        by-file (group-by #(abs-path root (-> % :loc :file)) (:findings result))
        errs (group-by #(abs-path root (:file %)) (:errors result))
        files (into (set published) (concat (keys by-file) (keys errs)))
        diags (into {} (for [f files]
                         [f (vec (concat (map #(finding->diagnostic root %) (by-file f))
                                         (map error->diagnostic (errs f))))]))]
    (doseq [[f ds] diags
            :when (not= ds (get-in @state [:last f]))]
      (send! {:method "textDocument/publishDiagnostics"
              :params {:uri (path->uri f) :diagnostics ds}}))
    (swap! state assoc :published (set (keep (fn [[f ds]] (when (seq ds) f)) diags)) :last diags)))

(defn- file-key
  "The key under which `path` is analysed, if it is in scope."
  [state path]
  (get (:keys @state) path))

(defn- reanalyse-text! [state path text]
  (when-let [k (file-key state path)]
    (let [ns-sym (get-in @state [:parsed k :ns])]
      (when ns-sym
        (swap! state assoc-in [:parsed k] (fe/analyze-source k text ns-sym))
        (analyse! state)))))

(defn- reload-file! [state path]
  (when-let [k (file-key state path)]
    (swap! state assoc-in [:parsed k]
           (let [p (load-file* k)]
             ;; analyze-file requires but does not reload; a save must see new macros/vars
             (if (seq (:errors p)) p
                 (try (require (:ns p) :reload) (load-file* k)
                      (catch Throwable t
                        (assoc p :errors [{:form (pr-str (list 'ns (:ns p)))
                                           :msg (str "load failed: " (.getMessage t))}]))))))
    (analyse! state)))

;; ---------------------------------------------------------------- code actions

(defn- overlaps? [{s :start e :end} {:keys [loc]}]
  (let [l0 (dec (:line loc 1)) l1 (dec (or (:end-line loc) (:line loc 1)))]
    (and (<= (:line s) l1) (>= (:line e) l0))))

(defn- buffer-text [state path]
  (or (get-in @state [:docs path]) (slurp path)))

(defn code-actions
  "Verified repairs for the findings under `range` in `path`."
  [state path range]
  (let [{:keys [root specs mode result]} @state
        k (file-key state path)
        text (buffer-text state path)
        ns-sym (get-in result [:parsed k :ns])]
    (vec
     (for [f (:findings result)
           :when (and k (= path (abs-path root (-> f :loc :file))) (overlaps? range f))
           :let [fix (some (fn [c]
                             (when (:ok? (repair/verify specs result k (:text c) f mode)) c))
                           (repair/candidates specs ns-sym text f))]
           :when fix]
       {:title (str "provenfix: " (name (:template fix))
                    (when (:release fix) (str " " (:release fix)))
                    " — " (name (:kind f)) " " (subs (str (:rule f)) 1))
        :kind "quickfix"
        :diagnostics [(finding->diagnostic root f)]
        :edit {:changes {(path->uri path) [(minimal-edit text (:text fix))]}}}))))

;; ---------------------------------------------------------------- dispatch

(defn- init-state [root {:keys [specs paths mode]}]
  (let [root (.getCanonicalPath (io/file root))
        spec-files (or (seq specs)
                       (filter #(.exists (io/file %)) [(str (io/file root ".provenfix/specs.edn"))]))
        files (fe/source-files (map #(abs-path root %) (or (seq paths) ["src"])))]
    {:root root
     :specs (core/load-specs (map #(abs-path root %) spec-files))
     :mode (keyword (or mode "bugs"))
     :keys (into {} (map (fn [f] [(abs-path root f) f])) files)
     :parsed (into (sorted-map) (for [f files] [f (load-file* f)]))
     :docs {}
     :cache {}}))

(def capabilities
  {:textDocumentSync {:openClose true :change 1 :save {:includeText false}}
   :codeActionProvider {:codeActionKinds ["quickfix"]}})

(defn handle
  "Handles one message; returns the response map for requests, nil otherwise.
  `send!` publishes notifications."
  [state send! {:keys [id method params] :as msg}]
  (let [reply (fn [result] {:id id :result result})]
    (case method
      "initialize"
      (let [root (or (some-> (:rootUri params) uri->path) (:rootPath params) ".")]
        (reset! state (init-state root (:initializationOptions params)))
        (reply {:capabilities capabilities :serverInfo {:name "provenfix" :version "0.1"}}))

      "initialized"
      (do (analyse! state) (publish! state send!) nil)

      "textDocument/didOpen"
      (let [{:keys [uri text]} (:textDocument params) p (uri->path uri)]
        (swap! state assoc-in [:docs p] text)
        (when (and (file-key state p) (not= text (slurp p)))
          (reanalyse-text! state p text)
          (publish! state send!))
        nil)

      "textDocument/didChange"
      (let [p (uri->path (-> params :textDocument :uri))
            text (:text (last (:contentChanges params)))]
        (swap! state assoc-in [:docs p] text)
        (when (reanalyse-text! state p text) (publish! state send!))
        nil)

      "textDocument/didSave"
      (let [p (uri->path (-> params :textDocument :uri))]
        (when (reload-file! state p) (publish! state send!))
        nil)

      "textDocument/didClose"
      (let [p (uri->path (-> params :textDocument :uri))]
        (swap! state update :docs dissoc p)
        (when (reanalyse-text! state p (slurp p)) (publish! state send!))
        nil)

      "textDocument/codeAction"
      (reply (code-actions state (uri->path (-> params :textDocument :uri)) (:range params)))

      "shutdown" (reply nil)

      (when (and id (not= method "$/cancelRequest"))
        (if method
          {:id id :error {:code -32601 :message (str "method not found: " method)}}
          nil)))))

(defn serve
  "Reads messages from `in` until `exit`; writes responses and notifications to `out`."
  [^InputStream in ^OutputStream out]
  (let [in (BufferedInputStream. in)
        state (atom nil)
        send! #(write-message out %)]
    (loop []
      (when-let [msg (read-message in)]
        (when-not (= "exit" (:method msg))
          (when-let [resp (try (handle state send! msg)
                               (catch Throwable t
                                 (binding [*out* *err*] (println "provenfix lsp:" (:method msg) (.getMessage t)))
                                 (when (:id msg)
                                   {:id (:id msg) :error {:code -32603 :message (str (.getMessage t))}})))]
            (send! resp))
          (recur))))))

(defn run-lsp
  "CLI: provenfix lsp. stdout carries the protocol only; anything the analysed
  code prints while loading goes to stderr."
  [_opts _paths]
  (let [out System/out]
    (System/setOut System/err)
    (binding [*out* *err*]
      (serve System/in out))
    0))
