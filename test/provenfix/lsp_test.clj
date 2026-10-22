(ns provenfix.lsp-test
  "AC7: the language server publishes diagnostics for edited buffers and offers
  verified repairs as code actions. Driven over the real framing, in process
  and once through bin/provenfix as a stdio subprocess."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [provenfix.lsp :as lsp])
  (:import (java.io ByteArrayInputStream ByteArrayOutputStream PipedInputStream PipedOutputStream)
           (java.util.concurrent LinkedBlockingQueue TimeUnit)))

(def root (.getCanonicalPath (io/file ".")))
(def lifecycle (.getCanonicalPath (io/file "test-resources/corpus/lifecycle.clj")))
(def lifecycle-uri (lsp/path->uri lifecycle))

(defn- client []
  (let [to-server (PipedOutputStream.)
        server-in (PipedInputStream. to-server (* 1024 1024))
        from-server (PipedInputStream. (* 4 1024 1024))
        server-out (PipedOutputStream. from-server)
        inbox (LinkedBlockingQueue.)
        ids (atom 0)]
    (future (lsp/serve server-in server-out) (.close server-out))
    (future (loop [] (when-let [m (lsp/read-message from-server)] (.put inbox m) (recur))))
    {:send (fn [method params & [request?]]
             (let [id (when request? (swap! ids inc))]
               (lsp/write-message to-server (cond-> {:method method :params params} id (assoc :id id)))
               id))
     :await (fn [pred]
              (loop []
                (let [m (.poll inbox 120 TimeUnit/SECONDS)]
                  (cond (nil? m) (throw (ex-info "timed out waiting for server" {}))
                        (pred m) m
                        :else (recur)))))}))

(defn- diagnostics-for [uri] #(and (= "textDocument/publishDiagnostics" (:method %)) (= uri (-> % :params :uri))))

(defn- apply-edit [text {:keys [range newText]}]
  (let [lines (str/split text #"\n" -1)
        off (fn [{:keys [line character]}]
              (+ (reduce + (map #(inc (count %)) (take line lines))) character))]
    (str (subs text 0 (off (:start range))) newText (subs text (off (:end range))))))

(defn- codes-at [diags]
  (set (map (juxt :code (comp :line :start :range) :message) diags)))

(deftest diagnostics-and-repairs-over-the-protocol
  (let [{:keys [send await]} (client)
        text (slurp lifecycle)
        id (send "initialize" {:rootUri (lsp/path->uri root)
                               :initializationOptions {:paths ["test-resources/corpus"]
                                                       :specs ["test-resources/corpus/specs.edn"
                                                               "test-resources/corpus/paper-specs.edn"]}}
                 true)
        init (await #(= id (:id %)))]
    (is (= ["quickfix"] (get-in init [:result :capabilities :codeActionProvider :codeActionKinds])))
    (send "initialized" {})
    (let [initial (-> (await (diagnostics-for lifecycle-uri)) :params :diagnostics)
          leak-on-throw (first (filter #(and (= "pg.tx/must-close" (:code %))
                                             (str/includes? (:message %) "exceptional")
                                             (= 19 (-> % :range :start :line)))
                                       initial))]
      (is (seq initial))
      (is leak-on-throw "A.2 leak reported at begin-transaction! (line 20)")
      (is (seq (:relatedInformation leak-on-throw)) "witness path carried as related information")

      (testing "code action: a verified repair as a minimal edit"
        (send "textDocument/didOpen" {:textDocument {:uri lifecycle-uri :languageId "clojure" :version 1 :text text}})
        (let [cid (send "textDocument/codeAction"
                        {:textDocument {:uri lifecycle-uri}
                         :range (:range leak-on-throw)
                         :context {:diagnostics [leak-on-throw]}}
                        true)
              actions (:result (await #(= cid (:id %))))
              action (first (filter #(str/includes? (:title %) "catch-rethrow") actions))
              [edit] (get-in action [:edit :changes (keyword lifecycle-uri)])]
          (is action (pr-str (map :title actions)))
          (is (< (count (:newText edit)) 400) "only the changed region is sent")
          (let [fixed (apply-edit text edit)]
            (send "textDocument/didChange" {:textDocument {:uri lifecycle-uri :version 2}
                                            :contentChanges [{:text fixed}]})
            (let [after (-> (await (diagnostics-for lifecycle-uri)) :params :diagnostics)]
              (is (not-any? #(and (= "pg.tx/must-close" (:code %))
                                  (str/includes? (:message %) "exceptional")
                                  (= 19 (-> % :range :start :line)))
                            after))
              (is (= (dec (count initial)) (count after)))))))

      (testing "an edited buffer that drops a rollback gets a new diagnostic"
        (let [broken (str/replace-first text "(catch Exception e (db/rollback! tx) (throw e))))))\n\n;; A.2"
                                        "(catch Exception e (throw e))))))\n\n;; A.2")]
          (is (not= broken text))
          (send "textDocument/didChange" {:textDocument {:uri lifecycle-uri :version 3}
                                          :contentChanges [{:text broken}]})
          (let [after (-> (await (diagnostics-for lifecycle-uri)) :params :diagnostics)]
            (is (= (inc (count initial)) (count after)))
            (is (seq (remove (codes-at initial) (codes-at after)))))))

      (let [sid (send "shutdown" nil true)]
        (is (contains? (await #(= sid (:id %))) :result))
        (send "exit" nil)))))

(deftest minimal-edit-round-trips
  (doseq [[a b] [["abc" "abc"] ["abc" "abXc"] ["(a\n b)\n" "(a\n (c b))\n"] ["" "x"] ["x\ny" ""]]]
    (is (= b (apply-edit a (lsp/minimal-edit a b))))))

(deftest stdio-subprocess-keeps-stdout-clean
  ;; the corpus prints a WARNING while loading; it must not reach the protocol stream
  (let [msgs (ByteArrayOutputStream.)
        frame (fn [m] (lsp/write-message msgs m))]
    (frame {:id 1 :method "initialize"
            :params {:rootUri (lsp/path->uri root)
                     :initializationOptions {:paths ["test-resources/corpus"]
                                             :specs ["test-resources/corpus/specs.edn"
                                                     "test-resources/corpus/paper-specs.edn"]}}})
    (frame {:method "initialized" :params {}})
    (frame {:id 2 :method "shutdown"})
    (frame {:method "exit"})
    (let [pb (doto (ProcessBuilder. ["bin/provenfix" "lsp"])
               (.redirectError java.lang.ProcessBuilder$Redirect/DISCARD))
          _ (.put (.environment pb) "PROVENFIX_ALIASES" ":dev")
          p (.start pb)]
      (with-open [o (.getOutputStream p)] (.write o (.toByteArray msgs)))
      (let [in (.getInputStream p)
            got (loop [acc []] (if-let [m (lsp/read-message in)] (recur (conj acc m)) acc))]
        (is (.waitFor p 120 TimeUnit/SECONDS))
        (is (zero? (.exitValue p)))
        (is (= [1 2] (keep :id got)))
        (is (some #(= "textDocument/publishDiagnostics" (:method %)) got))))))

(deftest initialize-with-defaults
  ;; no initializationOptions: specs from <root>/.provenfix/specs.edn, sources from <root>/src
  (let [dir (.toFile (java.nio.file.Files/createTempDirectory "provenfix-lsp" (make-array java.nio.file.attribute.FileAttribute 0)))
        state (atom nil)]
    (io/make-parents (io/file dir ".provenfix/specs.edn"))
    (spit (io/file dir ".provenfix/specs.edn") (slurp "test-resources/corpus/specs.edn"))
    (.mkdirs (io/file dir "src"))
    (is (:capabilities (:result (lsp/handle state identity {:id 1 :method "initialize"
                                                             :params {:rootUri (lsp/path->uri dir)}}))))
    (is (contains? (get-in @state [:specs :fns]) 'corpus.db/begin-transaction!))))
