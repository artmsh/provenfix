(ns corpus.realworld
  "Shapes found in the AC8 evaluation (anonymised): handles opened inline as
  call arguments, opened behind multi-arity wrappers, wrapped in decorator
  streams, and consumed by slurp."
  (:require [clojure.data.xml :as dxml]
            [clojure.java.io :as io]
            [clojure.zip :as zip]
            [next.jdbc :as jdbc])
  (:import (java.io BufferedInputStream ByteArrayInputStream InputStreamReader)
           (java.util.zip GZIPInputStream)))

(defn ^{:provenfix/expect #{[:java.closeable/must-close :leak :normal]
                            [:java.closeable/must-close :leak :throw]}}
  first-byte-inline
  "Opened as an argument and never bound: nothing can close it."
  [f]
  (.read (io/input-stream f)))

(defn ^{:provenfix/expect #{}}
  slurped [f]
  (slurp (io/reader f)))

(defn ^{:provenfix/expect #{}}
  open-stream
  ([f] (open-stream f 8192))
  ([f size] (BufferedInputStream. (io/input-stream f) size)))

(defn ^{:provenfix/expect #{[:java.closeable/must-close :leak :normal]
                            [:java.closeable/must-close :leak :throw]}}
  wrapper-leaked [f]
  (let [s (open-stream f)]
    (.read s)))

(defn ^{:provenfix/expect #{}}
  wrapper-closed [f]
  (with-open [s (open-stream f)]
    (.read s)))

;; ---- false-positive shapes from the open-source run

(defn ^{:provenfix/expect #{}}
  closed-twice
  "slurp closes, then with-open closes again: Closeable.close is idempotent."
  [f]
  (with-open [r (io/reader f)]
    (slurp r)))

(defn ^{:provenfix/expect #{}}
  stored-in-map
  "Handing over a map hands over its fields."
  [a f]
  (reset! a {:stream (io/input-stream f)}))

(defn ^{:provenfix/expect #{[:java.closeable/must-close :leak :throw]}}
  read-then-close-each
  "A loop's second unfolding sees a different element (no use-after-close);
  a throwing .read still skips the close."
  [fs]
  (doseq [r (mapv io/reader fs)]
    (.read r)
    (.close r)))

(defn ^{:provenfix/expect #{}}
  written-lazily
  "Handles created inside a lazy body live and die there."
  [fs]
  (doall
   (for [f fs]
     (with-open [w (java.io.BufferedWriter. (java.io.FileWriter. ^String f))]
       (.write w "x")))))

(defn ^{:provenfix/expect #{[:java.closeable/must-close :leak :normal]
                            [:java.closeable/must-close :leak :throw]}}
  first-line-threaded
  "Opened mid-thread: the repair splits the thread at the obligated step."
  [^bytes ba]
  (-> ba
      (java.io.ByteArrayInputStream.)
      (java.util.zip.GZIPInputStream.)
      (java.io.InputStreamReader. "UTF-8")
      ;; buffered for readLine
      (java.io.BufferedReader.)
      ;;(.ready)
      (.readLine)))

(defn ^{:provenfix/expect #{}}
  handed-to-closeable-wrapper
  "An unspecified Closeable wrapper takes ownership of what it wraps."
  [f]
  (java.io.PushbackReader. (io/reader f)))

(defn ^{:provenfix/expect #{[:java.closeable/must-close :leak :normal]}}
  handed-to-plain-wrapper
  "org.xml.sax.InputSource is not Closeable: the reader still needs a close.
  Binding it around the constructor would close it under the wrapper, so no
  repair is offered."
  [f]
  (org.xml.sax.InputSource. (io/reader f)))

(defn ^{:provenfix/expect #{[:java.closeable/must-close :leak :normal]}}
  gunzip-xml-lazy
  "Not repairable by binding the reader: the zipper reads it after the close."
  [^bytes ba]
  (-> ba
      (ByteArrayInputStream.)
      (GZIPInputStream.)
      (InputStreamReader. "UTF-8")
      (dxml/parse)
      (zip/xml-zip)))

(defn- slurp-bytes
  "Reads a stream to the end without closing it."
  [^java.io.InputStream in]
  (.readAllBytes in))

(defn- send-request
  "Reads the request body synchronously, like aws-api's invoke."
  [_client req]
  (some-> req :request :body slurp-bytes count))

(defn ^{:provenfix/expect #{[:java.closeable/must-close :leak :normal]}}
  scoped-from-stream
  "The stream is opened inside a let init and read by the call around it."
  [f]
  (let [n (count (slurp-bytes (io/input-stream f)))
        m (inc n)]
    m))

(defn ^{:provenfix/expect #{[:java.closeable/must-close :leak :normal]}}
  body-in-request-map
  "The stream sits in a request map consumed by the call around it."
  [client f]
  (send-request client {:op :put
                        :request (cond-> {:body (io/input-stream f)}
                                   client (assoc :client client))}))

(defn ^{:provenfix/expect #{[:java.closeable/must-close :leak :normal]
                            [:java.closeable/must-close :leak :throw]}}
  conn-under-statement
  "with-open closes the statement, not the connection opened inline for it.
  The connection must outlive the statement: it joins the binding vector."
  [ds q]
  (with-open [ps (jdbc/prepare (jdbc/get-connection ds) [q])]
    (.execute ps)))
