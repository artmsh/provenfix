(ns corpus.realworld
  "Shapes found in the AC8 evaluation (anonymised): handles opened inline as
  call arguments, opened behind multi-arity wrappers, wrapped in decorator
  streams, and consumed by slurp."
  (:require [clojure.java.io :as io])
  (:import (java.io BufferedInputStream)))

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
