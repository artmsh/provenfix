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
