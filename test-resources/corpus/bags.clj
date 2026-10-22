(ns corpus.bags
  "M6 bag predicates: a collection is summarised by one representative
  element and whether it is empty. A handle opened per element by one
  traversal is discharged by a close per element in another; an iteration
  that runs zero times does so only over an empty collection."
  (:require [clojure.java.io :as io]))

(defn ^{:provenfix/expect #{}}
  readers-closed-by-run! [fs]
  (let [rs (mapv io/reader fs)]
    (run! #(.close %) rs)))

(defn ^{:provenfix/expect #{}}
  readers-closed-by-doseq [fs]
  (let [rs (mapv io/reader fs)]
    (doseq [r rs] (.close r))))

(defn ^{:provenfix/expect #{[:java.closeable/must-close :leak :normal]}}
  readers-counted [fs]
  (let [rs (mapv io/reader fs)]
    (count rs)))

(defn ^{:provenfix/expect #{}}
  readers-returned
  "The caller receives the obligation to close every element."
  [fs]
  (mapv io/reader fs))

(defn ^{:provenfix/expect #{}}
  readers-from-caller [fs]
  (run! #(.close %) (readers-returned fs)))

(defn ^{:provenfix/expect #{}}
  first-reader-closed
  "Known false negative: closing the representative element closes every
  element (DESIGN §5, bag predicates)."
  [fs]
  (let [rs (mapv io/reader fs)]
    (.close (first rs))))

(defn ^{:provenfix/expect #{}}
  readers-by-name
  "Values stored under computed keys belong to the map the reduce returns."
  [fs]
  (reduce (fn [m f] (assoc m f (io/reader f))) {} fs))

(defn ^{:provenfix/expect #{[:java.closeable/must-close :leak :normal]}}
  readers-by-name-counted [fs]
  (count (readers-by-name fs)))

(defn ^{:provenfix/expect #{}}
  reader-under-computed-key [k f]
  {k (io/reader f)})

(defn ^{:provenfix/expect #{}}
  singleton-closed [f]
  (run! #(.close %) [(io/reader f)]))

(defn ^{:provenfix/expect #{}}
  merged-response [k f headers]
  (merge headers (reader-under-computed-key k f)))

(defn ^{:provenfix/expect #{}}
  conj-then-close-all [rs f]
  (run! #(.close %) (conj rs (io/reader f))))

(defn ^{:provenfix/expect #{[:java.closeable/must-close :leak :normal]}}
  merged-and-dropped [k f headers]
  (count (merge headers (reader-under-computed-key k f))))

(defn ^{:provenfix/expect #{}}
  merged-ctx-closed-by-with-open [opts f]
  (with-open [s (io/input-stream f)]
    (count (merge opts {:stream s}))))

(defn ^{:provenfix/expect #{}}
  conj-then-close-original [rs f]
  (let [r (io/reader f)]
    (count (conj rs r))
    (.close r)))
