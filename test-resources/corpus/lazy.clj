(ns corpus.lazy
  "M6 laziness (scenario A.7): a lazy sequence's reads happen where it is
  realised, not where it is built. Returned unrealised from with-open, they
  happen after the close."
  (:require [clojure.data.xml :as dxml]
            [clojure.java.io :as io]
            [clojure.xml :as xml]
            [clojure.zip :as zip]))

(defn ^{:provenfix/expect #{[:java.closeable/use-after-close :violation :normal]}}
  lines-escape [f]
  (with-open [r (io/reader f)]
    (line-seq r)))

(defn ^{:provenfix/expect #{}}
  lines-realised [f]
  (with-open [r (io/reader f)]
    (doall (line-seq r))))

(defn ^{:provenfix/expect #{}}
  lines-into [f]
  (with-open [r (io/reader f)]
    (into [] (line-seq r))))

(defn ^{:provenfix/expect #{[:java.closeable/use-after-close :violation :normal]}}
  lines-mapped-escape [f]
  (with-open [r (io/reader f)]
    (map count (line-seq r))))

(defn ^{:provenfix/expect #{}}
  lines-vec-mapped [f]
  (with-open [r (io/reader f)]
    (mapv count (line-seq r))))

(defn ^{:provenfix/expect #{[:java.closeable/use-after-close :violation :normal]}}
  lines-for [f]
  (with-open [r (io/reader f)]
    (for [l (line-seq r)] (count l))))

(defn ^{:provenfix/expect #{}}
  lines-of
  "The reader is the caller's: the reads travel in the summary."
  [r]
  (map count (line-seq r)))

(defn ^{:provenfix/expect #{[:java.closeable/use-after-close :violation :normal]}}
  lines-of-escape [f]
  (with-open [r (io/reader f)]
    (lines-of r)))

(defn ^{:provenfix/expect #{}}
  lines-of-counted [f]
  (with-open [r (io/reader f)]
    (count (lines-of r))))

(defn ^{:provenfix/expect #{[:java.closeable/use-after-close :violation :normal]}}
  lines-counted-late
  "Realised by a non-lazy call after the close."
  [f]
  (let [ls (with-open [r (io/reader f)] (line-seq r))]
    (count ls)))

(defn ^{:provenfix/expect #{[:java.closeable/use-after-close :violation :normal]}}
  xml-tree-escape
  "clojure.data.xml/parse is lazy and a zipper does not force it."
  [f]
  (with-open [r (io/reader f)]
    (zip/xml-zip (dxml/parse r))))

(defn ^{:provenfix/expect #{}}
  xml-tree-eager
  "clojure.xml/parse reads the whole document."
  [f]
  (with-open [r (io/reader f)]
    (zip/xml-zip (xml/parse (org.xml.sax.InputSource. r)))))
