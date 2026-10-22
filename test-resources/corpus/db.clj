(ns corpus.db
  "Stub data-access API. Bodies are irrelevant: the analysis only sees specs.")

(defn begin-transaction! [ds] (Object.))
(defn commit! [tx] nil)
(defn rollback! [tx] nil)
(defn execute! [tx sql] nil)
(defn make-handle [] (Object.))

(defn transact [ds f] (f (Object.)))
(defmacro with-transaction [[sym ds] & body]
  `(transact ~ds (fn [~sym] ~@body)))

(defn acquire-conn [pool] (Object.))
(defn release-conn [c] nil)
(defn query [c q] nil)
