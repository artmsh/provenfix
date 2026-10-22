(ns corpus.dispatch
  "M6 dynamic dispatch: protocol methods (extend-protocol, defrecord inline)
  and keyword-dispatched multimethods resolve to the union of their visible
  implementations, pruned by the argument's known class or dispatch key."
  (:require [corpus.db :as db]))

(defprotocol Finisher
  (finish! [x]))

(defrecord TxBox [tx]
  Finisher
  (finish! [_] (db/rollback! tx)))

(defrecord KeepBox [tx]
  Finisher
  (finish! [_] nil))

(extend-protocol Finisher
  java.util.Map
  (finish! [m] (db/rollback! (:tx m))))

(defn ^{:provenfix/expect #{}}
  via-record [ds]
  (let [tx (db/begin-transaction! ds)]
    (finish! (->TxBox tx))))

(defn ^{:provenfix/expect #{[:pg.tx/must-close :leak :normal]}}
  via-record-that-keeps [ds]
  (let [tx (db/begin-transaction! ds)]
    (finish! (->KeepBox tx))))

(defn ^{:provenfix/expect #{}}
  via-extended-map [ds]
  (let [tx (db/begin-transaction! ds)]
    (finish! {:tx tx})))

(defmulti end! :mode)

(defmethod end! :abort [{:keys [tx]}]
  (db/rollback! tx))

(defmethod end! :keep [{:keys [tx]}]
  tx)

(defn ^{:provenfix/expect #{}}
  via-multi-abort [ds]
  (let [tx (db/begin-transaction! ds)]
    (end! {:mode :abort :tx tx})
    nil))

(defn ^{:provenfix/expect #{[:pg.tx/must-close :leak :normal]}}
  via-multi-keep [ds]
  (let [tx (db/begin-transaction! ds)]
    (end! {:mode :keep :tx tx})
    nil))

(defn ^{:provenfix/expect #{[:pg.tx/must-close :leak :normal]}}
  via-multi-unknown-mode [ds mode]
  ;; mode is unknown: the :keep method is possible
  (let [tx (db/begin-transaction! ds)]
    (end! {:mode mode :tx tx})
    nil))
