(ns corpus.wrappers
  "AC4: obligations propagate through three wrapper levels and surface at the
  caller that drops the handle."
  (:require [corpus.db :as db]))

(defn ^{:provenfix/expect #{}} open-tx [ds] (db/begin-transaction! ds))
(defn ^{:provenfix/expect #{}} open-tx2 [ds] (let [tx (open-tx ds)] tx))
(defn ^{:provenfix/expect #{}} open-tx3 [ds] {:tx (open-tx2 ds) :ds ds})

(defn ^{:provenfix/expect #{[:pg.tx/must-close :leak :normal]
                            [:pg.tx/must-close :leak :throw]}}
  leaky-user [ds]
  (let [m (open-tx3 ds)]
    (db/execute! (:tx m) "insert")
    :done))

(defn ^{:provenfix/expect #{}}
  good-user [ds]
  (let [{:keys [tx]} (open-tx3 ds)]
    (try (db/execute! tx "insert")
         (db/commit! tx)
         (catch Exception e (db/rollback! tx) (throw e)))))
