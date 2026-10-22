(ns corpus.lifecycle
  "Use case A scenarios (DESIGN §2.A). :provenfix/expect lists the exact
  findings as [rule kind path-kind]."
  (:require [corpus.db :as db]))

;; A.1 transaction leaked on a normal path
(defn ^{:provenfix/expect #{[:pg.tx/must-close :leak :normal]}}
  leak-normal [ds x]
  (let [tx (db/begin-transaction! ds)]
    (if (:skip x)
      :skipped
      (try (db/execute! tx x)
           (db/commit! tx)
           :ok
           (catch Exception e (db/rollback! tx) (throw e))))))

;; A.2 transaction leaked when execute! throws between begin and commit
(defn ^{:provenfix/expect #{[:pg.tx/must-close :leak :throw]}}
  leak-on-throw [ds x]
  (let [tx (db/begin-transaction! ds)]
    (db/execute! tx x)
    (db/commit! tx)))

;; A.3 double end: the catch also covers the second execute!, which runs after commit
(defn ^{:provenfix/expect #{[:pg.tx/use-after-close :violation :normal]}}
  double-end [ds x]
  (let [tx (db/begin-transaction! ds)]
    (try (db/execute! tx x)
         (db/commit! tx)
         (db/execute! tx x)
         (catch Exception e (db/rollback! tx) (throw e)))))

;; A.4 use after end
(defn ^{:provenfix/expect #{[:pg.tx/use-after-close :violation :normal]}}
  use-after-commit [ds x]
  (let [tx (db/begin-transaction! ds)]
    (try (db/execute! tx x)
         (db/commit! tx)
         (catch Exception e (db/rollback! tx) (throw e)))
    (db/execute! tx x)))

;; A.5 correct variants
(defn ^{:provenfix/expect #{}}
  correct-try-catch [ds x]
  (let [tx (db/begin-transaction! ds)]
    (try (db/execute! tx x)
         (db/commit! tx)
         (catch Exception e (db/rollback! tx) (throw e)))))

(defn ^{:provenfix/expect #{}}
  insert-row! [tx row]
  (db/execute! tx row))

(defn ^{:provenfix/expect #{}}
  correct-with-helper [ds rows]
  (let [tx (db/begin-transaction! ds)]
    (try (insert-row! tx (first rows))
         (db/commit! tx)
         (catch Exception e (db/rollback! tx) (throw e)))))

(defn ^{:provenfix/expect #{[:pg.tx/use-after-close :violation :normal]}}
  helper-after-commit [ds rows]
  (let [tx (db/begin-transaction! ds)]
    (try (db/commit! tx)
         (catch Exception e (db/rollback! tx) (throw e)))
    (insert-row! tx (first rows))))

(defn ^{:provenfix/expect #{[:pg.tx/not-open :pre :normal]}}
  helper-without-begin []
  (let [tx (db/make-handle)]
    (insert-row! tx 1)))

;; A.6 lifecycle behind macros
(defn ^{:provenfix/expect #{}}
  with-open-ok [path]
  (with-open [in (java.io.FileInputStream. ^String path)]
    (.read in)))

(defn ^{:provenfix/expect #{[:java.closeable/must-close :leak :normal]
                            [:java.closeable/must-close :leak :throw]}}
  stream-leak [path]
  (let [in (java.io.FileInputStream. ^String path)]
    (.read in)))

(defn ^{:provenfix/expect #{}}
  bracket-ok [ds x]
  (db/with-transaction [tx ds]
    (db/execute! tx x)))

;; A.8 unchecked failure result
(defn ^{:provenfix/expect #{[:pool.conn/unchecked-failure :violation :normal]}}
  unchecked-conn [pool]
  (let [c (db/acquire-conn pool)]
    (try (db/query c "select 1")
         (finally (db/release-conn c)))))

(defn ^{:provenfix/expect #{}}
  checked-conn [pool]
  (when-let [c (db/acquire-conn pool)]
    (try (db/query c "select 1")
         (finally (db/release-conn c)))))

;; Escape: the handle is handed to a long-lived owner (Fig. 13 consume)
(defn ^{:provenfix/expect #{}}
  registered [registry ds]
  (let [tx (db/begin-transaction! ds)]
    (swap! registry assoc :tx tx)
    :registered))

;; Aliasing (DESIGN §5): undecided identity between parameters becomes a
;; precondition instead of a finding.
(defn ^{:provenfix/expect #{}}
  commit-then-use [a b]
  (db/commit! a)
  (db/execute! b 1))

(defn ^{:provenfix/expect #{[:pg.tx/use-after-close :pre :normal]
                            [:pg.tx/must-close :leak :throw]}}
  same-tx-twice [ds]
  (let [tx (db/begin-transaction! ds)]
    (commit-then-use tx tx)))

(defn ^{:provenfix/expect #{[:pg.tx/must-close :leak :throw]}}
  two-txs [ds]
  (let [t1 (db/begin-transaction! ds)
        t2 (db/begin-transaction! ds)]
    (commit-then-use t1 t2)
    (db/commit! t2)))
