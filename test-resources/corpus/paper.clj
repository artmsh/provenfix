(ns corpus.paper
  "AC2: FSE'24 worked examples translated to Clojure."
  (:require [corpus.mem :as mem]))

;; Fig. 2 — four allocation wrappers and their inferred futures.
;; wrap_malloc_I's out-parameter becomes a returned map.
(defn ^{:provenfix/expect #{}} wrap-malloc-I [] {:ptr (mem/alloc 4)})
(defn ^{:provenfix/expect #{}} wrap-malloc-II [] (let [p (mem/alloc 4)] p))
(defn ^{:provenfix/expect #{}} wrap-malloc-III []
  (let [p (mem/alloc 4)]
    (when (nil? p) (throw (ex-info "out of memory" {})))
    p))
(defn ^{:provenfix/expect #{[:mem/leak :leak :normal]}} wrap-malloc-IV []
  (let [p (mem/alloc 4)] nil))

;; Fig. 3 — double free through aliasing between q and (:f p).
(defn ^{:provenfix/expect #{}} foo [p]
  (if (:flag p) (mem/alloc 1) (:f p)))

(defn ^{:provenfix/expect #{[:mem/use-after-free :violation :normal]}}
  fig3-main [p0]
  (let [f (mem/alloc 1)
        p (assoc p0 :f f)
        q (foo p)]
    (mem/free q)
    (mem/free (:f p))))

;; Fig. 4 — the socket obligation moves to the caller through (:sock ls);
;; only the bind-failure path leaks.
(defn ^{:provenfix/expect #{}} port-listen [ls]
  (mem/listen (:sock ls))
  ls)

(defn ^{:provenfix/expect #{[:net/leak :leak :normal]}}
  reuse-port [ls]
  (let [sock (mem/socket)]
    (if (neg? sock)
      :err
      (if (neg? (mem/bind sock))
        :err
        (port-listen (assoc ls :sock sock))))))

;; Fig. 5 — unchecked null result.
(defn ^{:provenfix/expect #{[:net/unchecked-null :violation :normal]}}
  host-lookup [addr]
  (let [hp (mem/gethostbyaddr addr)]
    (mem/load hp)))

(defn ^{:provenfix/expect #{}} host-lookup-checked [addr]
  (let [hp (mem/gethostbyaddr addr)]
    (when hp (mem/load hp))))
