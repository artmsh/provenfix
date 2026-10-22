(ns corpus.mem
  "Stubs for the paper's C primitives (FSE'24 Fig. 1, Appendix B).")

(defn alloc [size] (Object.))
(defn free [p] nil)
(defn load [p] nil)            ; pointer dereference
(defn socket [] 3)
(defn bind [sock] 0)
(defn close [fd] nil)
(defn listen [fd] 0)
(defn gethostbyaddr [addr] nil)
