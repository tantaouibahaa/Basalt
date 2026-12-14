; Doubly negative: ((Bad → False) → False) → Bad is positive but not
; strictly positive, and is rejected.
(import "../../../stdlib/prelude.sexp")

(expect-error NonPositive
  (inductive () 0
    (Bad Type
      (Bad.mk (-> (-> (-> Bad False) False) Bad)))))
