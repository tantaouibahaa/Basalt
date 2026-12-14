; Bad : (Bad → False) → Bad would let us prove False.
(import "../../../stdlib/prelude.sexp")

(expect-error NonPositive
  (inductive () 0
    (Bad Type
      (Bad.mk (-> (-> Bad False) Bad)))))
