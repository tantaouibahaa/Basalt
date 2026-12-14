; A negative occurrence even when the codomain is harmless: (Bad → Nat) → Bad.
(import "../../../stdlib/prelude.sexp")

(expect-error NonPositive
  (inductive () 0
    (Bad Type
      (Bad.mk (-> (-> Bad Nat) Bad)))))
