; Applying a function to an argument of the wrong type.
(import "../../../stdlib/prelude.sexp")

(expect-error AppTypeMismatch (def x () Nat (Nat.succ Bool.true)))
