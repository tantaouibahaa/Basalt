; Applying a non-function.
(import "../../../stdlib/prelude.sexp")

(expect-error FunctionExpected (def x () Nat (Nat.zero Nat.zero)))
