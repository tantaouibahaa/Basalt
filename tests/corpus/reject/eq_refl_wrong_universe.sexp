; Eq.{u} takes α : Sort u; Nat lives in Sort 1, not Sort 0.
(import "../../../stdlib/prelude.sexp")

(expect-error AppTypeMismatch
  (theorem t () (Eq.{1} Nat 3 3) (Eq.refl.{0} Nat 3)))
