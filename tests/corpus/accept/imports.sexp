; Each file is imported at most once: the second import is a no-op, so the
; prelude's declarations are not declared twice.

(import "../../../stdlib/prelude.sexp")
(import "../../../stdlib/prelude.sexp")
(import "../../../stdlib/../stdlib/prelude.sexp")

(theorem still_works () (Eq.{1} Nat (Nat.add 1 1) 2) (Eq.refl.{1} Nat 2))
