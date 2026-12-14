; add recurses on its first argument, so add n 0 = n is not definitional:
; it needs induction.
(import "../../../stdlib/prelude.sexp")

(expect-error DeclTypeMismatch
  (theorem add_zero' () (Pi (n Nat) (Eq.{1} Nat (Nat.add n Nat.zero) n))
    (fun (n Nat) (Eq.refl.{1} Nat n))))
