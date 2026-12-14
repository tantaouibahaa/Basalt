; An induction step that proves the statement for succ (succ k) instead of
; succ k.
(import "../../../stdlib/prelude.sexp")

(expect-error AppTypeMismatch
  (theorem add_zero' () (Pi (n Nat) (Eq.{1} Nat (Nat.add n Nat.zero) n))
    (fun (n Nat)
      (Nat.rec.{0}
        (fun (k Nat) (Eq.{1} Nat (Nat.add k Nat.zero) k))
        (Eq.refl.{1} Nat Nat.zero)
        (fun (k Nat) (ih (Eq.{1} Nat (Nat.add k Nat.zero) k))
          (congrArg.{1, 1} Nat Nat (fun (x Nat) (Nat.succ (Nat.succ x))) (Nat.add k Nat.zero) k ih))
        n))))
