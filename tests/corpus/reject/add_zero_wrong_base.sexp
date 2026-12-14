; An induction whose base case proves 1 = 1 instead of add 0 0 = 0.
(import "../../../stdlib/prelude.sexp")

(expect-error AppTypeMismatch
  (theorem add_zero' () (Pi (n Nat) (Eq.{1} Nat (Nat.add n Nat.zero) n))
    (fun (n Nat)
      (Nat.rec.{0}
        (fun (k Nat) (Eq.{1} Nat (Nat.add k Nat.zero) k))
        (Eq.refl.{1} Nat (Nat.succ Nat.zero))
        (fun (k Nat) (ih (Eq.{1} Nat (Nat.add k Nat.zero) k))
          (congrArg.{1, 1} Nat Nat Nat.succ (Nat.add k Nat.zero) k ih))
        n))))
