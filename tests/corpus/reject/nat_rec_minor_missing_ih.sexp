; The successor minor premise takes the predecessor AND the induction
; hypothesis; a one-argument function is ill-typed.
(import "../../../stdlib/prelude.sexp")

(expect-error AppTypeMismatch
  (def f () (-> Nat Nat)
    (fun (m Nat)
      (Nat.rec.{1} (fun (_ Nat) Nat) Nat.zero (fun (k Nat) (Nat.succ k)) m))))
