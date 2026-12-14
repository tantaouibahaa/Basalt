; The successor minor premise must return the motive's type (Nat), not Bool.
(import "../../../stdlib/prelude.sexp")

(expect-error AppTypeMismatch
  (def f () (-> Nat Nat)
    (fun (m Nat)
      (Nat.rec.{1} (fun (_ Nat) Nat) Nat.zero (fun (_ Nat) (_ Nat) Bool.true) m))))
