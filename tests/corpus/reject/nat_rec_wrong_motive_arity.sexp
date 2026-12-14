; Nat.rec's motive takes one Nat; a two-argument motive is ill-typed.
(import "../../../stdlib/prelude.sexp")

(expect-error AppTypeMismatch
  (def f () (-> Nat Nat)
    (fun (m Nat)
      (Nat.rec.{1} (fun (_ Nat) (_ Nat) Nat) Nat.zero (fun (_ Nat) (ih Nat) ih) m))))
