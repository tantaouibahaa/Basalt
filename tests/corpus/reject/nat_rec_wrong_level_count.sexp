; Nat.rec has exactly one universe parameter (the motive's).
(import "../../../stdlib/prelude.sexp")

(expect-error WrongNumLevels
  (def f () (-> Nat Nat)
    (fun (m Nat)
      (Nat.rec (fun (_ Nat) Nat) Nat.zero (fun (_ Nat) (ih Nat) ih) m))))
