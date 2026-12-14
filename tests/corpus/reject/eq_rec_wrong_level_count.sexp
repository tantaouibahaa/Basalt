; Eq eliminates into any Sort, so Eq.rec takes the motive universe and Eq's.
(import "../../../stdlib/prelude.sexp")

(expect-error WrongNumLevels
  (theorem symm' () (Pi (a Nat) (b Nat) (h (Eq.{1} Nat a b)) (Eq.{1} Nat b a))
    (fun (a Nat) (b Nat) (h (Eq.{1} Nat a b))
      (Eq.rec.{1} Nat a (fun (x Nat) (_ (Eq.{1} Nat a x)) (Eq.{1} Nat x a)) (Eq.refl.{1} Nat a) b h))))
