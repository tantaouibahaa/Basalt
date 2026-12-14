; Exists.rec has exactly Exists's universe parameter; adding a motive
; universe (as for a large-eliminating type) is rejected.
(import "../../../stdlib/prelude.sexp")

(expect-error WrongNumLevels
  (def witness () (-> (Exists.{1} Nat (fun (n Nat) (Eq.{1} Nat n n))) Nat)
    (fun (h (Exists.{1} Nat (fun (n Nat) (Eq.{1} Nat n n))))
      (Exists.rec.{1, 1} Nat (fun (n Nat) (Eq.{1} Nat n n))
        (fun (_ (Exists.{1} Nat (fun (n Nat) (Eq.{1} Nat n n)))) Nat)
        (fun (w Nat) (_ (Eq.{1} Nat w w)) w)
        h))))
