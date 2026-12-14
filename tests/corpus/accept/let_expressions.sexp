; let-expressions: typing (with the let value visible in the body's
; type), reduction (zeta), shadowing.

(import "../../../stdlib/prelude.sexp")

(def let_simple () Nat (let (x Nat 2) (Nat.add x x)))
(theorem let_simple_eq () (Eq.{1} Nat let_simple 4) (Eq.refl.{1} Nat 4))

; Sequential bindings; later ones see earlier ones.
(def let_seq () Nat (let (x Nat 1) (y Nat (Nat.succ x)) (z Nat (Nat.add x y)) z))
(theorem let_seq_eq () (Eq.{1} Nat let_seq 3) (Eq.refl.{1} Nat 3))

; The body is typed knowing the value: T is Nat, so 3 : T.
(def let_type () Nat (let (T Type Nat) (x T 3) x))

; let in a type.
(def let_in_type () (let (T Type Nat) (-> T T)) (fun (n Nat) (Nat.succ n)))
(theorem let_in_type_eq () (Eq.{1} Nat (let_in_type 1) 2) (Eq.refl.{1} Nat 2))

; Shadowing: the let value refers to the outer x, the body to the inner one.
(def shadow () (-> Nat Nat) (fun (x Nat) (let (x Nat (Nat.succ x)) (Nat.add x x))))
(theorem shadow_eq () (Eq.{1} Nat (shadow 1) 4) (Eq.refl.{1} Nat 4))
(def shadow_binder () (-> Nat Nat Nat) (fun (x Nat) (x Nat) x))
(theorem shadow_binder_eq () (Eq.{1} Nat (shadow_binder 1 2) 2) (Eq.refl.{1} Nat 2))

; let-bound proofs and functions.
(theorem let_proof () (Pi (n Nat) (Eq.{1} Nat (Nat.add n 0) n))
  (fun (n Nat)
    (let (h (Eq.{1} Nat (Nat.add n Nat.zero) n) (Nat.add_zero n))
      h)))
(def let_fun () Nat
  (let (f (-> Nat Nat) (fun (k Nat) (Nat.add k k)))
    (f (f 1))))
(theorem let_fun_eq () (Eq.{1} Nat let_fun 4) (Eq.refl.{1} Nat 4))

; A let whose body does not use the binding.
(def let_unused () Nat (let (_ Nat 5) 6))
(theorem let_unused_eq () (Eq.{1} Nat let_unused 6) (Eq.refl.{1} Nat 6))
