; Nat literals: typed as Nat once Nat is declared with its standard shape,
; and definitionally equal to their unary constructor form.

(import "../../../stdlib/prelude.sexp")

(def three () Nat 3)
(theorem three_unary () (Eq.{1} Nat 3 (Nat.succ (Nat.succ (Nat.succ Nat.zero))))
  (Eq.refl.{1} Nat 3))
(theorem unary_three () (Eq.{1} Nat (Nat.succ (Nat.succ (Nat.succ Nat.zero))) three)
  (Eq.refl.{1} Nat (Nat.succ (Nat.succ (Nat.succ Nat.zero)))))
(theorem zero_lit () (Eq.{1} Nat 0 Nat.zero) (Eq.refl.{1} Nat Nat.zero))

(theorem two_add_two () (Eq.{1} Nat (Nat.add 2 2) 4) (Eq.refl.{1} Nat 4))
(theorem two_mul_three () (Eq.{1} Nat (Nat.mul 2 3) 6) (Eq.refl.{1} Nat 6))
(theorem pred_five () (Eq.{1} Nat (Nat.pred 5) 4) (Eq.refl.{1} Nat 4))
(theorem isEven_ten () (Eq.{1} Bool (Nat.isEven 10) Bool.true) (Eq.refl.{1} Bool Bool.true))
(theorem add_lits_unary () (Eq.{1} Nat (Nat.add 1 (Nat.succ 1)) (Nat.succ 2)) (Eq.refl.{1} Nat 3))

; Big literals: only the outer constructor is ever exposed.
(theorem big_succ ()
  (Eq.{1} Nat (Nat.succ 99999999999999999999999999) 100000000000000000000000000)
  (Eq.refl.{1} Nat 100000000000000000000000000))
(theorem big_zero_add ()
  (Eq.{1} Nat (Nat.add 0 123456789012345678901234567890) 123456789012345678901234567890)
  (Eq.refl.{1} Nat 123456789012345678901234567890))
(theorem big_pred ()
  (Eq.{1} Nat (Nat.pred 18446744073709551616) 18446744073709551615)
  (Eq.refl.{1} Nat 18446744073709551615))

; Literals as indices and as recursor majors.
(theorem nat_rec_lit ()
  (Eq.{1} Nat (Nat.rec.{1} (fun (_ Nat) Nat) 10 (fun (_ Nat) (ih Nat) (Nat.succ ih)) 3) 13)
  (Eq.refl.{1} Nat 13))
