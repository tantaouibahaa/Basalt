; Using the prelude's equality lemmas: symm, trans, congrArg, congrFun, subst.

(import "../../../stdlib/prelude.sexp")

(theorem two_eq () (Eq.{1} Nat 2 (Nat.add 1 1))
  (Eq.symm.{1} Nat (Nat.add 1 1) 2 (Eq.refl.{1} Nat 2)))

(theorem trans_symm ()
  (Pi (a Nat) (b Nat) (c Nat) (h1 (Eq.{1} Nat a b)) (h2 (Eq.{1} Nat c b)) (Eq.{1} Nat a c))
  (fun (a Nat) (b Nat) (c Nat) (h1 (Eq.{1} Nat a b)) (h2 (Eq.{1} Nat c b))
    (Eq.trans.{1} Nat a b c h1 (Eq.symm.{1} Nat c b h2))))

; congrArg with a partially applied function; add 1 b ≡ succ b by computation.
(theorem one_add_congr ()
  (Pi (a Nat) (b Nat) (h (Eq.{1} Nat a b)) (Eq.{1} Nat (Nat.add 1 a) (Nat.succ b)))
  (fun (a Nat) (b Nat) (h (Eq.{1} Nat a b))
    (congrArg.{1, 1} Nat Nat (Nat.add 1) a b h)))

; congrArg into a Prop-valued codomain: Eq.{1} at type Prop is Eq.{1} (Sort 0 : Sort 1).
(theorem congr_prop ()
  (Pi (P (-> Nat Prop)) (a Nat) (b Nat) (h (Eq.{1} Nat a b)) (Eq.{1} Prop (P a) (P b)))
  (fun (P (-> Nat Prop)) (a Nat) (b Nat) (h (Eq.{1} Nat a b))
    (congrArg.{1, 1} Nat Prop P a b h)))

(theorem congr_fun_add ()
  (Pi (h (Eq.{1} (-> Nat Nat) (Nat.add 0) (fun (x Nat) x))) (Eq.{1} Nat (Nat.add 0 5) 5))
  (fun (h (Eq.{1} (-> Nat Nat) (Nat.add 0) (fun (x Nat) x)))
    (congrFun.{1, 1} Nat Nat (Nat.add 0) (fun (x Nat) x) h 5)))

(theorem subst_add_zero ()
  (Pi (P (-> Nat Prop)) (n Nat) (-> (P (Nat.add n 0)) (P n)))
  (fun (P (-> Nat Prop)) (n Nat) (h (P (Nat.add n 0)))
    (Eq.subst.{1} Nat P (Nat.add n 0) n (Nat.add_zero n) h)))

; Proof irrelevance: symm (symm h) ≡ h.
(theorem symm_symm ()
  (Pi (a Nat) (b Nat) (h (Eq.{1} Nat a b))
    (Eq.{0} (Eq.{1} Nat a b) (Eq.symm.{1} Nat b a (Eq.symm.{1} Nat a b h)) h))
  (fun (a Nat) (b Nat) (h (Eq.{1} Nat a b))
    (Eq.refl.{0} (Eq.{1} Nat a b) h)))

; Universe-polymorphic use at a higher level: equality of types.
(theorem type_eq_symm ()
  (Pi (α Type) (β Type) (h (Eq.{2} Type α β)) (Eq.{2} Type β α))
  (fun (α Type) (β Type) (h (Eq.{2} Type α β))
    (Eq.symm.{2} Type α β h)))

(theorem add_comm_inst () (Eq.{1} Nat (Nat.add 2 3) (Nat.add 3 2))
  (Nat.add_comm 2 3))

(theorem add_right_comm ()
  (Pi (a Nat) (b Nat) (c Nat) (Eq.{1} Nat (Nat.add (Nat.add a b) c) (Nat.add (Nat.add a c) b)))
  (fun (a Nat) (b Nat) (c Nat)
    ; (a+b)+c = a+(b+c) = a+(c+b) = (a+c)+b
    (Eq.trans.{1} Nat (Nat.add (Nat.add a b) c) (Nat.add a (Nat.add b c)) (Nat.add (Nat.add a c) b)
      (Nat.add_assoc a b c)
      (Eq.trans.{1} Nat (Nat.add a (Nat.add b c)) (Nat.add a (Nat.add c b)) (Nat.add (Nat.add a c) b)
        (congrArg.{1, 1} Nat Nat (Nat.add a) (Nat.add b c) (Nat.add c b) (Nat.add_comm b c))
        (Eq.symm.{1} Nat (Nat.add (Nat.add a c) b) (Nat.add a (Nat.add c b)) (Nat.add_assoc a c b))))))
