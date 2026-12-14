; Mutual inductive predicates Even / Odd, and their (shared-motive)
; recursors. Both are Props with more than one constructor in the block,
; so they eliminate into Prop only: Even.rec and Odd.rec take no universe.

(import "../../../stdlib/prelude.sexp")

(inductive () 0
  (Even (-> Nat Prop)
    (Even.zero (Even Nat.zero))
    (Even.succ (Pi (n Nat) (h (Odd n)) (Even (Nat.succ n)))))
  (Odd (-> Nat Prop)
    (Odd.succ (Pi (n Nat) (h (Even n)) (Odd (Nat.succ n))))))

; Even.rec : (motive_1 : (a : Nat) → Even a → Prop) → (motive_2 : (a : Nat) → Odd a → Prop)
;   → (zero : motive_1 Nat.zero Even.zero)
;   → (succ : (n : Nat) → (h : Odd n) → motive_2 n h → motive_1 (Nat.succ n) (Even.succ n h))
;   → (succ' : (n : Nat) → (h : Even n) → motive_1 n h → motive_2 (Nat.succ n) (Odd.succ n h))
;   → (a : Nat) → (t : Even a) → motive_1 a t
; Odd.rec : same, but (a : Nat) → (t : Odd a) → motive_2 a t

(theorem even_two () (Even 2)
  (Even.succ 1 (Odd.succ 0 Even.zero)))

(theorem odd_three () (Odd 3)
  (Odd.succ 2 even_two))

(theorem even_four () (Even (Nat.add 2 2))
  (Even.succ 3 odd_three))

; Soundness of Even/Odd with respect to Nat.isEven, by mutual induction.
(theorem even_isEven () (Pi (a Nat) (h (Even a)) (Eq.{1} Bool (Nat.isEven a) Bool.true))
  (fun (a Nat) (h (Even a))
    (Even.rec
      (fun (a Nat) (_ (Even a)) (Eq.{1} Bool (Nat.isEven a) Bool.true))
      (fun (a Nat) (_ (Odd a)) (Eq.{1} Bool (Nat.isEven a) Bool.false))
      (Eq.refl.{1} Bool Bool.true)
      ; isEven (succ n) ≡ not (isEven n), and not false ≡ true
      (fun (n Nat) (_ (Odd n)) (ih (Eq.{1} Bool (Nat.isEven n) Bool.false))
        (congrArg.{1, 1} Bool Bool Bool.not (Nat.isEven n) Bool.false ih))
      (fun (n Nat) (_ (Even n)) (ih (Eq.{1} Bool (Nat.isEven n) Bool.true))
        (congrArg.{1, 1} Bool Bool Bool.not (Nat.isEven n) Bool.true ih))
      a h)))

(theorem odd_isEven () (Pi (a Nat) (h (Odd a)) (Eq.{1} Bool (Nat.isEven a) Bool.false))
  (fun (a Nat) (h (Odd a))
    (Odd.rec
      (fun (a Nat) (_ (Even a)) (Eq.{1} Bool (Nat.isEven a) Bool.true))
      (fun (a Nat) (_ (Odd a)) (Eq.{1} Bool (Nat.isEven a) Bool.false))
      (Eq.refl.{1} Bool Bool.true)
      (fun (n Nat) (_ (Odd n)) (ih (Eq.{1} Bool (Nat.isEven n) Bool.false))
        (congrArg.{1, 1} Bool Bool Bool.not (Nat.isEven n) Bool.false ih))
      (fun (n Nat) (_ (Even n)) (ih (Eq.{1} Bool (Nat.isEven n) Bool.true))
        (congrArg.{1, 1} Bool Bool Bool.not (Nat.isEven n) Bool.true ih))
      a h)))

; Every Even number is succ of an Odd number or zero.
(theorem even_cases ()
  (Pi (a Nat) (h (Even a))
    (Or (Eq.{1} Nat a 0) (Exists.{1} Nat (fun (m Nat) (And (Odd m) (Eq.{1} Nat a (Nat.succ m)))))))
  (fun (a Nat) (h (Even a))
    (Even.rec
      (fun (a Nat) (_ (Even a))
        (Or (Eq.{1} Nat a 0) (Exists.{1} Nat (fun (m Nat) (And (Odd m) (Eq.{1} Nat a (Nat.succ m)))))))
      (fun (a Nat) (_ (Odd a)) True)
      (Or.inl (Eq.{1} Nat Nat.zero 0) (Exists.{1} Nat (fun (m Nat) (And (Odd m) (Eq.{1} Nat Nat.zero (Nat.succ m)))))
        (Eq.refl.{1} Nat 0))
      (fun (n Nat) (hn (Odd n)) (_ True)
        (Or.inr (Eq.{1} Nat (Nat.succ n) 0)
          (Exists.{1} Nat (fun (m Nat) (And (Odd m) (Eq.{1} Nat (Nat.succ n) (Nat.succ m)))))
          (Exists.intro.{1} Nat (fun (m Nat) (And (Odd m) (Eq.{1} Nat (Nat.succ n) (Nat.succ m))))
            n
            (And.intro (Odd n) (Eq.{1} Nat (Nat.succ n) (Nat.succ n)) hn (Eq.refl.{1} Nat (Nat.succ n))))))
      (fun (n Nat) (_ (Even n)) (_ (Or (Eq.{1} Nat n 0) (Exists.{1} Nat (fun (m Nat) (And (Odd m) (Eq.{1} Nat n (Nat.succ m)))))))
        True.intro)
      a h)))
