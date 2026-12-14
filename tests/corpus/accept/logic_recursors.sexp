; The recursors of True, False, And, Or, Exists and Iff, used directly.

(import "../../../stdlib/prelude.sexp")

; True.rec.{u} : (motive : True → Sort u) → motive True.intro → (t : True) → motive t
(theorem true_rec_prop () (Pi (p Prop) (-> p (-> True p)))
  (fun (p Prop) (hp p) (t True) (True.rec.{0} (fun (_ True) p) hp t)))

; False.rec.{u} : (motive : False → Sort u) → (t : False) → motive t
(theorem false_imp () (Pi (p Prop) (-> False p))
  (fun (p Prop) (h False) (False.rec.{0} (fun (_ False) p) h)))
; The motive may depend on the major premise.
(theorem false_dep () (Pi (P (-> False Prop)) (h False) (P h))
  (fun (P (-> False Prop)) (h False) (False.rec.{0} P h)))
(theorem not_false () (Not False) (fun (h False) h))
(theorem contra () (Pi (p Prop) (q Prop) (-> p (Not p) q))
  (fun (p Prop) (q Prop) (hp p) (hn (Not p)) (absurd.{0} p q hp hn)))

; And.rec.{u} : (a b : Prop) → (motive : And a b → Sort u)
;   → ((left : a) → (right : b) → motive (And.intro a b left right)) → (t : And a b) → motive t
(theorem and_swap () (Pi (a Prop) (b Prop) (-> (And a b) (And b a)))
  (fun (a Prop) (b Prop) (h (And a b))
    (And.rec.{0} a b (fun (_ (And a b)) (And b a))
      (fun (l a) (r b) (And.intro b a r l))
      h)))
; The same with projections: And is a structure.
(theorem and_swap' () (Pi (a Prop) (b Prop) (-> (And a b) (And b a)))
  (fun (a Prop) (b Prop) (h (And a b))
    (And.intro b a (proj And 1 h) (proj And 0 h))))
(theorem and_left_proj () (Pi (a Prop) (b Prop) (-> (And a b) a))
  (fun (a Prop) (b Prop) (h (And a b)) (And.left a b h)))

; Or.rec : (a b : Prop) → (motive : Or a b → Prop)
;   → ((h : a) → motive (Or.inl a b h)) → ((h : b) → motive (Or.inr a b h)) → (t : Or a b) → motive t
(theorem or_swap () (Pi (a Prop) (b Prop) (-> (Or a b) (Or b a)))
  (fun (a Prop) (b Prop) (h (Or a b))
    (Or.rec a b (fun (_ (Or a b)) (Or b a))
      (fun (ha a) (Or.inr b a ha))
      (fun (hb b) (Or.inl b a hb))
      h)))
(theorem or_self () (Pi (a Prop) (-> (Or a a) a))
  (fun (a Prop) (h (Or a a)) (Or.elim a a a h (fun (x a) x) (fun (x a) x))))
(theorem or_false () (Pi (a Prop) (-> (Or a False) a))
  (fun (a Prop) (h (Or a False))
    (Or.rec a False (fun (_ (Or a False)) a)
      (fun (x a) x)
      (fun (f False) (False.elim.{0} a f))
      h)))

; Exists.rec.{u} : (α : Sort u) → (p : α → Prop) → (motive : Exists α p → Prop)
;   → ((w : α) → (h : p w) → motive (Exists.intro α p w h)) → (t : Exists α p) → motive t
(theorem exists_three () (Exists.{1} Nat (fun (n Nat) (Eq.{1} Nat n 3)))
  (Exists.intro.{1} Nat (fun (n Nat) (Eq.{1} Nat n 3)) 3 (Eq.refl.{1} Nat 3)))
(theorem exists_succ ()
  (-> (Exists.{1} Nat (fun (n Nat) (Eq.{1} Nat n 3)))
      (Exists.{1} Nat (fun (n Nat) (Eq.{1} Nat (Nat.succ n) 4))))
  (fun (h (Exists.{1} Nat (fun (n Nat) (Eq.{1} Nat n 3))))
    (Exists.rec.{1} Nat (fun (n Nat) (Eq.{1} Nat n 3))
      (fun (_ (Exists.{1} Nat (fun (n Nat) (Eq.{1} Nat n 3))))
        (Exists.{1} Nat (fun (n Nat) (Eq.{1} Nat (Nat.succ n) 4))))
      (fun (w Nat) (hw (Eq.{1} Nat w 3))
        (Exists.intro.{1} Nat (fun (n Nat) (Eq.{1} Nat (Nat.succ n) 4)) w
          (congrArg.{1, 1} Nat Nat Nat.succ w 3 hw)))
      h)))
; Exists over a Prop domain (u = 0) and over a type of types (u = 2).
(theorem exists_prop () (Exists.{0} True (fun (_ True) True))
  (Exists.intro.{0} True (fun (_ True) True) True.intro True.intro))
(theorem exists_type () (Exists.{2} Type (fun (α Type) (Eq.{2} Type α Nat)))
  (Exists.intro.{2} Type (fun (α Type) (Eq.{2} Type α Nat)) Nat (Eq.refl.{2} Type Nat)))
(theorem exists_elim_use ()
  (Pi (p (-> Nat Prop)) (q Prop) (-> (Exists.{1} Nat p) (Pi (n Nat) (-> (p n) q)) q))
  (fun (p (-> Nat Prop)) (q Prop) (h (Exists.{1} Nat p)) (f (Pi (n Nat) (-> (p n) q)))
    (Exists.elim.{1} Nat p q h f)))

; Iff.rec.{u} : (a b : Prop) → (motive : Iff a b → Sort u)
;   → ((mp : a → b) → (mpr : b → a) → motive (Iff.intro a b mp mpr)) → (t : Iff a b) → motive t
(theorem iff_and_comm () (Pi (a Prop) (b Prop) (Iff (And a b) (And b a)))
  (fun (a Prop) (b Prop)
    (Iff.intro (And a b) (And b a) (and_swap a b) (and_swap b a))))
(theorem iff_symm () (Pi (a Prop) (b Prop) (-> (Iff a b) (Iff b a)))
  (fun (a Prop) (b Prop) (h (Iff a b))
    (Iff.rec.{0} a b (fun (_ (Iff a b)) (Iff b a))
      (fun (mp (-> a b)) (mpr (-> b a)) (Iff.intro b a mpr mp))
      h)))
(theorem iff_mp_use () (Pi (a Prop) (b Prop) (-> (Iff a b) a b))
  (fun (a Prop) (b Prop) (h (Iff a b)) (ha a) (Iff.mp a b h ha)))
