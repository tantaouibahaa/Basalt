; A universe-polymorphic structure, its recursor and projections.

(import "../../../stdlib/prelude.sexp")

(inductive (u v) 2
  (Prod (Pi (α (Type u)) (β (Type v)) (Type (max u v)))
    (Prod.mk (Pi (α (Type u)) (β (Type v)) (fst α) (snd β) (Prod.{u, v} α β)))))
; Prod.rec.{w, u, v} : (α : Type u) → (β : Type v) → (motive : Prod α β → Sort w)
;   → ((fst : α) → (snd : β) → motive (Prod.mk α β fst snd)) → (t : Prod α β) → motive t

(def Prod.fst (u v) (Pi (α (Type u)) (β (Type v)) (-> (Prod.{u, v} α β) α))
  (fun (α (Type u)) (β (Type v)) (p (Prod.{u, v} α β)) (proj Prod 0 p)))

(def Prod.snd (u v) (Pi (α (Type u)) (β (Type v)) (-> (Prod.{u, v} α β) β))
  (fun (α (Type u)) (β (Type v)) (p (Prod.{u, v} α β))
    (Prod.rec.{(succ v), u, v} α β (fun (_ (Prod.{u, v} α β)) β) (fun (_ α) (b β) b) p)))

(def Prod.swap (u v) (Pi (α (Type u)) (β (Type v)) (-> (Prod.{u, v} α β) (Prod.{v, u} β α)))
  (fun (α (Type u)) (β (Type v)) (p (Prod.{u, v} α β))
    (Prod.mk.{v, u} β α (Prod.snd.{u, v} α β p) (Prod.fst.{u, v} α β p))))

(def pair () (Prod.{0, 0} Nat Bool) (Prod.mk.{0, 0} Nat Bool 3 Bool.true))

(theorem fst_pair () (Eq.{1} Nat (Prod.fst.{0, 0} Nat Bool pair) 3) (Eq.refl.{1} Nat 3))
(theorem snd_pair () (Eq.{1} Bool (Prod.snd.{0, 0} Nat Bool pair) Bool.true) (Eq.refl.{1} Bool Bool.true))
(theorem proj_pair () (Eq.{1} Bool (proj Prod 1 pair) Bool.true) (Eq.refl.{1} Bool Bool.true))
(theorem swap_pair ()
  (Eq.{1} (Prod.{0, 0} Bool Nat) (Prod.swap.{0, 0} Nat Bool pair) (Prod.mk.{0, 0} Bool Nat Bool.true 3))
  (Eq.refl.{1} (Prod.{0, 0} Bool Nat) (Prod.mk.{0, 0} Bool Nat Bool.true 3)))

; Mixed universes: a pair of a type and a number lives in Type 1.
(def tpair () (Prod.{1, 0} Type Nat) (Prod.mk.{1, 0} Type Nat Bool 0))
(theorem tpair_fst () (Eq.{2} Type (Prod.fst.{1, 0} Type Nat tpair) Bool) (Eq.refl.{2} Type Bool))

; Projections of a Prop structure: And.
(theorem and_proj () (Pi (a Prop) (b Prop) (ha a) (hb b) (Eq.{0} a (proj And 0 (And.intro a b ha hb)) ha))
  (fun (a Prop) (b Prop) (ha a) (hb b) (Eq.refl.{0} a ha)))
