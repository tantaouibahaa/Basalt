; Polymorphic combinators, eta, proof irrelevance. No inductive types.

(def id (u) (Pi (α (Sort u)) (-> α α))
  (fun (α (Sort u)) (a α) a))

(def const (u v) (Pi (α (Sort u)) (β (Sort v)) (-> α β α))
  (fun (α (Sort u)) (β (Sort v)) (a α) (_ β) a))

(def comp (u v w) (Pi (α (Sort u)) (β (Sort v)) (γ (Sort w)) (-> (-> β γ) (-> α β) α γ))
  (fun (α (Sort u)) (β (Sort v)) (γ (Sort w)) (g (-> β γ)) (f (-> α β)) (x α)
    (g (f x))))

(def flip (u v w) (Pi (α (Sort u)) (β (Sort v)) (γ (Sort w)) (-> (-> α β γ) β α γ))
  (fun (α (Sort u)) (β (Sort v)) (γ (Sort w)) (f (-> α β γ)) (b β) (a α)
    (f a b)))

; `Pi (α : Sort u), α → α` lives in Sort (imax (u+1) u): it is a Prop when u = 0.
(def id_self (u) (Pi (α (Sort u)) (-> α α))
  (id.{(imax (succ u) u)} (Pi (α (Sort u)) (-> α α)) id.{u}))

(def id_self' (u) (Pi (α (Sort u)) (-> α α))
  ((@ id (imax (succ u) u)) (Pi (α (Sort u)) (-> α α)) (@ id u)))

; Leibniz equality, to state definitional equalities without inductives.
(def LEq (u) (Pi (α (Sort u)) (-> α α Prop))
  (fun (α (Sort u)) (x α) (y α) (Pi (P (-> α Prop)) (-> (P x) (P y)))))

(theorem LEq.refl (u) (Pi (α (Sort u)) (x α) (LEq.{u} α x x))
  (fun (α (Sort u)) (x α) (P (-> α Prop)) (h (P x)) h))

(axiom A () Type)
(axiom B () Type)
(axiom C () Type)
(axiom f () (-> A B))
(axiom g () (-> B C))
(axiom a () A)

(theorem comp_def () (LEq.{1} C (comp.{1, 1, 1} A B C g f a) (g (f a)))
  (LEq.refl.{1} C (g (f a))))

(theorem const_def () (LEq.{1} A (const.{1, 1} A B a (f a)) a)
  (LEq.refl.{1} A a))

(theorem flip_def () (LEq.{1} A (flip.{1, 1, 1} A B A (const.{1, 1} A B) (f a) a) a)
  (LEq.refl.{1} A a))

(theorem id_self_def () (LEq.{1} A (id_self.{1} A a) a)
  (LEq.refl.{1} A a))

; comp with id on either side is (extensionally and here definitionally) the function.
(theorem comp_id () (LEq.{1} (-> A B) (comp.{1, 1, 1} A A B f (id.{1} A)) f)
  (LEq.refl.{1} (-> A B) f))

; Eta: (fun x => f x) ≡ f.
(theorem eta () (LEq.{1} (-> A B) (fun (x A) (f x)) f)
  (LEq.refl.{1} (-> A B) f))

; Proof irrelevance: any two proofs of a proposition are definitionally equal.
(axiom p () Prop)
(axiom h1 () p)
(axiom h2 () p)
(theorem proof_irrel () (LEq.{0} p h1 h2)
  (LEq.refl.{0} p h1))

; Definitions with reducibility hints still unfold for conversion.
(def idA () (-> A A) (fun (x A) x) :abbrev)
(def idA' () (-> A A) (fun (x A) x) :opaque)
(theorem idA_def () (LEq.{1} A (idA (idA' a)) a)
  (LEq.refl.{1} A a))

; Opaque constants are type-checked but never unfolded; their types are usable.
(opaque secret () A a)
(def use_secret () A (id.{1} A secret))

; Universe parameter list omitted when empty.
(def A2 Type A)
(theorem A2_def (LEq.{2} Type A2 A) (LEq.refl.{2} Type A))
