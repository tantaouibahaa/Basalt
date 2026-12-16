/-!
# Prelude

The basic library, in surface syntax. Every declaration here is
elaborated by `elab` and checked by the kernel.

Design notes:
* Numerals at `Nat` are kernel Nat literals; at another type `α` they are
  `@OfNat.ofNat α n _`. Operators go through Lean's classes (`HAdd`, ...,
  `LE`, `LT`); `instOfNatNat n : OfNat Nat n := ⟨n⟩`.
* The arithmetic operations `Nat.add`, `Nat.pred`, `Nat.sub`, `Nat.mul`
  and `Nat.pow` recurse on their *second* argument and elaborate exactly
  to the kernel's reference bodies (DESIGN.md §9a), so the kernel
  accelerates them on literals with GMP. Their base cases are written
  with `Nat.zero` (a literal `0` would not be the reference body).
* Proofs are term-mode (the Prelude is also loaded by the elaborator's
  own tests, which run without the tactic framework): induction is
  structural recursion on the proof's own function.
* Axioms: only Lean's `propext` and `Quot.sound` (declaring `Quot.sound`
  initializes the kernel's built-in quotients). `funext` is a theorem.
  The third axiom of Lean, `Classical.choice`, is in the `Classical`
  module (`import Classical`).
-/

universe u v w

/-! ## Equality -/

inductive Eq {α : Sort u} : α → α → Prop where
  | refl (a : α) : Eq a a

@[reducible] def rfl {α : Sort u} {a : α} : a = a := Eq.refl a

theorem Eq.subst {α : Sort u} {motive : α → Prop} {a b : α} (h : a = b) (m : motive a) : motive b :=
  Eq.rec (motive := fun x _ => motive x) m h

theorem Eq.symm {α : Sort u} {a b : α} (h : a = b) : b = a :=
  Eq.subst (motive := fun x => x = a) h rfl

theorem Eq.trans {α : Sort u} {a b c : α} (h₁ : a = b) (h₂ : b = c) : a = c :=
  Eq.subst (motive := fun x => a = x) h₂ h₁

theorem congrArg {α : Sort u} {β : Sort v} {a₁ a₂ : α} (f : α → β) (h : a₁ = a₂) : f a₁ = f a₂ :=
  Eq.subst (motive := fun x => f a₁ = f x) h rfl

theorem congrFun {α : Sort u} {β : α → Sort v} {f g : (x : α) → β x} (h : f = g) (a : α) : f a = g a :=
  Eq.subst (motive := fun (i : (x : α) → β x) => f a = i a) h rfl

theorem congr {α : Sort u} {β : Sort v} {f₁ f₂ : α → β} {a₁ a₂ : α} (h₁ : f₁ = f₂) (h₂ : a₁ = a₂) :
    f₁ a₁ = f₂ a₂ :=
  Eq.trans (congrFun h₁ a₁) (congrArg f₂ h₂)

def Eq.mpr {α β : Sort u} (h : α = β) (b : β) : α :=
  Eq.rec (motive := fun x _ => x) b (Eq.symm h)

def Eq.mp {α β : Sort u} (h : α = β) (a : α) : β :=
  Eq.rec (motive := fun x _ => x) a h

/-! ## Functions -/

@[reducible] def Function.comp {α : Sort u} {β : Sort v} {δ : Sort w} (f : β → δ) (g : α → β) : α → δ :=
  fun x => f (g x)

@[reducible] def id {α : Sort u} (a : α) : α := a

/-! ## Propositional logic -/

inductive True : Prop where
  | intro : True

theorem trivial : True := True.intro

inductive False : Prop

def False.elim {C : Sort u} (h : False) : C := False.rec (motive := fun _ => C) h

def Not (a : Prop) : Prop := a → False

def absurd {a : Prop} {b : Sort v} (h₁ : a) (h₂ : ¬a) : b := False.elim (h₂ h₁)

def Ne {α : Sort u} (a b : α) : Prop := ¬(a = b)

structure And (a b : Prop) : Prop where
  intro ::
  left : a
  right : b

inductive Or (a b : Prop) : Prop where
  | inl (h : a) : Or a b
  | inr (h : b) : Or a b

structure Iff (a b : Prop) : Prop where
  intro ::
  mp : a → b
  mpr : b → a

inductive Exists {α : Sort u} (p : α → Prop) : Prop where
  | intro (w : α) (h : p w) : Exists p

/-- `Nonempty α`: `α` has an element. A proposition: an element can be
picked only with the axiom `Classical.choice` (`import Classical`). -/
class inductive Nonempty (α : Sort u) : Prop where
  | intro (val : α) : Nonempty α

theorem Nonempty.elim {α : Sort u} {p : Prop} (h₁ : Nonempty α) (h₂ : α → p) : p :=
  match h₁ with
  | .intro a => h₂ a

theorem And.symm {a b : Prop} (h : a ∧ b) : b ∧ a := ⟨h.2, h.1⟩

theorem Or.symm {a b : Prop} : a ∨ b → b ∨ a
  | .inl h => .inr h
  | .inr h => .inl h

theorem Or.elim {a b c : Prop} (h : a ∨ b) (left : a → c) (right : b → c) : c :=
  match h with
  | .inl ha => left ha
  | .inr hb => right hb

theorem Iff.refl (a : Prop) : a ↔ a := ⟨fun h => h, fun h => h⟩

theorem Iff.symm {a b : Prop} (h : a ↔ b) : b ↔ a := ⟨h.mpr, h.mp⟩

theorem Iff.trans {a b c : Prop} (h₁ : a ↔ b) (h₂ : b ↔ c) : a ↔ c :=
  ⟨fun x => h₂.mp (h₁.mp x), fun x => h₁.mpr (h₂.mpr x)⟩

theorem Exists.elim {α : Sort u} {p : α → Prop} {b : Prop} (h₁ : ∃ x, p x) (h₂ : ∀ a, p a → b) : b :=
  match h₁ with
  | ⟨w, hw⟩ => h₂ w hw

theorem not_false : ¬False := fun h => h

theorem Ne.symm {α : Sort u} {a b : α} (h : a ≠ b) : b ≠ a := fun h' => h (Eq.symm h')

/-! ## Axioms, extensionality and propositional equalities -/

axiom propext {a b : Prop} : (a ↔ b) → a = b

axiom Quot.sound {α : Sort u} {r : α → α → Prop} {a b : α} : r a b → Quot.mk r a = Quot.mk r b

theorem funext {α : Sort u} {β : α → Sort v} {f g : (x : α) → β x} (h : ∀ x, f x = g x) : f = g :=
  congrArg
    (fun (q : Quot (fun (f g : (x : α) → β x) => ∀ x, f x = g x)) (x : α) =>
      Quot.lift (fun (f : (x : α) → β x) => f x) (fun (a b : (x : α) → β x) (h : ∀ x, a x = b x) => h x) q)
    (Quot.sound (r := fun (f g : (x : α) → β x) => ∀ x, f x = g x) h)

theorem eq_true {p : Prop} (h : p) : p = True := propext ⟨fun _ => True.intro, fun _ => h⟩

theorem eq_false {p : Prop} (h : ¬p) : p = False := propext ⟨h, fun f => False.elim f⟩

theorem of_eq_true {p : Prop} (h : p = True) : p := Eq.mpr h True.intro

theorem of_eq_false {p : Prop} (h : p = False) : ¬p := fun hp => Eq.mp h hp

theorem eq_self {α : Sort u} (a : α) : (a = a) = True := eq_true rfl

theorem implies_congr {p₁ p₂ : Sort u} {q₁ q₂ : Sort v} (h₁ : p₁ = p₂) (h₂ : q₁ = q₂) :
    (p₁ → q₁) = (p₂ → q₂) :=
  Eq.subst (motive := fun x => (p₁ → q₁) = (x → q₂)) h₁
    (Eq.subst (motive := fun y => (p₁ → q₁) = (p₁ → y)) h₂ rfl)

theorem forall_congr {α : Sort u} {p q : α → Prop} (h : ∀ a, p a = q a) : (∀ a, p a) = (∀ a, q a) :=
  propext ⟨fun hp a => Eq.mp (h a) (hp a), fun hq a => Eq.mpr (h a) (hq a)⟩

@[simp] theorem not_true_eq_false : (¬True) = False := eq_false (fun h => h True.intro)

@[simp] theorem not_false_eq_true : (¬False) = True := eq_true not_false

@[simp] theorem and_true (p : Prop) : (p ∧ True) = p := propext ⟨fun h => h.1, fun h => ⟨h, True.intro⟩⟩

@[simp] theorem true_and (p : Prop) : (True ∧ p) = p := propext ⟨fun h => h.2, fun h => ⟨True.intro, h⟩⟩

@[simp] theorem and_false (p : Prop) : (p ∧ False) = False := propext ⟨fun h => h.2, fun h => False.elim h⟩

@[simp] theorem false_and (p : Prop) : (False ∧ p) = False := propext ⟨fun h => h.1, fun h => False.elim h⟩

@[simp] theorem and_self (p : Prop) : (p ∧ p) = p := propext ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

@[simp] theorem or_true (p : Prop) : (p ∨ True) = True := propext ⟨fun _ => True.intro, fun h => Or.inr h⟩

@[simp] theorem true_or (p : Prop) : (True ∨ p) = True := propext ⟨fun _ => True.intro, fun h => Or.inl h⟩

@[simp] theorem or_false (p : Prop) : (p ∨ False) = p :=
  propext ⟨fun h => Or.elim h (fun x => x) (fun f => False.elim f), fun h => Or.inl h⟩

@[simp] theorem false_or (p : Prop) : (False ∨ p) = p :=
  propext ⟨fun h => Or.elim h (fun f => False.elim f) (fun x => x), fun h => Or.inr h⟩

@[simp] theorem or_self (p : Prop) : (p ∨ p) = p := propext ⟨fun h => Or.elim h (fun x => x) (fun x => x), fun h => Or.inl h⟩

@[simp] theorem true_implies (p : Prop) : (True → p) = p := propext ⟨fun h => h True.intro, fun h _ => h⟩

@[simp] theorem false_implies (p : Prop) : (False → p) = True := eq_true (fun f => False.elim f)

@[simp] theorem implies_true (α : Sort u) : (α → True) = True := eq_true (fun _ => True.intro)

@[simp] theorem iff_self (p : Prop) : (p ↔ p) = True := eq_true (Iff.refl p)

@[simp] theorem ne_eq {α : Sort u} (a b : α) : (a ≠ b) = ¬(a = b) := rfl

/-! ## Basic types -/

inductive PUnit : Sort u where
  | unit : PUnit

abbrev Unit : Type := PUnit

@[reducible] def Unit.unit : Unit := PUnit.unit

inductive Bool : Type where
  | false : Bool
  | true : Bool

open Bool

def not : Bool → Bool
  | true => false
  | false => true

def and : Bool → Bool → Bool
  | true, b => b
  | false, _ => false

def or : Bool → Bool → Bool
  | true, _ => true
  | false, b => b

theorem Bool.not_not (b : Bool) : (!(!b)) = b :=
  match b with
  | true => rfl
  | false => rfl

theorem Bool.and_comm (a b : Bool) : (a && b) = (b && a) :=
  match a, b with
  | true, true => rfl
  | true, false => rfl
  | false, true => rfl
  | false, false => rfl

theorem Bool.true_ne_false : true ≠ false :=
  fun h => Eq.subst (motive := fun b => Bool.rec (motive := fun _ => Prop) False True b) h True.intro

theorem Bool.false_ne_true : false ≠ true := fun h => Bool.true_ne_false (Eq.symm h)

/-! ## Decidable propositions -/

class inductive Decidable (p : Prop) : Type where
  | isFalse (h : ¬p) : Decidable p
  | isTrue (h : p) : Decidable p

/-- The Boolean value of a decidable proposition. -/
def Decidable.decide (p : Prop) [h : Decidable p] : Bool :=
  Decidable.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => true) h

theorem of_decide_eq_true {p : Prop} [inst : Decidable p] (h : Decidable.decide p = true) : p :=
  Decidable.rec (motive := fun d => @Decidable.decide p d = true → p)
    (fun _ e => False.elim (Bool.false_ne_true e)) (fun hp _ => hp) inst h

theorem of_decide_eq_false {p : Prop} [inst : Decidable p] (h : Decidable.decide p = false) : ¬p :=
  Decidable.rec (motive := fun d => @Decidable.decide p d = false → ¬p)
    (fun hn _ => hn) (fun _ e => False.elim (Bool.true_ne_false e)) inst h

theorem decide_eq_true {p : Prop} [inst : Decidable p] (h : p) : Decidable.decide p = true :=
  Decidable.rec (motive := fun d => @Decidable.decide p d = true)
    (fun hn => absurd h hn) (fun _ => rfl) inst

theorem decide_eq_false {p : Prop} [inst : Decidable p] (h : ¬p) : Decidable.decide p = false :=
  Decidable.rec (motive := fun d => @Decidable.decide p d = false)
    (fun _ => rfl) (fun hp => absurd hp h) inst

/-- A decision procedure from a Boolean test. -/
def Decidable.byBool {p : Prop} (b : Bool) (ht : b = true → p) (hf : b = false → ¬p) : Decidable p :=
  Bool.rec (motive := fun c => b = c → Decidable p)
    (fun e => Decidable.isFalse (hf e)) (fun e => Decidable.isTrue (ht e)) b rfl

def Decidable.byCases {p : Prop} {q : Sort u} [dec : Decidable p] (h1 : p → q) (h2 : ¬p → q) : q :=
  Decidable.rec (motive := fun _ => q) h2 h1 dec

theorem Decidable.by_contra {p : Prop} [dec : Decidable p] (h : ¬p → False) : p :=
  Decidable.byCases (fun hp => hp) (fun hn => False.elim (h hn))

theorem Decidable.em (p : Prop) [dec : Decidable p] : p ∨ ¬p :=
  Decidable.byCases (fun hp => Or.inl hp) (fun hn => Or.inr hn)

instance instDecidableTrue : Decidable True := Decidable.isTrue True.intro

instance instDecidableFalse : Decidable False := Decidable.isFalse not_false

instance instDecidableNot {p : Prop} [dp : Decidable p] : Decidable (¬p) :=
  Decidable.byCases (fun hp => Decidable.isFalse (fun hn => hn hp)) (fun hn => Decidable.isTrue hn)

instance instDecidableAnd {p q : Prop} [dp : Decidable p] [dq : Decidable q] : Decidable (p ∧ q) :=
  Decidable.byCases
    (fun hp => Decidable.byCases (fun hq => Decidable.isTrue ⟨hp, hq⟩) (fun hq => Decidable.isFalse (fun h => hq h.2)))
    (fun hp => Decidable.isFalse (fun h => hp h.1))

instance instDecidableOr {p q : Prop} [dp : Decidable p] [dq : Decidable q] : Decidable (p ∨ q) :=
  Decidable.byCases (fun hp => Decidable.isTrue (Or.inl hp))
    (fun hp => Decidable.byCases (fun hq => Decidable.isTrue (Or.inr hq))
      (fun hq => Decidable.isFalse (fun h => Or.elim h hp hq)))

instance instDecidableImp {p q : Prop} [dp : Decidable p] [dq : Decidable q] : Decidable (p → q) :=
  Decidable.byCases (fun hq => Decidable.isTrue (fun _ => hq))
    (fun hq => Decidable.byCases (fun hp => Decidable.isFalse (fun h => hq (h hp)))
      (fun hp => Decidable.isTrue (fun h => absurd h hp)))

instance instDecidableIff {p q : Prop} [dp : Decidable p] [dq : Decidable q] : Decidable (p ↔ q) :=
  Decidable.byCases
    (fun hp => Decidable.byCases (fun hq => Decidable.isTrue ⟨fun _ => hq, fun _ => hp⟩)
      (fun hq => Decidable.isFalse (fun h => hq (h.mp hp))))
    (fun hp => Decidable.byCases (fun hq => Decidable.isFalse (fun h => hp (h.mpr hq)))
      (fun hq => Decidable.isTrue ⟨fun h => absurd h hp, fun h => absurd h hq⟩))

instance instDecidableNe {α : Sort u} {a b : α} [d : Decidable (a = b)] : Decidable (a ≠ b) :=
  instDecidableNot

instance Bool.decEq (a b : Bool) : Decidable (a = b) :=
  match a, b with
  | false, false => Decidable.isTrue rfl
  | false, true => Decidable.isFalse Bool.false_ne_true
  | true, false => Decidable.isFalse Bool.true_ne_false
  | true, true => Decidable.isTrue rfl

export Decidable (decide)

/-! ## Conditionals

`if c then t else e` elaborates to `ite c t e` and `if h : c then t else e`
to `dite c (fun h => t) (fun h => e)`; a `Bool` condition `b` stands for
`b = true`, and a proposition where a `Bool` is expected for `decide p`. -/

/-- `if c then t else e`. -/
def ite {α : Sort u} (c : Prop) [h : Decidable c] (t e : α) : α :=
  Decidable.rec (motive := fun _ => α) (fun _ => e) (fun _ => t) h

/-- `if h : c then t h else e h`. -/
def dite {α : Sort u} (c : Prop) [h : Decidable c] (t : c → α) (e : ¬c → α) : α :=
  Decidable.rec (motive := fun _ => α) e t h

/-- `cond b x y` is `x` if `b` is `true`, else `y`. -/
def cond {α : Sort u} : Bool → α → α → α
  | true, x, _ => x
  | false, _, y => y

theorem if_pos {c : Prop} [h : Decidable c] (hc : c) {α : Sort u} {t e : α} : ite c t e = t :=
  Decidable.rec (motive := fun d => @ite α c d t e = t) (fun hn => absurd hc hn) (fun _ => rfl) h

theorem if_neg {c : Prop} [h : Decidable c] (hnc : ¬c) {α : Sort u} {t e : α} : ite c t e = e :=
  Decidable.rec (motive := fun d => @ite α c d t e = e) (fun _ => rfl) (fun hc => absurd hc hnc) h

theorem dif_pos {c : Prop} [h : Decidable c] (hc : c) {α : Sort u} {t : c → α} {e : ¬c → α} :
    dite c t e = t hc :=
  Decidable.rec (motive := fun d => @dite α c d t e = t hc) (fun hn => absurd hc hn) (fun _ => rfl) h

theorem dif_neg {c : Prop} [h : Decidable c] (hnc : ¬c) {α : Sort u} {t : c → α} {e : ¬c → α} :
    dite c t e = e hnc :=
  Decidable.rec (motive := fun d => @dite α c d t e = e hnc) (fun _ => rfl) (fun hc => absurd hc hnc) h

theorem ite_self {c : Prop} [h : Decidable c] {α : Sort u} (a : α) : ite c a a = a :=
  Decidable.rec (motive := fun d => @ite α c d a a = a) (fun _ => rfl) (fun _ => rfl) h

theorem ite_true {α : Sort u} (a b : α) : ite True a b = a := rfl

theorem ite_false {α : Sort u} (a b : α) : ite False a b = b := rfl

theorem cond_true {α : Sort u} (a b : α) : cond true a b = a := rfl

theorem cond_false {α : Sort u} (a b : α) : cond false a b = b := rfl

theorem decide_eq_true_eq {p : Prop} [h : Decidable p] : (decide p = true) = p :=
  propext ⟨of_decide_eq_true, decide_eq_true⟩

theorem decide_eq_false_iff_not {p : Prop} [h : Decidable p] : (decide p = false) ↔ ¬p :=
  ⟨of_decide_eq_false, decide_eq_false⟩

/-- Decidable equality on a type. -/
abbrev DecidableEq (α : Sort u) : Sort (max 1 u) := (a b : α) → Decidable (a = b)

instance instDecidableEqBool : DecidableEq Bool := Bool.decEq

/-- `if … then … else` on decidable propositions is decidable. -/
instance instDecidableIte {c t e : Prop} [dc : Decidable c] [dt : Decidable t] [de : Decidable e] :
    Decidable (ite c t e) :=
  Decidable.rec (motive := fun d => Decidable (@ite Prop c d t e)) (fun _ => de) (fun _ => dt) dc

def xor : Bool → Bool → Bool
  | true, b => not b
  | false, b => b

theorem Bool.not_true : (!true) = false := rfl
theorem Bool.not_false : (!false) = true := rfl
theorem Bool.true_and (b : Bool) : (true && b) = b := rfl
theorem Bool.false_and (b : Bool) : (false && b) = false := rfl
theorem Bool.true_or (b : Bool) : (true || b) = true := rfl
theorem Bool.false_or (b : Bool) : (false || b) = b := rfl

attribute [simp] ite_true ite_false cond_true cond_false ite_self decide_eq_true_eq if_pos if_neg dif_pos dif_neg
  Bool.not_true Bool.not_false Bool.true_and Bool.false_and Bool.true_or Bool.false_or

structure Prod (α : Type u) (β : Type v) where
  mk ::
  fst : α
  snd : β

/-- Pairs of arbitrary sorts (used to compile mutual recursion). -/
structure PProd (α : Sort u) (β : Sort v) : Sort (max (max 1 u) v) where
  mk ::
  fst : α
  snd : β

/-- Dependent pairs `Σ a, β a`, also written `(a : α) × β a`. -/
structure Sigma {α : Type u} (β : α → Type v) where
  mk ::
  fst : α
  snd : β fst

/-- Dependent pairs of arbitrary sorts `Σ' a, β a`, also written `(a : α) ×' β a`. -/
structure PSigma {α : Sort u} (β : α → Sort v) : Sort (max (max 1 u) v) where
  mk ::
  fst : α
  snd : β fst

/-- `{x // p x}`: the elements of `α` satisfying `p`, with the proof. -/
structure Subtype {α : Sort u} (p : α → Prop) : Sort (max 1 u) where
  val : α
  property : p val

def Prod.swap {α : Type u} {β : Type v} (p : α × β) : β × α := (p.2, p.1)

theorem Prod.swap_swap {α : Type u} {β : Type v} (p : α × β) : p.swap.swap = p :=
  match p with
  | (_, _) => rfl

inductive Option (α : Type u) where
  | none : Option α
  | some (val : α) : Option α

namespace Option

def map {α : Type u} {β : Type v} (f : α → β) : Option α → Option β
  | none => none
  | some a => some (f a)

def getD {α : Type u} : Option α → α → α
  | none, d => d
  | some a, _ => a

def isSome {α : Type u} : Option α → Bool
  | none => false
  | some _ => true

def bind {α : Type u} {β : Type v} : Option α → (α → Option β) → Option β
  | none, _ => none
  | some a, f => f a

theorem some.inj {α : Type u} {a b : α} (h : some a = some b) : a = b :=
  congrArg (fun o => getD o a) h

theorem none_ne_some {α : Type u} {a : α} : none ≠ some a :=
  fun h => Bool.false_ne_true (congrArg isSome h)

theorem some_ne_none {α : Type u} {a : α} : some a ≠ none :=
  fun h => Bool.true_ne_false (congrArg isSome h)

instance decEq {α : Type u} [DecidableEq α] : (a b : Option α) → Decidable (a = b)
  | none, none => Decidable.isTrue rfl
  | none, some _ => Decidable.isFalse none_ne_some
  | some _, none => Decidable.isFalse some_ne_none
  | some a, some b =>
    if h : a = b then Decidable.isTrue (congrArg some h)
    else Decidable.isFalse (fun e => h (some.inj e))

end Option

/-! ## Monads

Enough of Lean's monad hierarchy for `do` notation: `Pure`, `Bind` and
`Monad`, the identity monad `Id` (run with `Id.run`) and `Option`. -/

class Pure (f : Type u → Type v) where
  pure {α : Type u} : α → f α

class Bind (m : Type u → Type v) where
  bind {α β : Type u} : m α → (α → m β) → m β

class Monad (m : Type u → Type v) extends Pure m, Bind m

export Pure (pure)
export Bind (bind)

/-- The identity monad. -/
def Id (type : Type u) : Type u := type

namespace Id

def run {α : Type u} (x : Id α) : α := x

instance instMonad : Monad Id where
  pure x := x
  bind x f := f x

end Id

instance Option.instMonad : Monad Option := Monad.mk ⟨Option.some⟩ ⟨Option.bind⟩


/-! ## Sums -/

/-- `α ⊕ β`: a value of `α` or a value of `β`. -/
inductive Sum (α : Type u) (β : Type v) where
  | inl (val : α) : Sum α β
  | inr (val : β) : Sum α β

/-- `α ⊕' β`: `Sum` for arbitrary sorts. -/
inductive PSum (α : Sort u) (β : Sort v) : Sort (max (max 1 u) v) where
  | inl (val : α) : PSum α β
  | inr (val : β) : PSum α β

namespace Sum

/-- Case analysis on a sum, with a function for each side. -/
def elim {α : Type u} {β : Type v} {γ : Sort w} (f : α → γ) (g : β → γ) : α ⊕ β → γ
  | inl a => f a
  | inr b => g b

theorem elim_inl {α : Type u} {β : Type v} {γ : Sort w} (f : α → γ) (g : β → γ) (a : α) :
    Sum.elim f g (inl a) = f a := rfl

theorem elim_inr {α : Type u} {β : Type v} {γ : Sort w} (f : α → γ) (g : β → γ) (b : β) :
    Sum.elim f g (inr b) = g b := rfl

theorem inl.inj {α : Type u} {β : Type v} {a b : α} (h : (inl a : α ⊕ β) = inl b) : a = b :=
  congrArg (Sum.elim (fun x => x) (fun _ => a)) h

theorem inr.inj {α : Type u} {β : Type v} {a b : β} (h : (inr a : α ⊕ β) = inr b) : a = b :=
  congrArg (Sum.elim (fun _ => a) (fun x => x)) h

theorem inl_ne_inr {α : Type u} {β : Type v} {a : α} {b : β} : inl a ≠ (inr b : α ⊕ β) :=
  fun h => Bool.true_ne_false (congrArg (Sum.elim (fun _ => true) (fun _ => false)) h)

theorem inr_ne_inl {α : Type u} {β : Type v} {a : α} {b : β} : inr b ≠ (inl a : α ⊕ β) :=
  fun h => inl_ne_inr (Eq.symm h)

end Sum

attribute [simp] Sum.elim_inl Sum.elim_inr Sum.inl_ne_inr Sum.inr_ne_inl

instance instDecidableEqSum {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β] : DecidableEq (α ⊕ β) :=
  fun x y =>
    match x, y with
    | .inl a, .inl b =>
      if h : a = b then Decidable.isTrue (congrArg Sum.inl h)
      else Decidable.isFalse (fun e => h (Sum.inl.inj e))
    | .inl _, .inr _ => Decidable.isFalse Sum.inl_ne_inr
    | .inr _, .inl _ => Decidable.isFalse Sum.inr_ne_inl
    | .inr a, .inr b =>
      if h : a = b then Decidable.isTrue (congrArg Sum.inr h)
      else Decidable.isFalse (fun e => h (Sum.inr.inj e))

/-! ## Natural numbers -/

inductive Nat where
  | zero : Nat
  | succ (n : Nat) : Nat

/-! ## Arithmetic and order classes

As in Lean 4: `a + b` is `HAdd.hAdd a b` (heterogeneous, with the result
type an `outParam`), solved for a homogeneous operation by the default
instance `instHAdd` from `Add`; likewise for the other operators. -/

/-- Marks a class argument as an output of instance resolution. -/
@[reducible] def outParam (α : Sort u) : Sort u := α

class OfNat (α : Type u) (n : Nat) where
  ofNat : α

class HAdd (α : Type u) (β : Type v) (γ : outParam (Type w)) where
  hAdd : α → β → γ

class HSub (α : Type u) (β : Type v) (γ : outParam (Type w)) where
  hSub : α → β → γ

class HMul (α : Type u) (β : Type v) (γ : outParam (Type w)) where
  hMul : α → β → γ

class HDiv (α : Type u) (β : Type v) (γ : outParam (Type w)) where
  hDiv : α → β → γ

class HMod (α : Type u) (β : Type v) (γ : outParam (Type w)) where
  hMod : α → β → γ

class HPow (α : Type u) (β : Type v) (γ : outParam (Type w)) where
  hPow : α → β → γ

class HAppend (α : Type u) (β : Type v) (γ : outParam (Type w)) where
  hAppend : α → β → γ

class HAnd (α : Type u) (β : Type v) (γ : outParam (Type w)) where
  hAnd : α → β → γ

class HOr (α : Type u) (β : Type v) (γ : outParam (Type w)) where
  hOr : α → β → γ

class HXor (α : Type u) (β : Type v) (γ : outParam (Type w)) where
  hXor : α → β → γ

class HShiftLeft (α : Type u) (β : Type v) (γ : outParam (Type w)) where
  hShiftLeft : α → β → γ

class HShiftRight (α : Type u) (β : Type v) (γ : outParam (Type w)) where
  hShiftRight : α → β → γ

class Add (α : Type u) where
  add : α → α → α

class Sub (α : Type u) where
  sub : α → α → α

class Mul (α : Type u) where
  mul : α → α → α

class Div (α : Type u) where
  div : α → α → α

class Mod (α : Type u) where
  mod : α → α → α

class Pow (α : Type u) (β : Type v) where
  pow : α → β → α

class Append (α : Type u) where
  append : α → α → α

class AndOp (α : Type u) where
  and : α → α → α

class OrOp (α : Type u) where
  or : α → α → α

class Xor (α : Type u) where
  xor : α → α → α

class ShiftLeft (α : Type u) where
  shiftLeft : α → α → α

class ShiftRight (α : Type u) where
  shiftRight : α → α → α

class Complement (α : Type u) where
  complement : α → α

class Neg (α : Type u) where
  neg : α → α

class LE (α : Type u) where
  le : α → α → Prop

class LT (α : Type u) where
  lt : α → α → Prop

class BEq (α : Type u) where
  beq : α → α → Bool

class Inhabited (α : Sort u) where
  default : α

export Inhabited (default)

instance instNonemptyOfInhabited {α : Sort u} [Inhabited α] : Nonempty α := ⟨default⟩

@[default_instance]
instance instHAdd {α : Type u} [Add α] : HAdd α α α := ⟨fun a b => Add.add a b⟩

@[default_instance]
instance instHSub {α : Type u} [Sub α] : HSub α α α := ⟨fun a b => Sub.sub a b⟩

@[default_instance]
instance instHMul {α : Type u} [Mul α] : HMul α α α := ⟨fun a b => Mul.mul a b⟩

@[default_instance]
instance instHDiv {α : Type u} [Div α] : HDiv α α α := ⟨fun a b => Div.div a b⟩

@[default_instance]
instance instHMod {α : Type u} [Mod α] : HMod α α α := ⟨fun a b => Mod.mod a b⟩

@[default_instance]
instance instHPow {α : Type u} {β : Type v} [Pow α β] : HPow α β α := ⟨fun a b => Pow.pow a b⟩

instance instHAppend {α : Type u} [Append α] : HAppend α α α := ⟨fun a b => Append.append a b⟩

instance instHAnd {α : Type u} [AndOp α] : HAnd α α α := ⟨fun a b => AndOp.and a b⟩

instance instHOr {α : Type u} [OrOp α] : HOr α α α := ⟨fun a b => OrOp.or a b⟩

instance instHXor {α : Type u} [Xor α] : HXor α α α := ⟨fun a b => Xor.xor a b⟩

instance instHShiftLeft {α : Type u} [ShiftLeft α] : HShiftLeft α α α := ⟨fun a b => ShiftLeft.shiftLeft a b⟩

instance instHShiftRight {α : Type u} [ShiftRight α] : HShiftRight α α α := ⟨fun a b => ShiftRight.shiftRight a b⟩

/-- `a != b`. -/
def bne {α : Type u} [BEq α] (a b : α) : Bool := not (BEq.beq a b)

instance instInhabitedBool : Inhabited Bool := ⟨false⟩

instance instInhabitedProp : Inhabited Prop := ⟨True⟩

instance instBEqBool : BEq Bool := ⟨fun a b => Decidable.decide (a = b)⟩

namespace Nat

protected def add : Nat → Nat → Nat
  | n, .zero => n
  | n, .succ m => .succ (Nat.add n m)

def pred : Nat → Nat
  | .zero => .zero
  | .succ k => k

protected def sub : Nat → Nat → Nat
  | n, .zero => n
  | n, .succ m => pred (Nat.sub n m)

protected def mul : Nat → Nat → Nat
  | _, .zero => .zero
  | n, .succ m => Nat.add (Nat.mul n m) n

protected def pow : Nat → Nat → Nat
  | _, .zero => .succ .zero
  | n, .succ m => Nat.mul (Nat.pow n m) n

inductive le (n : Nat) : Nat → Prop where
  | refl : le n n
  | step {m : Nat} : le n m → le n (succ m)

protected def lt (n m : Nat) : Prop := le (succ n) m

def beq : Nat → Nat → Bool
  | .zero, .zero => true
  | .zero, .succ _ => false
  | .succ _, .zero => false
  | .succ n, .succ m => beq n m

/-- `n ≤ m` as a Boolean (the kernel's reference body, so it is evaluated
with GMP on literals). -/
def ble (n m : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun (_ : Nat) (ih : Nat → Bool) (m : Nat) =>
      Nat.rec (motive := fun _ => Bool) false (fun (m' : Nat) (_ : Bool) => ih m') m) n m

/-! ### Division, modulus and bitwise operations

Written exactly as the kernel's reference bodies (DESIGN.md §9a): bounded
`Nat.rec` loops, with `if c then a else b` spelled
`Bool.rec (motive := fun _ => Nat) b a c`. -/

protected def mod (n m : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) n
    (fun (_ : Nat) (r : Nat) => Bool.rec (motive := fun _ => Nat) r (Nat.sub r m) (Nat.ble m r)) n

protected def div (n m : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat)
    (Nat.rec (motive := fun _ => Nat) Nat.zero
      (fun (_ : Nat) (q : Nat) =>
        Bool.rec (motive := fun _ => Nat) q (Nat.succ q) (Nat.ble (Nat.mul (Nat.succ q) m) n)) n)
    Nat.zero (Nat.beq m Nat.zero)

def gcd (n m : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun (_ : Nat) (y : Nat) => y)
    (fun (_ : Nat) (g : Nat → Nat → Nat) (x : Nat) (y : Nat) =>
      Bool.rec (motive := fun _ => Nat) (g (Nat.mod y x) x) y (Nat.beq x Nat.zero)) n n m

def log2 (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun (_ : Nat) => Nat.zero)
    (fun (_ : Nat) (l : Nat → Nat) (x : Nat) =>
      Bool.rec (motive := fun _ => Nat) Nat.zero (Nat.succ (l (Nat.div x (Nat.succ (Nat.succ Nat.zero)))))
        (Nat.ble (Nat.succ (Nat.succ Nat.zero)) x)) n n

def land (n m : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun (_ : Nat) (_ : Nat) => Nat.zero)
    (fun (_ : Nat) (r : Nat → Nat → Nat) (x : Nat) (y : Nat) =>
      Nat.add (Nat.mul (Nat.succ (Nat.succ Nat.zero))
          (r (Nat.div x (Nat.succ (Nat.succ Nat.zero))) (Nat.div y (Nat.succ (Nat.succ Nat.zero)))))
        (Nat.mul (Nat.mod x (Nat.succ (Nat.succ Nat.zero))) (Nat.mod y (Nat.succ (Nat.succ Nat.zero)))))
    (Nat.add n m) n m

def lor (n m : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun (_ : Nat) (_ : Nat) => Nat.zero)
    (fun (_ : Nat) (r : Nat → Nat → Nat) (x : Nat) (y : Nat) =>
      Nat.add (Nat.mul (Nat.succ (Nat.succ Nat.zero))
          (r (Nat.div x (Nat.succ (Nat.succ Nat.zero))) (Nat.div y (Nat.succ (Nat.succ Nat.zero)))))
        (Nat.sub (Nat.add (Nat.mod x (Nat.succ (Nat.succ Nat.zero))) (Nat.mod y (Nat.succ (Nat.succ Nat.zero))))
          (Nat.mul (Nat.mod x (Nat.succ (Nat.succ Nat.zero))) (Nat.mod y (Nat.succ (Nat.succ Nat.zero))))))
    (Nat.add n m) n m

def xor (n m : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun (_ : Nat) (_ : Nat) => Nat.zero)
    (fun (_ : Nat) (r : Nat → Nat → Nat) (x : Nat) (y : Nat) =>
      Nat.add (Nat.mul (Nat.succ (Nat.succ Nat.zero))
          (r (Nat.div x (Nat.succ (Nat.succ Nat.zero))) (Nat.div y (Nat.succ (Nat.succ Nat.zero)))))
        (Nat.mod (Nat.add (Nat.mod x (Nat.succ (Nat.succ Nat.zero))) (Nat.mod y (Nat.succ (Nat.succ Nat.zero))))
          (Nat.succ (Nat.succ Nat.zero))))
    (Nat.add n m) n m

def shiftLeft (n m : Nat) : Nat := Nat.mul n (Nat.pow (Nat.succ (Nat.succ Nat.zero)) m)

def shiftRight (n m : Nat) : Nat := Nat.div n (Nat.pow (Nat.succ (Nat.succ Nat.zero)) m)

end Nat

/-! ### Instances -/

instance instOfNatNat (n : Nat) : OfNat Nat n := ⟨n⟩

instance instAddNat : Add Nat := ⟨Nat.add⟩
instance instSubNat : Sub Nat := ⟨Nat.sub⟩
instance instMulNat : Mul Nat := ⟨Nat.mul⟩
instance instDivNat : Div Nat := ⟨Nat.div⟩
instance instModNat : Mod Nat := ⟨Nat.mod⟩
instance instPowNat : Pow Nat Nat := ⟨Nat.pow⟩
instance instLENat : LE Nat := ⟨Nat.le⟩
instance instLTNat : LT Nat := ⟨Nat.lt⟩
instance instBEqNat : BEq Nat := ⟨Nat.beq⟩
instance instAndOpNat : AndOp Nat := ⟨Nat.land⟩
instance instOrOpNat : OrOp Nat := ⟨Nat.lor⟩
instance instXorNat : Xor Nat := ⟨Nat.xor⟩
instance instShiftLeftNat : ShiftLeft Nat := ⟨Nat.shiftLeft⟩
instance instShiftRightNat : ShiftRight Nat := ⟨Nat.shiftRight⟩
instance instInhabitedNat : Inhabited Nat := ⟨Nat.zero⟩

attribute [default_instance] instOfNatNat

namespace Nat

/-! ### Computation on literals (kernel GMP acceleration) -/

example : 2 + 3 = 5 := rfl
example : 100000 * 100000 = 10000000000 := rfl
example : 2 ^ 64 = 18446744073709551616 := rfl
example : 10 - 20 = 0 := rfl
example : pred 0 = 0 := rfl
example : 17 / 5 = 3 := rfl
example : 17 % 5 = 2 := rfl
example : gcd 12 18 = 6 := rfl
example : (12 &&& 10) = 8 := rfl
example : (12 ||| 3) = 15 := rfl
example : (12 ^^^ 10) = 6 := rfl
example : 1 <<< 10 = 1024 := rfl
example : 1024 >>> 3 = 128 := rfl
example : log2 1024 = 10 := rfl
example : @OfNat.ofNat Nat 5 (instOfNatNat 5) = 5 := rfl

/-! ### Basic lemmas -/

theorem add_zero (n : Nat) : n + 0 = n := rfl

theorem add_succ (n m : Nat) : n + succ m = succ (n + m) := rfl

theorem zero_add : (n : Nat) → 0 + n = n
  | .zero => rfl
  | .succ n => congrArg succ (zero_add n)

theorem succ_add : (n m : Nat) → succ n + m = succ (n + m)
  | _, .zero => rfl
  | n, .succ m => congrArg succ (succ_add n m)

theorem add_comm : (n m : Nat) → n + m = m + n
  | n, .zero => Eq.symm (zero_add n)
  | n, .succ m => Eq.trans (congrArg succ (add_comm n m)) (Eq.symm (succ_add m n))

theorem add_assoc (n m : Nat) : (k : Nat) → n + m + k = n + (m + k)
  | .zero => rfl
  | .succ k => congrArg succ (add_assoc n m k)

theorem succ_ne_zero (n : Nat) : succ n ≠ 0 :=
  fun h => Eq.subst (motive := fun k => Nat.rec (motive := fun _ => Prop) False (fun _ _ => True) k) h True.intro

theorem succ.inj {n m : Nat} (h : succ n = succ m) : n = m := congrArg pred h

theorem mul_zero (n : Nat) : n * 0 = 0 := rfl

theorem mul_succ (n m : Nat) : n * succ m = n * m + n := rfl

theorem zero_mul : (n : Nat) → 0 * n = 0
  | .zero => rfl
  | .succ n => zero_mul n

theorem le_refl (n : Nat) : n ≤ n := le.refl

theorem le_succ (n : Nat) : n ≤ succ n := le.step le.refl

theorem le_trans {n m k : Nat} (h₁ : n ≤ m) : m ≤ k → n ≤ k
  | .refl => h₁
  | .step h => le.step (le_trans h₁ h)

theorem zero_le : (n : Nat) → 0 ≤ n
  | .zero => le.refl
  | .succ n => le.step (zero_le n)

/-! ### Order -/

theorem succ_le_succ {n m : Nat} : n ≤ m → succ n ≤ succ m
  | .refl => le.refl
  | .step h => le.step (succ_le_succ h)

theorem pred_le : (n : Nat) → pred n ≤ n
  | .zero => le.refl
  | .succ n => le_succ n

theorem pred_le_pred {n m : Nat} : n ≤ m → pred n ≤ pred m
  | .refl => le.refl
  | .step h => le_trans (pred_le n) h

theorem le_of_succ_le_succ {n m : Nat} (h : succ n ≤ succ m) : n ≤ m := pred_le_pred h

theorem eq_zero_of_le_zero_aux {n m : Nat} (h : n ≤ m) : m = 0 → n = 0 :=
  match h with
  | .refl => fun e => e
  | .step _ => fun e => absurd e (succ_ne_zero _)

theorem not_succ_le_zero (n : Nat) (h : succ n ≤ 0) : False :=
  succ_ne_zero n (eq_zero_of_le_zero_aux h rfl)

theorem le_of_eq {n m : Nat} (h : n = m) : n ≤ m := Eq.subst (motive := fun k => n ≤ k) h le.refl

theorem eq_or_lt_of_le {n m : Nat} : n ≤ m → n = m ∨ n < m
  | .refl => .inl rfl
  | .step h => .inr (succ_le_succ h)

theorem lt_or_ge (n : Nat) : (m : Nat) → n < m ∨ m ≤ n
  | .zero => .inr (zero_le n)
  | .succ m =>
    Or.elim (lt_or_ge n m) (fun h => .inl (le.step h))
      (fun h => Or.elim (eq_or_lt_of_le h)
        (fun e => .inl (Eq.subst (motive := fun k => succ n ≤ succ k) (Eq.symm e) le.refl))
        (fun h' => .inr h'))

theorem lt_of_not_le {a b : Nat} (h : ¬a ≤ b) : b < a :=
  Or.elim (lt_or_ge b a) (fun h' => h') (fun h' => absurd h' h)

theorem le_of_not_lt {a b : Nat} (h : ¬a < b) : b ≤ a :=
  Or.elim (lt_or_ge a b) (fun h' => absurd h' h) (fun h' => h')

theorem lt_or_gt_of_ne {a b : Nat} (h : a ≠ b) : a < b ∨ b < a :=
  Or.elim (lt_or_ge a b) Or.inl
    (fun h' => Or.elim (eq_or_lt_of_le h') (fun e => absurd (Eq.symm e) h) Or.inr)

theorem not_succ_le_self : (n : Nat) → ¬succ n ≤ n
  | .zero => not_succ_le_zero 0
  | .succ n => fun h => not_succ_le_self n (le_of_succ_le_succ h)

theorem lt_irrefl (n : Nat) : ¬n < n := not_succ_le_self n

theorem le_add_right (n : Nat) : (k : Nat) → n ≤ n + k
  | .zero => le.refl
  | .succ k => le.step (le_add_right n k)

theorem add_le_add_right {n m : Nat} (h : n ≤ m) : (k : Nat) → n + k ≤ m + k
  | .zero => h
  | .succ k => succ_le_succ (add_le_add_right h k)

theorem add_le_add_left {n m : Nat} (k : Nat) : n ≤ m → k + n ≤ k + m
  | .refl => le.refl
  | .step h => le.step (add_le_add_left k h)

theorem add_le_add {a b c d : Nat} (h₁ : a ≤ b) (h₂ : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h₁ c) (add_le_add_left b h₂)

theorem le_of_add_le_add_right {a b : Nat} : (k : Nat) → a + k ≤ b + k → a ≤ b
  | .zero, h => h
  | .succ k, h => le_of_add_le_add_right k (le_of_succ_le_succ h)

theorem mul_le_mul_left {n m : Nat} (k : Nat) : n ≤ m → k * n ≤ k * m
  | .refl => le.refl
  | .step h => le_trans (mul_le_mul_left k h) (le_add_right _ k)

/-! ### Arithmetic -/

theorem add_right_comm (a b c : Nat) : a + b + c = a + c + b :=
  Eq.trans (add_assoc a b c) (Eq.trans (congrArg (fun x => a + x) (add_comm b c)) (Eq.symm (add_assoc a c b)))

theorem add_left_comm (n m k : Nat) : n + (m + k) = m + (n + k) :=
  Eq.trans (Eq.symm (add_assoc n m k)) (Eq.trans (congrArg (fun x => x + k) (add_comm n m)) (add_assoc m n k))

theorem add_add_add_comm (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) :=
  Eq.trans (add_assoc a b (c + d))
    (Eq.trans (congrArg (fun x => a + x) (add_left_comm b c d)) (Eq.symm (add_assoc a c (b + d))))

theorem le_of_add_le_add_left {a b c : Nat} (h : a + b ≤ a + c) : b ≤ c :=
  le_of_add_le_add_right a (Eq.mp (congr (congrArg le (add_comm a b)) (add_comm a c)) h)

theorem succ_mul (n : Nat) : (m : Nat) → succ n * m = n * m + m
  | .zero => rfl
  | .succ m =>
    Eq.trans (congrArg (fun x => x + succ n) (succ_mul n m)) (congrArg succ (add_right_comm (n * m) m n))

theorem mul_comm : (n m : Nat) → n * m = m * n
  | n, .zero => Eq.symm (zero_mul n)
  | n, .succ m => Eq.trans (congrArg (fun x => x + n) (mul_comm n m)) (Eq.symm (succ_mul m n))

theorem one_mul (n : Nat) : 1 * n = n :=
  Eq.trans (succ_mul 0 n) (Eq.trans (congrArg (fun x => x + n) (zero_mul n)) (zero_add n))

theorem mul_one (n : Nat) : n * 1 = n := zero_add n

theorem left_distrib (n m : Nat) : (k : Nat) → n * (m + k) = n * m + n * k
  | .zero => rfl
  | .succ k => Eq.trans (congrArg (fun x => x + n) (left_distrib n m k)) (add_assoc (n * m) (n * k) n)

theorem right_distrib (n m k : Nat) : (n + m) * k = n * k + m * k :=
  Eq.trans (mul_comm (n + m) k)
    (Eq.trans (left_distrib k n m) (congr (congrArg Nat.add (mul_comm k n)) (mul_comm k m)))

theorem mul_assoc (n m : Nat) : (k : Nat) → n * m * k = n * (m * k)
  | .zero => rfl
  | .succ k => Eq.trans (congrArg (fun x => x + n * m) (mul_assoc n m k)) (Eq.symm (left_distrib n (m * k) m))

theorem mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) :=
  Eq.trans (Eq.symm (mul_assoc a b c))
    (Eq.trans (congrArg (fun x => x * c) (mul_comm a b)) (mul_assoc b a c))

theorem mul_mul_mul_comm (a b c d : Nat) : a * b * (c * d) = a * c * (b * d) :=
  Eq.trans (mul_assoc a b (c * d))
    (Eq.trans (congrArg (fun x => a * x) (mul_left_comm b c d)) (Eq.symm (mul_assoc a c (b * d))))

theorem succ.injEq (n m : Nat) : (succ n = succ m) = (n = m) := propext ⟨succ.inj, congrArg succ⟩

theorem add_one_ne_zero (n : Nat) : n + 1 ≠ 0 := succ_ne_zero n

theorem add_right_cancel {m k : Nat} : (n : Nat) → m + n = k + n → m = k
  | .zero, h => h
  | .succ n, h => add_right_cancel n (succ.inj h)

theorem add_left_cancel {n m k : Nat} (h : n + m = n + k) : m = k :=
  add_right_cancel n (Eq.trans (add_comm m n) (Eq.trans h (add_comm n k)))

theorem add_right_cancel_iff (m k n : Nat) : (m + n = k + n) = (m = k) :=
  propext ⟨add_right_cancel n, fun h => congrArg (fun x => x + n) h⟩

theorem add_left_cancel_iff (n m k : Nat) : (n + m = n + k) = (m = k) :=
  propext ⟨add_left_cancel, fun h => congrArg (fun x => n + x) h⟩

/-! ### Truncated subtraction -/

theorem succ_sub_succ (n : Nat) : (m : Nat) → succ n - succ m = n - m
  | .zero => rfl
  | .succ m => congrArg pred (succ_sub_succ n m)

theorem sub_self : (n : Nat) → n - n = 0
  | .zero => rfl
  | .succ n => Eq.trans (succ_sub_succ n n) (sub_self n)

theorem sub_eq_zero_of_le {n m : Nat} : n ≤ m → n - m = 0
  | .refl => sub_self n
  | .step h => congrArg pred (sub_eq_zero_of_le h)

theorem exists_eq_add_of_le {m n : Nat} : m ≤ n → ∃ k, n = m + k
  | .refl => ⟨0, rfl⟩
  | .step h =>
    match exists_eq_add_of_le h with
    | ⟨k, e⟩ => ⟨succ k, congrArg succ e⟩

theorem add_sub_cancel (n : Nat) : (m : Nat) → n + m - m = n
  | .zero => rfl
  | .succ m => Eq.trans (succ_sub_succ (n + m) m) (add_sub_cancel n m)

theorem succ_sub_one (n : Nat) : succ n - 1 = n := rfl

theorem sub_add_cancel {n m : Nat} (h : m ≤ n) : n - m + m = n :=
  match exists_eq_add_of_le h with
  | ⟨k, e⟩ =>
    Eq.subst (motive := fun x => x - m + m = x) (Eq.symm e)
      (Eq.trans (congrArg (fun x => x - m + m) (add_comm m k))
        (Eq.trans (congrArg (fun x => x + m) (add_sub_cancel k m)) (add_comm k m)))

/-- The two cases of truncated subtraction (used by `omega`). -/
theorem sub_cases (a b : Nat) : (b ≤ a ∧ a - b + b = a) ∨ (a < b ∧ a - b = 0) :=
  Or.elim (lt_or_ge a b)
    (fun h => Or.inr ⟨h, sub_eq_zero_of_le (le_trans (le_succ a) h)⟩)
    (fun h => Or.inl ⟨h, sub_add_cancel h⟩)

/-! ### Boolean comparisons and decidability -/

theorem eq_of_beq_eq_true : (n m : Nat) → beq n m = true → n = m
  | .zero, .zero, _ => rfl
  | .zero, .succ _, h => False.elim (Bool.false_ne_true h)
  | .succ _, .zero, h => False.elim (Bool.false_ne_true h)
  | .succ n, .succ m, h => congrArg succ (eq_of_beq_eq_true n m h)

theorem ne_of_beq_eq_false : (n m : Nat) → beq n m = false → n ≠ m
  | .zero, .zero, h => False.elim (Bool.true_ne_false h)
  | .zero, .succ _, _ => fun e => succ_ne_zero _ (Eq.symm e)
  | .succ _, .zero, _ => fun e => succ_ne_zero _ e
  | .succ n, .succ m, h => fun e => ne_of_beq_eq_false n m h (succ.inj e)

theorem le_of_ble_eq_true : (n m : Nat) → ble n m = true → n ≤ m
  | .zero, m, _ => zero_le m
  | .succ _, .zero, h => False.elim (Bool.false_ne_true h)
  | .succ n, .succ m, h => succ_le_succ (le_of_ble_eq_true n m h)

theorem not_le_of_ble_eq_false : (n m : Nat) → ble n m = false → ¬n ≤ m
  | .zero, _, h => False.elim (Bool.true_ne_false h)
  | .succ n, .zero, _ => not_succ_le_zero n
  | .succ n, .succ m, h => fun hle => not_le_of_ble_eq_false n m h (le_of_succ_le_succ hle)

instance decEq (n m : Nat) : Decidable (n = m) :=
  Decidable.byBool (beq n m) (eq_of_beq_eq_true n m) (ne_of_beq_eq_false n m)

instance decLe (n m : Nat) : Decidable (n ≤ m) :=
  Decidable.byBool (ble n m) (le_of_ble_eq_true n m) (not_le_of_ble_eq_false n m)

instance decLt (n m : Nat) : Decidable (n < m) := decLe (succ n) m

attribute [simp] add_zero zero_add mul_zero zero_mul mul_one one_mul succ_ne_zero succ.injEq zero_le le_refl lt_irrefl
  add_one_ne_zero add_right_cancel_iff add_left_cancel_iff add_sub_cancel succ_sub_one

/-- The larger of two numbers. -/
def max (n m : Nat) : Nat := if n ≤ m then m else n

theorem le_max_left (n m : Nat) : n ≤ max n m :=
  Decidable.byCases (p := n ≤ m)
    (fun h => Eq.subst (motive := fun x => n ≤ x) (Eq.symm (if_pos h)) h)
    (fun h => Eq.subst (motive := fun x => n ≤ x) (Eq.symm (if_neg h)) (le_refl n))

theorem le_max_right (n m : Nat) : m ≤ max n m :=
  Decidable.byCases (p := n ≤ m)
    (fun h => Eq.subst (motive := fun x => m ≤ x) (Eq.symm (if_pos h)) (le_refl m))
    (fun h => Eq.subst (motive := fun x => m ≤ x) (Eq.symm (if_neg h)) (le_trans (le_succ m) (lt_of_not_le h)))

theorem max_le {n m k : Nat} (h₁ : n ≤ k) (h₂ : m ≤ k) : max n m ≤ k :=
  Decidable.byCases (p := n ≤ m)
    (fun h => Eq.subst (motive := fun x => x ≤ k) (Eq.symm (if_pos h)) h₂)
    (fun h => Eq.subst (motive := fun x => x ≤ k) (Eq.symm (if_neg h)) h₁)

theorem max_eq_right {n m : Nat} (h : n ≤ m) : max n m = m := if_pos h

theorem max_eq_left {n m : Nat} (h : ¬n ≤ m) : max n m = n := if_neg h

/-- The smaller of two numbers. -/
def min (n m : Nat) : Nat := if n ≤ m then n else m

theorem min_eq_left {n m : Nat} (h : n ≤ m) : min n m = n := if_pos h

theorem min_eq_right {n m : Nat} (h : ¬n ≤ m) : min n m = m := if_neg h

theorem zero_min (n : Nat) : min 0 n = 0 := min_eq_left (zero_le n)

theorem min_zero (n : Nat) : min n 0 = 0 :=
  Decidable.byCases (p := n ≤ 0)
    (fun h => Eq.trans (min_eq_left h) (eq_zero_of_le_zero_aux h rfl))
    (fun h => min_eq_right h)

theorem succ_min_succ (n m : Nat) : min (succ n) (succ m) = succ (min n m) :=
  Decidable.byCases (p := n ≤ m)
    (fun h => Eq.trans (min_eq_left (succ_le_succ h)) (congrArg succ (Eq.symm (min_eq_left h))))
    (fun h => Eq.trans (min_eq_right (fun h' => h (le_of_succ_le_succ h'))) (congrArg succ (Eq.symm (min_eq_right h))))

theorem min_le_left (n m : Nat) : min n m ≤ n :=
  Decidable.byCases (p := n ≤ m)
    (fun h => Eq.subst (motive := fun x => x ≤ n) (Eq.symm (min_eq_left h)) (le_refl n))
    (fun h => Eq.subst (motive := fun x => x ≤ n) (Eq.symm (min_eq_right h)) (le_trans (le_succ m) (lt_of_not_le h)))

theorem min_le_right (n m : Nat) : min n m ≤ m :=
  Decidable.byCases (p := n ≤ m)
    (fun h => Eq.subst (motive := fun x => x ≤ m) (Eq.symm (min_eq_left h)) h)
    (fun h => Eq.subst (motive := fun x => x ≤ m) (Eq.symm (min_eq_right h)) (le_refl m))

end Nat

/-! ## Well-founded recursion

`WellFounded.fix` is defined from `Acc.rec` (no axioms). Definitions by
well-founded recursion (`termination_by`, or a decreasing `Nat` argument
found automatically) are compiled to `WellFounded.fix Nat.lt_wfRel` on a
`Nat` measure; their unfolding equation `f.eq_def` is proved from
`WellFounded.fix_eq`. Such definitions do not reduce by evaluation in the
kernel (the accessibility proof blocks `Acc.rec`), so `decide` / `rfl` on
them generally fail: use `simp [f]` / `rw [f]` / `unfold f`. -/

inductive Acc {α : Sort u} (r : α → α → Prop) : α → Prop where
  | intro (x : α) (h : (y : α) → r y x → Acc r y) : Acc r x

theorem Acc.inv {α : Sort u} {r : α → α → Prop} {x y : α} (h₁ : Acc r x) (h₂ : r y x) : Acc r y :=
  Acc.rec (motive := fun x _ => (y : α) → r y x → Acc r y) (fun _ h _ => h) h₁ y h₂

inductive WellFounded {α : Sort u} (r : α → α → Prop) : Prop where
  | intro (h : (a : α) → Acc r a) : WellFounded r

theorem WellFounded.apply {α : Sort u} {r : α → α → Prop} (wf : WellFounded r) (a : α) : Acc r a :=
  WellFounded.rec (motive := fun _ => Acc r a) (fun p => p a) wf

def WellFounded.fixF {α : Sort u} {r : α → α → Prop} {C : α → Sort v}
    (F : (x : α) → ((y : α) → r y x → C y) → C x) (x : α) (a : Acc r x) : C x :=
  Acc.rec (motive := fun x _ => C x) (fun x _ ih => F x ih) a

theorem WellFounded.fixF_eq {α : Sort u} {r : α → α → Prop} {C : α → Sort v}
    (F : (x : α) → ((y : α) → r y x → C y) → C x) (x : α) (acx : Acc r x) :
    fixF F x acx = F x (fun (y : α) (p : r y x) => fixF F y (Acc.inv acx p)) :=
  Acc.rec (motive := fun x acx => fixF F x acx = F x (fun (y : α) (p : r y x) => fixF F y (Acc.inv acx p)))
    (fun _ _ _ => rfl) acx

def WellFounded.fix {α : Sort u} {C : α → Sort v} {r : α → α → Prop} (hwf : WellFounded r)
    (F : (x : α) → ((y : α) → r y x → C y) → C x) (x : α) : C x :=
  fixF F x (apply hwf x)

theorem WellFounded.fix_eq {α : Sort u} {C : α → Sort v} {r : α → α → Prop} (hwf : WellFounded r)
    (F : (x : α) → ((y : α) → r y x → C y) → C x) (x : α) :
    fix hwf F x = F x (fun (y : α) (_ : r y x) => fix hwf F y) :=
  fixF_eq F x (apply hwf x)

theorem Nat.acc_lt : (n : Nat) → (m : Nat) → m < n → Acc Nat.lt m
  | .zero, m, h => absurd h (Nat.not_succ_le_zero m)
  | .succ n, m, h =>
    Or.elim (Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ h))
      (fun e => Eq.subst (motive := fun k => Acc Nat.lt k) (Eq.symm e)
        (Acc.intro n (fun k hk => Nat.acc_lt n k hk)))
      (fun hlt => Nat.acc_lt n m hlt)

/-- `<` on `Nat` is well-founded. -/
theorem Nat.lt_wfRel : WellFounded Nat.lt :=
  WellFounded.intro (fun n => Acc.intro n (fun m h => Nat.acc_lt n m h))

namespace Nat

theorem ble_eq_true_of_le : (n m : Nat) → n ≤ m → ble n m = true
  | .zero, _, _ => rfl
  | .succ n, .zero, h => absurd h (not_succ_le_zero n)
  | .succ n, .succ m, h => ble_eq_true_of_le n m (le_of_succ_le_succ h)

theorem ble_eq_false_of_not_le (n m : Nat) (h : ¬n ≤ m) : ble n m = false :=
  Bool.rec (motive := fun b => ble n m = b → ble n m = false) (fun e => e)
    (fun e => absurd (le_of_ble_eq_true n m e) h) (ble n m) rfl

/-- One step of the `Nat.mod` loop. -/
def modStep (m r : Nat) : Nat := Bool.rec (motive := fun _ => Nat) r (Nat.sub r m) (Nat.ble m r)

/-- The `Nat.mod` loop after `k` steps. -/
def modLoop (n m k : Nat) : Nat := Nat.rec (motive := fun _ => Nat) n (fun _ r => modStep m r) k

theorem modStep_of_le {m r : Nat} (h : m ≤ r) : modStep m r = r - m :=
  congrArg (fun b => Bool.rec (motive := fun _ => Nat) r (Nat.sub r m) b) (ble_eq_true_of_le m r h)

theorem modStep_of_not_le {m r : Nat} (h : ¬m ≤ r) : modStep m r = r :=
  congrArg (fun b => Bool.rec (motive := fun _ => Nat) r (Nat.sub r m) b) (ble_eq_false_of_not_le m r h)

theorem sub_add_one_le {m r : Nat} (hm : 0 < m) (h : m ≤ r) : r - m + 1 ≤ r :=
  Eq.subst (motive := fun x => r - m + 1 ≤ x) (sub_add_cancel h) (add_le_add_left (r - m) hm)

theorem modLoop_inv (n m : Nat) (hm : 0 < m) : (k : Nat) → modLoop n m k < m ∨ modLoop n m k + k ≤ n
  | .zero => Or.inr (le_refl n)
  | .succ k =>
    Decidable.byCases (p := m ≤ modLoop n m k)
      (fun hle => Or.elim (modLoop_inv n m hm k)
        (fun hlt => absurd hle (Nat.not_succ_le_self _ ∘ fun h => le_trans hlt h))
        (fun hk => Or.inr (Eq.subst (motive := fun x => x + succ k ≤ n) (Eq.symm (modStep_of_le hle))
          (le_trans
            (le_of_eq (Eq.symm (succ_add (modLoop n m k - m) k)) :
              modLoop n m k - m + succ k ≤ modLoop n m k - m + 1 + k)
            (le_trans (add_le_add_right (sub_add_one_le hm hle) k) hk)))))
      (fun hnle => Or.inl (Eq.subst (motive := fun x => x < m) (Eq.symm (modStep_of_not_le hnle))
        (lt_of_not_le hnle)))

theorem mod_lt (a : Nat) {b : Nat} (h : 0 < b) : a % b < b :=
  Or.elim (modLoop_inv a b h a) (fun hl => hl)
    (fun hl => le_trans (succ_le_succ (le_of_add_le_add_right a
      (Eq.subst (motive := fun x => modLoop a b a + a ≤ x) (Eq.symm (zero_add a)) hl))) h)

/-- One step of the `Nat.div` loop. -/
def divStep (m n q : Nat) : Nat := Bool.rec (motive := fun _ => Nat) q (succ q) (ble (Nat.mul (succ q) m) n)

/-- The `Nat.div` loop after `k` steps. -/
def divLoop (n m k : Nat) : Nat := Nat.rec (motive := fun _ => Nat) zero (fun _ q => divStep m n q) k

theorem succ_mul_eq (q m : Nat) : succ q * m = m * q + m :=
  Eq.trans (succ_mul q m) (congrArg (fun x => x + m) (mul_comm q m))

/-- The division and modulus loops advance together. -/
theorem divLoop_modLoop (n m : Nat) : (k : Nat) → m * divLoop n m k + modLoop n m k = n
  | .zero => zero_add n
  | .succ k =>
    Decidable.byCases (p := m ≤ modLoop n m k)
      (fun hle =>
        Eq.subst (motive := fun x => m * x + modLoop n m (succ k) = n)
          (Eq.symm (congrArg (fun b => Bool.rec (motive := fun _ => Nat) (divLoop n m k) (succ (divLoop n m k)) b)
            (ble_eq_true_of_le _ n
              (Eq.subst (motive := fun x => succ (divLoop n m k) * m ≤ x) (divLoop_modLoop n m k)
                (Eq.subst (motive := fun x => x ≤ m * divLoop n m k + modLoop n m k)
                  (Eq.symm (succ_mul_eq (divLoop n m k) m))
                  (add_le_add_left (m * divLoop n m k) hle))))))
          (Eq.subst (motive := fun x => m * succ (divLoop n m k) + x = n) (Eq.symm (modStep_of_le hle))
            (Eq.trans (add_assoc (m * divLoop n m k) m (modLoop n m k - m))
              (Eq.trans
                (congrArg (fun x => m * divLoop n m k + x)
                  (Eq.trans (add_comm m (modLoop n m k - m)) (sub_add_cancel hle)))
                (divLoop_modLoop n m k)))))
      (fun hnle =>
        Eq.subst (motive := fun x => m * x + modLoop n m (succ k) = n)
          (Eq.symm (congrArg (fun b => Bool.rec (motive := fun _ => Nat) (divLoop n m k) (succ (divLoop n m k)) b)
            (ble_eq_false_of_not_le _ n (fun h => hnle (le_of_add_le_add_left
              (Eq.subst (motive := fun x => x ≤ m * divLoop n m k + modLoop n m k)
                (succ_mul_eq (divLoop n m k) m)
                (Eq.subst (motive := fun x => succ (divLoop n m k) * m ≤ x)
                  (Eq.symm (divLoop_modLoop n m k)) h)))))))
          (Eq.subst (motive := fun x => m * divLoop n m k + x = n) (Eq.symm (modStep_of_not_le hnle))
            (divLoop_modLoop n m k)))

theorem div_add_mod (n : Nat) : (m : Nat) → 0 < m → m * (n / m) + n % m = n
  | .zero, h => absurd h (lt_irrefl 0)
  | .succ m, _ => divLoop_modLoop n (succ m) n

/-- The facts `omega` uses about `n / k` and `n % k` for a literal `k`. -/
theorem div_mod_facts (n k : Nat) (h : 0 < k) : k * (n / k) + n % k = n ∧ n % k < k :=
  ⟨div_add_mod n k h, mod_lt n h⟩

/-- `omega`'s rounding step: from `g * p ≤ g * q + r` with `r < g`,
`p ≤ q` (the integer tightening of `g * (p - q) ≤ r`). -/
theorem le_of_mul_le_mul_add_lt {g p q r : Nat} (hr : r < g) (h : g * p ≤ g * q + r) : p ≤ q :=
  Or.elim (Nat.lt_or_ge q p)
    (fun hlt => False.elim (Nat.not_succ_le_self r (Nat.le_trans hr
      (Nat.le_of_add_le_add_left (a := g * q) (Nat.le_trans (Nat.mul_le_mul_left g hlt) h)))))
    (fun hge => hge)

end Nat

/-! ## Lists -/

inductive List (α : Type u) where
  | nil : List α
  | cons (head : α) (tail : List α) : List α

namespace List

def append {α : Type u} : List α → List α → List α
  | nil, ys => ys
  | cons x xs, ys => cons x (append xs ys)

def length {α : Type u} : List α → Nat
  | nil => 0
  | cons _ t => length t + 1

def map {α : Type u} {β : Type v} (f : α → β) : List α → List β
  | nil => nil
  | cons x xs => cons (f x) (map f xs)

def reverseAux {α : Type u} : List α → List α → List α
  | nil, acc => acc
  | cons x xs, acc => reverseAux xs (cons x acc)

def reverse {α : Type u} (xs : List α) : List α := reverseAux xs nil

instance instAppendList {α : Type u} : Append (List α) := ⟨append⟩

def head? {α : Type u} : List α → Option α
  | nil => .none
  | cons x _ => .some x

def headD {α : Type u} : List α → α → α
  | nil, d => d
  | cons x _, _ => x

def tail {α : Type u} : List α → List α
  | nil => nil
  | cons _ xs => xs

def isEmpty {α : Type u} : List α → Bool
  | nil => true
  | cons _ _ => false

theorem nil_ne_cons {α : Type u} {x : α} {xs : List α} : nil ≠ cons x xs :=
  fun h => Bool.true_ne_false (congrArg isEmpty h)

theorem cons_ne_nil {α : Type u} {x : α} {xs : List α} : cons x xs ≠ nil :=
  fun h => Bool.false_ne_true (congrArg isEmpty h)

theorem cons.inj {α : Type u} {x y : α} {xs ys : List α} (h : cons x xs = cons y ys) : x = y ∧ xs = ys :=
  ⟨congrArg (fun l => headD l x) h, congrArg tail h⟩

instance decEq {α : Type u} [DecidableEq α] : (xs ys : List α) → Decidable (xs = ys)
  | nil, nil => Decidable.isTrue rfl
  | nil, cons _ _ => Decidable.isFalse nil_ne_cons
  | cons _ _, nil => Decidable.isFalse cons_ne_nil
  | cons x xs, cons y ys =>
    if hx : x = y then
      match decEq xs ys with
      | Decidable.isTrue h => Decidable.isTrue (Eq.subst (motive := fun z => cons x xs = cons z ys) hx (congrArg (cons x) h))
      | Decidable.isFalse h => Decidable.isFalse (fun e => h (cons.inj e).2)
    else Decidable.isFalse (fun e => hx (cons.inj e).1)

theorem nil_append {α : Type u} (xs : List α) : [] ++ xs = xs := rfl

theorem cons_append {α : Type u} (x : α) (xs ys : List α) : (x :: xs) ++ ys = x :: (xs ++ ys) := rfl

theorem append_nil {α : Type u} : (xs : List α) → xs ++ [] = xs
  | nil => rfl
  | cons x xs => congrArg (cons x) (append_nil xs)

theorem append_assoc {α : Type u} : (xs ys zs : List α) → (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | nil, _, _ => rfl
  | cons x xs, ys, zs => congrArg (cons x) (append_assoc xs ys zs)

theorem length_append {α : Type u} : (xs ys : List α) → (xs ++ ys).length = xs.length + ys.length
  | nil, ys => Eq.symm (Nat.zero_add ys.length)
  | cons _ xs, ys =>
    Eq.trans (congrArg Nat.succ (length_append xs ys)) (Eq.symm (Nat.succ_add xs.length ys.length))

theorem map_append {α : Type u} {β : Type v} (f : α → β) :
    (xs ys : List α) → map f (xs ++ ys) = map f xs ++ map f ys
  | nil, _ => rfl
  | cons x xs, ys => congrArg (cons (f x)) (map_append f xs ys)

theorem length_map {α : Type u} {β : Type v} (f : α → β) : (xs : List α) → (map f xs).length = xs.length
  | nil => rfl
  | cons _ xs => congrArg Nat.succ (length_map f xs)

theorem length_nil {α : Type u} : (nil : List α).length = 0 := rfl

theorem length_cons {α : Type u} (x : α) (xs : List α) : (x :: xs).length = xs.length + 1 := rfl

theorem map_nil {α : Type u} {β : Type v} (f : α → β) : map f nil = nil := rfl

theorem map_cons {α : Type u} {β : Type v} (f : α → β) (x : α) (xs : List α) : map f (x :: xs) = f x :: map f xs := rfl

attribute [simp] nil_append cons_append append_nil append_assoc length_append map_append length_map
  length_nil length_cons map_nil map_cons

/-- `a ∈ l`: `a` is an element of `l`. -/
inductive Mem {α : Type u} (a : α) : List α → Prop where
  | head (as : List α) : Mem a (cons a as)
  | tail (b : α) {as : List α} : Mem a as → Mem a (cons b as)

/-- The element at position `n`, if any. -/
def get? {α : Type u} : List α → Nat → Option α
  | nil, _ => .none
  | cons a _, 0 => .some a
  | cons _ as, n + 1 => get? as n

theorem get?_nil {α : Type u} (n : Nat) : get? (nil : List α) n = .none := rfl

theorem get?_cons_zero {α : Type u} (a : α) (as : List α) : get? (cons a as) 0 = .some a := rfl

theorem get?_cons_succ {α : Type u} (a : α) (as : List α) (n : Nat) : get? (cons a as) (n + 1) = get? as n := rfl

/-- An element found by `get?` is a member. -/
theorem mem_of_get? {α : Type u} {a : α} : (l : List α) → (n : Nat) → get? l n = .some a → Mem a l
  | nil, _, h => absurd h Option.none_ne_some
  | cons b _, 0, h => Eq.subst (motive := fun x => Mem a (cons x _)) (Option.some.inj (Eq.symm h)) (Mem.head _)
  | cons b as, n + 1, h => Mem.tail b (mem_of_get? as n h)

theorem get?_map {α : Type u} {β : Type v} (f : α → β) :
    (l : List α) → (n : Nat) → get? (map f l) n = Option.map f (get? l n)
  | nil, _ => rfl
  | cons _ _, 0 => rfl
  | cons _ as, n + 1 => get?_map f as n

/-! ### Folds, filters, prefixes, zips and searches

Defined as in Lean core (`Init/Prelude.lean`, `Init/Data/List/Basic.lean`),
with Lean's names for the lemmas; membership is `Mem a l` (there is no
`∈` notation). -/

/-- `foldl f init [a, b, c] = f (f (f init a) b) c`. -/
def foldl {α : Type u} {β : Type v} (f : α → β → α) : (init : α) → List β → α
  | a, nil => a
  | a, cons b l => foldl f (f a b) l

/-- `foldr f init [a, b, c] = f a (f b (f c init))`. -/
def foldr {α : Type u} {β : Type v} (f : α → β → β) (init : β) : List α → β
  | nil => init
  | cons a l => f a (foldr f init l)

/-- The elements of a list that satisfy `p`, in order. -/
def filter {α : Type u} (p : α → Bool) : List α → List α
  | nil => nil
  | cons a as => match p a with
    | true => cons a (filter p as)
    | false => filter p as

/-- The first `n` elements (all of them if there are fewer). -/
def take {α : Type u} : Nat → List α → List α
  | 0, _ => nil
  | _ + 1, nil => nil
  | n + 1, cons a as => cons a (take n as)

/-- The list without its first `n` elements. -/
def drop {α : Type u} : Nat → List α → List α
  | 0, as => as
  | _ + 1, nil => nil
  | n + 1, cons _ as => drop n as

/-- `f` applied to the elements at the same position, up to the shorter
length. -/
def zipWith {α : Type u} {β : Type v} {γ : Type w} (f : α → β → γ) : List α → List β → List γ
  | cons x xs, cons y ys => cons (f x y) (zipWith f xs ys)
  | _, _ => nil

/-- The pairs of elements at the same position, up to the shorter length. -/
def zip {α : Type u} {β : Type v} : List α → List β → List (α × β) := zipWith Prod.mk

/-- Does some element satisfy `p`? -/
def any {α : Type u} : List α → (α → Bool) → Bool
  | nil, _ => false
  | cons h t, p => p h || any t p

/-- Do all elements satisfy `p`? -/
def all {α : Type u} : List α → (α → Bool) → Bool
  | nil, _ => true
  | cons h t, p => p h && all t p

/-- The first element satisfying `p`, if any. -/
def find? {α : Type u} (p : α → Bool) : List α → Option α
  | nil => .none
  | cons a as => match p a with
    | true => .some a
    | false => find? p as

/-! #### Membership -/

theorem not_mem_nil {α : Type u} (a : α) : ¬Mem a nil :=
  fun h => Mem.rec (motive := fun l _ => l = nil → False) (fun _ e => cons_ne_nil e) (fun _ _ _ _ e => cons_ne_nil e) h rfl

theorem mem_cons {α : Type u} {a b : α} {l : List α} : Mem a (cons b l) ↔ a = b ∨ Mem a l :=
  ⟨fun h => Mem.rec (motive := fun l' _ => l' = cons b l → a = b ∨ Mem a l)
      (fun _ e => Or.inl (cons.inj e).1)
      (fun _ _ h' _ e => Or.inr (Eq.subst (motive := fun t => Mem a t) (cons.inj e).2 h')) h rfl,
   fun h => Or.elim h (fun e => Eq.subst (motive := fun t => Mem a (cons t l)) e (Mem.head l)) (fun h' => Mem.tail b h')⟩

theorem mem_cons_self {α : Type u} (a : α) (l : List α) : Mem a (cons a l) := Mem.head l

/-! #### Folds -/

theorem foldl_nil {α : Type u} {β : Type v} (f : α → β → α) (b : α) : foldl f b nil = b := rfl

theorem foldl_cons {α : Type u} {β : Type v} (f : α → β → α) (b : α) (a : β) (l : List β) :
    foldl f b (cons a l) = foldl f (f b a) l := rfl

theorem foldr_nil {α : Type u} {β : Type v} (f : α → β → β) (b : β) : foldr f b nil = b := rfl

theorem foldr_cons {α : Type u} {β : Type v} (f : α → β → β) (b : β) (a : α) (l : List α) :
    foldr f b (cons a l) = f a (foldr f b l) := rfl

theorem foldl_append {α : Type u} {β : Type v} (f : β → α → β) :
    (b : β) → (l l' : List α) → foldl f b (l ++ l') = foldl f (foldl f b l) l'
  | _, nil, _ => rfl
  | b, cons a l, l' => foldl_append f (f b a) l l'

theorem foldr_append {α : Type u} {β : Type v} (f : α → β → β) (b : β) :
    (l l' : List α) → foldr f b (l ++ l') = foldr f (foldr f b l') l
  | nil, _ => rfl
  | cons a l, l' => congrArg (f a) (foldr_append f b l l')

/-! #### `filter` -/

theorem filter_nil {α : Type u} (p : α → Bool) : filter p nil = nil := rfl

theorem filter_cons_of_pos {α : Type u} {p : α → Bool} {a : α} {l : List α} (pa : p a = true) :
    filter p (cons a l) = cons a (filter p l) :=
  Eq.subst (motive := fun b => (match b with | true => cons a (filter p l) | false => filter p l) = cons a (filter p l))
    (Eq.symm pa) rfl

theorem filter_cons_of_neg {α : Type u} {p : α → Bool} {a : α} {l : List α} (pa : ¬p a = true) :
    filter p (cons a l) = filter p l :=
  Bool.rec (motive := fun b => p a = b → filter p (cons a l) = filter p l)
    (fun e => Eq.subst (motive := fun b => (match b with | true => cons a (filter p l) | false => filter p l) = filter p l)
      (Eq.symm e) rfl)
    (fun e => absurd e pa) (p a) rfl

theorem filter_cons {α : Type u} (x : α) (xs : List α) (p : α → Bool) :
    filter p (cons x xs) = if p x = true then cons x (filter p xs) else filter p xs :=
  Decidable.byCases (p := p x = true)
    (fun h => Eq.trans (filter_cons_of_pos h) (Eq.symm (if_pos h)))
    (fun h => Eq.trans (filter_cons_of_neg h) (Eq.symm (if_neg h)))

theorem filter_append {α : Type u} (p : α → Bool) :
    (l l' : List α) → filter p (l ++ l') = filter p l ++ filter p l'
  | nil, _ => rfl
  | cons a l, l' =>
    Decidable.byCases (p := p a = true)
      (fun h => Eq.trans (filter_cons_of_pos h)
        (Eq.trans (congrArg (cons a) (filter_append p l l'))
          (congrArg (· ++ filter p l') (Eq.symm (filter_cons_of_pos h)))))
      (fun h => Eq.trans (filter_cons_of_neg h)
        (Eq.trans (filter_append p l l')
          (congrArg (· ++ filter p l') (Eq.symm (filter_cons_of_neg h)))))

theorem length_filter_le {α : Type u} (p : α → Bool) : (l : List α) → (filter p l).length ≤ l.length
  | nil => Nat.le_refl 0
  | cons a l =>
    Decidable.byCases (p := p a = true)
      (fun h => Eq.subst (motive := fun t => length t ≤ l.length + 1) (Eq.symm (filter_cons_of_pos h))
        (Nat.succ_le_succ (length_filter_le p l)))
      (fun h => Eq.subst (motive := fun t => length t ≤ l.length + 1) (Eq.symm (filter_cons_of_neg h))
        (Nat.le_trans (length_filter_le p l) (Nat.le_succ l.length)))

theorem mem_filter {α : Type u} {p : α → Bool} {x : α} : {as : List α} → (Mem x (filter p as) ↔ Mem x as ∧ p x = true)
  | nil => ⟨fun h => absurd h (not_mem_nil x), fun h => absurd h.1 (not_mem_nil x)⟩
  | cons a l =>
    Decidable.byCases (p := p a = true)
      (fun pa =>
        let e := congrArg (Mem x) (filter_cons_of_pos (l := l) pa)
        ⟨fun h => Or.elim (Iff.mp mem_cons (Eq.mp e h))
            (fun hx => ⟨Iff.mpr mem_cons (Or.inl hx), Eq.subst (motive := fun t => p t = true) (Eq.symm hx) pa⟩)
            (fun h' => ⟨Mem.tail a ((mem_filter (as := l)).mp h').1, ((mem_filter (as := l)).mp h').2⟩),
         fun h => Eq.mpr e (Or.elim (Iff.mp mem_cons h.1)
            (fun hx => Iff.mpr mem_cons (Or.inl hx))
            (fun h' => Mem.tail a ((mem_filter (as := l)).mpr ⟨h', h.2⟩)))⟩)
      (fun pa =>
        let e := congrArg (Mem x) (filter_cons_of_neg (l := l) pa)
        ⟨fun h => ⟨Mem.tail a ((mem_filter (as := l)).mp (Eq.mp e h)).1, ((mem_filter (as := l)).mp (Eq.mp e h)).2⟩,
         fun h => Eq.mpr e (Or.elim (Iff.mp mem_cons h.1)
            (fun hx => absurd (Eq.subst (motive := fun t => p t = true) hx h.2) pa)
            (fun h' => (mem_filter (as := l)).mpr ⟨h', h.2⟩))⟩)

/-! #### `take` and `drop` -/

theorem take_nil {α : Type u} : (i : Nat) → take i (nil : List α) = nil
  | 0 => rfl
  | _ + 1 => rfl

theorem take_zero {α : Type u} (l : List α) : take 0 l = nil := rfl

theorem take_succ_cons {α : Type u} (a : α) (as : List α) (i : Nat) : take (i + 1) (cons a as) = cons a (take i as) := rfl

theorem drop_nil {α : Type u} : (i : Nat) → drop i (nil : List α) = nil
  | 0 => rfl
  | _ + 1 => rfl

theorem drop_zero {α : Type u} (l : List α) : drop 0 l = l := rfl

theorem drop_succ_cons {α : Type u} (a : α) (l : List α) (n : Nat) : drop (n + 1) (cons a l) = drop n l := rfl

theorem take_append_drop {α : Type u} : (n : Nat) → (l : List α) → take n l ++ drop n l = l
  | 0, _ => rfl
  | _ + 1, nil => rfl
  | n + 1, cons a l => congrArg (cons a) (take_append_drop n l)

theorem length_take {α : Type u} : (i : Nat) → (l : List α) → (take i l).length = Nat.min i l.length
  | 0, l => Eq.symm (Nat.zero_min l.length)
  | i + 1, nil => Eq.symm (Nat.min_zero (i + 1))
  | i + 1, cons _ l => Eq.trans (congrArg Nat.succ (length_take i l)) (Eq.symm (Nat.succ_min_succ i l.length))

theorem length_drop {α : Type u} : (i : Nat) → (l : List α) → (drop i l).length = l.length - i
  | 0, _ => rfl
  | _ + 1, nil => Eq.symm (Nat.sub_eq_zero_of_le (Nat.zero_le _))
  | i + 1, cons _ l => Eq.trans (length_drop i l) (Eq.symm (Nat.succ_sub_succ l.length i))

/-! #### `zipWith` and `zip` -/

theorem zipWith_nil_left {α : Type u} {β : Type v} {γ : Type w} (f : α → β → γ) (l : List β) :
    zipWith f nil l = nil := rfl

theorem zipWith_nil_right {α : Type u} {β : Type v} {γ : Type w} (f : α → β → γ) : (l : List α) →
    zipWith f l nil = nil
  | nil => rfl
  | cons _ _ => rfl

theorem zipWith_cons_cons {α : Type u} {β : Type v} {γ : Type w} (f : α → β → γ) (a : α) (as : List α)
    (b : β) (bs : List β) : zipWith f (cons a as) (cons b bs) = cons (f a b) (zipWith f as bs) := rfl

theorem length_zipWith {α : Type u} {β : Type v} {γ : Type w} (f : α → β → γ) :
    (l₁ : List α) → (l₂ : List β) → (zipWith f l₁ l₂).length = Nat.min l₁.length l₂.length
  | nil, l₂ => Eq.symm (Nat.zero_min l₂.length)
  | cons _ l₁, nil => Eq.symm (Nat.min_zero (l₁.length + 1))
  | cons _ l₁, cons _ l₂ =>
    Eq.trans (congrArg Nat.succ (length_zipWith f l₁ l₂)) (Eq.symm (Nat.succ_min_succ l₁.length l₂.length))

theorem zip_nil_left {α : Type u} {β : Type v} (l : List β) : zip (nil : List α) l = nil := rfl

theorem zip_nil_right {α : Type u} {β : Type v} (l : List α) : zip l (nil : List β) = nil :=
  zipWith_nil_right Prod.mk l

theorem zip_cons_cons {α : Type u} {β : Type v} (a : α) (as : List α) (b : β) (bs : List β) :
    zip (cons a as) (cons b bs) = cons (a, b) (zip as bs) := rfl

theorem length_zip {α : Type u} {β : Type v} (l₁ : List α) (l₂ : List β) :
    (zip l₁ l₂).length = Nat.min l₁.length l₂.length :=
  length_zipWith Prod.mk l₁ l₂

/-! #### `reverse` -/

theorem reverse_nil {α : Type u} : reverse (nil : List α) = nil := rfl

theorem reverseAux_eq {α : Type u} : (as bs : List α) → reverseAux as bs = reverse as ++ bs
  | nil, _ => rfl
  | cons a as, bs =>
    Eq.trans (reverseAux_eq as (cons a bs))
      (Eq.trans (Eq.symm (append_assoc (reverse as) (cons a nil) bs))
        (congrArg (· ++ bs) (Eq.symm (reverseAux_eq as (cons a nil)))))

theorem reverse_cons {α : Type u} (a : α) (as : List α) : reverse (cons a as) = reverse as ++ cons a nil :=
  reverseAux_eq as (cons a nil)

theorem reverse_append {α : Type u} : (as bs : List α) → reverse (as ++ bs) = reverse bs ++ reverse as
  | nil, bs => Eq.symm (append_nil (reverse bs))
  | cons a as, bs =>
    Eq.trans (reverse_cons a (as ++ bs))
      (Eq.trans (congrArg (· ++ cons a nil) (reverse_append as bs))
        (Eq.trans (append_assoc (reverse bs) (reverse as) (cons a nil))
          (congrArg (reverse bs ++ ·) (Eq.symm (reverse_cons a as)))))

theorem reverse_reverse {α : Type u} : (as : List α) → reverse (reverse as) = as
  | nil => rfl
  | cons a as =>
    Eq.trans (congrArg reverse (reverse_cons a as))
      (Eq.trans (reverse_append (reverse as) (cons a nil))
        (congrArg (cons a) (reverse_reverse as)))

theorem length_reverse {α : Type u} : (as : List α) → (reverse as).length = as.length
  | nil => rfl
  | cons a as =>
    Eq.trans (congrArg length (reverse_cons a as))
      (Eq.trans (length_append (reverse as) (cons a nil)) (congrArg Nat.succ (length_reverse as)))

/-! #### `any` and `all` -/

theorem any_nil {α : Type u} (p : α → Bool) : any nil p = false := rfl

theorem any_cons {α : Type u} (p : α → Bool) (a : α) (l : List α) : any (cons a l) p = (p a || any l p) := rfl

theorem all_nil {α : Type u} (p : α → Bool) : all nil p = true := rfl

theorem all_cons {α : Type u} (p : α → Bool) (a : α) (l : List α) : all (cons a l) p = (p a && all l p) := rfl

theorem all_eq_true {α : Type u} {p : α → Bool} : {l : List α} → (all l p = true ↔ ∀ x, Mem x l → p x = true)
  | nil => ⟨fun _ x h => absurd h (not_mem_nil x), fun _ => rfl⟩
  | cons a l =>
    Bool.rec (motive := fun b => p a = b → (all (cons a l) p = true ↔ ∀ x, Mem x (cons a l) → p x = true))
      (fun e =>
        let c : all (cons a l) p = false := congrArg (· && all l p) e
        ⟨fun h => absurd (Eq.trans (Eq.symm h) c) Bool.true_ne_false,
         fun h => absurd (Eq.trans (Eq.symm (h a (Mem.head l))) e) Bool.true_ne_false⟩)
      (fun e =>
        let c : all (cons a l) p = all l p := congrArg (· && all l p) e
        ⟨fun h x hx => Or.elim (Iff.mp mem_cons hx)
            (fun hxa => Eq.trans (congrArg p hxa) e)
            (fun h' => (all_eq_true (l := l)).mp (Eq.trans (Eq.symm c) h) x h'),
         fun h => Eq.trans c ((all_eq_true (l := l)).mpr (fun x hx => h x (Mem.tail a hx)))⟩)
      (p a) rfl

theorem any_eq_true {α : Type u} {p : α → Bool} : {l : List α} → (any l p = true ↔ ∃ x, Mem x l ∧ p x = true)
  | nil => ⟨fun h => absurd h Bool.false_ne_true, fun ⟨x, hx, _⟩ => absurd hx (not_mem_nil x)⟩
  | cons a l =>
    Bool.rec (motive := fun b => p a = b → (any (cons a l) p = true ↔ ∃ x, Mem x (cons a l) ∧ p x = true))
      (fun e =>
        let c : any (cons a l) p = any l p := congrArg (· || any l p) e
        ⟨fun h => Exists.elim ((any_eq_true (l := l)).mp (Eq.trans (Eq.symm c) h))
            (fun x hx => ⟨x, Mem.tail a hx.1, hx.2⟩),
         fun ⟨x, hx, px⟩ => Eq.trans c ((any_eq_true (l := l)).mpr
            (Or.elim (Iff.mp mem_cons hx)
              (fun hxa => absurd (Eq.trans (Eq.symm px) (Eq.trans (congrArg p hxa) e)) Bool.true_ne_false)
              (fun h' => ⟨x, h', px⟩)))⟩)
      (fun e => ⟨fun _ => ⟨a, Mem.head l, e⟩, fun _ => congrArg (· || any l p) e⟩)
      (p a) rfl

/-! #### `find?` -/

theorem find?_nil {α : Type u} (p : α → Bool) : find? p nil = .none := rfl

theorem find?_cons_of_pos {α : Type u} {p : α → Bool} {a : α} (l : List α) (h : p a = true) :
    find? p (cons a l) = .some a :=
  Eq.subst (motive := fun b => ((match b with | true => Option.some a | false => find? p l) : Option α) = Option.some a)
    (Eq.symm h) rfl

theorem find?_cons_of_neg {α : Type u} {p : α → Bool} {a : α} (l : List α) (h : ¬p a = true) :
    find? p (cons a l) = find? p l :=
  Bool.rec (motive := fun b => p a = b → find? p (cons a l) = find? p l)
    (fun e => Eq.subst (motive := fun b => ((match b with | true => Option.some a | false => find? p l) : Option α) = find? p l)
      (Eq.symm e) rfl)
    (fun e => absurd e h) (p a) rfl

theorem find?_some {α : Type u} {p : α → Bool} {a : α} : {l : List α} → find? p l = .some a → p a = true
  | nil, h => absurd h Option.none_ne_some
  | cons b l, h =>
    Decidable.byCases (p := p b = true)
      (fun pb => Eq.subst (motive := fun t => p t = true)
        (Option.some.inj (Eq.trans (Eq.symm (find?_cons_of_pos l pb)) h)) pb)
      (fun pb => find?_some (l := l) (Eq.trans (Eq.symm (find?_cons_of_neg l pb)) h))

theorem mem_of_find?_eq_some {α : Type u} {p : α → Bool} {a : α} : {l : List α} → find? p l = .some a → Mem a l
  | nil, h => absurd h Option.none_ne_some
  | cons b l, h =>
    Decidable.byCases (p := p b = true)
      (fun pb => Eq.subst (motive := fun t => Mem t (cons b l))
        (Option.some.inj (Eq.trans (Eq.symm (find?_cons_of_pos l pb)) h)) (Mem.head l))
      (fun pb => Mem.tail b (mem_of_find?_eq_some (l := l) (Eq.trans (Eq.symm (find?_cons_of_neg l pb)) h)))

attribute [simp] foldl_nil foldl_cons foldr_nil foldr_cons foldl_append foldr_append filter_nil filter_cons_of_pos
  filter_cons_of_neg filter_append mem_filter take_nil take_zero take_succ_cons drop_nil drop_zero drop_succ_cons
  take_append_drop length_take length_drop zipWith_nil_left zipWith_nil_right zipWith_cons_cons length_zipWith
  zip_nil_left zip_nil_right zip_cons_cons length_zip reverse_nil reverse_append reverse_reverse length_reverse
  any_nil any_cons all_nil all_cons all_eq_true any_eq_true find?_nil find?_cons_of_pos find?_cons_of_neg

example : filter (fun n => Nat.ble 2 n) [1, 2, 3] = [2, 3] := rfl
example : take 2 [1, 2, 3] = [1, 2] := rfl
example : drop 2 [1, 2, 3] = [3] := rfl
example : zip [1, 2, 3] [true, false] = [(1, true), (2, false)] := rfl
example : foldr (· + ·) 0 [1, 2, 3] = 6 := rfl
example : foldl (· + ·) 0 [1, 2, 3] = 6 := rfl
example : reverse [1, 2, 3] = [3, 2, 1] := rfl
example : all [1, 2, 3] (fun n => Nat.ble 1 n) = true := rfl
example : any [1, 2, 3] (fun n => Nat.beq n 4) = false := rfl
example : find? (fun n => Nat.ble 2 n) [1, 2, 3] = .some 2 := rfl

example : [1, 2] ++ [3] = [1, 2, 3] := rfl
example : length [1, 2, 3] = 3 := rfl

end List

/-! ## Characters and strings

A `Char` is a Unicode scalar value with a proof of validity, a `String` a
list of characters. These are exactly the shapes the kernel requires for
string literals (DESIGN.md §9b); the elaborator writes a literal `"hi"` as
`String.mk [Char.mk 104 (Eq.refl true), Char.mk 105 (Eq.refl true)]` and
`'a'` as `Char.mk 97 (Eq.refl true)`. -/

namespace Nat

/-- `n < 0xD800 ∨ (0xE000 ≤ n ∧ n < 0x110000)`, as a Boolean equation, so
that for a literal code point the proof is `Eq.refl true`. -/
def isValidChar (n : Nat) : Prop :=
  @Eq Bool
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) Bool.false (Nat.ble (Nat.succ n) 1114112) (Nat.ble 57344 n))
      Bool.true
      (Nat.ble (Nat.succ n) 55296))
    Bool.true

end Nat

structure Char where
  val : Nat
  valid : Nat.isValidChar val

namespace Char

def toNat (c : Char) : Nat := c.val

theorem ext : (c d : Char) → c.val = d.val → c = d
  | ⟨v, hv⟩, ⟨_, hw⟩, h =>
    Eq.subst (motive := fun x => (hx : Nat.isValidChar x) → Char.mk v hv = Char.mk x hx) h (fun _ => rfl) hw

instance decEq (c d : Char) : Decidable (c = d) :=
  match Nat.decEq c.val d.val with
  | Decidable.isTrue h => Decidable.isTrue (ext c d h)
  | Decidable.isFalse h => Decidable.isFalse (fun e => h (congrArg Char.val e))

end Char

structure String where
  data : List Char

namespace String

def length (s : String) : Nat := s.data.length

def append (s t : String) : String := ⟨s.data ++ t.data⟩

instance instAppend : Append String := ⟨String.append⟩

def push (s : String) (c : Char) : String := ⟨s.data ++ [c]⟩

def toList (s : String) : List Char := s.data

theorem ext : (s t : String) → s.data = t.data → s = t
  | ⟨_⟩, ⟨_⟩, h => congrArg String.mk h

instance decEq (s t : String) : Decidable (s = t) :=
  match List.decEq s.data t.data with
  | Decidable.isTrue h => Decidable.isTrue (ext s t h)
  | Decidable.isFalse h => Decidable.isFalse (fun e => h (congrArg String.data e))

end String

/-! ## `for` loops

`for x in xs do …` in a `do` block is `ForIn.forIn xs init (fun x s => …)`
(Lean's `ForIn`): the body returns `ForInStep.yield s` to go on with the
state `s` and `ForInStep.done s` to stop (`break`, or an early `return`).
Instances: lists and the ranges `[a:b]`, `[:b]`, `[a:b:s]`. -/

/-- The result of one iteration of a `for` loop's body. -/
inductive ForInStep (α : Type u) where
  /-- Stop the loop with this state. -/
  | done : α → ForInStep α
  /-- Go on with this state. -/
  | yield : α → ForInStep α

universe u₁ u₂

universe u₁ u₂

/-- `ρ` is a collection of elements of `α` that `for` can iterate over in
the monad `m`. -/
class ForIn (m : Type u₁ → Type u₂) (ρ : Type u) (α : outParam (Type v)) where
  forIn {β : Type u₁} (x : ρ) (b : β) (f : α → β → m (ForInStep β)) : m β

export ForIn (forIn)

/-- The loop of `List.forIn`. -/
def List.forIn.loop {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (f : α → β → m (ForInStep β)) :
    List α → β → m β
  | [], b => pure (f := m) b
  | a :: as, b => bind (m := m) (f a b) (fun (r : ForInStep β) => match r with
    | ForInStep.done b => pure (f := m) b
    | ForInStep.yield b => List.forIn.loop f as b)

/-- Iterate over the elements of a list, in order. -/
def List.forIn {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (as : List α) (init : β)
    (f : α → β → m (ForInStep β)) : m β :=
  List.forIn.loop f as init

instance List.instForIn {α : Type u} {m : Type v → Type w} [Monad m] : ForIn m (List α) α where
  forIn := List.forIn

/-- The ranges of `for` loops: `[a:b]` is the numbers `a, a + 1, …` below
`b`, `[a:b:s]` steps by `s`, `[:b]` starts at `0`. (Lean's
`Std.Legacy.Range`, without its proof that the step is positive: a step of
`0` repeats `start` at most `stop` times.) -/
structure Std.Legacy.Range where
  start : Nat := 0
  stop : Nat
  step : Nat := 1

/-- The loop of `Std.Legacy.Range.forIn`, with fuel `fuel`. -/
def Std.Legacy.Range.forIn.loop {β : Type u} {m : Type u → Type v} [Monad m] (f : Nat → β → m (ForInStep β))
    (stop step : Nat) : Nat → Nat → β → m β
  | 0, _, b => pure (f := m) b
  | fuel + 1, i, b =>
    if i < stop then
      bind (m := m) (f i b) (fun (r : ForInStep β) => match r with
        | ForInStep.done b => pure (f := m) b
        | ForInStep.yield b => Std.Legacy.Range.forIn.loop f stop step fuel (i + step) b)
    else pure (f := m) b

/-- Iterate over `start, start + step, …` below `stop`. -/
def Std.Legacy.Range.forIn {β : Type u} {m : Type u → Type v} [Monad m] (r : Std.Legacy.Range) (init : β)
    (f : Nat → β → m (ForInStep β)) : m β :=
  Std.Legacy.Range.forIn.loop f r.stop r.step r.stop r.start init

instance Std.Legacy.Range.instForIn {m : Type u → Type v} [Monad m] : ForIn m Std.Legacy.Range Nat where
  forIn := Std.Legacy.Range.forIn
