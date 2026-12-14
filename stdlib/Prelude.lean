/-!
# Prelude

The basic library, in surface syntax. Every declaration here is
elaborated by `elab` and checked by the kernel.

Design notes:
* Numerals are `Nat` literals (no `OfNat` yet).
* The arithmetic operations `Nat.add`, `Nat.pred`, `Nat.sub`, `Nat.mul`
  and `Nat.pow` recurse on their *second* argument and elaborate exactly
  to the kernel's reference bodies (DESIGN.md §9a), so the kernel
  accelerates them on literals with GMP. Their base cases are written
  with `Nat.zero` (a literal `0` would not be the reference body).
* Proofs are term-mode (`by` is not implemented yet): induction is
  structural recursion on the proof's own function.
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

structure Prod (α : Type u) (β : Type v) where
  mk ::
  fst : α
  snd : β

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

end Option

/-! ## Natural numbers -/

inductive Nat where
  | zero : Nat
  | succ (n : Nat) : Nat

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

/-! ### Computation on literals (kernel GMP acceleration) -/

example : 2 + 3 = 5 := rfl
example : 100000 * 100000 = 10000000000 := rfl
example : 2 ^ 64 = 18446744073709551616 := rfl
example : 10 - 20 = 0 := rfl
example : pred 0 = 0 := rfl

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

def head? {α : Type u} : List α → Option α
  | nil => .none
  | cons x _ => .some x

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

example : [1, 2] ++ [3] = [1, 2, 3] := rfl
example : length [1, 2, 3] = 3 := rfl

end List
