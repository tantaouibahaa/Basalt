-- Term elaboration: binders, implicit arguments, let/have/show, holes, ∃.

universe u

def id' {α : Sort u} (a : α) : α := a
def const' {α : Sort u} {β : Sort u} (a : α) (_ : β) : α := a

example : id' 5 = 5 := rfl
example : @id' Nat 5 = 5 := rfl
example : id' (α := Nat) 5 = 5 := rfl
example : const' 1 true = 1 := rfl
example : (fun x => x + 1) 2 = 3 := rfl
example : (fun (x : Nat) (y : Nat) => x * y) 3 4 = 12 := rfl
example : (· + 1) 4 = 5 := rfl
example : (let x := 3; x + x) = 6 := rfl
example : Nat := let f := fun (n : Nat) => n + 1; f (f 0)

def compose {α β γ : Type u} (g : β → γ) (f : α → β) : α → γ := fun x => g (f x)

example : compose (· + 1) (· * 2) 5 = 11 := rfl
example : (Nat.succ ∘ Nat.succ) 0 = 2 := rfl

theorem have_demo (p q : Prop) (hp : p) (hq : q) : p ∧ q :=
  have h1 : p := hp
  have h2 := hq
  ⟨h1, h2⟩

theorem show_demo (n : Nat) : n + 0 = n := show n + 0 = n from rfl

theorem exists_demo : ∃ n : Nat, n + n = 4 := ⟨2, rfl⟩

theorem exists_two : ∃ (a b : Nat), a + b = 3 := ⟨1, 2, rfl⟩

theorem forall_demo : ∀ n : Nat, n + 0 = n := fun _ => rfl

theorem implies_demo (p q r : Prop) : (p → q) → (q → r) → p → r := fun f g x => g (f x)

theorem and_swap (p q : Prop) : p ∧ q → q ∧ p := fun ⟨hp, hq⟩ => ⟨hq, hp⟩

theorem or_swap (p q : Prop) : p ∨ q → q ∨ p
  | .inl h => .inr h
  | .inr h => .inl h

theorem iff_demo (p : Prop) : p ↔ p := ⟨id' , id'⟩

theorem ne_demo : (1 : Nat) ≠ 2 := fun h => Nat.succ_ne_zero 0 (Eq.symm (Nat.succ.inj h))

theorem not_demo (p : Prop) (hp : p) : ¬¬p := fun hn => hn hp

theorem hole_demo : 2 + 2 = 4 := Eq.refl _

def arrow_types (α β : Type) (f : α → β) (a : α) : β := f a

def sortDemo : Type 1 := Type
def propDemo : Prop := True ∧ True
def sortU (α : Sort u) : Sort (max 1 u) := α → PUnit.{max 1 u}

example : Prop := ∀ (α : Type) (x : α), x = x

theorem ascription_demo : ((3 : Nat) + (4 : Nat) : Nat) = 7 := rfl

theorem calc_demo (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c :=
  calc a = b := h1
    _ = c := h2

theorem anon_ctor_nested : True ∧ True ∧ True := ⟨.intro, .intro, .intro⟩

def tuple3 : Nat × Nat × Nat := (1, 2, 3)
example : tuple3.2.1 = 2 := rfl

theorem strict_impl ⦃a b : Nat⦄ (h : a = b) : b = a := Eq.symm h

theorem use_strict : (2 : Nat) = 2 := strict_impl rfl
