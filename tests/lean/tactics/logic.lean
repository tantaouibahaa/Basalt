-- Propositional and first-order tautologies.

theorem and_swap (p q : Prop) : p ∧ q → q ∧ p := by
  intro ⟨hp, hq⟩
  exact ⟨hq, hp⟩

theorem or_swap (p q : Prop) : p ∨ q → q ∨ p := by
  intro h
  cases h with
  | inl hp => right; exact hp
  | inr hq => left; exact hq

theorem and_or_distrib (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  constructor
  · intro ⟨hp, hqr⟩
    cases hqr with
    | inl hq => exact Or.inl ⟨hp, hq⟩
    | inr hr => exact Or.inr ⟨hp, hr⟩
  · intro h
    rcases h with ⟨hp, hq⟩ | ⟨hp, hr⟩
    · exact ⟨hp, Or.inl hq⟩
    · exact ⟨hp, Or.inr hr⟩

theorem imp_trans (p q r : Prop) (hpq : p → q) (hqr : q → r) : p → r := by
  intro hp
  apply hqr
  apply hpq
  assumption

theorem not_not_intro (p : Prop) : p → ¬¬p := by
  intro hp hnp
  exact hnp hp

theorem contrapositive (p q : Prop) : (p → q) → ¬q → ¬p := by
  intro hpq hnq hp
  exact hnq (hpq hp)

theorem demorgan (p q : Prop) : ¬(p ∨ q) ↔ ¬p ∧ ¬q := by
  constructor
  · intro h
    exact ⟨fun hp => h (Or.inl hp), fun hq => h (Or.inr hq)⟩
  · intro ⟨hnp, hnq⟩ h
    cases h with
    | inl hp => exact hnp hp
    | inr hq => exact hnq hq

theorem exists_swap {α : Type} (p : α → α → Prop) : (∃ x y, p x y) → ∃ y x, p x y := by
  intro ⟨x, y, h⟩
  exact ⟨y, x, h⟩

theorem forall_and {α : Type} (p q : α → Prop) : (∀ x, p x ∧ q x) → (∀ x, p x) ∧ (∀ x, q x) := by
  intro h
  constructor
  · intro x; exact (h x).1
  · intro x; exact (h x).2

theorem exists_of_forall {α : Type} (a : α) (p : α → Prop) (h : ∀ x, p x) : ∃ x, p x := by
  exists a
  exact h a

theorem false_elim (p : Prop) (h : False) : p := by
  contradiction

theorem absurd' (p q : Prop) (hp : p) (hnp : ¬p) : q := by
  contradiction

theorem exfalso_demo (p : Prop) (hp : p) (hnp : ¬p) : 1 = 2 := by
  exfalso
  exact hnp hp

theorem iff_comm' (p q : Prop) : (p ↔ q) ↔ (q ↔ p) := by
  constructor <;> intro h <;> exact ⟨h.2, h.1⟩

theorem and_assoc' (p q r : Prop) : (p ∧ q) ∧ r → p ∧ (q ∧ r) := by
  intro ⟨⟨hp, hq⟩, hr⟩
  exact ⟨hp, hq, hr⟩

theorem or_assoc' (p q r : Prop) : (p ∨ q) ∨ r → p ∨ (q ∨ r) := by
  rintro ((hp | hq) | hr)
  · exact Or.inl hp
  · exact Or.inr (Or.inl hq)
  · exact Or.inr (Or.inr hr)

theorem em_dec (p : Prop) [Decidable p] : p ∨ ¬p := by
  by_cases h : p
  · left; exact h
  · right; exact h

theorem trivial_true : True := by trivial

theorem obtain_demo (p q : Prop) (h : p ∧ q) : q := by
  obtain ⟨_, hq⟩ := h
  exact hq

theorem have_demo (p q r : Prop) (hp : p) (hpq : p → q) (hqr : q → r) : r := by
  have hq : q := hpq hp
  have := hqr hq
  exact this

theorem suffices_demo (p q : Prop) (hp : p) (hpq : p → q) : q := by
  suffices h : p by exact hpq h
  exact hp

theorem show_demo (p : Prop) (hp : p) : p := by
  show p
  exact hp

theorem specialize_demo (p : Nat → Prop) (h : ∀ n, p n) : p 3 := by
  specialize h 3
  exact h
