theorem and_swap (p q : Prop) : p ∧ q → q ∧ p := by
  intro ⟨hp, hq⟩
  exact ⟨hq, hp⟩

theorem or_swap (p q : Prop) : p ∨ q → q ∨ p := by
  intro h
  cases h with
  | inl hp => exact Or.inr hp
  | inr hq => exact Or.inl hq

theorem imp_trans (p q r : Prop) (hpq : p → q) (hqr : q → r) : p → r := by
  intro hp
  apply hqr
  apply hpq
  exact hp

theorem constructor_example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  · exact hp
  · exact hq

theorem bullets (a b : Nat) (h : a = b) : b = a ∧ a = a := by
  refine ⟨?_, ?_⟩
  · rw [h]
  · rfl

theorem first_try (n : Nat) : n + 0 = n := by
  first
  | rfl
  | simp
  try omega

theorem all_goals_example (p : Prop) (hp : p) : p ∧ p := by
  constructor
  all_goals exact hp

theorem have_show (a b : Nat) (h : a = b) : b = a := by
  have h' : b = a := h.symm
  show b = a
  exact h'

theorem rw_at (a b c : Nat) (h₁ : a = b) (h₂ : a = c) : b = c := by
  rw [h₁] at h₂
  exact h₂

theorem simp_at (xs : List Nat) (h : xs ++ [] = [1]) : xs = [1] := by
  simp at h
  exact h

theorem rev_rw (a b : Nat) (h : a = b) (p : Nat → Prop) (hb : p b) : p a := by
  rw [← h] at hb
  rw [h]
  exact hb

example : 2 + 2 = 4 := by exact?
example : ∀ n : Nat, n = n := by intro n; rfl
example (p q : Prop) (hp : p) : p ∨ q := by
  repeat (first | exact Or.inl hp | constructor)
