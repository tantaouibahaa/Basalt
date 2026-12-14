-- Tactic combinators and goal management.

example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor <;> assumption

example (p q r : Prop) (hp : p) (hq : q) (hr : r) : (p ∧ q) ∧ r := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  all_goals assumption

example (p : Prop) (hp : p) : p ∧ True := by
  constructor
  any_goals exact hp
  trivial

example (p q : Prop) (hq : q) : p ∨ q := by
  first
  | exact Or.inl (by assumption)
  | exact Or.inr hq

example (p : Prop) (hp : p) : p := by
  try contradiction
  exact hp

example : True ∧ True ∧ True := by
  repeat constructor

example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  case right => exact hq
  case left => exact hp

example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  next => exact hp
  next => exact hq

example (n : Nat) : n = n := by
  cases n
  · rfl
  · rfl

example (a b : Nat) (h : a = b) : b = a := by
  (symm; exact h)

example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  apply And.intro
  · exact hp
  · exact hq

example : ∃ n : Nat, n + 2 = 5 := by
  refine ⟨3, ?_⟩
  rfl

example (f : Nat → Nat) (h : ∀ x, f x = x) : f (f 2) = 2 := by
  rw [h, h]

example (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c := by
  calc a = b := h1
    _ = c := h2

example (a b : Nat) (h : a = b) : a + 0 = b := by
  change a = b
  exact h

example (x : Nat) (h : x = 2) : x + x = 4 := by
  subst h
  rfl

example (x y : Nat) (h1 : x = y) (h2 : y = 3) : x = 3 := by
  rw [h1]
  exact h2

example (x y : Nat) (h1 : x = y) (h2 : x = 3) : y = 3 := by
  rw [h1] at h2
  exact h2

example (x : Nat) (h : 0 + x = 5) : x = 5 := by
  simp at h
  exact h

example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  simp [*]

example (x : Nat) (h : x = 5) : x + 0 = 5 := by
  simp only [Nat.add_zero]
  exact h

example (n : Nat) : n + 0 = n := by simp

example (xs : List Nat) : (xs ++ []).length = xs.length := by simp

example (p : Prop) (h : p) : p ∧ p := by
  exact ⟨h, h⟩

example (a b : Nat) : a + b = b + a := by
  revert a
  intro a
  exact Nat.add_comm a b

example (a b : Nat) (h : a = b) (junk : 1 = 1) : a = b := by
  clear junk
  exact h
