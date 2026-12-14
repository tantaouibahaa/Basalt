theorem cases_two (p q r : Prop) (h : p ∨ q ∨ r) : r ∨ q ∨ p := by
  rcases h with hp | hq | hr
  · right; right; exact hp
  · right; left; exact hq
  · left; exact hr

theorem case_tags (n : Nat) : n = 0 ∨ n > 0 := by
  cases n
  case zero => left; rfl
  case succ m =>
    right
    exact Nat.succ_pos m

theorem next_tags (n : Nat) : n + 0 = n := by
  induction n
  next => rfl
  next k ih => simp

theorem gen (n m : Nat) (h : n = m) : m = n := by
  induction n generalizing m with
  | zero => exact h.symm
  | succ k ih => omega

theorem using_elim (n : Nat) : 0 ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih => exact Nat.zero_le n

theorem then_all (p q : Prop) (hp : p) (hq : q) : (p ∧ q) ∧ (p ∧ q) := by
  constructor <;> constructor <;> assumption

theorem simp_variants (xs : List Nat) (h : xs.length = 0) (h2 : True) : xs = [] := by
  simp only [List.length_eq_zero] at h
  simp [*, -List.map] at h2 ⊢
  simp_all
  exact h

theorem rw_many (a b c : Nat) (h₁ : a = b) (h₂ : b = c) (h₃ : a = 5) : c = 5 := by
  rw [← h₂, ← h₁] at *
  rw [h₃]

theorem nested_bullets (p q r : Prop) (hp : p) (hq : q) (hr : r) : p ∧ (q ∧ r) := by
  constructor
  · exact hp
  · constructor
    · exact hq
    · exact hr

theorem paren_seq (p : Prop) (hp : p) : p ∧ p := by
  constructor
  (exact hp)
  (exact hp; done)

theorem any_goals_ex (p : Prop) (hp : p) : p ∧ True := by
  constructor
  any_goals trivial
  exact hp

theorem match_tactic (o : Option Nat) : o = o := by
  match o with
  | some n => rfl
  | none => rfl

theorem have_goal (p : Prop) (hp : p) : p := by
  have h : p
  · exact hp
  exact h

theorem let_tactic : 2 = 2 := by
  let x := 2
  show x = 2
  rfl

theorem calc_tactic (a b : Nat) (h : a = b) : a + 0 = b := by
  calc a + 0 = a := by simp
    _ = b := h

theorem exists_intro : ∃ n : Nat, n + 1 = 2 := by
  refine ⟨1, ?_⟩
  rfl

theorem intro_many : ∀ a b c : Nat, a + b + c = a + (b + c) := by
  intro a b c
  apply Nat.add_assoc

theorem if_tactic (n : Nat) : n = n := by
  if h : n = 0 then
    subst h
    rfl
  else
    rfl
