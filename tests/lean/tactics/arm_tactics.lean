-- `by` blocks in pattern-matching arms see the arm's pattern variables
-- (equation compiler, `match`, `fun` with patterns), as in Lean.

theorem eqn_arm : ∀ (n : Nat), n = 0 → n = 0
  | 0, h => by exact h
  | n + 1, h => by exact h

theorem eqn_arm_field : ∀ (n : Nat), n ≠ 0 → ∃ k, n = k + 1
  | 0, h => by exact absurd rfl h
  | n + 1, _ => by exact ⟨n, rfl⟩

theorem eqn_arm_cases : ∀ (n : Nat), n = 0 → n + 0 = 0
  | 0, _ => by rfl
  | n + 1, h => by cases h

theorem eqn_arm_rw : ∀ (n : Nat), n = 0 → n = 1 → False
  | n, h1, h2 => by rw [h1] at h2; cases h2

theorem list_arm : ∀ (l : List Nat), l = [] → l.length = 0
  | [], _ => rfl
  | x :: xs, h => by cases h

theorem match_arm (n : Nat) (h : n = 0) : n = 0 :=
  match n, h with
  | 0, h' => by exact h'
  | k + 1, h' => by exact h'

-- A variable pattern that stands for a constructor application.
def addOr : Nat → Nat → Nat
  | 0, m => m
  | x, m => by exact x + m

example : addOr 3 4 = 7 := rfl

-- The discriminant keeps its own name next to the pattern variable.
theorem match_rename (n : Nat) (h : n = 5) : n = 5 :=
  match n with
  | k => by exact h

theorem fun_pat : ∀ p : Nat × Nat, p.1 = 2 → p.1 + 0 = 2 := fun (a, b) h => by exact h

theorem fun_alts : ∀ p : Nat × Nat, p.1 = 2 → p.1 = 2 := fun
  | (a, b), h => by exact h

-- Under further binders, and in nested tactic blocks.
theorem nested : ∀ (n : Nat), n = 0 → ∀ m : Nat, m = n → m = 0
  | n, h => fun m hm => by
    have h2 : m = n := by exact hm
    rw [h2]; exact h

-- Tactic-mode `match` arms.
theorem tactic_match (p : Nat × Nat) (h : p.1 = 3) : p.1 = 3 := by
  match p, h with
  | (a, b), h2 => exact h2

-- Structural recursion with the recursive call in a tactic arm.
theorem add_zero' : ∀ (n : Nat), 0 + n = n
  | 0 => by rfl
  | n + 1 => by rw [Nat.add_succ, add_zero' n]

-- A binder inside the arm shadows a pattern variable of the same name, in
-- tactic blocks as in terms.
theorem inner_binder : ∀ (n : Nat), n = 0 → ∀ (h : 1 = 1), 1 = 1
  | _, h => fun h => by exact h

theorem inner_binder' : ∀ (n : Nat), n = 0 → ∀ (_ : 1 = 1), n = 0
  | _, h => fun _ => by exact h
