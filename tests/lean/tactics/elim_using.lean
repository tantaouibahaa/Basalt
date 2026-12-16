-- `cases … using` and `induction … using` with custom eliminators (Lean's
-- `ElimInfo`): the motive is the goal abstracted over the targets, each
-- argument concluding with the motive is a case, named after its binder.

theorem two_cases {motive : Nat → Prop} (n : Nat) (zero : motive 0)
    (succ : ∀ m, motive (m + 1)) : motive n := by
  cases n with
  | zero => exact zero
  | succ m => exact succ m

theorem cases_custom (n : Nat) : n = 0 ∨ ∃ m, n = m + 1 := by
  cases n using two_cases with
  | zero => exact Or.inl rfl
  | succ m => exact Or.inr ⟨m, rfl⟩

-- Without alternatives: the cases are goals, in order.
theorem cases_custom' (n : Nat) (h : n ≠ 0) : ∃ m, n = m + 1 := by
  cases n using two_cases
  · exact absurd rfl h
  · exact ⟨_, rfl⟩

-- `cases … using` the type's recursor.
theorem cases_rec (n : Nat) : n = 0 ∨ n ≥ 1 := by
  cases n using Nat.rec with
  | zero => exact Or.inl rfl
  | succ m ih => exact Or.inr (Nat.succ_le_succ (Nat.zero_le _))

-- Strong induction, with hypotheses depending on the target reverted.
theorem strong_rec {motive : Nat → Prop} (n : Nat)
    (ind : ∀ n, (∀ m, m < n → motive m) → motive n) : motive n := by
  have h : ∀ k, ∀ m, m < k → motive m := by
    intro k
    induction k with
    | zero => intro m hm; omega
    | succ k ih =>
      intro m hm
      exact ind m (fun j hj => ih j (by omega))
  exact h (n + 1) n (by omega)

theorem two_step (P : Nat → Prop) (h0 : P 0) (h1 : P 1) (h : ∀ n, P n → P (n + 2)) (n : Nat)
    (hn : n ≥ 0) : P n := by
  induction n using strong_rec with
  | ind n ih =>
    match n, ih with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | n + 2, ih => exact h n (ih n (by omega) (by omega))

-- An eliminator of an indexed family: the index is an implicit target.
inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons {n : Nat} : α → Vec α n → Vec α (n + 1)

theorem Vec.elim {α : Type} {motive : (n : Nat) → Vec α n → Prop} {n : Nat} (v : Vec α n)
    (nil : motive 0 .nil) (cons : ∀ {n} (a : α) (v : Vec α n), motive (n + 1) (.cons a v)) :
    motive n v := by
  cases v with
  | nil => exact nil
  | cons a v => exact cons a v

def Vec.len {α : Type} {n : Nat} : Vec α n → Nat
  | .nil => 0
  | .cons _ v => v.len + 1

theorem Vec.len_le {α : Type} {n : Nat} (v : Vec α n) : v.len ≤ n + v.len := by
  cases v using Vec.elim with
  | nil => simp [Vec.len]
  | cons a w => omega
