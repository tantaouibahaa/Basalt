-- `cases`, `induction`, `rcases`, `injection`, `subst` on (indexed) families.

inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons {n : Nat} (x : α) (xs : Vec α n) : Vec α (n + 1)

inductive Even : Nat → Prop where
  | zero : Even 0
  | step {n : Nat} : Even n → Even (n + 2)

theorem even_four : Even 4 := by
  apply Even.step
  apply Even.step
  exact Even.zero

theorem not_even_one : ¬Even 1 := by
  intro h
  cases h

theorem even_inv {n : Nat} (h : Even (n + 2)) : Even n := by
  cases h with
  | step h' => exact h'

theorem even_double (n : Nat) : Even (n + n) := by
  induction n with
  | zero => exact Even.zero
  | succ n ih =>
    have e : Nat.succ n + Nat.succ n = n + n + 2 := by omega
    rw [e]
    exact Even.step ih

theorem even_add {m n : Nat} (hm : Even m) (hn : Even n) : Even (m + n) := by
  induction hm with
  | zero => simpa using hn
  | step h ih =>
    rename_i k
    have e : (k + 2) + n = (k + n) + 2 := by omega
    rw [e]
    exact Even.step ih

theorem eq_symm' {α : Type} {a b : α} (h : a = b) : b = a := by
  cases h
  rfl

theorem eq_trans' {α : Type} {a b c : α} (h1 : a = b) (h2 : b = c) : a = c := by
  subst h1
  exact h2

theorem succ_inj' {n m : Nat} (h : Nat.succ n = Nat.succ m) : n = m := by
  injection h

theorem zero_ne_succ (n : Nat) : 0 ≠ Nat.succ n := by
  intro h
  contradiction

theorem le_cases (n : Nat) (h : n ≤ 0) : n = 0 := by
  cases h
  rfl

theorem option_cases (o : Option Nat) (h : o ≠ Option.none) : ∃ x, o = Option.some x := by
  cases o with
  | none => exact absurd rfl h
  | some x => exact ⟨x, rfl⟩

theorem rcases_demo (p : Nat → Prop) (h : ∃ n, p n ∧ n = 3) : p 3 := by
  rcases h with ⟨n, hp, rfl⟩
  exact hp

theorem obtain_exists (h : ∃ n : Nat, n + 1 = 3) : ∃ m : Nat, m = 2 := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by omega⟩

theorem bool_cases (b : Bool) : b = true ∨ b = false := by
  cases b
  · right; rfl
  · left; rfl

theorem cases_term (n : Nat) : n = 0 ∨ ∃ m, n = Nat.succ m := by
  cases n with
  | zero => left; rfl
  | succ m => right; exact ⟨m, rfl⟩

def Vec.toList {α : Type} : {n : Nat} → Vec α n → List α
  | _, .nil => []
  | _, .cons x xs => x :: xs.toList

theorem Vec.length_toList {α : Type} {n : Nat} (v : Vec α n) : v.toList.length = n := by
  induction v with
  | nil => rfl
  | cons x xs ih => simp [Vec.toList, ih]

theorem vec_zero_len {α : Type} {n : Nat} (v : Vec α (n + 1)) : 0 < n + 1 := by
  cases v with
  | cons x xs => omega

theorem induction_generalizing (n m : Nat) (h : n + m = 0) : n = 0 := by
  induction m generalizing n with
  | zero => exact h
  | succ m _ => cases h

theorem prod_cases {α β : Type} (p : α × β) : (p.1, p.2) = p := by
  cases p
  rfl
