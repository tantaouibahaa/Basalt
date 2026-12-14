/-!
# Natural numbers from scratch

A small development of Peano naturals.
-/

inductive MyNat where
  | zero : MyNat
  | succ (n : MyNat) : MyNat
  deriving Repr, DecidableEq

namespace MyNat

/-- Addition by recursion on the second argument. -/
def add : MyNat → MyNat → MyNat
  | n, zero => n
  | n, succ m => succ (add n m)

instance : Add MyNat := ⟨add⟩

def ofNat : Nat → MyNat
  | 0 => zero
  | n + 1 => succ (ofNat n)

@[simp] theorem add_zero (n : MyNat) : n + zero = n := rfl

@[simp] theorem add_succ (n m : MyNat) : n + succ m = succ (n + m) := rfl

theorem zero_add (n : MyNat) : zero + n = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [add_succ, ih]

theorem succ_add (n m : MyNat) : succ n + m = succ (n + m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [add_succ, add_succ, ih]

theorem add_comm (n m : MyNat) : n + m = m + n := by
  induction m with
  | zero => simp [zero_add]
  | succ m ih => simp [succ_add, ih]

theorem add_assoc (a b c : MyNat) : a + b + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ c ih => simp only [add_succ, ih]

end MyNat
