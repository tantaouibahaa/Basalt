-- Tactic proofs about strings and `do` programs.

example : "abc" ≠ "abd" := by decide
example : "ab" ++ "c" = "abc" := by decide
example : 'q' ≠ 'r' := by decide

def safeDiv (a b : Nat) : Option Nat := do
  if b = 0 then Option.none
  else return a / b

theorem safeDiv_zero (a : Nat) : safeDiv a 0 = Option.none := rfl

theorem safeDiv_pos (a b : Nat) (h : b ≠ 0) : safeDiv a b = Option.some (a / b) := by
  unfold safeDiv
  simp [h]
  rfl

def double (n : Nat) : Id Nat := do
  let mut x := n
  x := x + x
  return x

theorem double_eq (n : Nat) : Id.run (double n) = 2 * n := by
  show n + n = 2 * n
  omega

theorem sigma_fst (p : Σ n : Nat, List Nat) (h : p.1 = 3) : p.1 + 1 = 4 := by
  omega
