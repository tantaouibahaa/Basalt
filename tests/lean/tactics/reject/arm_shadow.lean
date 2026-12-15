-- The pattern variable `h` hides the hypothesis `h` of the signature in
-- the arm's tactic block, as it does in term mode.
theorem t (h : 1 = 1) : ∀ (n : Nat), n = 0 → n = 0
  | 0, h => by exact (h : 1 = 1)
  | n + 1, h => by exact h
-- expect-error: type mismatch
