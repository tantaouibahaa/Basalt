-- expect-error: omega could not prove the goal
theorem bad (x : Nat) (h : x ≤ 3) : x ≤ 2 := by
  omega
