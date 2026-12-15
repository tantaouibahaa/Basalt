-- expect-error: ring failed: the normal forms differ
theorem bad (a b : Nat) : (a + b) * (a + b) = a * a + b * b := by
  ring
