-- expect-error: did not find instance of the pattern
theorem bad (a b c : Nat) (h : a = b) : c = c + 0 := by
  rw [h]
