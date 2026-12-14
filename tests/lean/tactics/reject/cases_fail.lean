-- expect-error: alternative `succ` has not been provided
theorem bad (n : Nat) : n = n := by
  cases n with
  | zero => rfl
