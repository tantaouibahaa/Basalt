-- expect-error: function expected
-- The binder `a : Nat` shadows the theorem `a`: it is not a recursive call.
theorem a (a : Nat) : ∀ n : Nat, n = n := by
  intro n
  exact a n
