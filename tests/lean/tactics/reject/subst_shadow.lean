-- After `subst`, a shadowed hypothesis stays shadowed: `h` is still the
-- newer `h : b = 3`, not the older `h : a = 2` (now `b = 2`).
-- expect-error: type mismatch
theorem subst_shadow (a b : Nat) (h : a = 2) (h : b = 3) (e : b = a) : b = 2 := by
  subst e
  exact h
