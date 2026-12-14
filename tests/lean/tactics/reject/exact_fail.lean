-- expect-error: type mismatch
theorem bad (p q : Prop) (hp : p) : q := by
  exact hp
