-- expect-error: unsolved goals
theorem bad (p q : Prop) (hp : p) : p ∧ q := by
  constructor
  exact hp
