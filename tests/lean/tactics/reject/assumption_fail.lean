-- expect-error: assumption
theorem bad (p q : Prop) (hp : p) : q := by
  assumption
