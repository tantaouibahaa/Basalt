-- expect-error: simp made no progress
theorem bad (p : Prop) (hp : p) : p := by
  simp
