-- expect-error: contradiction failed
theorem bad (p : Prop) (hp : p) : False := by
  contradiction
