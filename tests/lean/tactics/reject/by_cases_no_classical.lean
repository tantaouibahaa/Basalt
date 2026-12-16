-- Without `import Classical`, `by_cases` needs a `Decidable` instance.
-- expect-error: failed to synthesize

theorem t (p q : Prop) (h : p → q) (h' : ¬p → q) : q := by
  by_cases hp : p
  · exact h hp
  · exact h' hp
