theorem bad (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  · exact hp )
  · exact hq

theorem after (p : Prop) (hp : p) : p := by
  exact hp

-- expect-error: 3:14
-- expect-decls: bad after
