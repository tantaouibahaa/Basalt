-- An unsolved `_` in the value of `have`, `let` and `exact` is an error at
-- the tactic ("don't know how to synthesize placeholder"), as in Lean; it
-- does not become a goal. So is a `?_` hole in `obtain … := e` and `exact`.
theorem have_nat : True := by
  have s1 := List.length (α := Nat) _
  have s2 : s1 = s1 := rfl
  exact True.intro
-- expect-error: 5:37: don't know how to synthesize placeholder

theorem have_arg (p : Nat → Prop) (h : ∀ n, p n) : True := by
  have h2 := h _
  trivial
-- expect-error: 11:16: don't know how to synthesize placeholder

theorem have_exists : True := by
  have h2 : ∃ n : Nat, n = n := ⟨_, rfl⟩
  trivial
-- expect-error: 16:34: don't know how to synthesize placeholder

theorem let_nat : True := by
  let s1 := List.length (α := Nat) _
  exact True.intro
-- expect-error: 21:36: don't know how to synthesize placeholder

theorem obtain_hole : True := by
  obtain ⟨a, b⟩ : Nat × Nat := (?_, 1)
  exact True.intro
-- expect-error: 26:33: don't know how to synthesize placeholder

theorem exact_hole : True := by
  exact show True from ?_
-- expect-error: 31:24: don't know how to synthesize placeholder
