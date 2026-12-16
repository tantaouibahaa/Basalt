-- `have`/`let` with `?_` holes in the value (Lean's `refine_lift`): the
-- holes become goals after the main goal, in order.

theorem have_hole_pair : True := by
  have s1 : Nat × Nat := (?a, ?_)
  case a => exact 1
  trivial
  exact 2

theorem have_hole_order : True := by
  have s1 : Nat × Nat := (?a, ?_)
  trivial
  exact 1
  exact 2

theorem let_hole : True := by
  let s1 : Nat := ?_
  trivial
  exact 1

theorem have_hole_prop (p : Prop) (h : p) : p := by
  have s1 : p ∧ True := ⟨?_, ?_⟩
  exact s1.1
  exact h
  trivial

theorem have_hole_ascription : True := by
  have h := (?_ : Nat)
  exact True.intro
  exact 3

theorem have_show_hole : True := by
  have h : 1 = 1 := show 1 = 1 from ?_
  trivial
  rfl

-- Placeholders solved by unification are fine.
theorem have_solved (p : Nat → Prop) (h : ∀ n, p n) : p 3 := by
  have h2 : p 3 := h _
  exact h2

theorem obtain_solved : True := by
  obtain ⟨n, hn⟩ : ∃ n : Nat, n = 1 := ⟨_, rfl⟩
  exact True.intro
