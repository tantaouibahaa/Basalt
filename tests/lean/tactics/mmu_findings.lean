-- Usability gaps found while proving pt-os's page-table code.

-- `subst` keeps a shadowed hypothesis inaccessible: reintroduced after the
-- substitution, the older `h` must not shadow the newer one.
theorem subst_shadow (a b : Nat) (h : a = 2) (h : b = 3) (e : b = a) : b = 3 := by
  subst e
  exact h

theorem subst_shadow' (a b : Nat) (h : a = 2) (h : a + 1 = 3) (e : b = a) : b + 1 = 3 := by
  subst e
  exact h

-- `rw [if_pos rfl]` where the condition holds only by unfolding (`not`).
theorem if_pos_not (a b : Nat) : (if (!false) = true then a else b) = a := by
  rw [if_pos rfl]

theorem if_pos_and (a b : Nat) (h : (if (true && true) = true then a else b) = b) : a = b := by
  rw [if_pos rfl] at h
  exact h

theorem if_neg_not (a b : Nat) : (if (!true) = true then a else b) = b := by
  rw [if_neg (by decide)]

-- A `by` block that is an item of `⟨…⟩` or `[…]` ends at `,`.
theorem anon_by (p : Prop) (hp : p) : (False → p) ∧ p := ⟨fun e => by cases e, hp⟩
theorem anon_by3 (p : Prop) (hp : p) : (False → p) ∧ p ∧ p := ⟨fun e => by cases e, hp, hp⟩
theorem anon_by_last (p : Prop) (hp : p) : p ∧ (False → p) := ⟨hp, fun e => by cases e⟩
theorem anon_by_lines (p : Prop) (hp : p) : (False → p) ∧ p := ⟨fun e => by
    cases e, hp⟩
theorem list_by (n : Nat) (h : n = 1) : [n, 2] = [1, by exact 2] := by rw [h]
-- In parentheses a tactic's own commas still belong to it.
theorem paren_by : ∃ a b : Nat, a + b = 3 := (by exists 1, 2)
theorem nested_by (p : Prop) (hp : p) : p ∧ (∃ a b : Nat, a + b = 3) := ⟨hp, (by exists 1, 2)⟩

-- Nested `obtain` patterns.
theorem obtain_nested (p q r : Prop) (h : (p ∧ q) ∧ r) : q := by
  obtain ⟨⟨a, b⟩, c⟩ := h
  exact b

theorem obtain_nested_ex (P Q : Nat → Prop) (h : (∃ n, P n) ∧ (∃ m, Q m)) : ∃ k, P k := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := h
  exact ⟨x, hx⟩

theorem obtain_typed (p q r : Prop) (hp : p) (hq : q) (hr : r) : q := by
  obtain ⟨⟨a, b⟩, c⟩ : (p ∧ q) ∧ r := ⟨⟨hp, hq⟩, hr⟩
  exact b

theorem obtain_alts (p q r : Prop) (h : (p ∨ q) ∧ r) : r := by
  obtain ⟨hpq | hpq, hr⟩ := h <;> exact hr

theorem obtain_alts_paren (p q r : Prop) (h : (p ∨ q) ∧ r) : r := by
  obtain ⟨(hp | hq), hr⟩ := h
  · exact hr
  · exact hr

theorem obtain_clear (p q r : Prop) (h : (p ∧ q) ∧ r) : q := by
  obtain ⟨⟨-, b⟩, -⟩ := h
  exact b

theorem obtain_rfl (P : Nat → Nat → Prop) (h : ∃ a, ∃ b, P a b ∧ a = b) : ∃ a, P a a := by
  obtain ⟨a, ⟨b, ⟨hp, rfl⟩⟩⟩ := h
  exact ⟨a, hp⟩

-- `unfold … at *` and `at h ⊢`.
def dbl (n : Nat) : Nat := n + n

theorem unfold_star (a : Nat) (h : dbl a = 4) (h2 : dbl 1 = 2) : a + a = 4 := by
  unfold dbl at *
  exact h

theorem unfold_star_goal (a : Nat) (h : dbl a = 4) : dbl a = 4 := by
  unfold dbl at *
  exact h

theorem unfold_at_goal (a : Nat) (h : dbl a = 4) : dbl a = 4 := by
  unfold dbl at h ⊢
  exact h

-- Each untyped binder of a `∀` group gets its own type.
def run : Nat → Bool → Option Bool
  | 0, b => .some b
  | n + 1, b => run n (!b)

example : ∀ n z, run n true = .some z → z = z := fun _ _ _ => rfl
example : ∀ n z, n + 1 = 1 ∧ z = true → True := fun _ _ _ => True.intro
theorem forall_group : ∀ (a b), a + 0 = a ∧ b = true ∨ b = false := by
  intro a b
  cases b
  · exact Or.inr rfl
  · exact Or.inl ⟨rfl, rfl⟩

-- The `rfl` that `rw` tries afterwards fails fast on nested terms that
-- differ deep inside (it used to repeat the failing comparison at every
-- level: exponential in the nesting).
def zero' (_ : Nat) : Nat := 0

theorem rw_rfl_nested (f : Nat → Nat) (a : Nat) (h : a = a) :
    f a + 256 * (f (a+1) + 256 * (f (a+2) + 256 * (f (a+3) + 256 * (f (a+4) + 256 * (f (a+5) + 256 * (f (a+6)
      + 256 * (f (a+7) + 256 * (f (a+8) + 256 * f (a+9))))))))) =
    f a + 256 * (f (a+1) + 256 * (f (a+2) + 256 * (f (a+3) + 256 * (f (a+4) + 256 * (f (a+5) + 256 * (f (a+6)
      + 256 * (f (a+7) + 256 * (f (a+8) + 256 * (f (a+9) + 256 * zero' 0))))))))) := by
  rw [h]
  rfl
