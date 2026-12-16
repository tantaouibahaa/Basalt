import Classical

/-! The `Classical` module: `Classical.choice` and what Lean derives from it. -/

theorem em_use (p : Prop) : p ∨ ¬p := Classical.em p

-- `by_cases` and `by_contra` on propositions without a `Decidable` instance.
theorem cases_any (p q : Prop) (h : p → q) (h' : ¬p → q) : q := by
  by_cases hp : p
  · exact h hp
  · exact h' hp

theorem dne (p : Prop) (h : ¬¬p) : p := by
  by_contra hn
  exact h hn

theorem dne' (p : Prop) (h : ¬¬p) : p := Classical.not_not.mp h

theorem byContra_term (p : Prop) (h : ¬¬p) : p := Classical.byContradiction h

theorem byCases_term (p q : Prop) (h : p → q) (h' : ¬p → q) : q := Classical.byCases h h'

theorem exists_of_not_forall {α : Type} (P : α → Prop) (h : ¬∀ x, P x) : ∃ x, ¬P x :=
  Classical.not_forall.mp h

-- Choice functions.
theorem choose_works : ∃ n : Nat, n = 3 → True :=
  ⟨Classical.choose (⟨3, rfl⟩ : ∃ n : Nat, n = 3), fun _ => True.intro⟩

theorem choose_spec_use : Classical.choose (⟨3, rfl⟩ : ∃ n : Nat, n = 3) = 3 :=
  Classical.choose_spec (⟨3, rfl⟩ : ∃ n : Nat, n = 3)

theorem skolem_use (r : Nat → Nat → Prop) (h : ∀ x, ∃ y, r x y) : ∃ f : Nat → Nat, ∀ x, r x (f x) :=
  Classical.axiomOfChoice h

-- `propDecidable` is a scoped instance: `if` on any proposition after `open Classical`.
open Classical in
noncomputable def indicator (p : Prop) : Nat := if p then 1 else 0

section
open Classical

theorem indicator_cases (p : Prop) : indicator p = 1 ∨ indicator p = 0 := by
  unfold indicator
  by_cases h : p
  · left; rw [if_pos h]
  · right; rw [if_neg h]

-- Instances found before the low-priority `propDecidable`: `decide` still evaluates.
example : (3 : Nat) < 5 := by decide
end

#print axioms em_use
