-- Tactic proofs of universe-polymorphic statements.
universe u v
theorem p1 {α : Type u} (xs : List α) : xs ++ [] = xs := by simp
theorem p2 {α : Type u} (xs ys zs : List α) : xs ++ ys ++ zs = xs ++ (ys ++ zs) := by
  rw [List.append_assoc]
theorem p3 {α : Sort u} {a b : α} (h : a = b) : b = a := by
  cases h
  rfl
theorem p4 {α : Type u} {β : Type v} (f : α → β) (xs : List α) : (xs.map f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]
theorem p5 {α : Sort u} {a b c : α} (h1 : a = b) (h2 : b = c) : a = c := by
  subst h1 h2
  rfl
theorem p6 {α : Type u} (o : Option α) : o = Option.none ∨ ∃ x, o = Option.some x := by
  cases o with
  | none => left; rfl
  | some x => right; exact ⟨x, rfl⟩
