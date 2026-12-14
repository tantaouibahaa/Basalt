theorem exists_succ : ∃ n : Nat, n > 0 := ⟨1, Nat.one_pos⟩

theorem exists_pair : ∃ (a : Nat) (b : Nat), a + b = 3 := ⟨1, 2, rfl⟩

theorem forall_le : ∀ n : Nat, 0 ≤ n := fun n => Nat.zero_le n

theorem forall_imp (p q : Nat → Prop) (h : ∀ x, p x → q x) (hp : ∀ x, p x) : ∀ x, q x :=
  fun x => h x (hp x)

theorem forall_implicit : ∀ {α : Type} (xs : List α), xs ++ [] = xs := by
  intro α xs
  simp

theorem neg_example (p : Prop) (hnp : ¬p) : p → False := fun hp => hnp hp

theorem iff_example (p q : Prop) : p ∧ q ↔ q ∧ p := by
  constructor
  · intro ⟨hp, hq⟩
    exact ⟨hq, hp⟩
  · intro ⟨hq, hp⟩
    exact ⟨hp, hq⟩

theorem ne_example : (1 : Nat) ≠ 2 := by decide

theorem exists_elim (h : ∃ n : Nat, n = 5) : True := by
  obtain ⟨n, hn⟩ := h
  trivial

theorem pi_style : Π (n : Nat), n = n := fun _ => rfl

theorem forall_ascii : forall n : Nat, n + 0 = n := fun n => rfl
