-- Custom eliminators: errors.
theorem two_cases_bad {motive : Nat → Prop} (n : Nat) (zero : motive 0)
    (succ : ∀ m, motive (m + 1)) : motive n := by
  cases n using Nat.add
-- expect-error: `Nat.add` is not an eliminator

theorem bad_alt (n : Nat) : n = n := by
  cases n using Nat.rec with
  | zero => rfl
  | cons m ih => rfl
-- expect-error: invalid alternative name `cons`
