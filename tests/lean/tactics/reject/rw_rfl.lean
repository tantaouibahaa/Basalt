-- `rw` tries `rfl` with reducible transparency afterwards, as Lean's
-- `rw` (`try (with_reducible rfl)`): `i + 0` is not reducibly `i` (it is
-- by unfolding `Nat.add`), so the goal stays open, as in Lean 4.
-- (`tests/lean/tactics/rw_rfl_ok.lean`: what it closes.)
theorem t (i j : Nat) (h : j = 0) : Option.some (i + j) = Option.some i := by rw [h]
-- expect-error: unsolved goals
-- expect-error: ⊢ Option.some (i + 0) = Option.some i
