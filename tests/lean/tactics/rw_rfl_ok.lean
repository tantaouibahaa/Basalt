-- `rw` closes goals that `rfl` closes with reducible transparency
-- (`tests/lean/tactics/reject/rw_rfl.lean` for one it leaves open).
inductive Tm where
  | bvar : Nat → Tm
  | app : Tm → Tm → Tm

theorem offset (i j : Nat) (h : j = 1) : i + j = Nat.succ i := by rw [h]
theorem beta (i j : Nat) (h : j = i) : (fun x => x) j = i := by rw [h]
theorem proj (i j k : Nat) (h : j = k) : (i, j).1 = i := by rw [h]
theorem lits (i j : Nat) (h : j = i) : 2 + 2 + j = 4 + i := by rw [h]
-- Not reducibly equal: `rw` leaves `Tm.bvar (i + 0) = Tm.bvar i`, which
-- `rfl` (default transparency) closes.
theorem plus_zero (i j : Nat) (h : j = 0) : Tm.bvar (i + j) = Tm.bvar i := by rw [h]; rfl
