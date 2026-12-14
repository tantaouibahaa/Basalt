-- Subtraction is not commutative: no proof of a false lemma.
import BitVec
-- expect-error: omega could not prove the goal
theorem bad (x y : BitVec 8) : x - y = y - x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_sub]
  omega
