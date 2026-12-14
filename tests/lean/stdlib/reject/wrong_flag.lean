-- `cmp 3, 5` borrows: the carry flag is clear, not set.
import BitVec
-- expect-error: decide failed
example : (BitVec.adc (3 : BitVec 64) (~~~5) true).2 = ⟨true, false, true, false⟩ := by decide
