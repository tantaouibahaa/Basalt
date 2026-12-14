-- Sign extension of a negative byte fills with ones, not zeros.
import BitVec
-- expect-error: decide failed
example : BitVec.signExtend 64 (0x80 : BitVec 8) = 0x80 := by decide
