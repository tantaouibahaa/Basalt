-- `adds INT_MAX, 1` overflows (V set); claiming no overflow is false.
import BitVec
-- expect-error: decide failed
example : (BitVec.adc (0x7fffffffffffffff : BitVec 64) 1 false).2.v = false := by decide
