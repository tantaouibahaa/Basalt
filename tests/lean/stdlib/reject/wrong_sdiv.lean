-- ARM64 `sdiv` truncates: -7 / 2 = -3, not -4.
import BitVec
-- expect-error: decide failed
example : BitVec.sdiv (-7 : BitVec 64) 2 = -4 := by decide
