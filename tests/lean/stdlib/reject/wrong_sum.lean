-- A wrong 64-bit sum (off by one), by `decide` and by `rfl`.
import BitVec
-- expect-error: decide failed
example : (0xdeadbeefcafebabe : BitVec 64) + 0x1234 = 0xdeadbeefcafeccf3 := by decide
-- expect-error: The rfl tactic failed
example : (0xdeadbeefcafebabe : BitVec 64) + 0x1234 = 0xdeadbeefcafeccf3 := by rfl
