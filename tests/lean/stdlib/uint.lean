-- Fixed-width unsigned integers.
import UInt

example : (200 : UInt8) + 100 = 44 := by decide
example : (0 : UInt64) - 1 = 0xffffffffffffffff := by decide
example : (0xdeadbeefcafebabe : UInt64) + 0x1234 = 0xdeadbeefcafeccf2 := by decide
example : (1 : UInt32) <<< 33 = 2 := by decide
example : (0x80000000 : UInt32) >>> 31 = 1 := by decide
example : (0xff : UInt16) &&& 0x0f = 0x0f := by decide
example : (0xf0 : UInt8) ||| 0x0f = 0xff := by decide
example : (0xff : UInt8) ^^^ 0x0f = 0xf0 := by decide
example : ~~~(0 : UInt16) = 0xffff := by decide
example : (7 : UInt64) / 0 = 0 := by decide
example : (7 : UInt64) % 3 = 1 := by decide
example : (300 : UInt64).toUInt8 = 44 := by decide
example : (3 : UInt8) < 4 := by decide
example : (0xdeadbeef : UInt32).toNat = 3735928559 := rfl
example (x y : UInt64) : x + y = y + x := UInt64.add_comm x y
example (x y : UInt64) : (x + y).toNat = (x.toNat + y.toNat) % 2 ^ 64 := UInt64.toNat_add x y
example (x : UInt32) : x ^^^ x = 0 := UInt32.xor_self x
