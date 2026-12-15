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

-- Bitwise operations on a variable and a mask, by unfolding. Named, so that
-- they are exported and replayed: checker2 must unfold `HAnd.hAnd` (an
-- abbreviation) before `Nat.land`, whose loop would otherwise run on `x`.
theorem toNat_and_not_mask (x : UInt64) : (x &&& ~~~(4095 : UInt64)).toNat = x.toNat &&& (~~~4095 : UInt64).toNat := rfl
theorem toNat_and_not_mask' (x : UInt64) : (x &&& ~~~(4095 : UInt64)).toNat = x.toNat &&& 18446744073709547520 := rfl
theorem toNat_or_mask (x : UInt64) : (x ||| 4095).toNat = x.toNat ||| 4095 := rfl
theorem toNat_xor_mask (x : UInt64) : (x ^^^ 0xff00).toNat = x.toNat ^^^ 0xff00 := rfl
theorem toNat_and_land (x y : UInt64) : (x &&& y).toNat = Nat.land x.toNat y.toNat := rfl
theorem toNat_and_mask32 (x : UInt32) : (x &&& 0xfff).toNat = x.toNat &&& 0xfff := rfl
