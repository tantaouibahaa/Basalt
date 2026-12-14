-- `BitVec w`: lemmas and concrete 64-bit computation by `decide` and `rfl`.
import BitVec

open BitVec

/-! ## Computation -/

example : (0xdeadbeefcafebabe : BitVec 64) + 0x1234 = 0xdeadbeefcafeccf2 := by decide
example : (0xdeadbeefcafebabe : BitVec 64) + 0x1234 = 0xdeadbeefcafeccf2 := rfl
example : (0xdeadbeefcafebabe : BitVec 64) * 0x10 = 0xeadbeefcafebabe0 := by decide
example : (0 : BitVec 64) - 1 = 0xffffffffffffffff := by decide
example : -(1 : BitVec 64) = 0xffffffffffffffff := by decide
example : (0xff00ff00ff00ff00 : BitVec 64) &&& 0x0ff00ff00ff00ff0 = 0x0f000f000f000f00 := by decide
example : (0xff00ff00ff00ff00 : BitVec 64) ||| 0x00ff00ff00ff00ff = 0xffffffffffffffff := by decide
example : (0xff00ff00ff00ff00 : BitVec 64) ^^^ 0xffffffffffffffff = 0x00ff00ff00ff00ff := by decide
example : ~~~(0 : BitVec 64) = 0xffffffffffffffff := by decide
example : (0x1 : BitVec 64) <<< 63 = 0x8000000000000000 := by decide
example : (0x1 : BitVec 64) <<< 64 = 0 := by decide
example : (0x8000000000000000 : BitVec 64) >>> 63 = 1 := by decide
example : (0x8000000000000000 : BitVec 64) >>> (3 : BitVec 64) = 0x1000000000000000 := by decide
example : sshiftRight (0x8000000000000000 : BitVec 64) 4 = 0xf800000000000000 := by decide
example : sshiftRight (0x4000000000000000 : BitVec 64) 4 = 0x0400000000000000 := by decide
example : rotateRight (0x0123456789abcdef : BitVec 64) 8 = 0xef0123456789abcd := by decide
example : rotateLeft (0x0123456789abcdef : BitVec 64) 8 = 0x23456789abcdef01 := by decide
example : rotateRight (0x0123456789abcdef : BitVec 64) 64 = 0x0123456789abcdef := by decide
example : udiv (100 : BitVec 64) 7 = 14 := by decide
example : umod (100 : BitVec 64) 7 = 2 := by decide
example : urem (100 : BitVec 64) 0 = 100 := by decide
example : udiv (100 : BitVec 64) 0 = 0 := by decide
example : sdiv (-100 : BitVec 64) 7 = -14 := by decide
example : sdiv (100 : BitVec 64) (-7) = -14 := by decide
example : sdiv (-100 : BitVec 64) (-7) = 14 := by decide
example : sdiv (0x8000000000000000 : BitVec 64) (-1) = 0x8000000000000000 := by decide
example : sdiv (-5 : BitVec 64) 0 = 0 := by decide
example : srem (-100 : BitVec 64) 7 = -2 := by decide
example : (0xfffffffffffffff6 : BitVec 64).toInt = -10 := by decide
example : (10 : BitVec 64).toInt = 10 := by decide
example : (0x80 : BitVec 8).msb = true := by decide
example : (0x7f : BitVec 8).msb = false := by decide
example : signExtend 64 (0x80 : BitVec 8) = 0xffffffffffffff80 := by decide
example : signExtend 64 (0x7f : BitVec 8) = 0x7f := by decide
example : signExtend 64 (0xdeadbeef : BitVec 32) = 0xffffffffdeadbeef := by decide
example : signExtend 8 (0xff80 : BitVec 16) = 0x80 := by decide
example : zeroExtend 64 (0xdeadbeef : BitVec 32) = 0xdeadbeef := by decide
example : truncate 16 (0xdeadbeef : BitVec 32) = 0xbeef := by decide
example : extractLsb 15 8 (0xdeadbeef : BitVec 32) = 0xbe := by decide
example : extractLsb' 4 8 (0xdeadbeef : BitVec 32) = 0xee := by decide
example : (0xdead : BitVec 16) ++ (0xbeef : BitVec 16) = (0xdeadbeef : BitVec 32) := by decide
example : (0x5 : BitVec 4).getLsbD 0 = true := by decide
example : (0x5 : BitVec 4).getLsbD 1 = false := by decide
example : (0x5 : BitVec 4).getMsbD 1 = true := by decide
example : (0x5 : BitVec 4).getLsbD 7 = false := by decide
example : ult (3 : BitVec 64) (-1) = true := by decide
example : slt (3 : BitVec 64) (-1) = false := by decide
example : sle (-3 : BitVec 64) (-1) = true := by decide
example : ule (0xffffffffffffffff : BitVec 64) 0 = false := by decide
example : (3 : BitVec 64) < 4 := by decide
example : BitVec.ofInt 64 (-1) = 0xffffffffffffffff := by decide

/-! ## Add with carry: ARM's `AddWithCarry` -/

-- `cmp 5, 5`: Z and C set (equal, no borrow).
example : (adc (5 : BitVec 64) (~~~5) true).2 = ⟨false, true, true, false⟩ := by decide
-- `cmp 3, 5`: negative, borrow (C clear).
example : (adc (3 : BitVec 64) (~~~5) true).2 = ⟨true, false, false, false⟩ := by decide
-- `adds INT_MAX, 1`: signed overflow (V), negative result.
example : (adc (0x7fffffffffffffff : BitVec 64) 1 false).2 = ⟨true, false, false, true⟩ := by decide
-- `adds UINT_MAX, 1`: unsigned overflow (C), zero result.
example : (adc (0xffffffffffffffff : BitVec 64) 1 false).2 = ⟨false, true, true, false⟩ := by decide
-- `cmp INT_MIN, 1`: signed overflow on subtraction.
example : (adc (0x8000000000000000 : BitVec 64) (~~~1) true).2 = ⟨false, false, true, true⟩ := by decide
example : (adc (0xdeadbeefcafebabe : BitVec 64) 0x1234 false).1 = 0xdeadbeefcafeccf2 := by decide
-- 32-bit forms.
example : (adc (0x80000000 : BitVec 32) (~~~1) true).2 = ⟨false, false, true, true⟩ := by decide

/-! ## Lemmas -/

variable {w : Nat}

example (x y : BitVec w) : (x + y).toNat = (x.toNat + y.toNat) % 2 ^ w := toNat_add x y
example (x y : BitVec w) : (x * y).toNat = (x.toNat * y.toNat) % 2 ^ w := toNat_mul x y
example (x y : BitVec w) : (x &&& y).toNat = x.toNat &&& y.toNat := toNat_and x y
example (x : BitVec w) (n : Nat) : (x >>> n).toNat = x.toNat >>> n := toNat_shiftRight x n
example (x y : BitVec w) (h : x.toNat = y.toNat) : x = y := eq_of_toNat_eq h
example (x : BitVec w) : BitVec.ofNat w x.toNat = x := ofNat_toNat x

theorem ring_example (x y z : BitVec w) : (x + y) * z = z * y + x * z := by
  rw [right_distrib, mul_comm x z, mul_comm y z, add_comm]

theorem sub_example (x y : BitVec w) : x - y + y - x = 0 := by
  rw [sub_add_cancel, sub_self]

theorem neg_example (x : BitVec w) : -(-x) + -x = 0 := by
  rw [neg_neg, add_neg_cancel]

theorem bitwise_example (x y z : BitVec w) : (x &&& y) &&& (z &&& 0) = 0 := by
  rw [and_zero, and_zero]

theorem xor_example (x y : BitVec w) : x ^^^ y ^^^ y = x := by
  rw [xor_assoc, xor_self, xor_zero]

theorem not_example (x : BitVec w) : ~~~(~~~x) ||| 0 = x := by
  rw [not_not, or_zero]

example (x : BitVec 64) : extractLsb 15 8 (zeroExtend 128 x) = extractLsb 15 8 x :=
  extractLsb_setWidth x (by decide) (by decide)

example (x : BitVec 64) : extractLsb' 0 32 (setWidth 32 x) = extractLsb' 0 32 x :=
  extractLsb'_setWidth x (by decide)

example (x : BitVec 32) : (signExtend 64 x).toInt = x.toInt := toInt_signExtend x (by decide)

example (x : BitVec 32) : truncate 32 (zeroExtend 64 x) = x := setWidth_setWidth_of_le x (by decide)

example (x y : BitVec 64) : (adc x (~~~y) true).1 = x - y := adc_sub_fst x y
example (x y : BitVec 64) : (adc x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := adc_sub_c x y
example (x y : BitVec 64) : (adc x (~~~y) true).2.z = decide (x = y) := adc_sub_z x y
example (x y : BitVec 64) : (adc x y false).2.c = decide (2 ^ 64 ≤ x.toNat + y.toNat) := adc_false_c x y

example (x y : BitVec w) (i : Nat) : (x ^^^ y).getLsbD i = _root_.xor (x.getLsbD i) (y.getLsbD i) :=
  getLsbD_xor x y i
example (x : BitVec 8) : x.getLsbD 8 = false := getLsbD_ge x (by decide)
example (x : BitVec 8) : x.msb = decide (2 ^ 8 ≤ 2 * x.toNat) := msb_eq_decide x
