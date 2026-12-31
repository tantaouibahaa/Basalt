/-!
# Shifts, masks and flags of the compiled allocator

What the shift, mask and compare instructions of `try_free_frame` compute,
as natural-number arithmetic (`PtOs/FrameBin.lean`).
-/

import PtOs.InstrForms
import PtOs.MmuBits

namespace PtOs.FrameBin

open Arm64

/-- Keeping the low `n` bits is `% 2 ^ n`. -/
theorem land_mask (y n : Nat) : y &&& (2 ^ n - 1) = y % 2 ^ n := by
  apply MmuBits.testBit_ext
  intro i
  rw [Nat.testBit_land, MmuBits.testBit_low_mask]
  by_cases hi : i < n
  · have h := testBit_add_two_pow_mul_low (b := y / 2 ^ n) (Nat.mod_lt y (Nat.two_pow_pos n)) hi
    have e : y % 2 ^ n + 2 ^ n * (y / 2 ^ n) = y := by
      rw [Nat.add_comm]
      exact Nat.div_add_mod y (2 ^ n) (Nat.two_pow_pos n)
    rw [e] at h
    rw [decide_eq_true hi, h]
    cases Nat.testBit (y % 2 ^ n) i <;> rfl
  · have h : Nat.testBit (y % 2 ^ n) i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt y (Nat.two_pow_pos n)) (Nat.pow_le_pow_right (by omega)))
    rw [decide_eq_false hi, h]
    cases Nat.testBit y i <;> rfl

/-- The low `64 - r` bits of `x` rotated right by `r`. -/
theorem ror_low (x r : Nat) (hx : x < 2 ^ 64) (hr : r ≤ 64) : rorN 64 x r % 2 ^ (64 - r) = x / 2 ^ r := by
  unfold rorN
  rw [Nat.mod_two_pow_mod_two_pow _ (show 64 - r ≤ 64 by omega), Nat.shiftRight_eq, Nat.shiftLeft_eq]
  have hq : x / 2 ^ r < 2 ^ (64 - r) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r), ← Nat.pow_add]
    have e : r + (64 - r) = 64 := by omega
    rw [e]
    exact hx
  have hs := MmuBits.lor_split (a := x / 2 ^ r) (b := 0) (c := 0) (d := x) hq (Nat.two_pow_pos (64 - r))
  rw [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.lor_zero, Nat.zero_lor] at hs
  rw [Nat.mul_comm x, hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]

/-- `LSR Xd, Xn, #r` (`UBFM Xd, Xn, #r, #63`). -/
theorem exec_lsr (tr : Translator) (s : State) (d n r : Nat) (hr : r ≤ 64) :
    exec false tr (.BITFIELD true true false d n r 63 (2 ^ 64 - 1) (2 ^ (64 - r) - 1)) s =
      .ok (s.wX d (BitVec.ofNat 64 ((s.rX n).toNat / 2 ^ r))).next := by
  show Res.ok (State.next (s.wX d (BitVec.ofNat 64 ((0 &&& (ones 64 - (2 ^ (64 - r) - 1))) |||
    (((0 &&& (ones 64 - (2 ^ 64 - 1))) ||| (rorN 64 (s.rX n).toNat r &&& (2 ^ 64 - 1))) &&& (2 ^ (64 - r) - 1)))))) = _
  rw [Nat.zero_land, Nat.zero_land, Nat.zero_lor, Nat.zero_lor, land_mask, land_mask,
    Nat.mod_two_pow_mod_two_pow _ (show 64 - r ≤ 64 by omega), ror_low _ r (s.rX n).isLt hr]

/-- A register operand shifted left by `a`. -/
theorem shiftW_lsl (v : BitVec 64) (a : Nat) : shiftW 64 v.toNat .LSL a = v.toNat * 2 ^ a % 2 ^ 64 := by
  show ((BitVec.ofNat 64 v.toNat) <<< a).toNat = _
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_mod, Nat.shiftLeft_eq]

/-- A register operand not shifted. -/
theorem shiftW_0 (v : BitVec 64) : BitVec.ofNat 64 (shiftW 64 v.toNat .LSL 0) = v := by
  rw [shiftW_lsl, Nat.pow_zero, Nat.mul_one, BitVec.toNat_mod, BitVec.ofNat_toNat]

/-- `CMP Xn, Xm`. -/
theorem exec_cmpReg (tr : Translator) (s : State) (n m : Nat) :
    exec false tr (.ADD_SUB_SHIFT true true true 31 n m .LSL 0) s =
      .ok (s.setNZCV (BitVec.adc (s.rX n) (~~~(s.rX m)) true).2).next := by
  show Res.ok (State.next (s.setNZCV (BitVec.adc (s.rX n) (~~~(BitVec.ofNat 64 (shiftW 64 (s.rX m).toNat .LSL 0))) true).2)) = _
  rw [shiftW_0]

/-- `ADD Xd, Xn, Xm`. -/
theorem exec_addReg (tr : Translator) (s : State) (d n m : Nat) :
    exec false tr (.ADD_SUB_SHIFT true false false d n m .LSL 0) s = .ok (s.wX d (s.rX n + s.rX m)).next := by
  show Res.ok (State.next (s.wX d (s.rX n + BitVec.ofNat 64 (shiftW 64 (s.rX m).toNat .LSL 0)))) = _
  rw [shiftW_0]

/-- `TST Xn, Xm`. -/
theorem exec_tstReg (tr : Translator) (s : State) (n m : Nat) :
    exec false tr (.LOGICAL_SHIFT true .AND true false 31 n m .LSL 0) s =
      .ok (s.setNZCV (logicFlags true (s.rX n &&& s.rX m))).next := by
  show Res.ok (State.next (s.setNZCV (logicFlags true (s.rX n &&& BitVec.ofNat 64 (shiftW 64 (s.rX m).toNat .LSL 0))))) = _
  rw [shiftW_0]

/-- `BIC Xd, Xn, Xm`. -/
theorem exec_bic (tr : Translator) (s : State) (d n m : Nat) :
    exec false tr (.LOGICAL_SHIFT true .AND false true d n m .LSL 0) s =
      .ok (s.wX d (s.rX n &&& ~~~(s.rX m))).next := by
  show Res.ok (State.next (s.wX d (s.rX n &&& ~~~(BitVec.ofNat 64 (shiftW 64 (s.rX m).toNat .LSL 0))))) = _
  rw [shiftW_0]

theorem beq_zero (n : Nat) : (n == 0) = decide (n = 0) := by
  cases n with
  | zero => rfl
  | succ n => rfl

/-- `TST Xn, #0xfff`: `Z` is set exactly for a multiple of 4096. -/
theorem tst_page (x : BitVec 64) : (logicFlags true (x &&& BitVec.ofNat 64 4095)).z = decide (x.toNat % 4096 = 0) := by
  show ((x.toNat &&& (2 ^ 12 - 1)) == 0) = _
  rw [land_mask]
  exact beq_zero (x.toNat % 2 ^ 12)

/-- The carry of `CMP`: no borrow. -/
theorem cmp_c (x y : BitVec 64) : (BitVec.adc x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := BitVec.adc_sub_c x y

end PtOs.FrameBin
