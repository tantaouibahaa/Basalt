/-!
# Instruction forms of the compiled `AddressSpace::unmap`

What the logical, bit-field, test-bit, register-offset and SP-relative
instructions of `unmap` do (`PtOs/UnmapBin.lean`), with the values the page-table walk needs
as numbers: a table address out of a descriptor, the byte offset of an
index, and the operand of `TLBI VAE1IS`.
-/

import PtOs.FrameBin
import PtOs.MmuBits

namespace PtOs.FrameBin

open Arm64 PtOs.MmuBits

theorem exec_andImm (tr : Translator) (s : State) (d n : Nat) (imm : BitVec 64) (hd : d < 31) :
    exec false tr (.LOGICAL_IMM true .AND false d n imm) s = .ok (s.wX d (s.rX n &&& imm)).next := by
  show Res.ok (State.next (s.wXSP d (s.rX n &&& imm))) = _
  rw [wXSP_lt s d _ hd]

theorem exec_andImmW (tr : Translator) (s : State) (d n : Nat) (imm : BitVec 64) (hd : d < 31) :
    exec false tr (.LOGICAL_IMM false .AND false d n imm) s = .ok (s.wX d (trunc false (s.rX n &&& imm))).next := by
  show Res.ok (State.next (s.wXSP d (trunc false (s.rX n &&& imm)))) = _
  rw [wXSP_lt s d _ hd]

theorem exec_orrLsl (tr : Translator) (s : State) (d n m a : Nat) :
    exec false tr (.LOGICAL_SHIFT true .ORR false false d n m .LSL a) s =
      .ok (s.wX d (s.rX n ||| BitVec.ofNat 64 (shiftW 64 (s.rX m).toNat .LSL a))).next := rfl

theorem exec_subImm (tr : Translator) (s : State) (d n : Nat) (imm : BitVec 64) (hd : d < 31) (hn : n < 31) :
    exec false tr (.ADD_SUB_IMM true true false d n imm) s = .ok (s.wX d (s.rX n - imm)).next := by
  show Res.ok (State.next (s.wXSP d (BitVec.adc (s.rXSP n) (~~~imm) true).1)) = _
  rw [rXSP_lt s n hn, wXSP_lt s d _ hd, BitVec.adc_sub_fst]

theorem exec_tbz_set (tr : Translator) (s : State) (t : Nat) (off : BitVec 64) (h : bit (s.rX t) 0 = true) :
    exec false tr (.TBZ 0 false t off) s = .ok s.next := by
  show Res.ok (if bit (s.rX t) 0 == false then { s with PC := s.PC + off } else s.next) = _
  rw [h]
  rfl

theorem exec_tbz_clear (tr : Translator) (s : State) (t : Nat) (off : BitVec 64) (h : bit (s.rX t) 0 = false) :
    exec false tr (.TBZ 0 false t off) s = .ok { s with PC := s.PC + off } := by
  show Res.ok (if bit (s.rX t) 0 == false then { s with PC := s.PC + off } else s.next) = _
  rw [h]
  rfl

theorem exec_tlbi (tr : Translator) (s : State) (op : TlbiOp) (t : Nat) (hEL : s.PSTATE.EL = .EL1) :
    exec false tr (.TLBI op t) s = .ok (tlbi op (s.rX t) s).next := by
  show (match s.PSTATE.EL with
    | .EL0 => Res.exc .UNDEFINED
    | .EL1 => .ok (tlbi op (s.rX t) s).next) = _
  rw [hEL]

theorem bit0 (x : BitVec 64) : bit x 0 = Nat.testBit x.toNat 0 := rfl

/-! ## Values -/

theorem and_ff8 (x : Nat) : x &&& 0xff8 = 8 * (x / 8 % 512) := by
  have h : x % 2 ^ 3 + 2 ^ 3 * (x / 2 ^ 3) = x := Nat.mod_add_div _ _
  have h2 : 0xff8 = 2 ^ 3 * (2 ^ 9 - 1) := by decide
  have e := land_split (b := x / 2 ^ 3) (d := 2 ^ 9 - 1) (Nat.mod_lt x (Nat.two_pow_pos 3)) (Nat.two_pow_pos 3)
  rw [h, Nat.land_zero, Nat.zero_add, land_mod] at e
  rw [h2]
  exact e.trans (Nat.zero_add _)

/-- `(va >> 18) & 0xff8`: the byte offset of `va`'s L2 entry. -/
theorem l2off (v : Nat) (h : 274877906944 ≤ v ∧ v < 275951648768) :
    v / 2 ^ 18 &&& 0xff8 = 8 * ((v - 274877906944) / 2097152 % 512) := by
  rw [and_ff8]
  omega

/-- A table's address with an entry's byte offset. -/
theorem or_table (t o : Nat) (ho : o < 4096) : t * 4096 ||| o = t * 4096 + o := by
  have e := lor_split (b := t) (d := 0) (Nat.two_pow_pos 12) (show o < 2 ^ 12 from ho)
  have e1 : 0 + 2 ^ 12 * t = t * 4096 := by omega
  rw [e1, Nat.mul_zero, Nat.add_zero, Nat.zero_lor, Nat.lor_zero] at e
  rw [e]
  omega

/-- `(va >> 12) | (asid << 48)`. -/
theorem or_asid (n a : Nat) (hn : n < 2 ^ 48) (ha : a < 256) : n ||| (a * 2 ^ 48 % 2 ^ 64) = n + 2 ^ 48 * a := by
  have e0 : a * 2 ^ 48 % 2 ^ 64 = 0 + 2 ^ 48 * a := by
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have e := lor_split (b := 0) (d := a) hn (Nat.two_pow_pos 48)
  rw [Nat.mul_zero, Nat.add_zero, Nat.lor_zero, Nat.zero_lor] at e
  rw [e0]
  exact e

/-- `BFI Xd, Xn, #3, #9` into a table's address: the address of an entry. -/
theorem bfi_val (t v : Nat) (ht : t < 2 ^ 36) (hv : v < 2 ^ 52) :
    ((t * 4096 &&& (ones 64 - 0xfff)) |||
      (((t * 4096 &&& (ones 64 - 0xff8)) ||| (rorN 64 v 61 &&& 0xff8)) &&& 0xfff)) = t * 4096 + 8 * (v % 512) := by
  have e1 : t * 4096 = 0 + 2 ^ 12 * t := by omega
  have m1 : ones 64 - 0xfff = 0 + 2 ^ 12 * (2 ^ 52 - 1) := by decide
  have m2 : ones 64 - 0xff8 = 7 + 2 ^ 12 * (2 ^ 52 - 1) := by decide
  have ht2 : t < 2 ^ 52 := Nat.lt_of_lt_of_le ht (Nat.pow_le_pow_right (by decide))
  have a1 : t * 4096 &&& (ones 64 - 0xfff) = t * 4096 := by
    rw [m1, e1, land_split (Nat.two_pow_pos 12) (Nat.two_pow_pos 12), Nat.land_zero, land_low_mask ht2]
  have a2 : t * 4096 &&& (ones 64 - 0xff8) = t * 4096 := by
    rw [m2, e1, land_split (Nat.two_pow_pos 12) (by decide), Nat.zero_land, land_low_mask ht2]
  have r : rorN 64 v 61 = 8 * v := by
    unfold rorN
    rw [Nat.shiftRight_eq, Nat.shiftLeft_eq, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide))),
      Nat.zero_lor, Nat.mod_eq_of_lt (show v * 2 ^ (64 - 61) < 2 ^ 64 by
        have e : (2 : Nat) ^ (64 - 61) = 8 := rfl
        rw [e]
        omega)]
    exact Nat.mul_comm _ _
  have a3 : rorN 64 v 61 &&& 0xff8 = 8 * (v % 512) := by
    rw [r, and_ff8]
    omega
  have hk : 8 * (v % 512) < 4096 := by omega
  have m3 : (0xfff : Nat) = 2 ^ 12 - 1 := by decide
  have a4 : (t * 4096 + 8 * (v % 512)) % 2 ^ 12 = 8 * (v % 512) := by omega
  rw [a1, a2, a3, or_table t _ hk, m3, land_mod, a4, or_table t _ hk]

theorem exec_bfi (tr : Translator) (s : State) (d n : Nat) (t v : Nat) (hd : (s.rX d).toNat = t * 4096) (hn : (s.rX n).toNat = v)
    (ht : t < 2 ^ 36) (hv : v < 2 ^ 52) :
    exec false tr (.BITFIELD true false false d n 61 8 0xff8 0xfff) s =
      .ok (s.wX d (BitVec.ofNat 64 (t * 4096 + 8 * (v % 512)))).next := by
  show Res.ok (State.next (s.wX d (BitVec.ofNat 64 (((s.rX d).toNat &&& (ones 64 - 0xfff)) |||
    ((((s.rX d).toNat &&& (ones 64 - 0xff8)) ||| (rorN 64 (s.rX n).toNat 61 &&& 0xff8)) &&& 0xfff))))) = _
  rw [hd, hn, bfi_val t v ht hv]

/-- `UBFX Xd, Xn, #12, #9`. -/
theorem exec_ubfx12 (tr : Translator) (s : State) (d n : Nat) :
    exec false tr (.BITFIELD true true false d n 12 20 (rorN 64 (2 ^ 21 - 1) 12) 511) s =
      .ok (s.wX d (BitVec.ofNat 64 ((s.rX n).toNat / 2 ^ 12 % 512))).next := by
  show Res.ok (State.next (s.wX d (BitVec.ofNat 64 ((0 &&& (ones 64 - 511)) |||
    (((0 &&& (ones 64 - rorN 64 (2 ^ 21 - 1) 12)) ||| (rorN 64 (s.rX n).toNat 12 &&& rorN 64 (2 ^ 21 - 1) 12)) &&& 511))))) = _
  have m : rorN 64 (2 ^ 21 - 1) 12 &&& 511 = 2 ^ 9 - 1 := by decide
  have r := ror_low (s.rX n).toNat 12 (s.rX n).isLt (by decide)
  have e : rorN 64 (s.rX n).toNat 12 % 2 ^ 9 = (s.rX n).toNat / 2 ^ 12 % 2 ^ 9 := by
    rw [← Nat.mod_two_pow_mod_two_pow (rorN 64 (s.rX n).toNat 12) (show 9 ≤ 64 - 12 by decide), r]
  rw [Nat.zero_land, Nat.zero_land, Nat.zero_lor, Nat.zero_lor, Nat.land_assoc, m, land_mod, e]

theorem dec_ubfx12 : decode 0xd34c502b = .BITFIELD true true false 11 1 12 20 (rorN 64 (2 ^ 21 - 1) 12) 511 := rfl

/-- `STR XZR, [Xn, Xm, LSL #3]`. -/
theorem exec_strReg0 (tr : Translator) (s : State) (n m : Nat) (a : BitVec 64) (hn : n < 31)
    (ha : s.rX n + extendReg true (s.rX m) .UXTX 3 = a) (hal : a.toNat % 8 = 0) (ht : ∃ d, tr .WRITE a = .ok a d) :
    exec false tr (.LDST .STORE 3 false 64 31 n (.reg m .UXTX 3) false) s =
      .ok { s with mem := writeLE s.mem a 0 8, PC := s.PC + 4 } := by
  show ((memWrite tr s (s.rXSP n + extendReg true (s.rX m) .UXTX 3) 8 (storeVal s 31 8) false).bind fun s1 =>
    Res.ok (State.next s1)) = _
  rw [rXSP_lt s n hn, ha, memWrite_id tr s a _ _ hal ht, storeVal_zr31]
  rfl

theorem uxtx3 (k : Nat) (hk : k < 512) : extendReg true (BitVec.ofNat 64 k) .UXTX 3 = BitVec.ofNat 64 (8 * k) := by
  have h : (BitVec.ofNat 64 k).toNat = k := toNat_ofNat_lt (by omega)
  show BitVec.ofNat 64 (((BitVec.ofNat 64 k).toNat % 2 ^ 64) * 2 ^ 3 % 2 ^ 64) = _
  rw [h, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show k * 2 ^ 3 < 2 ^ 64 by omega),
    show k * 2 ^ 3 = 8 * k from Nat.mul_comm _ _]

end PtOs.FrameBin
