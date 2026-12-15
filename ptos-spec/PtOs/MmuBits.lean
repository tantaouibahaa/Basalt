/-!
# Bits and bytes of the translated page-table code

`PtOs.Generated.Mmu` computes descriptors with `|` and `&` on `u64`s and
reads and writes them with `read_volatile`/`write_volatile` in the byte
memory `Rust.Mem`; the model's descriptors are `mkDesc` values read with
`readDesc` from the ARM64 model's memory. This file relates the two:

* `armMem m`: the ARM64 model's view of the Rust memory `m` (the same
  bytes, addressed by `BitVec 64`).
* `readUsize_desc`, `writeUsize_slot`: an aligned 64-bit read is `readDesc`,
  an aligned 64-bit write of slot `i` of frame `t` is `writeSlot`.
* `lor_split`, `land_split`: `|` and `&` work separately on the low `n`
  bits and the rest; from them, what masking and or-ing do to the
  descriptor shapes pt-os uses (`desc_addr`, `desc_low`, `or_desc`, …).
-/

import PtOs.System
import Rust.Core
import PtOs.FrameBits

namespace PtOs.MmuBits

open Arm64

/-! ## Bits -/

theorem testBit_ext {x y : Nat} (h : ∀ i, Nat.testBit x i = Nat.testBit y i) : x = y := by
  have hx : x < 2 ^ (x + y) := Nat.lt_of_lt_of_le (Nat.lt_two_pow x) (Nat.pow_le_pow_right (Nat.le_add_right x y))
  have hy : y < 2 ^ (x + y) := Nat.lt_of_lt_of_le (Nat.lt_two_pow y) (Nat.pow_le_pow_right (by omega))
  have h1 := PtOs.FrameBits.le_of_testBit (x + y) x y hx (fun i hi => by rw [← h i]; exact hi)
  have h2 := PtOs.FrameBits.le_of_testBit (x + y) y x hy (fun i hi => by rw [h i]; exact hi)
  omega

/-- Bit `i ≥ n` of `a + 2^n * b` is bit `i - n` of `b`. -/
theorem testBit_split {a b n i : Nat} (ha : a < 2 ^ n) :
    Nat.testBit (a + 2 ^ n * b) i = if i < n then Nat.testBit a i else Nat.testBit b (i - n) := by
  by_cases hi : i < n
  · rw [if_pos hi, testBit_add_two_pow_mul_low ha hi]
  · rw [if_neg hi]
    have e : i = n + (i - n) := by omega
    rw [e, testBit_add_two_pow_mul_high ha, Nat.add_sub_cancel_left]

theorem lor_split {a b c d n : Nat} (ha : a < 2 ^ n) (hc : c < 2 ^ n) :
    (a + 2 ^ n * b) ||| (c + 2 ^ n * d) = (a ||| c) + 2 ^ n * (b ||| d) := by
  apply testBit_ext
  intro i
  rw [Nat.testBit_lor, testBit_split ha, testBit_split hc, testBit_split (Nat.lor_lt_two_pow ha hc)]
  by_cases hi : i < n
  · rw [if_pos hi, if_pos hi, if_pos hi, Nat.testBit_lor]
  · rw [if_neg hi, if_neg hi, if_neg hi, Nat.testBit_lor]

theorem land_split {a b c d n : Nat} (ha : a < 2 ^ n) (hc : c < 2 ^ n) :
    (a + 2 ^ n * b) &&& (c + 2 ^ n * d) = (a &&& c) + 2 ^ n * (b &&& d) := by
  apply testBit_ext
  intro i
  rw [Nat.testBit_land, testBit_split ha, testBit_split hc, testBit_split (Nat.land_lt_two_pow ha hc)]
  by_cases hi : i < n
  · rw [if_pos hi, if_pos hi, if_pos hi, Nat.testBit_land]
  · rw [if_neg hi, if_neg hi, if_neg hi, Nat.testBit_land]

theorem testBit_low_mask (n i : Nat) : Nat.testBit (2 ^ n - 1) i = decide (i < n) := by
  have h := PtOs.FrameBits.testBit_compl n 0 i (Nat.two_pow_pos n)
  rw [Nat.sub_zero, PtOs.FrameBits.testBit_zero_left] at h
  rw [h]
  cases decide (i < n) <;> rfl

theorem land_low_mask {x n : Nat} (h : x < 2 ^ n) : x &&& (2 ^ n - 1) = x := by
  apply testBit_ext
  intro i
  rw [Nat.testBit_land, testBit_low_mask]
  by_cases hi : i < n
  · rw [decide_eq_true hi]
    cases Nat.testBit x i <;> rfl
  · rw [decide_eq_false hi, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega)))]
    rfl

theorem land_mod {x n : Nat} : x &&& (2 ^ n - 1) = x % 2 ^ n := by
  have hm : 2 ^ n - 1 < 2 ^ n := by have := Nat.two_pow_pos n; omega
  have e1 : x = x % 2 ^ n + 2 ^ n * (x / 2 ^ n) := (Nat.mod_add_div x (2 ^ n)).symm
  have e2 : 2 ^ n - 1 = (2 ^ n - 1) + 2 ^ n * 0 := by rw [Nat.mul_zero, Nat.add_zero]
  rw [e1, e2, land_split (Nat.mod_lt x (Nat.two_pow_pos n)) hm, Nat.land_zero, Nat.mul_zero, Nat.add_zero,
    land_low_mask (Nat.mod_lt x (Nat.two_pow_pos n)), ← e1]

/-! ## Descriptor shapes

A descriptor is `lo + 2^12 * (f + 2^36 * h)`: attribute bits `lo`
(bits 0–11), the frame number `f` (bits 12–47) and the upper attributes
`h` (bits 48–63). -/

/-- `mkDesc` in that shape. -/
theorem mkDescNat_shape (lo : List Bool) (f : Nat) (hi : List Bool) :
    mkDescNat lo f hi = bitsVal lo + 2 ^ 12 * (f + 2 ^ 36 * (16 * bitsVal hi)) := by
  unfold mkDescNat
  have e : (2 : Nat) ^ 40 = 2 ^ 36 * 16 := Nat.pow_add 2 36 4
  rw [e, Nat.mul_assoc]

/-- `ADDR_MASK` (`0x0000_ffff_ffff_f000`) in that shape. -/
theorem addrMask_shape : (281474976706560 : Nat) = 0 + 2 ^ 12 * ((2 ^ 36 - 1) + 2 ^ 36 * 0) := by decide

/-- `d & ADDR_MASK` is the frame address of a descriptor. -/
theorem desc_addr {lo f h : Nat} (hlo : lo < 2 ^ 12) (hf : f < 2 ^ 36) :
    (lo + 2 ^ 12 * (f + 2 ^ 36 * h)) &&& 281474976706560 = 2 ^ 12 * f := by
  rw [addrMask_shape, land_split hlo (Nat.two_pow_pos 12), Nat.land_zero, Nat.zero_add,
    land_split hf (by have := Nat.two_pow_pos 36; omega), Nat.land_zero, Nat.mul_zero, Nat.add_zero, land_low_mask hf]

/-- `d & m`, for `m` in the low 12 bits, sees only the attribute bits. -/
theorem desc_low {lo X m : Nat} (hlo : lo < 2 ^ 12) (hm : m < 2 ^ 12) : (lo + 2 ^ 12 * X) &&& m = lo &&& m := by
  have e : m = m + 2 ^ 12 * 0 := by rw [Nat.mul_zero, Nat.add_zero]
  rw [e, land_split hlo hm, Nat.land_zero, Nat.mul_zero, Nat.add_zero, ← e]

/-- A frame address or-ed with attribute bits. -/
theorem or_desc {lo f h : Nat} (hf : f < 2 ^ 36) (hlo : lo < 2 ^ 12) :
    (2 ^ 12 * f) ||| (lo + 2 ^ 12 * (2 ^ 36 * h)) = lo + 2 ^ 12 * (f + 2 ^ 36 * h) := by
  have e1 : 2 ^ 12 * f = 0 + 2 ^ 12 * f := (Nat.zero_add _).symm
  rw [e1, lor_split (Nat.two_pow_pos 12) hlo, Nat.zero_lor]
  have e2 : f = f + 2 ^ 36 * 0 := by rw [Nat.mul_zero, Nat.add_zero]
  have e3 : 2 ^ 36 * h = 0 + 2 ^ 36 * h := (Nat.zero_add _).symm
  rw [e2, e3, lor_split hf (Nat.two_pow_pos 36), Nat.lor_zero, Nat.zero_lor, Nat.mul_zero, Nat.add_zero, Nat.zero_add]

/-! ## Bytes

The Rust memory `Rust.Mem` and the ARM64 model's memory hold the same
bytes: `armMem m` is `m` seen by the model. -/

def armMem (m : Rust.Mem) : BitVec 64 → BitVec 8 := fun x => BitVec.ofNat 8 (m x.toNat).toNat

theorem armMem_byte (m : Rust.Mem) {A : Nat} (h : A < 2 ^ 64) : (armMem m (BitVec.ofNat 64 A)).toNat = (m A).toNat := by
  unfold armMem
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat_of_lt h]
  exact Nat.mod_eq_of_lt (m A).toNat_lt

/-- The little-endian value of `n` bytes of `m` at `A`. -/
def leN (m : Rust.Mem) : Nat → Nat → Nat
  | _, 0 => 0
  | A, n + 1 => (m A).toNat + 256 * leN m (A + 1) n

theorem readLE_armMem (m : Rust.Mem) : ∀ (n A : Nat), A + n ≤ 2 ^ 64 →
    readLE (armMem m) (BitVec.ofNat 64 A) n = leN m A n := by
  intro n
  induction n with
  | zero => intro A _; rfl
  | succ n ih =>
    intro A h
    rw [PtOs.readLE_succ, armMem_byte m (by omega), PtOs.ofNat_add_one, ih (A + 1) (by omega)]
    rfl

theorem le64_toNat (m : Rust.Mem) (A : Nat) : (Rust.le64 m A).toNat = leN m A 8 := by
  have b0 := (m A).toNat_lt
  have b1 := (m (A + 1)).toNat_lt
  have b2 := (m (A + 2)).toNat_lt
  have b3 := (m (A + 3)).toNat_lt
  have b4 := (m (A + 4)).toNat_lt
  have b5 := (m (A + 5)).toNat_lt
  have b6 := (m (A + 6)).toNat_lt
  have b7 := (m (A + 7)).toNat_lt
  have hs : UInt8.size = 256 := rfl
  rw [hs] at b0 b1 b2 b3 b4 b5 b6 b7
  have hl : leN m A 8 = (m A).toNat + 256 * ((m (A + 1)).toNat + 256 * ((m (A + 1 + 1)).toNat + 256 * ((m (A + 1 + 1 + 1)).toNat
      + 256 * ((m (A + 1 + 1 + 1 + 1)).toNat + 256 * ((m (A + 1 + 1 + 1 + 1 + 1)).toNat
      + 256 * ((m (A + 1 + 1 + 1 + 1 + 1 + 1)).toNat + 256 * ((m (A + 1 + 1 + 1 + 1 + 1 + 1 + 1)).toNat + 256 * 0))))))) := rfl
  have e2 : A + 1 + 1 = A + 2 := rfl
  have e3 : A + 1 + 1 + 1 = A + 3 := rfl
  have e4 : A + 1 + 1 + 1 + 1 = A + 4 := rfl
  have e5 : A + 1 + 1 + 1 + 1 + 1 = A + 5 := rfl
  have e6 : A + 1 + 1 + 1 + 1 + 1 + 1 = A + 6 := rfl
  have e7 : A + 1 + 1 + 1 + 1 + 1 + 1 + 1 = A + 7 := rfl
  rw [hl, e7, e6, e5, e4, e3, e2]
  unfold Rust.le64
  show (BitVec.ofNat 64 _).toNat = _
  rw [BitVec.toNat_ofNat]
  have p1 : (2 : Nat) ^ 8 = 256 := rfl
  have p2 : (2 : Nat) ^ 16 = 65536 := rfl
  have p3 : (2 : Nat) ^ 24 = 16777216 := rfl
  have p4 : (2 : Nat) ^ 32 = 4294967296 := rfl
  have p5 : (2 : Nat) ^ 40 = 1099511627776 := rfl
  have p6 : (2 : Nat) ^ 48 = 281474976710656 := rfl
  have p7 : (2 : Nat) ^ 56 = 72057594037927936 := rfl
  have p8 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  rw [p1, p2, p3, p4, p5, p6, p7, p8, Nat.mod_eq_of_lt (by omega)]
  omega

/-- An aligned 64-bit read is the model's descriptor read. -/
theorem readUsize_desc {m : Rust.Mem} {a v : UInt64} (h : Rust.readUsize m a = .ok v) :
    BitVec.ofNat 64 v.toNat = readDesc (armMem m) (BitVec.ofNat 64 a.toNat) ∧ a.toNat ≠ 0 ∧ a.toNat % 8 = 0 := by
  unfold Rust.readUsize at h
  by_cases h0 : a.toNat = 0
  · rw [if_pos h0] at h
    exact (Rust.ok_ne_ub h.symm).elim
  rw [if_neg h0] at h
  by_cases h8 : a.toNat % 8 = 0
  · rw [if_pos h8] at h
    refine ⟨?_, h0, h8⟩
    rw [← Rust.ok_inj h]
    have hA : a.toNat + 8 ≤ 2 ^ 64 := by have := a.toBitVec.isLt; have : a.toNat < 2 ^ 64 := this; omega
    unfold readDesc
    rw [readLE_armMem m 8 a.toNat hA, le64_toNat]
  · rw [if_neg h8] at h
    exact (Rust.ok_ne_ub h.symm).elim

/-- An aligned 64-bit write of slot `i` of frame `t` is `writeSlot`. -/
theorem writeUsize_slot {m m' : Rust.Mem} {a v : UInt64} {t i : Nat} (h : Rust.writeUsize m a v = .ok m')
    (ha : a.toNat = t * 4096 + i * 8) (hi : i < 512) :
    armMem m' = writeSlot (armMem m) t i (BitVec.ofNat 64 v.toNat) := by
  unfold Rust.writeUsize at h
  by_cases h0 : a.toNat = 0
  · rw [if_pos h0] at h
    exact (Rust.ok_ne_ub h.symm).elim
  rw [if_neg h0] at h
  by_cases h8 : a.toNat % 8 = 0
  · rw [if_pos h8] at h
    rw [← Rust.ok_inj h]
    funext x
    unfold armMem writeSlot
    by_cases hx : x.toNat / 8 = t * 512 + i
    · have hr : a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 8 := by omega
      rw [if_pos hr, if_pos hx]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat_of_lt (show v.toNat < 2 ^ 64 from v.toBitVec.isLt)]
      have e : x.toNat - a.toNat = x.toNat % 8 := by omega
      unfold Rust.byteOf
      rw [UInt8.toNat_ofNat, e, Nat.shiftRight_eq]
      exact Nat.mod_mod _ _
    · have hr : ¬(a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 8) := fun hr => hx (by omega)
      rw [if_neg hr, if_neg hx]
  · rw [if_neg h8] at h
    exact (Rust.ok_ne_ub h.symm).elim

end PtOs.MmuBits
