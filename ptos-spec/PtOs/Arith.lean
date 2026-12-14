/-!
# Arithmetic on descriptors, addresses and bytes

Symbolic lemmas used by the page-table proofs. Nothing here evaluates a
division or a remainder on a literal: `checker2` has no `Nat`
acceleration yet, and such an evaluation exhausts its work budget. Bit
patterns are therefore written as lists of booleans (`bitsVal`), whose
bits are read off structurally.
-/

import Arm64.Proofs

namespace PtOs

open Arm64

/-! ## Case analysis helpers -/

theorem opt_cases {α : Type} (o : Option α) : o = .none ∨ ∃ a, o = .some a := by
  cases o with
  | none => exact Or.inl rfl
  | some a => exact Or.inr ⟨a, rfl⟩

/-! ## Bits of sums -/

theorem two_pow_mul_pos (n : Nat) : 0 < 2 ^ n := Nat.two_pow_pos n

/-- `a + 2^n * b < 2^(n+m)` for `a < 2^n`, `b < 2^m`. -/
theorem add_two_pow_mul_lt {a b n m : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ m) : a + 2 ^ n * b < 2 ^ (n + m) := by
  have h1 : 2 ^ n * (b + 1) ≤ 2 ^ n * 2 ^ m := Nat.mul_le_mul_left (2 ^ n) hb
  have h2 : 2 ^ n * (b + 1) = 2 ^ n * b + 2 ^ n := by rw [Nat.left_distrib, Nat.mul_one]
  rw [Nat.pow_add]
  omega

theorem div_add_two_pow_mul {a b n : Nat} (ha : a < 2 ^ n) : (a + 2 ^ n * b) / 2 ^ n = b := by
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt ha, Nat.zero_add]

theorem shiftRight_add_two_pow_mul {a b n : Nat} (ha : a < 2 ^ n) : (a + 2 ^ n * b) >>> n = b := by
  rw [Nat.shiftRight_eq]
  exact div_add_two_pow_mul ha

/-- The low bits of `a + 2^n * b` are those of `a`. -/
theorem testBit_add_two_pow_mul_low {a b n i : Nat} (ha : a < 2 ^ n) (hi : i < n) :
    Nat.testBit (a + 2 ^ n * b) i = Nat.testBit a i := by
  unfold Nat.testBit
  rw [Nat.shiftRight_eq, Nat.shiftRight_eq]
  have e : 2 ^ n = 2 ^ i * (2 * 2 ^ (n - i - 1)) := by
    rw [← Nat.two_pow_succ, ← Nat.pow_add]
    have : i + (n - i - 1 + 1) = n := by omega
    rw [this]
  rw [e, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- The bits of `a + 2^n * b` from `n` on are those of `b`. -/
theorem testBit_add_two_pow_mul_high {a b n : Nat} (ha : a < 2 ^ n) (i : Nat) :
    Nat.testBit (a + 2 ^ n * b) (n + i) = Nat.testBit b i := by
  unfold Nat.testBit
  rw [Nat.shiftRight_add, shiftRight_add_two_pow_mul ha]

/-- `(a + 2^n * b) % 2^n = a` for `a < 2^n`. -/
theorem mod_add_two_pow_mul {a b n : Nat} (ha : a < 2 ^ n) : (a + 2 ^ n * b) % 2 ^ n = a := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

/-! ## Bit lists -/

/-- The number whose binary digits, least significant first, are `l`. -/
def bitsVal : List Bool → Nat
  | [] => 0
  | b :: l => 2 * bitsVal l + b2n b

/-- Bit `i` of a bit list (`false` past its end). -/
def bitAt : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: l, i + 1 => bitAt l i

theorem b2n_le_one (b : Bool) : b2n b ≤ 1 := by
  cases b
  · exact Nat.zero_le 1
  · exact Nat.le_refl 1

theorem bitsVal_lt (l : List Bool) : bitsVal l < 2 ^ l.length := by
  induction l with
  | nil => exact Nat.lt_succ_self 0
  | cons b l ih =>
    have hb := b2n_le_one b
    show 2 * bitsVal l + b2n b < 2 ^ (l.length + 1)
    rw [Nat.two_pow_succ]
    omega

theorem testBit_bitsVal (l : List Bool) : ∀ i, Nat.testBit (bitsVal l) i = bitAt l i := by
  induction l with
  | nil =>
    intro i
    show Nat.testBit 0 i = false
    unfold Nat.testBit
    rw [Nat.shiftRight_eq, Nat.zero_div]
    rfl
  | cons b l ih =>
    intro i
    cases i with
    | zero =>
      show Nat.testBit (2 * bitsVal l + b2n b) 0 = b
      rw [Nat.testBit_zero, Nat.two_mul_add_mod_two (b2n_le_one b)]
      cases b <;> rfl
    | succ i =>
      show Nat.testBit (2 * bitsVal l + b2n b) (i + 1) = bitAt l i
      rw [Nat.testBit_succ, Nat.two_mul_add_div_two (b2n_le_one b)]
      exact ih i

/-! ## Descriptors

`mkDesc lo addr hi` is the 64-bit descriptor with bits 0–11 from `lo`,
the output/next-level address `addr * 4096` in bits 12–47, and bits 52–63
from `hi` (`lo` has 12 entries, `hi` at most 12, `addr < 2^36`). -/

def mkDescNat (lo : List Bool) (addr : Nat) (hi : List Bool) : Nat :=
  bitsVal lo + 2 ^ 12 * (addr + 2 ^ 40 * bitsVal hi)

def mkDesc (lo : List Bool) (addr : Nat) (hi : List Bool) : BitVec 64 :=
  BitVec.ofNat 64 (mkDescNat lo addr hi)

/-- The shape conditions of `mkDesc`. -/
structure DescOk (lo : List Bool) (addr : Nat) (hi : List Bool) : Prop where
  lo_len : lo.length = 12
  hi_len : hi.length ≤ 12
  addr_lt : addr < 2 ^ 36

theorem lt_pow_mono {x m n : Nat} (h : x < 2 ^ m) (hmn : m ≤ n) : x < 2 ^ n :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right hmn)

theorem mkDescNat_lt {lo hi : List Bool} {addr : Nat} (h : DescOk lo addr hi) : mkDescNat lo addr hi < 2 ^ 64 := by
  have hlo : bitsVal lo < 2 ^ 12 := by
    have := bitsVal_lt lo
    rw [h.lo_len] at this
    exact this
  have hhi : bitsVal hi < 2 ^ 12 := lt_pow_mono (bitsVal_lt hi) h.hi_len
  have ha : addr < 2 ^ 40 := lt_pow_mono h.addr_lt (by decide)
  have h1 : addr + 2 ^ 40 * bitsVal hi < 2 ^ (40 + 12) := add_two_pow_mul_lt ha hhi
  exact add_two_pow_mul_lt hlo h1

theorem mkDesc_toNat {lo hi : List Bool} {addr : Nat} (h : DescOk lo addr hi) :
    (mkDesc lo addr hi).toNat = mkDescNat lo addr hi :=
  BitVec.toNat_ofNat_of_lt (mkDescNat_lt h)

theorem bitsVal_lo_lt {lo : List Bool} (h : lo.length = 12) : bitsVal lo < 2 ^ 12 := by
  have := bitsVal_lt lo
  rw [h] at this
  exact this

/-- Bits 0–11 of a descriptor. -/
theorem mkDesc_bit_lo {lo hi : List Bool} {addr : Nat} (h : DescOk lo addr hi) {i : Nat} (hi12 : i < 12) :
    bit (mkDesc lo addr hi) i = bitAt lo i := by
  unfold bit BitVec.getLsbD
  rw [mkDesc_toNat h]
  unfold mkDescNat
  rw [testBit_add_two_pow_mul_low (bitsVal_lo_lt h.lo_len) hi12, testBit_bitsVal]

/-- Bits 52–63 of a descriptor. -/
theorem mkDesc_bit_hi {lo hi : List Bool} {addr : Nat} (h : DescOk lo addr hi) (j : Nat) :
    bit (mkDesc lo addr hi) (12 + (40 + j)) = bitAt hi j := by
  unfold bit BitVec.getLsbD
  rw [mkDesc_toNat h]
  unfold mkDescNat
  rw [testBit_add_two_pow_mul_high (bitsVal_lo_lt h.lo_len), testBit_add_two_pow_mul_high (lt_pow_mono (n := 40) h.addr_lt (by decide)),
    testBit_bitsVal]

/-- The address field (bits 12–47). -/
theorem mkDesc_fld_addr {lo hi : List Bool} {addr : Nat} (h : DescOk lo addr hi) :
    fld (mkDesc lo addr hi) 12 36 = addr := by
  unfold fld
  rw [BitVec.toNat_extractLsb', mkDesc_toNat h]
  unfold mkDescNat
  rw [shiftRight_add_two_pow_mul (bitsVal_lo_lt h.lo_len)]
  have e : (2 : Nat) ^ 40 = 2 ^ 36 * 2 ^ 4 := Nat.pow_add 2 36 4
  rw [e, Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h.addr_lt]

/-! ## The zero descriptor -/

theorem bit_zero_desc (i : Nat) : bit (0 : BitVec 64) i = false := by
  unfold bit BitVec.getLsbD
  rw [BitVec.toNat_zero]
  unfold Nat.testBit
  rw [Nat.shiftRight_eq, Nat.zero_div]
  rfl

/-! ## TTBR0: table base and ASID -/

/-- `TTBR0_EL1` for an L1 table at frame `l1` with ASID `a`
(`AddressSpace::ttbr0`: `l1 | asid << 48`, `src/arch/mmu.rs:334-336`). -/
def ttbrOf (l1 a : Nat) : BitVec 64 := BitVec.ofNat 64 (l1 * 4096 + 2 ^ 48 * a)

theorem ttbr_lt {l1 a : Nat} (hl : l1 < 2 ^ 36) (ha : a < 2 ^ 16) : l1 * 4096 + 2 ^ 48 * a < 2 ^ 64 := by
  have h1 : l1 * 4096 < 2 ^ 48 := by
    have e : (2 : Nat) ^ 48 = 2 ^ 36 * 4096 := Nat.pow_add 2 36 12
    rw [e, Nat.mul_comm l1, Nat.mul_comm (2 ^ 36)]
    exact Nat.mul_lt_mul_of_lt_left 4096 (by decide) hl
  exact add_two_pow_mul_lt h1 ha

end PtOs
