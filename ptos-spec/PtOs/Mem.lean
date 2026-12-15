/-!
# Descriptor slots in byte memory

The model's memory is `BitVec 64 → BitVec 8`; the walk reads a
descriptor as 8 little-endian bytes (`readDesc`). Table frames are
4 KiB-aligned, so slot `i` of frame `t` is the 8 bytes at
`t * 4096 + i * 8`. This file gives the memory effects of the kernel's
page-table writes and what `readDesc` sees after them:

* `writeSlot mem t i v`: the aligned 64-bit store of `v` into slot `i`
  of frame `t` (a `write_volatile` of a `u64`, `src/arch/mmu.rs:326, 373,
  407, 425`);
* `zeroFrame mem t`: `alloc_frame` zeroing a frame (`src/mem/frame.rs:75`);
* `writeTable mem t D`: the 512 stores filling a table (`mmu.rs:324-327`).
-/

import PtOs.Walk

namespace PtOs

open Arm64

/-! ## Division facts for slot bytes -/

theorem mod_mul_split (x a b : Nat) (ha : 0 < a) (hb : 0 < b) : x % (a * b) = x % a + a * (x / a % b) := by
  have hD := Nat.mod_add_div (x / a) b
  have hx := Nat.mod_add_div x a
  have e1 : a * (x / a) = a * (x / a % b) + a * b * (x / a / b) := by
    rw [Nat.mul_assoc, ← Nat.left_distrib, hD]
  have hr : x % a < a := Nat.mod_lt x ha
  have hR : x / a % b < b := Nat.mod_lt _ hb
  have h3 : a * (x / a % b + 1) ≤ a * b := Nat.mul_le_mul_left a hR
  have h4 : a * (x / a % b + 1) = a * (x / a % b) + a := Nat.mul_succ _ _
  have u := Nat.div_mod_unique (n := x) (m := a * b) (q := x / a / b) (r := x % a + a * (x / a % b)) (by omega)
    (by omega)
  exact u.2

/-- Slots are determined by their word index. (`omega` here cannot do
this integer step, hence the division argument.) -/
theorem word_inj {t i t' i' : Nat} (hi : i < 512) (hi' : i' < 512) (h : t' * 512 + i' = t * 512 + i) :
    t' = t ∧ i' = i := by
  have a := Nat.div_mod_unique (n := t * 512 + i) (m := 512) (q := t) (r := i) hi (by omega)
  have b := Nat.div_mod_unique (n := t * 512 + i) (m := 512) (q := t') (r := i') hi' (by omega)
  exact ⟨b.1.symm.trans a.1, b.2.symm.trans a.2⟩

/-- The byte offset facts of slot `i` of frame `t`. -/
structure SlotByte (t i k : Nat) : Prop where
  lt : t * 4096 + i * 8 + k < 2 ^ 64
  frame : (t * 4096 + i * 8 + k) / 4096 = t
  word : (t * 4096 + i * 8 + k) / 8 = t * 512 + i
  byte : (t * 4096 + i * 8 + k) % 8 = k
  idx : (t * 4096 + i * 8 + k) % 4096 / 8 = i

theorem two_pow_48 : (2 : Nat) ^ 36 * 4096 = 2 ^ 48 := (Nat.pow_add 2 36 12).symm

theorem slot_lt_pow {t i k : Nat} (ht : t < 2 ^ 36) (hi : i < 512) (hk : k < 8) :
    t * 4096 + i * 8 + k < 2 ^ 48 := by
  have h1 : (t + 1) * 4096 ≤ 2 ^ 36 * 4096 := Nat.mul_le_mul_right 4096 ht
  have h2 : (t + 1) * 4096 = t * 4096 + 4096 := Nat.succ_mul t 4096
  rw [h2, two_pow_48] at h1
  have key : ∀ M : Nat, t * 4096 + 4096 ≤ M → t * 4096 + i * 8 + k < M := fun M h => by omega
  exact key _ h1

theorem slotByte_lt {t i k : Nat} (ht : t < 2 ^ 36) (hi : i < 512) (hk : k < 8) :
    t * 4096 + i * 8 + k < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (slot_lt_pow ht hi hk) (Nat.pow_le_pow_right (by decide))

theorem slotByte_frame {t i k : Nat} (hi : i < 512) (hk : k < 8) : (t * 4096 + i * 8 + k) / 4096 = t :=
  Nat.div_eq_of_lt_le (by omega) (by omega)

theorem slotByte_word {t i k : Nat} (hk : k < 8) : (t * 4096 + i * 8 + k) / 8 = t * 512 + i :=
  Nat.div_eq_of_lt_le (by omega) (by omega)

theorem slotByte_byte {t i k : Nat} (hk : k < 8) : (t * 4096 + i * 8 + k) % 8 = k :=
  (Nat.div_mod_unique (q := t * 512 + i) hk (by omega)).2

theorem slotByte_idx {t i k : Nat} (hi : i < 512) (hk : k < 8) : (t * 4096 + i * 8 + k) % 4096 / 8 = i := by
  have hm : (t * 4096 + i * 8 + k) % 4096 = i * 8 + k :=
    (Nat.div_mod_unique (q := t) (by omega) (by omega)).2
  rw [hm]
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

theorem slotByte {t i k : Nat} (ht : t < 2 ^ 36) (hi : i < 512) (hk : k < 8) : SlotByte t i k :=
  ⟨slotByte_lt ht hi hk, slotByte_frame hi hk, slotByte_word hk, slotByte_byte hk, slotByte_idx hi hk⟩

theorem slot_lt {t i : Nat} (ht : t < 2 ^ 36) (hi : i < 512) : t * 4096 + i * 8 + 8 ≤ 2 ^ 64 := by
  have h := (slotByte ht hi (k := 7) (by decide)).lt
  have key : ∀ M : Nat, t * 4096 + i * 8 + 7 < M → t * 4096 + i * 8 + 8 ≤ M := fun M h => h
  exact key _ h

/-! ## Reading eight bytes -/

theorem ofNat_add_one (x : Nat) : BitVec.ofNat 64 x + 1 = BitVec.ofNat 64 (x + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  show (x % 2 ^ 64 + 1 % 2 ^ 64) % 2 ^ 64 = (x + 1) % 2 ^ 64
  rw [← Nat.add_mod]

theorem readLE_succ (mem : BitVec 64 → BitVec 8) (a : BitVec 64) (n : Nat) :
    readLE mem a (n + 1) = (mem a).toNat + 256 * readLE mem (a + 1) n := rfl

theorem shift8_succ (v j : Nat) : v >>> (8 * (j + 1)) = (v >>> (8 * j)) >>> 8 := by
  rw [← Nat.shiftRight_add]
  have : 8 * (j + 1) = 8 * j + 8 := Nat.mul_succ 8 j
  rw [this]

/-- `x % 2^(8(n+1)) = x % 256 + 256 * ((x >>> 8) % 2^(8n))`. -/
theorem mod_byte_split (x n : Nat) : x % 2 ^ (8 * (n + 1)) = x % 256 + 256 * ((x >>> 8) % 2 ^ (8 * n)) := by
  have e : (2 : Nat) ^ (8 * (n + 1)) = 2 ^ 8 * 2 ^ (8 * n) := by
    rw [← Nat.pow_add]
    have : 8 * (n + 1) = 8 + 8 * n := by omega
    rw [this]
  rw [e, mod_mul_split x (2 ^ 8) (2 ^ (8 * n)) (Nat.two_pow_pos 8) (Nat.two_pow_pos _), Nat.shiftRight_eq]

/-- Eight bytes holding the little-endian bytes of `v` read back as `v`. -/
theorem readLE_bytes (mem : BitVec 64 → BitVec 8) (A v : Nat)
    (hb : ∀ k, k < 8 → mem (BitVec.ofNat 64 (A + k)) = BitVec.ofNat 8 (v >>> (8 * k))) :
    ∀ n j, j + n ≤ 8 → readLE mem (BitVec.ofNat 64 (A + j)) n = (v >>> (8 * j)) % 2 ^ (8 * n) := by
  intro n
  induction n with
  | zero =>
    intro j _
    show 0 = (v >>> (8 * j)) % 2 ^ 0
    rw [Nat.pow_zero, Nat.mod_one]
  | succ n ih =>
    intro j hj
    rw [readLE_succ, hb j (by omega), ofNat_add_one, Nat.add_assoc, ih (j + 1) (by omega), shift8_succ,
      mod_byte_split, BitVec.toNat_ofNat]

theorem readDesc_bytes (mem : BitVec 64 → BitVec 8) (A : Nat) (v : BitVec 64)
    (hb : ∀ k, k < 8 → mem (BitVec.ofNat 64 (A + k)) = BitVec.ofNat 8 (v.toNat >>> (8 * k))) :
    readDesc mem (BitVec.ofNat 64 A) = v := by
  have h := readLE_bytes mem A v.toNat hb 8 0 (by decide)
  rw [Nat.add_zero] at h
  unfold readDesc
  rw [h, Nat.mul_zero, Nat.shiftRight_zero]
  show BitVec.ofNat 64 (v.toNat % 2 ^ 64) = v
  rw [BitVec.toNat_mod, BitVec.ofNat_toNat]

theorem readLE_congr (mem mem' : BitVec 64 → BitVec 8) (A : Nat) :
    ∀ n, (∀ k, k < n → mem' (BitVec.ofNat 64 (A + k)) = mem (BitVec.ofNat 64 (A + k))) →
      readLE mem' (BitVec.ofNat 64 A) n = readLE mem (BitVec.ofNat 64 A) n := by
  intro n
  induction n generalizing A with
  | zero => intro _; rfl
  | succ n ih =>
    intro hb
    rw [readLE_succ, readLE_succ, ofNat_add_one]
    have h0 := hb 0 (Nat.succ_pos n)
    rw [Nat.add_zero] at h0
    rw [h0, ih (A + 1) (fun k hk => by
      have := hb (k + 1) (by omega)
      have e : A + 1 + k = A + (k + 1) := by omega
      rw [e]
      exact this)]

theorem readDesc_congr (mem mem' : BitVec 64 → BitVec 8) (A : Nat)
    (hb : ∀ k, k < 8 → mem' (BitVec.ofNat 64 (A + k)) = mem (BitVec.ofNat 64 (A + k))) :
    readDesc mem' (BitVec.ofNat 64 A) = readDesc mem (BitVec.ofNat 64 A) := by
  unfold readDesc
  rw [readLE_congr mem mem' A 8 hb]

/-! ## Slot addresses -/

theorem slot_toNat {t i k : Nat} (ht : t < 2 ^ 36) (hi : i < 512) (hk : k < 8) :
    (BitVec.ofNat 64 (t * 4096 + i * 8 + k)).toNat = t * 4096 + i * 8 + k :=
  BitVec.toNat_ofNat_of_lt (slotByte ht hi hk).lt

/-- Memory that is unchanged in frame `t` reads the same descriptors
there. -/
theorem readDesc_frame (mem mem' : BitVec 64 → BitVec 8) {t i : Nat} (ht : t < 2 ^ 36) (hi : i < 512)
    (h : ∀ x : BitVec 64, x.toNat / 4096 = t → mem' x = mem x) :
    readDesc mem' (BitVec.ofNat 64 (t * 4096 + i * 8)) = readDesc mem (BitVec.ofNat 64 (t * 4096 + i * 8)) := by
  apply readDesc_congr
  intro k hk
  apply h
  rw [slot_toNat ht hi hk]
  exact (slotByte ht hi hk).frame

/-! ## The kernel's table writes -/

/-- An aligned 64-bit store of `v` into slot `i` of frame `t`. -/
def writeSlot (mem : BitVec 64 → BitVec 8) (t i : Nat) (v : BitVec 64) : BitVec 64 → BitVec 8 :=
  fun x => if x.toNat / 8 = t * 512 + i then BitVec.ofNat 8 (v.toNat >>> (8 * (x.toNat % 8))) else mem x

/-- `alloc_frame`'s zeroing of frame `t` (`src/mem/frame.rs:75`). -/
def zeroFrame (mem : BitVec 64 → BitVec 8) (t : Nat) : BitVec 64 → BitVec 8 :=
  fun x => if x.toNat / 4096 = t then 0 else mem x

/-- Frame `t` filled with the descriptors `D 0, …, D 511`. -/
def writeTable (mem : BitVec 64 → BitVec 8) (t : Nat) (D : Nat → BitVec 64) : BitVec 64 → BitVec 8 :=
  fun x => if x.toNat / 4096 = t then BitVec.ofNat 8 ((D (x.toNat % 4096 / 8)).toNat >>> (8 * (x.toNat % 8))) else mem x

theorem readDesc_writeSlot (mem : BitVec 64 → BitVec 8) {t i t' i' : Nat} (v : BitVec 64)
    (ht : t < 2 ^ 36) (hi : i < 512) (ht' : t' < 2 ^ 36) (hi' : i' < 512) :
    readDesc (writeSlot mem t i v) (BitVec.ofNat 64 (t' * 4096 + i' * 8)) =
      if t' = t ∧ i' = i then v else readDesc mem (BitVec.ofNat 64 (t' * 4096 + i' * 8)) := by
  by_cases he : t' = t ∧ i' = i
  · rw [if_pos he]
    apply readDesc_bytes
    intro k hk
    have sb := slotByte ht' hi' hk
    unfold writeSlot
    rw [slot_toNat ht' hi' hk, sb.word, sb.byte, he.1, he.2]
    exact if_pos rfl
  · rw [if_neg he]
    apply readDesc_congr
    intro k hk
    have sb := slotByte ht' hi' hk
    unfold writeSlot
    have hne : ¬(t' * 512 + i' = t * 512 + i) := fun hw => he (word_inj hi hi' hw)
    rw [slot_toNat ht' hi' hk, sb.word, if_neg hne]

theorem readDesc_zeroFrame (mem : BitVec 64 → BitVec 8) {t t' i' : Nat}
    (ht' : t' < 2 ^ 36) (hi' : i' < 512) :
    readDesc (zeroFrame mem t) (BitVec.ofNat 64 (t' * 4096 + i' * 8)) =
      if t' = t then 0 else readDesc mem (BitVec.ofNat 64 (t' * 4096 + i' * 8)) := by
  by_cases he : t' = t
  · rw [if_pos he]
    apply readDesc_bytes
    intro k hk
    have sb := slotByte ht' hi' hk
    unfold zeroFrame
    rw [slot_toNat ht' hi' hk, sb.frame, he, if_pos (rfl : t = t), BitVec.toNat_zero, Nat.shiftRight_eq, Nat.zero_div]
  · rw [if_neg he]
    apply readDesc_congr
    intro k hk
    have sb := slotByte ht' hi' hk
    unfold zeroFrame
    rw [slot_toNat ht' hi' hk, sb.frame, if_neg he]

theorem readDesc_writeTable (mem : BitVec 64 → BitVec 8) {t t' i' : Nat} (D : Nat → BitVec 64)
    (ht' : t' < 2 ^ 36) (hi' : i' < 512) :
    readDesc (writeTable mem t D) (BitVec.ofNat 64 (t' * 4096 + i' * 8)) =
      if t' = t then D i' else readDesc mem (BitVec.ofNat 64 (t' * 4096 + i' * 8)) := by
  by_cases he : t' = t
  · rw [if_pos he]
    apply readDesc_bytes
    intro k hk
    have sb := slotByte ht' hi' hk
    unfold writeTable
    rw [slot_toNat ht' hi' hk, sb.frame, sb.idx, sb.byte, he]
    exact if_pos rfl
  · rw [if_neg he]
    apply readDesc_congr
    intro k hk
    have sb := slotByte ht' hi' hk
    unfold writeTable
    rw [slot_toNat ht' hi' hk, sb.frame, if_neg he]

end PtOs
