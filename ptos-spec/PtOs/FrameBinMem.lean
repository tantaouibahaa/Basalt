/-!
# The frame allocator's state in memory

Where rustc put `static POOL: IrqMutex<Pool>` in the pinned ELF, and what
a store does to it. The offsets are rustc's choices for this build
(`Pool` is not `repr(C)`), read off the code; that they are the right ones
is a hypothesis of the theorems (`PoolAt`, `ASSUMPTIONS.md`).
-/

import PtOs.FrameBinSym
import PtOs.FrameBinArith
import PtOs.FrameAlloc

namespace PtOs.FrameBin

open Arm64

/-- The fields of `POOL` at `P`: the bitmap at 8, then `start`, `end`,
`bump`, `free_list`, `free` (the lock is the byte at 0). -/
structure Fields (m : Mm) (P : Nat) (p : Frame.Pool) : Prop where
  used : ∀ i, i < 2048 → readLE m (BitVec.ofNat 64 (P + 8 + 8 * i)) 8 = (p.used i).toNat
  start : readLE m (BitVec.ofNat 64 (P + 0x4008)) 8 = p.start.toNat
  end_ : readLE m (BitVec.ofNat 64 (P + 0x4010)) 8 = p.«end».toNat
  bump : readLE m (BitVec.ofNat 64 (P + 0x4018)) 8 = p.bump.toNat
  free_list : readLE m (BitVec.ofNat 64 (P + 0x4020)) 8 = p.free_list.toNat
  free : readLE m (BitVec.ofNat 64 (P + 0x4028)) 8 = p.free.toNat

/-- `POOL` at `P` holds `p` and is unlocked. -/
structure PoolAt (m : Mm) (P : Nat) (p : Frame.Pool) : Prop where
  lock : readLE m (BitVec.ofNat 64 P) 1 = 0
  fields : Fields m P p

/-- The bytes the function owns: `POOL` and the 16 bytes below `SP`. -/
def Own (P S : Nat) (x : Nat) : Prop := (P ≤ x ∧ x < P + 0x4030) ∨ (S - 16 ≤ x ∧ x < S)

/-- Outside `X`, the machine's memory is the translation's. -/
def RamAt (X : Nat → Prop) (m : Mm) (sm : Rust.Mem) : Prop :=
  ∀ x, x < 2 ^ 64 → ¬X x → (m (BitVec.ofNat 64 x)).toNat = (sm x).toNat

section
variable {m : Mm} {P S : Nat} {p : Frame.Pool}

/-- A store outside the fields. -/
theorem fields_out (h : Fields m P p) (hP : P + 0x4030 ≤ 2 ^ 64) (A v n : Nat) (hA : A + n ≤ 2 ^ 64)
    (hd : A + n ≤ P + 8 ∨ P + 0x4030 ≤ A) : Fields (writeLE m (BitVec.ofNat 64 A) v n) P p := by
  have e : ∀ B, P + 8 ≤ B → B + 8 ≤ P + 0x4030 →
      readLE (writeLE m (BitVec.ofNat 64 A) v n) (BitVec.ofNat 64 B) 8 = readLE m (BitVec.ofNat 64 B) 8 :=
    fun B h1 h2 => readLE_writeLE_disj m A v n B 8 hA (by omega) (by omega)
  exact ⟨fun i hi => (e _ (by omega) (by omega)).trans (h.used i hi), (e _ (by omega) (by omega)).trans h.start,
    (e _ (by omega) (by omega)).trans h.end_, (e _ (by omega) (by omega)).trans h.bump,
    (e _ (by omega) (by omega)).trans h.free_list, (e _ (by omega) (by omega)).trans h.free⟩

theorem rd_same (m : Mm) (A : Nat) (v : UInt64) :
    readLE (writeLE m (BitVec.ofNat 64 A) v.toNat 8) (BitVec.ofNat 64 A) 8 = v.toNat := by
  rw [readLE_writeLE_same _ _ _ _ (by decide)]
  exact Nat.mod_eq_of_lt v.toBitVec.isLt

/-- A store to word `w` of the bitmap. -/
theorem fields_used (h : Fields m P p) (hP : P + 0x4030 ≤ 2 ^ 64) (w : Nat) (hw : w < 2048) (v : UInt64) :
    Fields (writeLE m (BitVec.ofNat 64 (P + 8 + 8 * w)) v.toNat 8) P
      { p with used := fun j => if j = w then v else p.used j } := by
  have e : ∀ B, B + 8 ≤ P + 0x4030 → (B + 8 ≤ P + 8 + 8 * w ∨ P + 8 + 8 * w + 8 ≤ B) →
      readLE (writeLE m (BitVec.ofNat 64 (P + 8 + 8 * w)) v.toNat 8) (BitVec.ofNat 64 B) 8 =
        readLE m (BitVec.ofNat 64 B) 8 :=
    fun B h1 h2 => readLE_writeLE_disj m _ _ 8 B 8 (by omega) (by omega) h2
  refine ⟨fun i hi => ?_, (e _ (by omega) (by omega)).trans h.start, (e _ (by omega) (by omega)).trans h.end_,
    (e _ (by omega) (by omega)).trans h.bump, (e _ (by omega) (by omega)).trans h.free_list,
    (e _ (by omega) (by omega)).trans h.free⟩
  show _ = (if i = w then v else p.used i).toNat
  by_cases hiw : i = w
  · rw [if_pos hiw, hiw]
    exact rd_same m _ v
  · rw [if_neg hiw]
    exact (e _ (by omega) (by omega)).trans (h.used i hi)

/-- A store to `free_list`. -/
theorem fields_fl (h : Fields m P p) (hP : P + 0x4030 ≤ 2 ^ 64) (v : UInt64) :
    Fields (writeLE m (BitVec.ofNat 64 (P + 0x4020)) v.toNat 8) P { p with free_list := v } := by
  have e : ∀ B, B + 8 ≤ P + 0x4030 → (B + 8 ≤ P + 0x4020 ∨ P + 0x4020 + 8 ≤ B) →
      readLE (writeLE m (BitVec.ofNat 64 (P + 0x4020)) v.toNat 8) (BitVec.ofNat 64 B) 8 = readLE m (BitVec.ofNat 64 B) 8 :=
    fun B h1 h2 => readLE_writeLE_disj m _ _ 8 B 8 (by omega) (by omega) h2
  exact ⟨fun i hi => (e _ (by omega) (by omega)).trans (h.used i hi), (e _ (by omega) (by omega)).trans h.start,
    (e _ (by omega) (by omega)).trans h.end_, (e _ (by omega) (by omega)).trans h.bump, rd_same m _ v,
    (e _ (by omega) (by omega)).trans h.free⟩

/-- A store to `free`. -/
theorem fields_free (h : Fields m P p) (hP : P + 0x4030 ≤ 2 ^ 64) (v : UInt64) :
    Fields (writeLE m (BitVec.ofNat 64 (P + 0x4028)) v.toNat 8) P { p with free := v } := by
  have e : ∀ B, B + 8 ≤ P + 0x4028 →
      readLE (writeLE m (BitVec.ofNat 64 (P + 0x4028)) v.toNat 8) (BitVec.ofNat 64 B) 8 = readLE m (BitVec.ofNat 64 B) 8 :=
    fun B h1 => readLE_writeLE_disj m _ _ 8 B 8 (by omega) (by omega) (Or.inl h1)
  exact ⟨fun i hi => (e _ (by omega)).trans (h.used i hi), (e _ (by omega)).trans h.start,
    (e _ (by omega)).trans h.end_, (e _ (by omega)).trans h.bump, (e _ (by omega)).trans h.free_list, rd_same m _ v⟩

/-- A store to bytes the function owns is not seen outside them. -/
theorem ram_own {X : Nat → Prop} {sm : Rust.Mem} (h : RamAt X m sm) (A v n : Nat) (hA : A + n ≤ 2 ^ 64)
    (hX : ∀ x, A ≤ x ∧ x < A + n → X x) : RamAt X (writeLE m (BitVec.ofNat 64 A) v n) sm := by
  intro x hx hn
  rw [writeLE_out m A v n _ hA (by
    rw [toNat_ofNat_lt hx]
    by_cases h1 : x < A
    · exact Or.inl h1
    · by_cases h2 : A + n ≤ x
      · exact Or.inr h2
      · exact absurd (hX x ⟨by omega, by omega⟩) hn)]
  exact h x hx hn

theorem byteOf_toNat (v : UInt64) (k : Nat) : (Rust.byteOf v k).toNat = v.toNat / 2 ^ (8 * k) % 2 ^ 8 := by
  unfold Rust.byteOf
  rw [UInt8.toNat_ofNat]

/-- A store of a word is `writeUsize`. -/
theorem ram_link {X : Nat → Prop} {sm sm' : Rust.Mem} (h : RamAt X m sm) (a v : UInt64) (ha : a.toNat + 8 ≤ 2 ^ 64)
    (hw : Rust.writeUsize sm a v = .ok sm') : RamAt X (writeLE m (BitVec.ofNat 64 a.toNat) v.toNat 8) sm' := by
  intro x hx hn
  have hs : (sm' x) = if a.toNat ≤ x ∧ x < a.toNat + 8 then Rust.byteOf v (x - a.toNat) else sm x := by
    unfold Rust.writeUsize at hw
    by_cases h0 : a.toNat = 0
    · rw [if_pos h0] at hw
      cases hw
    · rw [if_neg h0] at hw
      by_cases h8 : a.toNat % 8 = 0
      · rw [if_pos h8] at hw
        rw [← Rust.ok_inj hw]
      · rw [if_neg h8] at hw
        cases hw
  rw [hs]
  by_cases hi : a.toNat ≤ x ∧ x < a.toNat + 8
  · rw [if_pos hi, byteOf_toNat]
    have e : BitVec.ofNat 64 x = BitVec.ofNat 64 a.toNat + BitVec.ofNat 64 (x - a.toNat) := by
      rw [ofNat_add_ofNat]
      have : a.toNat + (x - a.toNat) = x := by omega
      rw [this]
    rw [e, writeLE_at _ _ _ _ _ (by omega) (by omega), BitVec.toNat_ofNat, Nat.shiftRight_eq]
  · rw [if_neg hi, writeLE_out m a.toNat _ 8 _ ha (by rw [toNat_ofNat_lt hx]; omega)]
    exact h x hx hn

/-- A word read back past a store elsewhere. -/
theorem slot_out {A v : Nat} (h : readLE m (BitVec.ofNat 64 A) 8 = v) (hA : A + 8 ≤ 2 ^ 64) (B u n : Nat)
    (hB : B + n ≤ 2 ^ 64) (hd : A + 8 ≤ B ∨ B + n ≤ A) :
    readLE (writeLE m (BitVec.ofNat 64 B) u n) (BitVec.ofNat 64 A) 8 = v :=
  (readLE_writeLE_disj m B u n A 8 hB hA hd).trans h

end

end PtOs.FrameBin
