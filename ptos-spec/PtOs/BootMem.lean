/-!
# The memory the boot path writes, and the kernel tables it leaves

The boot code's stores, in order (`boot.rs:39-103` and the `.bss` loop):

* `M1`: the DTB pointer (`x0`) into `__pt_boot_dtb`;
* `M2`: `BOOT_L1[1] := BOOT_L2 | 3` (`_start >> 30 = 1`);
* `M3`: `BOOT_L2[0] := BOOT_L3 | 3` (`(_start >> 21) & 511 = 0`);
* `ML k`: the first `k` entries of `BOOT_L3` (`l3v`);
* `MB i`: the first `16 * i` bytes of `.bss` zeroed.

`bootK` is the kernel table set they leave: `BOOT_L1` and `BOOT_L2` as
`PtOs.Concrete.virtL1`/`virtL2` (checked against all 512 entries of each
extracted from the ELF, `l1_data`, `l2_data`), `BOOT_L3` as
`PtOs.Concrete.kL3` (checked against the loop's value for all 512 indices,
`l3v_eq`). `bootK_mem` is `KernelMem` for every memory from `ML 512` on.
-/

import PtOs.BootSpec
import PtOs.Concrete

namespace PtOs.Boot

open Arm64 PtOs.Concrete

/-! ## The extracted tables -/

def qAt : List (BitVec 64) → Nat → BitVec 64
  | [], _ => 0
  | d :: _, 0 => d
  | _ :: ds, n + 1 => qAt ds n

/-- `p i d` for every entry `d` of the table, at its index `i`: one walk,
where `allBelow` with `qAt` walks to every entry from the start. -/
def qAll (p : Nat → BitVec 64 → Bool) : List (BitVec 64) → Nat → Bool
  | [], _ => true
  | d :: ds, i => p i d && qAll p ds (i + 1)

theorem qAll_spec (p : Nat → BitVec 64 → Bool) : ∀ (ds : List (BitVec 64)) (k i : Nat),
    qAll p ds k = true → i < ds.length → p (k + i) (qAt ds i) = true := by
  intro ds
  induction ds with
  | nil => intro _ _ _ h; cases h
  | cons d ds ih =>
    intro k i h hi
    have h' : (p k d && qAll p ds (k + 1)) = true := h
    have h1 := band_eq_true h'
    cases i with
    | zero => exact h1.1
    | succ i =>
      have := ih (k + 1) i h1.2 (by have : i + 1 < ds.length + 1 := hi; omega)
      have e : k + 1 + i = k + (i + 1) := by omega
      rw [e] at this
      exact this

theorem allBelow_of : ∀ (n : Nat) (p : Nat → Bool), (∀ i, i < n → p i = true) → allBelow n p = true := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro p h
    show (p n && allBelow n p) = true
    rw [h n (Nat.lt_succ_self n), ih p (fun i hi => h i (by omega))]
    rfl

/-- A check of all entries of a table, in one walk. -/
theorem allBelow_qAt (p : Nat → BitVec 64 → Bool) {ds : List (BitVec 64)} {n : Nat} (hn : ds.length = n)
    (h : qAll p ds 0 = true) : allBelow n (fun i => p i (qAt ds i)) = true :=
  allBelow_of _ _ (fun i hi => by
    have := qAll_spec p ds 0 i h (by rw [hn]; exact hi)
    rw [Nat.zero_add] at this
    exact this)

theorem l1_len : ptBootL1Data.length = 512 := rfl
theorem l2_len : ptBootL2Data.length = 512 := rfl

/-- `BOOT_L1` in the image is `virtL1` except entry 1 (which the boot code
writes). -/
theorem l1_data : allBelow 512 (fun i => i == 1 || qAt ptBootL1Data i == virtL1 0x40119 i) = true :=
  allBelow_qAt (fun i d => i == 1 || d == virtL1 0x40119 i) l1_len (by decide)

/-- `BOOT_L2` in the image is `virtL2` except entry 0 (which the boot code
writes). -/
theorem l2_data : allBelow 512 (fun i => i == 0 || qAt ptBootL2Data i == virtL2 0x4011a i) = true :=
  allBelow_qAt (fun i d => i == 0 || d == virtL2 0x4011a i) l2_len (by decide)

theorem tableAt_read : ∀ (ds : List (BitVec 64)) (mem : BitVec 64 → BitVec 8) (A i : Nat),
    tableAt mem (BitVec.ofNat 64 A) ds → i < ds.length → readLE mem (BitVec.ofNat 64 (A + 8 * i)) 8 = (qAt ds i).toNat := by
  intro ds
  induction ds with
  | nil => intro _ _ _ _ h; cases h
  | cons d ds ih =>
    intro mem A i h hi
    obtain ⟨h1, h2⟩ := h
    cases i with
    | zero => exact h1
    | succ i =>
      have e : BitVec.ofNat 64 A + 8 = BitVec.ofNat 64 (A + 8) := ofNat_add_ofNat A 8
      rw [e] at h2
      have r := ih mem (A + 8) i h2 (by simp at hi; omega)
      have e2 : A + 8 + 8 * i = A + 8 * (i + 1) := by omega
      rw [e2] at r
      exact r

theorem allBelow_or {p q : Nat → Bool} {n : Nat} (h : allBelow n (fun i => p i || q i) = true) {i : Nat} (hi : i < n)
    (hp : p i = false) : q i = true := by
  have r : (p i || q i) = true := allBelow_spec n _ h i hi
  rw [hp] at r
  exact r

theorem eq_of_beq_bv {x y : BitVec 64} (h : (x == y) = true) : x = y := by
  have e : (x == y) = decide (x = y) := rfl
  rw [e] at h
  exact of_decide_eq_true h

/-! ## The stores -/

def M1 (s0 : State) : BitVec 64 → BitVec 8 := writeLE s0.mem (BitVec.ofNat 64 0x40117000) (s0.rX 0).toNat 8
def M2 (s0 : State) : BitVec 64 → BitVec 8 :=
  writeLE (M1 s0) (BitVec.ofNat 64 0x40118008) (0x40119003 : BitVec 64).toNat 8
def M3 (s0 : State) : BitVec 64 → BitVec 8 :=
  writeLE (M2 s0) (BitVec.ofNat 64 0x40119000) (0x4011a003 : BitVec 64).toNat 8

/-- `pa | KERNEL_DATA_PAGE` and `pa | KERNEL_TEXT_PAGE` for page `k` of the
kernel's 2 MiB block (the literals at `0x40080258` and `0x40080260`). -/
def dataV (k : Nat) : BitVec 64 := BitVec.ofNat 64 (0x40000000 + k * 4096) ||| 0x0060000000000707
def textV (k : Nat) : BitVec 64 := BitVec.ofNat 64 (0x40000000 + k * 4096) ||| 0x0040000000000787

/-- The value the loop stores into `BOOT_L3[k]`: a code page iff
`_start <= pa < __text_end`. -/
def l3v (k : Nat) : BitVec 64 := if k < 0x80 then dataV k else if k < 0xab then textV k else dataV k

/-- All 512 entries the loop writes are `kL3`'s. -/
theorem l3v_all : allBelow 512 (fun k => l3v k == kL3 0x40000 0x40080 0x400ab k) = true := by decide

theorem l3v_eq {k : Nat} (hk : k < 512) : l3v k = kL3 0x40000 0x40080 0x400ab k :=
  eq_of_beq_bv (allBelow_spec 512 _ l3v_all k hk)

def ML (s0 : State) : Nat → BitVec 64 → BitVec 8
  | 0 => M3 s0
  | k + 1 => writeLE (ML s0 k) (BitVec.ofNat 64 (L3A + 8 * k)) (l3v k).toNat 8

def MB (s0 : State) : Nat → BitVec 64 → BitVec 8
  | 0 => ML s0 512
  | i + 1 => writeLE (writeLE (MB s0 i) (BitVec.ofNat 64 (BSS0 + 16 * i)) 0 8) (BitVec.ofNat 64 (BSS0 + 16 * i + 8)) 0 8

/-- The number of 16-byte stores of the `.bss` loop. -/
def NB : Nat := 0x1426

theorem nb_eq : BSS0 + 16 * NB = BSS1 := by decide

/-! ## Everything written is in `Wb` -/

theorem wb_of {A y : Nat} (h1 : DTB ≤ A) (h2 : A + 8 ≤ STACK) (hy1 : A ≤ y) (hy2 : y < A + 8) : Wb y :=
  ⟨Nat.le_trans h1 hy1, by omega⟩

theorem agree_w {m : BitVec 64 → BitVec 8} {s0 : State} (h : Agree m s0.mem Wb) (A v : Nat) (h1 : DTB ≤ A)
    (h2 : A + 8 ≤ STACK) : Agree (writeLE m (BitVec.ofNat 64 A) v 8) s0.mem Wb :=
  agree_write h A v 8 (by unfold STACK at h2; omega) (fun _ a b => wb_of h1 h2 a b)

theorem agree_M1 (s0 : State) : Agree (M1 s0) s0.mem Wb := agree_w (agree_refl _ _) _ _ (by decide) (by decide)
theorem agree_M2 (s0 : State) : Agree (M2 s0) s0.mem Wb := agree_w (agree_M1 s0) _ _ (by decide) (by decide)
theorem agree_M3 (s0 : State) : Agree (M3 s0) s0.mem Wb := agree_w (agree_M2 s0) _ _ (by decide) (by decide)

theorem agree_ML (s0 : State) : ∀ k, k ≤ 512 → Agree (ML s0 k) s0.mem Wb := by
  intro k
  induction k with
  | zero => intro _; exact agree_M3 s0
  | succ k ih =>
    intro hk
    exact agree_w (ih (by omega)) _ _ (by unfold L3A DTB; omega) (by unfold L3A STACK; omega)

theorem agree_MB (s0 : State) : ∀ i, i ≤ NB → Agree (MB s0 i) s0.mem Wb := by
  intro i
  induction i with
  | zero => intro _; exact agree_ML s0 512 (Nat.le_refl _)
  | succ i ih =>
    intro hi
    unfold NB at hi
    exact agree_w (agree_w (ih (by unfold NB; omega)) _ _ (by unfold BSS0 DTB; omega) (by unfold BSS0 STACK; omega))
      _ _ (by unfold BSS0 DTB; omega) (by unfold BSS0 STACK; omega)

/-! ## Reading the tables back -/

theorem rd_w (m : BitVec 64 → BitVec 8) (A v B : Nat) (hA : A + 8 ≤ 2 ^ 64) (hB : B + 8 ≤ 2 ^ 64)
    (h : B + 8 ≤ A ∨ A + 8 ≤ B) : readLE (writeLE m (BitVec.ofNat 64 A) v 8) (BitVec.ofNat 64 B) 8 = readLE m (BitVec.ofNat 64 B) 8 :=
  readLE_writeLE_disj m A v 8 B 8 hA hB h

theorem rd_same (m : BitVec 64 → BitVec 8) (A : Nat) (v : BitVec 64) :
    readLE (writeLE m (BitVec.ofNat 64 A) v.toNat 8) (BitVec.ofNat 64 A) 8 = v.toNat := by
  rw [readLE_writeLE_same m A v.toNat 8 (by decide)]
  exact BitVec.toNat_mod v

/-- Outside `BOOT_L3`, `ML k` reads as `M3`. -/
theorem rd_ML_out (s0 : State) (B : Nat) (hB : B + 8 ≤ L3A) : ∀ k, k ≤ 512 →
    readLE (ML s0 k) (BitVec.ofNat 64 B) 8 = readLE (M3 s0) (BitVec.ofNat 64 B) 8 := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    show readLE (writeLE (ML s0 k) (BitVec.ofNat 64 (L3A + 8 * k)) (l3v k).toNat 8) (BitVec.ofNat 64 B) 8 = _
    rw [rd_w _ _ _ _ (by unfold L3A at hB ⊢; omega) (by unfold L3A at hB; omega) (Or.inl (by omega)), ih (by omega)]

/-- `BOOT_L3[k]` once written. -/
theorem rd_ML_l3 (s0 : State) (k : Nat) (hk : k < 512) : ∀ n, k < n → n ≤ 512 →
    readLE (ML s0 n) (BitVec.ofNat 64 (L3A + 8 * k)) 8 = (l3v k).toNat := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h1 h2
    show readLE (writeLE (ML s0 n) (BitVec.ofNat 64 (L3A + 8 * n)) (l3v n).toNat 8) (BitVec.ofNat 64 (L3A + 8 * k)) 8 = _
    by_cases e : k = n
    · rw [e]; exact rd_same _ _ _
    · rw [rd_w _ _ _ _ (by unfold L3A; omega) (by unfold L3A; omega) (by omega)]
      exact ih (by omega) (by omega)

/-- Below `.bss`, `MB i` reads as `ML 512`. -/
theorem rd_MB_out (s0 : State) (B : Nat) (hB : B + 8 ≤ BSS0) : ∀ i, i ≤ NB →
    readLE (MB s0 i) (BitVec.ofNat 64 B) 8 = readLE (ML s0 512) (BitVec.ofNat 64 B) 8 := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    unfold NB at hi
    show readLE (writeLE (writeLE (MB s0 i) (BitVec.ofNat 64 (BSS0 + 16 * i)) 0 8) (BitVec.ofNat 64 (BSS0 + 16 * i + 8)) 0 8)
      (BitVec.ofNat 64 B) 8 = _
    unfold BSS0 at hB ⊢
    rw [rd_w _ _ _ _ (by omega) (by omega) (Or.inl (by omega)), rd_w _ _ _ _ (by omega) (by omega) (Or.inl (by omega))]
    exact ih (by unfold NB; omega)

/-! ## The kernel tables left in memory -/

/-- The kernel tables the boot path leaves (`BOOT_L1 = 0x40118000`,
`BOOT_L2 = 0x40119000`, `BOOT_L3 = 0x4011a000`, code frames `_start /
4096 = 0x40080` to `__text_end / 4096 = 0x400ab`). -/
def bootK : KernelTables :=
  ⟨virtL1 0x40119, virtL2 0x4011a, kL3 0x40000 0x40080 0x400ab, 0x40118, 0x40119, 0x4011a, 0x40080, 0x400ab⟩

theorem bootK_ok : KernelOk bootK := virt_kernelOk (by decide) (by decide) (by decide)

theorem virtL1_1 : virtL1 0x40119 1 = 0x40119003 := by decide
theorem virtL2_0 : virtL2 0x4011a 0 = 0x4011a003 := by decide

theorem rd_M3_l1 {s0 : State} (h : BootPre s0) (i : Nat) (hi : i < 512) :
    readLE (M3 s0) (BitVec.ofNat 64 (0x40118000 + 8 * i)) 8 = (virtL1 0x40119 i).toNat := by
  unfold M3
  rw [rd_w _ _ _ _ (by decide) (by omega) (Or.inl (by omega))]
  unfold M2
  by_cases e : i = 1
  · rw [e, virtL1_1]
    exact rd_same _ _ _
  · rw [rd_w _ _ _ _ (by decide) (by omega) (by omega)]
    unfold M1
    rw [rd_w _ _ _ _ (by decide) (by omega) (Or.inr (by omega))]
    rw [tableAt_read ptBootL1Data s0.mem 0x40118000 i h.l1 (by rw [l1_len]; exact hi)]
    have hb : (i == 1) = false := beq_false_of_ne e
    rw [eq_of_beq_bv (allBelow_or l1_data hi hb)]

theorem rd_M3_l2 {s0 : State} (h : BootPre s0) (j : Nat) (hj : j < 512) :
    readLE (M3 s0) (BitVec.ofNat 64 (0x40119000 + 8 * j)) 8 = (virtL2 0x4011a j).toNat := by
  unfold M3
  by_cases e : j = 0
  · rw [e, virtL2_0]
    exact rd_same _ _ _
  · rw [rd_w _ _ _ _ (by decide) (by omega) (Or.inr (by omega))]
    unfold M2
    rw [rd_w _ _ _ _ (by decide) (by omega) (Or.inr (by omega))]
    unfold M1
    rw [rd_w _ _ _ _ (by decide) (by omega) (Or.inr (by omega))]
    rw [tableAt_read ptBootL2Data s0.mem 0x40119000 j h.l2 (by rw [l2_len]; exact hj)]
    have hb : (j == 0) = false := beq_false_of_ne e
    rw [eq_of_beq_bv (allBelow_or l2_data hj hb)]

theorem readDesc_of {m : BitVec 64 → BitVec 8} {B : Nat} {d : BitVec 64} (h : readLE m (BitVec.ofNat 64 B) 8 = d.toNat) :
    readDesc m (BitVec.ofNat 64 B) = d := by
  unfold readDesc
  rw [h]
  exact BitVec.ofNat_toNat d

/-- The tables are in memory from the end of the `BOOT_L3` loop on,
through the `.bss` loop. -/
theorem bootK_mem {s0 : State} (h : BootPre s0) (i : Nat) (hi : i ≤ NB) : KernelMem (MB s0 i) bootK := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    show readDesc (MB s0 i) (BitVec.ofNat 64 (0x40118 * 4096 + a * 8)) = virtL1 0x40119 a
    have e : 0x40118 * 4096 + a * 8 = 0x40118000 + 8 * a := by omega
    rw [e]
    apply readDesc_of
    rw [rd_MB_out s0 _ (by unfold BSS0; omega) i hi, rd_ML_out s0 _ (by unfold L3A; omega) 512 (Nat.le_refl _)]
    exact rd_M3_l1 h a ha
  · intro a ha
    show readDesc (MB s0 i) (BitVec.ofNat 64 (0x40119 * 4096 + a * 8)) = virtL2 0x4011a a
    have e : 0x40119 * 4096 + a * 8 = 0x40119000 + 8 * a := by omega
    rw [e]
    apply readDesc_of
    rw [rd_MB_out s0 _ (by unfold BSS0; omega) i hi, rd_ML_out s0 _ (by unfold L3A; omega) 512 (Nat.le_refl _)]
    exact rd_M3_l2 h a ha
  · intro a ha
    show readDesc (MB s0 i) (BitVec.ofNat 64 (0x4011a * 4096 + a * 8)) = kL3 0x40000 0x40080 0x400ab a
    have e : 0x4011a * 4096 + a * 8 = L3A + 8 * a := by unfold L3A; omega
    rw [e]
    apply readDesc_of
    rw [rd_MB_out s0 _ (by unfold BSS0 L3A; omega) i hi, rd_ML_l3 s0 a ha 512 ha (Nat.le_refl _), l3v_eq ha]

end PtOs.Boot
