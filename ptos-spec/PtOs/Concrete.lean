/-!
# pt-os's concrete values satisfy the abstract hypotheses

The proofs take the kernel's tables (`KernelOk`) and the control
registers (`CtrlOk`) as hypotheses. Here the values pt-os actually uses,
written with the Rust expressions (`|`, `<<`), are checked to satisfy
them, by evaluation:

* `rpi_kernelOk`, `virt_kernelOk`: `BOOT_L1`/`BOOT_L2`/`BOOT_L3` for
  both platforms, as the boot core fills them in (see `PtOs.Layout` for
  the source lines), for every end of the code `__text_end`;
* `ptos_ctrlOk`: `TCR` and `SCTLR_MMU_ON`;
* `rust_desc_*`: the Rust descriptor expressions (user pages and tables,
  and the boot code's table and `BOOT_L3` entries) equal the model's
  `mkDesc` forms, for sample frames (the general case is the bitwise fact
  that `|` of disjoint bit ranges is `+`, listed in `ASSUMPTIONS.md`).
-/

import PtOs.Isolation

namespace PtOs.Concrete

open Arm64

/-! ## The Rust constants (`mmu.rs`, see `PtOs.Layout`) -/

def VALID_BLOCK : BitVec 64 := 1
def VALID_TABLE : BitVec 64 := 3
def VALID_PAGE : BitVec 64 := 3
def ATTR_DEVICE : BitVec 64 := 0 <<< 2
def ATTR_NORMAL : BitVec 64 := 1 <<< 2
def AP_EL1_RW : BitVec 64 := 0 <<< 6
def AP_EL1_RO : BitVec 64 := 2 <<< 6
def AP_EL0_RW : BitVec 64 := 1 <<< 6
def AP_EL0_RO : BitVec 64 := 3 <<< 6
def SH_INNER : BitVec 64 := 3 <<< 8
def AF : BitVec 64 := 1 <<< 10
def NG : BitVec 64 := 1 <<< 11
def PXN : BitVec 64 := 1 <<< 53
def UXN : BitVec 64 := 1 <<< 54
def PXN_TABLE : BitVec 64 := 1 <<< 59

def normal_block (addr : BitVec 64) : BitVec 64 :=
  addr ||| VALID_BLOCK ||| ATTR_NORMAL ||| SH_INNER ||| AF ||| AP_EL1_RW ||| PXN ||| UXN
def device_block (addr : BitVec 64) : BitVec 64 := addr ||| VALID_BLOCK ||| ATTR_DEVICE ||| AF ||| AP_EL1_RW ||| PXN ||| UXN
def KERNEL_TEXT_PAGE : BitVec 64 := VALID_PAGE ||| ATTR_NORMAL ||| SH_INNER ||| AF ||| AP_EL1_RO ||| UXN
def KERNEL_DATA_PAGE : BitVec 64 := VALID_PAGE ||| ATTR_NORMAL ||| SH_INNER ||| AF ||| AP_EL1_RW ||| PXN ||| UXN

def TCR : BitVec 64 := 25 ||| (1 <<< 8) ||| (1 <<< 10) ||| (3 <<< 12) ||| (1 <<< 23) ||| (2 <<< 30)
def SCTLR_MMU_ON : BitVec 64 := 0x30D00800 ||| (1 <<< 19) ||| (1 <<< 12) ||| (1 <<< 2) ||| 1

/-! ## The boards' kernel tables

`BOOT_L1`, `BOOT_L2` and `BOOT_L3` after the boot core has filled them
in: the kernel is linked at `0x8_0000` on the Pi and `0x4008_0000` on
`virt`, so the patched entries are `BOOT_L1[0]` (Pi) or `BOOT_L1[1]`
(`virt`), and `BOOT_L2[0]` on both. `BOOT_L3` describes the 2 MiB block
from frame `base` (0 on the Pi, `0x40000` on `virt`); the code frames
start at `__kernel_start / 4096` (`0x80`, `0x40080`) and end at
`__text_end / 4096`, which only the linker knows: it is a parameter
(`textHi`) below. -/

def RPI_RAM_END : Nat := 0x1c000000

/-- The Pi's `L2_ENTRIES` (`addr = (i as u64) << 21`; `i < 512`, so no
bits are lost). -/
def rpiBlocks (i : Nat) : BitVec 64 :=
  if 0x3f000000 ≤ i * 2 ^ 21 then device_block (BitVec.ofNat 64 (i * 2 ^ 21))
  else if RPI_RAM_END ≤ i * 2 ^ 21 then 0
  else normal_block (BitVec.ofNat 64 (i * 2 ^ 21))

/-- `BOOT_L2` on the Pi, entry 0 patched to `BOOT_L3`. -/
def rpiL2 (l3f i : Nat) : BitVec 64 := if i = 0 then l3TableDesc l3f else rpiBlocks i

/-- `BOOT_L1` on the Pi, entry 0 patched to `BOOT_L2`. -/
def rpiL1 (l2f i : Nat) : BitVec 64 :=
  if i = 0 then l3TableDesc l2f else if i = 1 then device_block 0x40000000 else 0

/-- `virt`'s `L2_ENTRIES`: RAM from `RAM_START = 0x4000_0000`. -/
def virtBlocks (i : Nat) : BitVec 64 := normal_block (BitVec.ofNat 64 (0x40000000 + i * 2 ^ 21))

/-- `BOOT_L2` on `virt`, entry 0 patched to `BOOT_L3`. -/
def virtL2 (l3f i : Nat) : BitVec 64 := if i = 0 then l3TableDesc l3f else virtBlocks i

/-- `BOOT_L1` on `virt`, entry 1 patched to `BOOT_L2`. -/
def virtL1 (l2f i : Nat) : BitVec 64 :=
  if i = 0 then device_block 0
  else if i = 1 then l3TableDesc l2f
  else if i = 2 then normal_block 0x80000000
  else 0

/-- `BOOT_L3` as the boot code fills it: page `k` of the block from frame
`base` is a code page if its frame is in `lo..hi`, else a data page. -/
def kL3 (base lo hi k : Nat) : BitVec 64 :=
  if lo ≤ base + k ∧ base + k < hi then kTextDesc (base + k) else kDataDesc (base + k)

/-- The boot code's expression for the same entry (`boot.rs`, the loop
filling `BOOT_L3`): `pa | KERNEL_TEXT_PAGE` or `pa | KERNEL_DATA_PAGE`. -/
def rustKL3 (base lo hi k : Nat) : BitVec 64 :=
  if lo ≤ base + k ∧ base + k < hi then BitVec.ofNat 64 ((base + k) * 4096) ||| KERNEL_TEXT_PAGE
  else BitVec.ofNat 64 ((base + k) * 4096) ||| KERNEL_DATA_PAGE

/-! ## Checking by evaluation -/

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allBelow n p

theorem allBelow_spec : ∀ (n : Nat) (p : Nat → Bool), allBelow n p = true → ∀ i, i < n → p i = true := by
  intro n
  induction n with
  | zero => intro p _ i hi; omega
  | succ n ih =>
    intro p h i hi
    have h' : (p n && allBelow n p) = true := h
    have hb := band_eq_true h'
    by_cases e : i = n
    · rw [e]
      exact hb.1
    · exact ih p hb.2 i (by omega)

def kleafB (d : BitVec 64) : Bool := !bit d 1 && !bit d 6 && !bit d 11 && bit d 53 && bit d 54

theorem kleaf_of {d : BitVec 64} (h : kleafB d = true) : KLeaf d := by
  have h1 := band_eq_true h
  have h2 := band_eq_true h1.1
  have h3 := band_eq_true h2.1
  have h4 := band_eq_true h3.1
  refine ⟨?_, ?_, ?_, h2.2, h1.2⟩
  · exact Arm64.Proofs.bool_eq_false (fun e => by rw [e] at h4; cases h4.1)
  · exact Arm64.Proofs.bool_eq_false (fun e => by rw [e] at h4; cases h4.2)
  · exact Arm64.Proofs.bool_eq_false (fun e => by rw [e] at h3; cases h3.2)

def kl2B (d : BitVec 64) : Bool := !bit d 0 || kleafB d

theorem kl2_of {l3f : Nat} {d : BitVec 64} (h : kl2B d = true) : KL2Ok l3f d := by
  by_cases h0 : bit d 0 = true
  · have h' : (!bit d 0 || kleafB d) = true := h
    rw [h0] at h'
    exact .leaf (kleaf_of h')
  · exact .invalid (Arm64.Proofs.bool_eq_false h0)

theorem rpi_blocks_all : allBelow 512 (fun i => kl2B (rpiBlocks i)) = true := by decide
theorem virt_blocks_all : allBelow 512 (fun i => kl2B (virtBlocks i)) = true := by decide
theorem rpi_l1_1 : kleafB (device_block 0x40000000) = true := by decide
theorem virt_l1_0 : kleafB (device_block 0) = true := by decide
theorem virt_l1_2 : kleafB (normal_block 0x80000000) = true := by decide
theorem zero_invalid : bit (0 : BitVec 64) 0 = false := by decide

/-- Every entry of `BOOT_L3` is a kernel page, executable only for the
code frames `lo..hi`. -/
theorem kL3_ok {base lo hi : Nat} (hb : base + 512 ≤ 2 ^ 36) (k : Nat) (hk : k < 512) : KL3Ok lo hi (kL3 base lo hi k) := by
  have hf : base + k < 2 ^ 36 := by omega
  unfold kL3
  by_cases ht : lo ≤ base + k ∧ base + k < hi
  · rw [if_pos ht]
    have b := kTextDesc_bits hf
    exact .page ⟨b.b1, b.b6, b.b11, b.b54, fun _ => by rw [b.addr]; exact ht⟩
  · rw [if_neg ht]
    have b := kDataDesc_bits hf
    refine .page ⟨b.b1, b.b6, b.b11, b.b54, fun h => ?_⟩
    rw [b.b53] at h
    cases h

/-- A level-2 table whose entry 0 is the table descriptor of `BOOT_L3`
and whose other entries pass `kl2B`. -/
theorem l2_ok_of {L : Nat → BitVec 64} {B : Nat → BitVec 64} {l3f : Nat} (h3 : l3f < 2 ^ 36)
    (hL : ∀ j, L j = if j = 0 then l3TableDesc l3f else B j) (hB : allBelow 512 (fun i => kl2B (B i)) = true) :
    ∀ j, j < 512 → KL2Ok l3f (L j) := by
  intro j hj
  rw [hL j]
  by_cases e : j = 0
  · rw [if_pos e]
    exact .table (l3TableDesc_bits h3).b1 (l3TableDesc_bits h3).addr
  · rw [if_neg e]
    exact kl2_of (allBelow_spec 512 _ hB j hj)

theorem rpi_kernelOk {l1f l2f l3f textHi : Nat} (h1 : l1f < 2 ^ 36) (h2 : l2f < 2 ^ 36) (h3 : l3f < 2 ^ 36) :
    KernelOk ⟨rpiL1 l2f, rpiL2 l3f, kL3 0 0x80 textHi, l1f, l2f, l3f, 0x80, textHi⟩ := by
  refine ⟨?_, ?_, l2_ok_of h3 (fun _ => rfl) rpi_blocks_all, kL3_ok (by decide), h1, h2, h3⟩
  · intro i _
    show KL1Ok l2f (rpiL1 l2f i)
    unfold rpiL1
    by_cases e0 : i = 0
    · rw [if_pos e0]
      exact .table (l3TableDesc_bits h2).b1 (l3TableDesc_bits h2).addr
    · rw [if_neg e0]
      by_cases e1 : i = 1
      · rw [if_pos e1]
        exact .leaf (kleaf_of rpi_l1_1)
      · rw [if_neg e1]
        exact .invalid zero_invalid
  · show bit (rpiL1 l2f USER_L1_INDEX) 0 = false
    unfold rpiL1
    rw [if_neg (by decide : ¬USER_L1_INDEX = 0), if_neg (by decide : ¬USER_L1_INDEX = 1)]
    exact zero_invalid

theorem virt_kernelOk {l1f l2f l3f textHi : Nat} (h1 : l1f < 2 ^ 36) (h2 : l2f < 2 ^ 36) (h3 : l3f < 2 ^ 36) :
    KernelOk ⟨virtL1 l2f, virtL2 l3f, kL3 0x40000 0x40080 textHi, l1f, l2f, l3f, 0x40080, textHi⟩ := by
  refine ⟨?_, ?_, l2_ok_of h3 (fun _ => rfl) virt_blocks_all, kL3_ok (by decide), h1, h2, h3⟩
  · intro i _
    show KL1Ok l2f (virtL1 l2f i)
    unfold virtL1
    by_cases e0 : i = 0
    · rw [if_pos e0]
      exact .leaf (kleaf_of virt_l1_0)
    · rw [if_neg e0]
      by_cases e1 : i = 1
      · rw [if_pos e1]
        exact .table (l3TableDesc_bits h2).b1 (l3TableDesc_bits h2).addr
      · rw [if_neg e1]
        by_cases e2 : i = 2
        · rw [if_pos e2]
          exact .leaf (kleaf_of virt_l1_2)
        · rw [if_neg e2]
          exact .invalid zero_invalid
  · show bit (virtL1 l2f USER_L1_INDEX) 0 = false
    unfold virtL1
    rw [if_neg (by decide : ¬USER_L1_INDEX = 0), if_neg (by decide : ¬USER_L1_INDEX = 1),
      if_neg (by decide : ¬USER_L1_INDEX = 2)]
    exact zero_invalid

/-! ## Control registers -/

theorem tcr_t0sz : fld TCR 0 6 = 25 := by decide
theorem tcr_epd0 : bit TCR 7 = false := by decide
theorem tcr_tg0 : fld TCR 14 2 = 0 := by decide
theorem tcr_as : bit TCR 36 = false := by decide
theorem tcr_hpd0 : bit TCR 41 = false := by decide
theorem sctlr_m : bit SCTLR_MMU_ON 0 = true := by decide
/-- `SCTLR_EL1.WXN` is set (not needed by the proofs: PXN alone keeps
EL1 to the code frames). -/
theorem sctlr_wxn : bit SCTLR_MMU_ON 19 = true := by decide

theorem ptos_ctrlOk {s : State} (htcr : s.sys.TCR_EL1 = TCR) (hsc : s.sys.SCTLR_EL1 = SCTLR_MMU_ON) : CtrlOk s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htcr]; exact tcr_t0sz
  · rw [htcr]; exact tcr_epd0
  · rw [htcr]; exact tcr_tg0
  · rw [htcr]; exact tcr_as
  · rw [htcr]; exact tcr_hpd0
  · rw [hsc]; exact sctlr_m

/-! ## The Rust descriptor expressions -/

/-- `map`'s descriptor (`mmu.rs:468-476`). -/
def rustPage (pa : Nat) (p : Perms) : BitVec 64 :=
  BitVec.ofNat 64 pa ||| VALID_PAGE ||| ATTR_NORMAL ||| SH_INNER ||| AF ||| NG ||| PXN |||
    (if p.write then AP_EL0_RW else AP_EL0_RO) ||| (if p.exec then 0 else UXN)

/-- `AddressSpace::new`'s user L1 entry (`mmu.rs:398`) and `pte`'s L2
entry (`mmu.rs:445`). -/
def rustUserL1 (l2 : Nat) : BitVec 64 := BitVec.ofNat 64 (l2 * 4096) ||| VALID_TABLE ||| PXN_TABLE
def rustL2 (l3 : Nat) : BitVec 64 := BitVec.ofNat 64 (l3 * 4096) ||| VALID_TABLE

def samples : List Nat := [0, 1, 0x40000, 0x5ffff, 0x12345, 2 ^ 36 - 1]
def perms : List Perms := [⟨false, false⟩, ⟨true, false⟩, ⟨false, true⟩]

def allL {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | a :: l => p a && allL p l

theorem rust_desc_page :
    allL (fun f => allL (fun p => rustPage (f * 4096) p == pageDesc f p) perms) samples = true := by decide
theorem rust_desc_userL1 : allL (fun t => rustUserL1 t == userL1Desc t) samples = true := by decide
theorem rust_desc_l2 : allL (fun t => rustL2 t == l3TableDesc t) samples = true := by decide

/-- The table descriptors the boot code writes into `BOOT_L1` and
`BOOT_L2` (`table | 3`). -/
theorem rust_desc_boot_table : allL (fun t => (BitVec.ofNat 64 (t * 4096) ||| 3) == l3TableDesc t) samples = true := by
  decide

/-- The boot code's `BOOT_L3` entries, for sample blocks, code ranges and
pages. -/
theorem rust_desc_kl3 :
    allL (fun b => allL (fun k => rustKL3 b (b + 0x80) (b + 0xae) k == kL3 b (b + 0x80) (b + 0xae) k)
      [0, 1, 0x7f, 0x80, 0x81, 0xad, 0xae, 0x1ff]) [0, 0x40000, 2 ^ 36 - 512] = true := by decide

end PtOs.Concrete
