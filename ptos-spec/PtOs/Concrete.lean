/-!
# pt-os's concrete values satisfy the abstract hypotheses

The proofs take the kernel's tables (`KernelOk`) and the control
registers (`CtrlOk`) as hypotheses. Here the values pt-os actually uses,
written with the Rust expressions (`|`, `<<`), are checked to satisfy
them, by evaluation:

* `rpi_kernelOk`, `virt_kernelOk`: `BOOT_L1`/`BOOT_L2` for both
  platforms (`src/platform/rpi.rs:28-71`, `src/platform/virt.rs:12-44`,
  with `BOOT_L1[0]` patched to the L2 table at boot, `boot.rs:61-67`);
* `ptos_ctrlOk`: `TCR` and `SCTLR_MMU_ON` (`mmu.rs:91`, `mmu.rs:97`);
* `rust_desc_*`: the Rust descriptor expressions (`mmu.rs:325`,
  `mmu.rs:371`, `mmu.rs:395-403`) equal the model's `mkDesc` forms, for
  sample frames (the general case is the bitwise fact that `|` of
  disjoint bit ranges is `+`, listed in `ASSUMPTIONS.md`).
-/

import PtOs.Isolation

namespace PtOs.Concrete

open Arm64

/-! ## The Rust constants (`mmu.rs:55-73`) -/

def VALID_BLOCK : BitVec 64 := 1
def VALID_TABLE : BitVec 64 := 3
def VALID_PAGE : BitVec 64 := 3
def ATTR_DEVICE : BitVec 64 := 0 <<< 2
def ATTR_NORMAL : BitVec 64 := 1 <<< 2
def AP_EL1_RW : BitVec 64 := 0 <<< 6
def AP_EL0_RW : BitVec 64 := 1 <<< 6
def AP_EL0_RO : BitVec 64 := 3 <<< 6
def SH_INNER : BitVec 64 := 3 <<< 8
def AF : BitVec 64 := 1 <<< 10
def NG : BitVec 64 := 1 <<< 11
def PXN : BitVec 64 := 1 <<< 53
def UXN : BitVec 64 := 1 <<< 54
def PXN_TABLE : BitVec 64 := 1 <<< 59

def normal_block (addr : BitVec 64) : BitVec 64 := addr ||| VALID_BLOCK ||| ATTR_NORMAL ||| SH_INNER ||| AF ||| AP_EL1_RW ||| UXN
def device_block (addr : BitVec 64) : BitVec 64 := addr ||| VALID_BLOCK ||| ATTR_DEVICE ||| AF ||| AP_EL1_RW ||| PXN ||| UXN

def TCR : BitVec 64 := 25 ||| (1 <<< 8) ||| (1 <<< 10) ||| (3 <<< 12) ||| (1 <<< 23) ||| (2 <<< 30)
def SCTLR_MMU_ON : BitVec 64 := 0x30D00800 ||| (1 <<< 12) ||| (1 <<< 2) ||| 1

/-! ## The boards' kernel tables -/

def RPI_RAM_END : Nat := 0x1c000000

/-- `addr = (i as u64) << 21` (`i < 512`, so no bits are lost). -/
def rpiL2 (i : Nat) : BitVec 64 :=
  if 0x3f000000 ≤ i * 2 ^ 21 then device_block (BitVec.ofNat 64 (i * 2 ^ 21))
  else if RPI_RAM_END ≤ i * 2 ^ 21 then 0
  else normal_block (BitVec.ofNat 64 (i * 2 ^ 21))

def rpiL1 (l2f i : Nat) : BitVec 64 :=
  if i = 0 then l3TableDesc l2f else if i = 1 then device_block 0x40000000 else 0

def virtL2 (i : Nat) : BitVec 64 := device_block (BitVec.ofNat 64 (i * 2 ^ 21))

def virtL1 (l2f i : Nat) : BitVec 64 :=
  if i = 0 then l3TableDesc l2f
  else if i = 1 then normal_block 0x40000000
  else if i = 2 then normal_block 0x80000000
  else 0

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

def kleafB (d : BitVec 64) : Bool := !bit d 1 && !bit d 6 && !bit d 11 && bit d 54

theorem kleaf_of {d : BitVec 64} (h : kleafB d = true) : KLeaf d := by
  have h1 := band_eq_true h
  have h2 := band_eq_true h1.1
  have h3 := band_eq_true h2.1
  refine ⟨?_, ?_, ?_, h1.2⟩
  · exact Arm64.Proofs.bool_eq_false (fun e => by rw [e] at h3; cases h3.1)
  · exact Arm64.Proofs.bool_eq_false (fun e => by rw [e] at h3; cases h3.2)
  · exact Arm64.Proofs.bool_eq_false (fun e => by rw [e] at h2; cases h2.2)

def kl2B (d : BitVec 64) : Bool := !bit d 0 || kleafB d

theorem kl2_of {d : BitVec 64} (h : kl2B d = true) : KL2Ok d := by
  by_cases h0 : bit d 0 = true
  · have h' : (!bit d 0 || kleafB d) = true := h
    rw [h0] at h'
    exact .leaf (kleaf_of h')
  · exact .invalid (Arm64.Proofs.bool_eq_false h0)

theorem rpi_l2_all : allBelow 512 (fun i => kl2B (rpiL2 i)) = true := by decide
theorem virt_l2_all : allBelow 512 (fun i => kl2B (virtL2 i)) = true := by decide
theorem rpi_l1_1 : kleafB (device_block 0x40000000) = true := by decide
theorem virt_l1_1 : kleafB (normal_block 0x40000000) = true := by decide
theorem virt_l1_2 : kleafB (normal_block 0x80000000) = true := by decide
theorem zero_invalid : bit (0 : BitVec 64) 0 = false := by decide

theorem rpi_kernelOk {l1f l2f : Nat} (h1 : l1f < 2 ^ 36) (h2 : l2f < 2 ^ 36) :
    KernelOk ⟨rpiL1 l2f, rpiL2, l1f, l2f⟩ := by
  refine ⟨?_, ?_, fun j hj => kl2_of (allBelow_spec 512 _ rpi_l2_all j hj), h1, h2⟩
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

theorem virt_kernelOk {l1f l2f : Nat} (h1 : l1f < 2 ^ 36) (h2 : l2f < 2 ^ 36) :
    KernelOk ⟨virtL1 l2f, virtL2, l1f, l2f⟩ := by
  refine ⟨?_, ?_, fun j hj => kl2_of (allBelow_spec 512 _ virt_l2_all j hj), h1, h2⟩
  · intro i _
    show KL1Ok l2f (virtL1 l2f i)
    unfold virtL1
    by_cases e0 : i = 0
    · rw [if_pos e0]
      exact .table (l3TableDesc_bits h2).b1 (l3TableDesc_bits h2).addr
    · rw [if_neg e0]
      by_cases e1 : i = 1
      · rw [if_pos e1]
        exact .leaf (kleaf_of virt_l1_1)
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

theorem ptos_ctrlOk {s : State} (htcr : s.sys.TCR_EL1 = TCR) (hsc : s.sys.SCTLR_EL1 = SCTLR_MMU_ON) : CtrlOk s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htcr]; exact tcr_t0sz
  · rw [htcr]; exact tcr_epd0
  · rw [htcr]; exact tcr_tg0
  · rw [htcr]; exact tcr_as
  · rw [htcr]; exact tcr_hpd0
  · rw [hsc]; exact sctlr_m

/-! ## The Rust descriptor expressions -/

/-- `map`'s descriptor (`mmu.rs:395-403`). -/
def rustPage (pa : Nat) (p : Perms) : BitVec 64 :=
  BitVec.ofNat 64 pa ||| VALID_PAGE ||| ATTR_NORMAL ||| SH_INNER ||| AF ||| NG ||| PXN |||
    (if p.write then AP_EL0_RW else AP_EL0_RO) ||| (if p.exec then 0 else UXN)

/-- `AddressSpace::new`'s user L1 entry (`mmu.rs:325`) and `pte`'s L2
entry (`mmu.rs:371`). -/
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

end PtOs.Concrete
