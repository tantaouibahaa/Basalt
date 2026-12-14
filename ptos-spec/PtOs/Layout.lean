/-!
# pt-os's page-table layout

Every constant below cites the Rust source of pt-os
(`/Users/bahaa/preemptive-threads`, commit 868e531) as `file:line`.

## Translation regime (`src/arch/mmu.rs:7-30`, `src/arch/boot.rs:184-197`)

* `TCR_EL1 = 25 | 1<<8 | 1<<10 | 3<<12 | 1<<23 | 2<<30` (`mmu.rs:91`):
  T0SZ = 25 (39-bit VA, walk starts at level 1), TG0 = 4 KiB, EPD0 = 0,
  EPD1 = 1, HPD0 = 0 (hierarchical attributes on), AS = 0 (8-bit ASIDs),
  A1 = 0 (ASID from TTBR0), IPS = 0 (32-bit PA).
* `MAIR_EL1 = 0xff00` (`mmu.rs:86`): index 0 Device-nGnRnE, index 1 Normal WB.
* `SCTLR_EL1 = 0x30D00800 | 1<<12 | 1<<2 | 1` (`mmu.rs:97`): M = 1, C = 1,
  I = 1, A = 0, WXN = 0.

## Descriptor bits (`src/arch/mmu.rs:55-73`)

| constant | value | line |
|---|---|---|
| `VALID_BLOCK` | `0b01` | 55 |
| `VALID_TABLE` | `0b11` | 56 |
| `VALID_PAGE` | `0b11` | 57 |
| `ATTR_DEVICE` | `0 << 2` | 58 |
| `ATTR_NORMAL` | `1 << 2` | 59 |
| `AP_EL1_RW` | `0b00 << 6` | 61 |
| `AP_EL0_RW` | `0b01 << 6` | 63 |
| `AP_EL0_RO` | `0b11 << 6` | 65 |
| `SH_INNER` | `0b11 << 8` | 66 |
| `AF` | `1 << 10` | 67 |
| `NG` | `1 << 11` | 68 |
| `PXN` | `1 << 53` | 69 |
| `UXN` | `1 << 54` | 70 |
| `PXN_TABLE` | `1 << 59` | 72 |
| `ADDR_MASK` | `0x0000_ffff_ffff_f000` | 73 |

## Tables

* Kernel: `BOOT_L1` (`mmu.rs:49`) holds the platform's `L1_ENTRIES`, with
  entry 0 patched at boot to `BOOT_L2 | 3` (`boot.rs:61-67`); `BOOT_L2`
  (`mmu.rs:53`) holds `L2_ENTRIES`, 2 MiB blocks of the first GiB. Both
  come from `memory_map` (`src/platform/rpi.rs:28-71`,
  `src/platform/virt.rs:12-44`) and are built only from `normal_block`
  (`mmu.rs:76-78`: `addr | VALID_BLOCK | ATTR_NORMAL | SH_INNER | AF |
  AP_EL1_RW | UXN`), `device_block` (`mmu.rs:81-83`: `addr | VALID_BLOCK |
  ATTR_DEVICE | AF | AP_EL1_RW | PXN | UXN`) and 0. The concrete tables are
  in `PtOs.Concrete`; here they are abstracted by `KernelOk`.
* A user address space (`AddressSpace::new`, `mmu.rs:308-331`): a private
  L1 that copies `BOOT_L1` except entry `USER_L1_INDEX = 256`
  (`mmu.rs:250`), which is `l2 | VALID_TABLE | PXN_TABLE` (`mmu.rs:325`);
  a private L2 whose entries are 0 or `l3 | VALID_TABLE` (`mmu.rs:372`);
  L3 tables whose entries are 0 or the page descriptor of `map`
  (`mmu.rs:395-403`): `pa | VALID_PAGE | ATTR_NORMAL | SH_INNER | AF | NG |
  PXN | (AP_EL0_RW or AP_EL0_RO) | (UXN unless exec)`.
* The user window is `USER_BASE = 256 << 30` to `USER_END = USER_BASE +
  2^30` (`mmu.rs:252-254`), pages of `PAGE_SIZE = 4096` (`mmu.rs:256`).
-/

import PtOs.Arith

namespace PtOs

open Arm64

/-! ## Constants -/

/-- `USER_L1_INDEX` (`src/arch/mmu.rs:250`). -/
def USER_L1_INDEX : Nat := 256

/-- `USER_ASIDS` (`src/arch/mmu.rs:201`): ASIDs 1..255 are for users, 0 is
the kernel's. -/
def USER_ASIDS : Nat := 255

/-- Access rights of a user page (`PagePerms`, `src/arch/mmu.rs:261-266`). -/
structure Perms where
  write : Bool
  exec : Bool

/-! ## Descriptors as bit patterns

Bits 0–11 and 52–63 as lists (least significant first). -/

def f10 : List Bool := [false, false, false, false, false, false, false, false, false, false]

/-- Bits 0–11 of a user page (`src/arch/mmu.rs:395-403`): valid page
(`VALID_PAGE`, bits 0–1), `AttrIndx = 1` (`ATTR_NORMAL`, bits 2–4), NS = 0,
`AP[1] = 1` (bit 6, both `AP_EL0_RW` and `AP_EL0_RO`), `AP[2] = !write`
(bit 7), `SH = 0b11` (`SH_INNER`, bits 8–9), `AF` (bit 10), `nG` (bit 11). -/
def pageLo (p : Perms) : List Bool :=
  [true, true, true, false, false, false, true, !p.write, true, true, true, true]

/-- Bits 52–54 of a user page: Contiguous = 0, `PXN` (53), `UXN = !exec`
(54). -/
def pageHi (p : Perms) : List Bool := [false, true, !p.exec]

/-- The level-3 descriptor `map` writes for frame `f` (`mmu.rs:395-403`). -/
def pageDesc (f : Nat) (p : Perms) : BitVec 64 := mkDesc (pageLo p) f (pageHi p)

/-- Bits 0–11 of a table descriptor (`VALID_TABLE`, `mmu.rs:56`). -/
def tableLo : List Bool := true :: true :: f10

/-- `PXN_TABLE` in bits 52–63 (bit 59, `mmu.rs:72`). -/
def pxnTableHi : List Bool := [false, false, false, false, false, false, false, true]

/-- L1 entry 256 of a user address space: `l2 | VALID_TABLE | PXN_TABLE`
(`mmu.rs:325`). -/
def userL1Desc (l2 : Nat) : BitVec 64 := mkDesc tableLo l2 pxnTableHi

/-- An L2 entry of the user window pointing at an L3 table: `l3 |
VALID_TABLE` (`mmu.rs:372`). -/
def l3TableDesc (t : Nat) : BitVec 64 := mkDesc tableLo t []

/-- The L2 entry for L3 table `t`, if any (0 = invalid). -/
def l2DescOf : Option Nat → BitVec 64
  | .none => 0
  | .some t => l3TableDesc t

/-- The L3 entry for a page, if any (`unmap` writes 0, `mmu.rs:425`). -/
def pteOf : Option (Nat × Perms) → BitVec 64
  | .none => 0
  | .some (f, p) => pageDesc f p

theorem l2DescOf_none : l2DescOf .none = 0 := rfl
theorem l2DescOf_some (t : Nat) : l2DescOf (.some t) = l3TableDesc t := rfl
theorem pteOf_none : pteOf .none = 0 := rfl
theorem pteOf_some (f : Nat) (p : Perms) : pteOf (.some (f, p)) = pageDesc f p := rfl

/-! ## Bits of the user descriptors -/

theorem pageDesc_ok {f : Nat} (p : Perms) (hf : f < 2 ^ 36) : DescOk (pageLo p) f (pageHi p) :=
  ⟨rfl, by decide, hf⟩

theorem tableDesc_ok {t : Nat} (ht : t < 2 ^ 36) : DescOk tableLo t pxnTableHi :=
  ⟨rfl, by decide, ht⟩

theorem l3TableDesc_ok {t : Nat} (ht : t < 2 ^ 36) : DescOk tableLo t [] :=
  ⟨rfl, by decide, ht⟩

/-- What the walk reads from a page descriptor. -/
structure PageBits (d : BitVec 64) (f : Nat) (p : Perms) : Prop where
  b0 : bit d 0 = true
  b1 : bit d 1 = true
  b6 : bit d 6 = true
  b7 : bit d 7 = !p.write
  b10 : bit d 10 = true
  b11 : bit d 11 = true
  b53 : bit d 53 = true
  b54 : bit d 54 = !p.exec
  addr : fld d 12 36 = f

theorem pageDesc_bits {f : Nat} (p : Perms) (hf : f < 2 ^ 36) : PageBits (pageDesc f p) f p :=
  let h := pageDesc_ok p hf
  { b0 := mkDesc_bit_lo h (i := 0) (by decide)
    b1 := mkDesc_bit_lo h (i := 1) (by decide)
    b6 := mkDesc_bit_lo h (i := 6) (by decide)
    b7 := mkDesc_bit_lo h (i := 7) (by decide)
    b10 := mkDesc_bit_lo h (i := 10) (by decide)
    b11 := mkDesc_bit_lo h (i := 11) (by decide)
    b53 := mkDesc_bit_hi h 1
    b54 := mkDesc_bit_hi h 2
    addr := mkDesc_fld_addr h }

/-- What the walk reads from a table descriptor. -/
structure TableBits (d : BitVec 64) (t : Nat) (pxnT : Bool) : Prop where
  b0 : bit d 0 = true
  b1 : bit d 1 = true
  b59 : bit d 59 = pxnT
  b60 : bit d 60 = false
  b61 : bit d 61 = false
  b62 : bit d 62 = false
  addr : fld d 12 36 = t

theorem userL1Desc_bits {l2 : Nat} (h2 : l2 < 2 ^ 36) : TableBits (userL1Desc l2) l2 true :=
  let h := tableDesc_ok h2
  { b0 := mkDesc_bit_lo h (i := 0) (by decide)
    b1 := mkDesc_bit_lo h (i := 1) (by decide)
    b59 := mkDesc_bit_hi h 7
    b60 := mkDesc_bit_hi h 8
    b61 := mkDesc_bit_hi h 9
    b62 := mkDesc_bit_hi h 10
    addr := mkDesc_fld_addr h }

theorem l3TableDesc_bits {t : Nat} (ht : t < 2 ^ 36) : TableBits (l3TableDesc t) t false :=
  let h := l3TableDesc_ok ht
  { b0 := mkDesc_bit_lo h (i := 0) (by decide)
    b1 := mkDesc_bit_lo h (i := 1) (by decide)
    b59 := mkDesc_bit_hi h 7
    b60 := mkDesc_bit_hi h 8
    b61 := mkDesc_bit_hi h 9
    b62 := mkDesc_bit_hi h 10
    addr := mkDesc_fld_addr h }

/-! ## The kernel tables, abstractly

The concrete tables of both platforms satisfy `KernelOk`
(`PtOs.Concrete`). -/

/-- A kernel block: `AP[1] = 0` (bit 6: no EL0 access; `AP_EL1_RW`),
`nG = 0` (bit 11), `UXN` (bit 54), and a block, not a table (bit 1 = 0,
`VALID_BLOCK`). -/
structure KLeaf (d : BitVec 64) : Prop where
  b1 : bit d 1 = false
  b6 : bit d 6 = false
  b11 : bit d 11 = false
  b54 : bit d 54 = true

/-- A kernel level-1 entry: invalid, a kernel block, or the table
descriptor of `BOOT_L2` (entry 0, `boot.rs:61-67`). -/
inductive KL1Ok (l2f : Nat) (d : BitVec 64) : Prop where
  | invalid : bit d 0 = false → KL1Ok l2f d
  | leaf : KLeaf d → KL1Ok l2f d
  | table : bit d 1 = true → fld d 12 36 = l2f → KL1Ok l2f d

/-- A kernel level-2 entry: invalid or a kernel block. -/
inductive KL2Ok (d : BitVec 64) : Prop where
  | invalid : bit d 0 = false → KL2Ok d
  | leaf : KLeaf d → KL2Ok d

/-- The kernel's tables: the contents of `BOOT_L1` and `BOOT_L2` and the
frames they live in. -/
structure KernelTables where
  l1 : Nat → BitVec 64
  l2 : Nat → BitVec 64
  l1f : Nat
  l2f : Nat

structure KernelOk (K : KernelTables) : Prop where
  l1_ok : ∀ i, i < 512 → KL1Ok K.l2f (K.l1 i)
  /-- `BOOT_L1[256]` is 0 on both platforms: with the kernel's own
  TTBR0 the user window is unmapped. -/
  l1_user : bit (K.l1 USER_L1_INDEX) 0 = false
  l2_ok : ∀ j, j < 512 → KL2Ok (K.l2 j)
  l1f_lt : K.l1f < 2 ^ 36
  l2f_lt : K.l2f < 2 ^ 36

/-- The control registers as pt-os sets them, as far as translation
depends on them (`PtOs.Concrete.ptos_ctrl` checks the actual values). -/
structure CtrlOk (s : State) : Prop where
  t0sz : fld s.sys.TCR_EL1 0 6 = 25
  epd0 : bit s.sys.TCR_EL1 7 = false
  tg0 : fld s.sys.TCR_EL1 14 2 = 0
  as8 : bit s.sys.TCR_EL1 36 = false
  hpd0 : bit s.sys.TCR_EL1 41 = false
  mmu : bit s.sys.SCTLR_EL1 0 = true

/-- The kernel's TTBR0 (`kernel_ttbr0`, `mmu.rs:138-140`: `BOOT_L1`, ASID 0). -/
def kernelTtbr (K : KernelTables) : BitVec 64 := ttbrOf K.l1f 0

end PtOs
