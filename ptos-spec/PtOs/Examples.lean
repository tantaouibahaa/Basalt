/-!
# Concrete sanity checks

Small address spaces built exactly as the model of `AddressSpace::new`,
`pte` and `map` lays them out (`l1Init`, `l2DescOf`, `pteOf`), with
pt-os's `TCR_EL1`, `SCTLR_EL1` and `MAIR_EL1`, walked by the ARM64
model's `translate` and checked by `decide`.

The last part is the negative example: if `unmap` did not issue
`TLBI VAE1`, a stale TLB entry would let the old owner write into a frame
that now belongs to another process, and an allowed translator does so.
-/

import PtOs.Isolation

namespace PtOs.Examples

open Arm64
open Arm64.Examples

/-! ## The layout -/

/-- pt-os's `TCR` (`mmu.rs:91`) and `SCTLR_MMU_ON` (`mmu.rs:97`). -/
def tcr : BitVec 64 := 0x80803519
def sctlr : BitVec 64 := 0x30d01805
def mair : BitVec 64 := 0xff00

/-- A kernel L1 with one 1 GiB Normal block at 0 (`normal_block`,
`mmu.rs:76-78`: AP = 00, UXN, nG = 0), and an empty kernel L2. -/
def kTables : KernelTables :=
  ⟨fun i => if i = 0 then 0x0040000000000705 else 0, fun _ => 0, 0x40, 0x41⟩

def rw : Perms := ⟨true, false⟩
def rx : Perms := ⟨false, true⟩

/-- Process 1 (ASID 1): L1 0x50, L2 0x51, one L3 table 0x52 (L2 index 0);
page 0 is frame 0x60 (RW), page 1 is frame 0x61 (RX). -/
def pP : Proc :=
  ⟨1, 0x50, 0x51, fun j => if j = 0 then .some 0x52 else .none,
   fun j k => if j = 0 ∧ k = 0 then .some (0x60, rw) else if j = 0 ∧ k = 1 then .some (0x61, rx) else .none⟩

/-- Process 2 (ASID 2): L1 0x58, L2 0x59, L3 0x5a; page 0 is frame 0x70 (RW). -/
def pQ : Proc :=
  ⟨2, 0x58, 0x59, fun j => if j = 0 then .some 0x5a else .none,
   fun j k => if j = 0 ∧ k = 0 then .some (0x70, rw) else .none⟩

/-- The tables of an address space in memory. -/
def spaceMemOf (mem : BitVec 64 → BitVec 8) (P : Proc) (t3 : Nat) : BitVec 64 → BitVec 8 :=
  let m := writeTable mem P.l1 (l1Init kTables P.l2)
  let m := writeTable m P.l2 (fun j => l2DescOf (P.l3 j))
  writeTable m t3 (fun k => pteOf (P.pages 0 k))

def mem0 : BitVec 64 → BitVec 8 :=
  let m := writeTable (fun _ => 0) kTables.l1f kTables.l1
  let m := writeTable m kTables.l2f kTables.l2
  spaceMemOf (spaceMemOf m pP 0x52) pQ 0x5a

/-- EL0 running process `P`. -/
def atP (P : Proc) (mem : BitVec 64 → BitVec 8) (tlb : List TlbEntry) : State :=
  { base with
    PSTATE := { base.PSTATE with EL := .EL0 }
    mem := mem
    sys := { base.sys with SCTLR_EL1 := sctlr, TCR_EL1 := tcr, MAIR_EL1 := mair, TTBR0_EL1 := ttbrOf P.l1 P.asid }
    tlb := tlb }

/-- `USER_BASE` (`mmu.rs:252`): L1 index 256. -/
def userBase : BitVec 64 := 0x4000000000

def okAt (r : TransResult) (pa : BitVec 64) : Bool :=
  match r with
  | .ok a _ => a == pa
  | .fault _ => false

def faults (r : TransResult) : Bool :=
  match r with
  | .ok _ _ => false
  | .fault _ => true

/-! ## Translations by the model's walk -/

-- Process 1 reads and writes its RW page: frame 0x60.
theorem check_1 : okAt (translate (atP pP mem0 []) .READ (userBase + 0x123)) 0x60123 = true := by decide
theorem check_2 : okAt (translate (atP pP mem0 []) .WRITE (userBase + 0x123)) 0x60123 = true := by decide
-- It cannot execute it (UXN) ...
theorem check_3 : faults (translate (atP pP mem0 []) .FETCH (userBase + 0x123)) = true := by decide
-- ... but executes and reads its RX page (frame 0x61), which it cannot write.
theorem check_4 : okAt (translate (atP pP mem0 []) .FETCH (userBase + 0x1000)) 0x61000 = true := by decide
theorem check_5 : okAt (translate (atP pP mem0 []) .READ (userBase + 0x1008)) 0x61008 = true := by decide
theorem check_6 : faults (translate (atP pP mem0 []) .WRITE (userBase + 0x1008)) = true := by decide
-- An unmapped page of the window faults.
theorem check_7 : faults (translate (atP pP mem0 []) .READ (userBase + 0x2000)) = true := by decide
-- The kernel's identity map (L1 entry 0) is invisible to EL0.
theorem check_8 : faults (translate (atP pP mem0 []) .READ 0x1000) = true := by decide
theorem check_9 : faults (translate (atP pP mem0 []) .FETCH 0x1000) = true := by decide
-- The same VA under process 2 reaches process 2's frame 0x70.
theorem check_10 : okAt (translate (atP pQ mem0 []) .WRITE (userBase + 0x123)) 0x70123 = true := by decide
-- EL1 never executes a user page (PXN), though it may read it.
theorem check_11 : faults (translate { atP pP mem0 [] with PSTATE := base.PSTATE } .FETCH (userBase + 0x1000)) = true := by
  decide
theorem check_12 : okAt (translate { atP pP mem0 [] with PSTATE := base.PSTATE } .READ (userBase + 0x1000)) 0x61000 = true := by
  decide
-- The walk lemmas' TLBI operand: `tlb_flush_page(1, USER_BASE)` is `1 << 48 | USER_BASE >> 12`.
theorem check_13 : tlbiVal 1 (pageNum 0 0) = 0x0001000004000000 := by decide

/-! ## Without the TLBI on unmap, isolation fails -/

/-- The TLB entry a walk of page 0 of process 1 caches. -/
def cached : TlbEntry :=
  match walk (atP pP mem0 []) userBase with
  | .ok e => e
  | .fault _ _ => ⟨false, 0, 0, 0, 0, 0, false, false, 0⟩

theorem check_14 : (cached.nG && cached.asid == 1 && cached.pa == 0x60000 && cached.AP == 1) = true := by decide

/-- Process 1 unmaps page 0 (the PTE cleared) but skips `TLBI VAE1`; frame
0x60 is freed and handed to process 2, which maps it at its page 1. -/
def pP' : Proc := { pP with pages := fun j k => if j = 0 ∧ k = 1 then .some (0x61, rx) else .none }
def pQ' : Proc := { pQ with pages := fun j k => if j = 0 ∧ k = 0 then .some (0x70, rw)
  else if j = 0 ∧ k = 1 then .some (0x60, rw) else .none }

def memBad : BitVec 64 → BitVec 8 := spaceMemOf (spaceMemOf mem0 pP' 0x52) pQ' 0x5a

/-- Process 1 runs again with the stale entry still cached. -/
def sBad : State := atP pP' memBad [cached]

/-- The translator that uses the cached entry wherever it matches and
walks elsewhere: the architecture allows it. -/
def trBad : Translator := fun acc va =>
  if cached.matches sBad.asid va then translateUsing sBad (.ok cached) acc va else translate sBad acc va

theorem trBad_allowed : AllowedTranslator sBad trBad := by
  intro acc va
  by_cases h : cached.matches sBad.asid va = true
  · exact ⟨.ok cached, .cached cached (.head []) h, if_pos h⟩
  · exact ⟨walk sBad va, .fresh, if_neg h⟩

/-- The fresh walk of process 1 now faults at `USER_BASE` ... -/
theorem check_15 : faults (translate sBad .WRITE userBase) = true := by decide

/-- ... but with the allowed stale lookup, process 1 writes frame 0x60,
which process 2 now maps. -/
theorem stale_write : okAt (trBad .WRITE userBase) 0x60000 = true := by decide

theorem check_16 : pQ'.pages 0 1 = .some (0x60, rw) := rfl

/-- The `TLBI VAE1` that `unmap` issues removes the entry. -/
theorem check_17 : (tlbi .VAE1 (tlbiVal 1 (pageNum 0 0)) sBad).tlb.length = 0 := by decide

end PtOs.Examples
