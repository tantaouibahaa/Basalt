/-!
# Stage-1 address translation (EL1&0 regime) and the TLB

The walk follows the Arm ARM's `AArch64.TranslationTableWalk` for the
configuration pt-os uses: TTBR0_EL1 only, 4 KiB granule, and a start level
chosen by `TCR_EL1.T0SZ` (T0SZ = 25, pt-os's value, starts at level 1).
Level 1 and 2 descriptors may be blocks, level 3 descriptors are pages.

Modelled: `AP[2:1]`, `UXN`, `PXN`, the hierarchical `APTable`, `UXNTable`
and `PXNTable` (unless `TCR_EL1.HPD0`), `nG` with the ASID from
`TTBR0_EL1[63:48]` (8 or 16 bits by `TCR_EL1.AS`), `AF` (no hardware
update: `AF = 0` is an Access flag fault), `AttrIndx` with `MAIR_EL1`
(only the Device/Normal distinction matters, for alignment),
`SCTLR_EL1.WXN`, and the implicit PXN of EL0-writable memory.
`SCTLR_EL1.M = 0` makes translation the identity (data accesses are then
Device-nGnRnE, instruction fetches Normal, as the Arm ARM says).

Deviations (documented in `arm64/model/README.md`): an address in the
TTBR1 range always faults (pt-os sets `EPD1`); granules other than 4 KiB
and T0SZ outside 16–39 are treated as a level-0 translation fault rather
than modelled; output-address-size faults on descriptors are not checked
(PA size 48 bits); `PSTATE.PAN` is not modelled (treated as 0).

The TLB (`State.tlb`) is a list of cached final descriptors. The
deterministic `translate` always walks afresh; the specification
`LookupChoice` allows any matching cached entry instead, however stale,
and `tlbFill` caches a successful walk at any time.
-/

import Arm64.Decode

namespace Arm64

inductive AccType where
  | FETCH
  | READ
  | WRITE
  deriving DecidableEq, BEq

inductive FaultType where
  | TRANSLATION
  | ACCESS_FLAG
  | PERMISSION
  | ALIGNMENT
  | ADDRESS_SIZE

structure Fault where
  type : FaultType
  level : Nat
  va : BitVec 64
  acc : AccType

/-- The fault status code (DFSC/IFSC of the ESR). -/
def Fault.fsc (f : Fault) : Nat :=
  match f.type with
  | .TRANSLATION => 4 + f.level
  | .ACCESS_FLAG => 8 + f.level
  | .PERMISSION => 12 + f.level
  | .ALIGNMENT => 0x21
  | .ADDRESS_SIZE => f.level

/-- The result of a walk: the final descriptor, or a fault at a level. -/
inductive WalkResult where
  | ok (e : TlbEntry)
  | fault (type : FaultType) (level : Nat)

/-- The 64-bit descriptor at physical address `a` (little-endian). -/
def readDesc (mem : BitVec 64 → BitVec 8) (a : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (readLE mem a 8)

/-- The leaf (block or page) descriptor `desc` at `level`, with the
accumulated table attributes `apT0` (APTable[0]: no EL0 access), `apT1`
(APTable[1]: read-only), `xnU`, `xnP`. -/
def leafEntry (desc : BitVec 64) (level : Nat) (va : BitVec 64) (asid : BitVec 16)
    (apT0 apT1 xnU xnP : Bool) : WalkResult :=
  if !bit desc 10 then .fault .ACCESS_FLAG level
  else
    let sh := blockBits level
    let ap2 := bit desc 7 || apT1
    let ap1 := bit desc 6 && !apT0
    .ok { nG := bit desc 11, asid := asid, level := level, va := va,
          pa := BitVec.ofNat 64 (fld desc sh (48 - sh) * 2 ^ sh),
          AP := 2 * b2n ap2 + b2n ap1, UXN := bit desc 54 || xnU, PXN := bit desc 53 || xnP,
          attrIndx := fld desc 2 3 }

/-- One level of the walk (structural in `fuel`, at most 4 levels).
`table` is the physical address of the table, `idxBits` the width of
this level's index. -/
def walkLevel (mem : BitVec 64 → BitVec 8) (va : BitVec 64) (asid : BitVec 16) (hpd : Bool) :
    (fuel level table idxBits : Nat) → (apT0 apT1 xnU xnP : Bool) → WalkResult
  | 0, level, _, _, _, _, _, _ => .fault .TRANSLATION level
  | fuel + 1, level, table, idxBits, apT0, apT1, xnU, xnP =>
    let idx := (va.toNat >>> blockBits level) % 2 ^ idxBits
    let desc := readDesc mem (BitVec.ofNat 64 (table + idx * 8))
    if !bit desc 0 then .fault .TRANSLATION level
    else if level == 3 then
      (if bit desc 1 then leafEntry desc 3 va asid apT0 apT1 xnU xnP else .fault .TRANSLATION 3)
    else if !bit desc 1 then
      (if level == 0 then .fault .TRANSLATION 0 else leafEntry desc level va asid apT0 apT1 xnU xnP)
    else
      let h := !hpd
      walkLevel mem va asid hpd fuel (level + 1) (fld desc 12 36 * 4096) 9
        (apT0 || (h && bit desc 61)) (apT1 || (h && bit desc 62)) (xnU || (h && bit desc 60)) (xnP || (h && bit desc 59))

/-- The start level for T0SZ (4 KiB granule). -/
def startLevel (t0sz : Nat) : Nat := if t0sz ≤ 24 then 0 else if t0sz ≤ 33 then 1 else 2

/-- A fresh stage-1 walk of `va` through `TTBR0_EL1`. -/
def walk (s : State) (va : BitVec 64) : WalkResult :=
  let tcr := s.sys.TCR_EL1
  let t0sz := fld tcr 0 6
  if va.toNat >>> (64 - t0sz) != 0 then .fault .TRANSLATION 0
  else if bit tcr 7 then .fault .TRANSLATION 0
  else if fld tcr 14 2 != 0 || t0sz < 16 || 39 < t0sz then .fault .TRANSLATION 0
  else
    let lvl := startLevel t0sz
    walkLevel s.mem va s.asid (bit tcr 41) 4 lvl (fld s.sys.TTBR0_EL1 1 47 * 2) ((64 - t0sz) - blockBits lvl)
      false false false false

/-! ## Permissions -/

/-- Stage-1 permission check (`AArch64.CheckPermission`, Armv8.0, no PAN):
may an access of kind `acc` at `el` use the entry `e`? -/
def permits (e : TlbEntry) (el : EL) (acc : AccType) (wxn : Bool) : Bool :=
  let ap2 := e.AP / 2 == 1
  let ap1 := e.AP % 2 == 1
  let userR := ap1
  let userW := ap1 && !ap2
  let privW := !ap2
  let uxn := e.UXN || (wxn && userW)
  let pxn := e.PXN || userW || (wxn && privW)
  match el, acc with
  | .EL0, .FETCH => !uxn
  | .EL0, .READ => userR
  | .EL0, .WRITE => userW
  | .EL1, .FETCH => !pxn
  | .EL1, .READ => true
  | .EL1, .WRITE => privW

/-- The output address of `va` through `e`. -/
def TlbEntry.outAddr (e : TlbEntry) (va : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (e.pa.toNat + va.toNat % 2 ^ blockBits e.level)

/-- The MAIR_EL1 attribute byte for an index: Device iff its high nibble
is 0. -/
def isDevice (s : State) (attrIndx : Nat) : Bool := fld s.sys.MAIR_EL1 (8 * attrIndx + 4) 4 == 0

/-! ## Translation -/

/-- The result of translating one access. -/
inductive TransResult where
  | ok (pa : BitVec 64) (device : Bool)
  | fault (f : Fault)

/-- A translation function for one step: the access kind and the VA to
the outcome. The deterministic step uses `translate s`; the
specification allows any `AllowedTranslator`. -/
abbrev Translator : Type := AccType → BitVec 64 → TransResult

/-- The outcome of an access given the stage-1 lookup result `r` (a
fresh walk or a TLB entry). With `SCTLR_EL1.M = 0` the lookup is not
used: the address is the identity (an Address size fault if it exceeds
the 48-bit PA space), data is Device, instruction fetches Normal. -/
def translateUsing (s : State) (r : WalkResult) (acc : AccType) (va : BitVec 64) : TransResult :=
  if !bit s.sys.SCTLR_EL1 0 then
    (if va.toNat >>> 48 != 0 then .fault ⟨.ADDRESS_SIZE, 0, va, acc⟩ else .ok va (acc != .FETCH))
  else match r with
    | .fault ty lvl => .fault ⟨ty, lvl, va, acc⟩
    | .ok e =>
      if permits e s.PSTATE.EL acc (bit s.sys.SCTLR_EL1 19) then .ok (e.outAddr va) (isDevice s e.attrIndx)
      else .fault ⟨.PERMISSION, e.level, va, acc⟩

/-- Deterministic translation: always a fresh walk. -/
def translate (s : State) : Translator := fun acc va => translateUsing s (walk s va) acc va

/-- Flat memory, as the test vectors without translation use: the
identity, Normal memory, no permission checks. -/
def flatTranslator : Translator := fun _ va => .ok va false

/-! ## The TLB specification -/

/-- List membership (the Prelude has none). -/
inductive Mem {α : Type} (a : α) : List α → Prop where
  | head (l : List α) : Mem a (a :: l)
  | tail (b : α) {l : List α} : Mem a l → Mem a (b :: l)

/-- The stage-1 lookups the architecture allows for `va` in `s`: a fresh
walk, or any cached entry that matches `va` under the current ASID (or
is global), however stale. -/
inductive LookupChoice (s : State) (va : BitVec 64) : WalkResult → Prop where
  | fresh : LookupChoice s va (walk s va)
  | cached (e : TlbEntry) : Mem e s.tlb → e.matches s.asid va = true → LookupChoice s va (.ok e)

/-- A translator the architecture allows for one step from `s`. -/
def AllowedTranslator (s : State) (tr : Translator) : Prop :=
  ∀ (acc : AccType) (va : BitVec 64), ∃ r, LookupChoice s va r ∧ tr acc va = translateUsing s r acc va

theorem translate_allowed (s : State) : AllowedTranslator s (translate s) :=
  fun _ va => ⟨walk s va, .fresh, rfl⟩

/-- Cache the result of a successful walk of `va` (the TLB may do so at
any time). -/
def tlbFill (s : State) (va : BitVec 64) : State :=
  match walk s va with
  | .ok e => { s with tlb := e :: s.tlb }
  | .fault _ _ => s

def filterL {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | a :: l => if p a then a :: filterL p l else filterL p l

/-- The ASID operand of a TLBI (`Xt[63:48]`, 8 bits if `TCR_EL1.AS = 0`). -/
def tlbiAsid (s : State) (val : BitVec 64) : BitVec 16 :=
  let a := fld val 48 16
  if bit s.sys.TCR_EL1 36 then BitVec.ofNat 16 a else BitVec.ofNat 16 (a % 256)

/-- Which entries a TLBI keeps. Invalidating more than required is always
allowed (a TLB may drop entries at any time), so the last-level variants
are modelled as their all-level counterparts. -/
def tlbiKeep (op : TlbiOp) (asid : BitVec 16) (va : BitVec 64) (e : TlbEntry) : Bool :=
  match op with
  | .VMALLE1 => false
  | .ASIDE1 => !(e.nG && e.asid == asid)
  | .VAE1 => !(e.coversVA va && (!e.nG || e.asid == asid))
  | .VAAE1 => !e.coversVA va

/-- The effect of `TLBI op, Xt` with `Xt = val`. -/
def tlbi (op : TlbiOp) (val : BitVec 64) (s : State) : State :=
  { s with tlb := filterL (tlbiKeep op (tlbiAsid s val) (BitVec.ofNat 64 (fld val 0 44 * 4096))) s.tlb }

end Arm64
