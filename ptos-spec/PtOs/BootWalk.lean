/-!
# Translation once the MMU is on

After `msr sctlr_el1` (`0x4008023c`) every fetch and store of the boot
path goes through `bootK`. `idT_on`: with `TCR_EL1 = TCR`,
`SCTLR_EL1 = SCTLR_MMU_ON`, `TTBR0_EL1 = kernelTtbr bootK` and the tables
in memory, the kernel's 2 MiB `[0x40000000, 0x40200000)` is the identity:
fetchable at EL1 on code pages (`[_start, __text_end)`), writable on the
others.
-/

import PtOs.BootMem

namespace PtOs.Boot

open Arm64 PtOs.Concrete

/-- The control registers `__pt_cpu_setup` leaves. -/
structure OnRegs (r : SysRegs) : Prop where
  tcr : r.TCR_EL1 = TCR
  sctlr : r.SCTLR_EL1 = SCTLR_MMU_ON
  ttbr : r.TTBR0_EL1 = kernelTtbr bootK

theorem desc_text (f : Nat) (hf : f < 2 ^ 36) : bit (kTextDesc f) 10 = true ∧ bit (kTextDesc f) 7 = true :=
  let h : DescOk kTextLo f kTextHi := ⟨rfl, by decide, hf⟩
  ⟨mkDesc_bit_lo h (i := 10) (by decide), mkDesc_bit_lo h (i := 7) (by decide)⟩

theorem desc_data (f : Nat) (hf : f < 2 ^ 36) : bit (kDataDesc f) 10 = true ∧ bit (kDataDesc f) 7 = false :=
  let h : DescOk kDataLo f kDataHi := ⟨rfl, by decide, hf⟩
  ⟨mkDesc_bit_lo h (i := 10) (by decide), mkDesc_bit_lo h (i := 7) (by decide)⟩

/-- Facts of the level-3 descriptor of a page of the kernel block. -/
structure L3Desc (d : BitVec 64) (f : Nat) (text : Bool) : Prop where
  b0 : bit d 0 = true
  b1 : bit d 1 = true
  b6 : bit d 6 = false
  b7 : bit d 7 = text
  b10 : bit d 10 = true
  b53 : bit d 53 = !text
  addr : fld d 12 36 = f

theorem l3desc (k : Nat) (hk : k < 512) :
    L3Desc (kL3 0x40000 0x40080 0x400ab k) (0x40000 + k) (decide (0x40080 ≤ 0x40000 + k ∧ 0x40000 + k < 0x400ab)) := by
  have hf : 0x40000 + k < 2 ^ 36 := by omega
  unfold kL3
  by_cases ht : 0x40080 ≤ 0x40000 + k ∧ 0x40000 + k < 0x400ab
  · rw [if_pos ht, decide_eq_true ht]
    have b := kTextDesc_bits hf
    have c := desc_text _ hf
    exact ⟨b.b0, b.b1, b.b6, c.2, c.1, b.b53, b.addr⟩
  · rw [if_neg ht, decide_eq_false ht]
    have b := kDataDesc_bits hf
    have c := desc_data _ hf
    exact ⟨b.b0, b.b1, b.b6, c.2, c.1, b.b53, b.addr⟩

theorem l1_1 : bootK.l1 1 = l3TableDesc 0x40119 := rfl
theorem l2_0 : bootK.l2 0 = l3TableDesc 0x4011a := rfl

theorem bor_false (b : Bool) : (b || false) = b := by cases b <;> rfl
theorem false_or' (b : Bool) : (false || b) = b := rfl

/-- The walk of an address of the kernel block. -/
theorem walk_boot {s : State} (hctl : CtrlOk s) (hkm : KernelMem s.mem bootK)
    (ht : s.sys.TTBR0_EL1 = kernelTtbr bootK) {va : Nat} (h1 : 0x40000000 ≤ va) (h2 : va < 0x40200000) :
    walk s (BitVec.ofNat 64 va) =
      leafEntry (kL3 0x40000 0x40080 0x400ab (va / 4096 - 0x40000)) 3 (BitVec.ofNat 64 va) s.asid false false false false := by
  have hv : (BitVec.ofNat 64 va).toNat = va := toNat_ofNat_lt (by omega)
  rw [walk_eq hctl, hv]
  have h39 : (va >>> 39 != 0) = false := by
    rw [Nat.shiftRight_eq]
    have : va / 2 ^ 39 = 0 := Nat.div_eq_of_lt (by show va < 549755813888; omega)
    rw [this]
    rfl
  rw [h39, if_neg (by intro e; cases e)]
  unfold kernelTtbr at ht
  rw [ht, ttbr_base (bootK_ok.l1f_lt) (Nat.two_pow_pos 16)]
  -- level 1
  have i1 : ((BitVec.ofNat 64 va).toNat >>> blockBits 1) % 2 ^ 9 = 1 := by
    rw [hv]
    show (va / 1073741824) % 512 = 1
    have : va / 1073741824 = 1 := by omega
    rw [this]
  have t1 := l3TableDesc_bits (t := 0x40119) (by decide)
  have d1 := hkm.l1 1 (by decide)
  rw [l1_1] at d1
  rw [walkLevel_table (fuel := 3) (level := 1) (idxBits := 9) i1 d1 t1.b0 rfl t1.b1, t1.addr, t1.b59, t1.b60, t1.b61,
    t1.b62]
  -- level 2
  have i2 : ((BitVec.ofNat 64 va).toNat >>> blockBits 2) % 2 ^ 9 = 0 := by
    rw [hv]
    show (va / 2097152) % 512 = 0
    have : va / 2097152 = 512 := by omega
    rw [this]
  have t2 := l3TableDesc_bits (t := 0x4011a) (by decide)
  have d2 := hkm.l2 0 (by decide)
  rw [l2_0] at d2
  rw [walkLevel_table (fuel := 2) (level := 2) (idxBits := 9) i2 d2 t2.b0 rfl t2.b1, t2.addr, t2.b59, t2.b60, t2.b61,
    t2.b62]
  -- level 3
  have hk : va / 4096 - 0x40000 < 512 := by omega
  have i3 : ((BitVec.ofNat 64 va).toNat >>> blockBits 3) % 2 ^ 9 = va / 4096 - 0x40000 := by
    rw [hv]
    show (va / 4096) % 512 = _
    omega
  have t3 := l3desc _ hk
  have d3 := hkm.l3 _ hk
  exact walkLevel_page (fuel := 1) (idxBits := 9) i3 d3 t3.b0 t3.b1

/-- A text page `va` fetches; a data page `va` is written; both reads. -/
def Allowed (acc : AccType) (va : Nat) : Prop :=
  match acc with
  | .FETCH => 0x40080000 ≤ va ∧ va < 0x400ab000
  | .READ => True
  | .WRITE => ¬(0x40080000 ≤ va ∧ va < 0x400ab000)

theorem translateUsing_ok {s : State} {e : TlbEntry} {acc : AccType} {va : BitVec 64} (hm : bit s.sys.SCTLR_EL1 0 = true)
    (hp : permits e s.PSTATE.EL acc (bit s.sys.SCTLR_EL1 19) = true) :
    translateUsing s (.ok e) acc va = .ok (e.outAddr va) (isDevice s e.attrIndx) := by
  unfold translateUsing
  rw [hm, hp]
  rfl

/-- The entry of a page of the kernel block. -/
def pageE (d : BitVec 64) (asid : BitVec 16) (va : BitVec 64) : TlbEntry :=
  { nG := bit d 11, asid := asid, level := 3, va := va, pa := BitVec.ofNat 64 (fld d 12 36 * 2 ^ 12),
    AP := 2 * b2n (bit d 7 || false) + b2n (bit d 6 && !false), UXN := bit d 54 || false, PXN := bit d 53 || false,
    attrIndx := fld d 2 3 }

theorem leaf_page {d : BitVec 64} {asid : BitVec 16} {va : BitVec 64} (h10 : bit d 10 = true) :
    leafEntry d 3 va asid false false false false = .ok (pageE d asid va) := by
  unfold leafEntry
  rw [h10]
  rfl

theorem idT_on {s0 : State} {p : Pt} {m : BitVec 64 → BitVec 8} {acc : AccType} {va : Nat}
    (hr : OnRegs (applySys p.sysw s0.sys)) (hkm : KernelMem m bootK) (h1 : 0x40000000 ≤ va) (h2 : va < 0x40200000)
    (ha : Allowed acc va) : IdT s0 p m acc va := by
  intro s hs
  have htcr : s.sys.TCR_EL1 = TCR := by rw [hs.sys]; exact hr.tcr
  have hsc : s.sys.SCTLR_EL1 = SCTLR_MMU_ON := by rw [hs.sys]; exact hr.sctlr
  have htt : s.sys.TTBR0_EL1 = kernelTtbr bootK := by rw [hs.sys]; exact hr.ttbr
  have hctl := ptos_ctrlOk htcr hsc
  have hkm' : KernelMem s.mem bootK := by rw [hs.mem]; exact hkm
  have hk : va / 4096 - 0x40000 < 512 := by omega
  have t3 := l3desc _ hk
  have hf : 0x40000 + (va / 4096 - 0x40000) = va / 4096 := by omega
  rw [hf] at t3
  have hw := walk_boot hctl hkm' htt h1 h2
  rw [leaf_page t3.b10] at hw
  have hv : (BitVec.ofNat 64 va).toNat = va := toNat_ofNat_lt (by omega)
  have hout : (pageE (kL3 0x40000 0x40080 0x400ab (va / 4096 - 0x40000)) s.asid (BitVec.ofNat 64 va)).outAddr
      (BitVec.ofNat 64 va) = BitVec.ofNat 64 va := by
    unfold TlbEntry.outAddr pageE
    show BitVec.ofNat 64 ((BitVec.ofNat 64 (fld (kL3 0x40000 0x40080 0x400ab (va / 4096 - 0x40000)) 12 36 * 2 ^ 12)).toNat +
      (BitVec.ofNat 64 va).toNat % 2 ^ 12) = _
    rw [t3.addr, hv, toNat_ofNat_lt (by show va / 4096 * 4096 < 2 ^ 64; omega)]
    have e : va / 4096 * 4096 + va % 4096 = va := by omega
    show BitVec.ofNat 64 (va / 4096 * 4096 + va % 4096) = _
    rw [e]
  have hp : permits (pageE (kL3 0x40000 0x40080 0x400ab (va / 4096 - 0x40000)) s.asid (BitVec.ofNat 64 va))
      s.PSTATE.EL acc (bit s.sys.SCTLR_EL1 19) = true := by
    rw [hs.el, hsc, sctlr_wxn]
    unfold pageE
    rw [t3.b6, t3.b7, t3.b53]
    cases acc with
    | FETCH =>
      have ht : decide (0x40080 ≤ va / 4096 ∧ va / 4096 < 0x400ab) = true := decide_eq_true (by
        have := ha; unfold Allowed at this; omega)
      rw [ht]
      rfl
    | READ => rfl
    | WRITE =>
      have ht : decide (0x40080 ≤ va / 4096 ∧ va / 4096 < 0x400ab) = false := decide_eq_false (by
        have := ha; unfold Allowed at this; omega)
      rw [ht]
      rfl
  refine ⟨isDevice s (pageE (kL3 0x40000 0x40080 0x400ab (va / 4096 - 0x40000)) s.asid (BitVec.ofNat 64 va)).attrIndx, ?_⟩
  show translateUsing s (walk s (BitVec.ofNat 64 va)) acc (BitVec.ofNat 64 va) = _
  rw [hw, translateUsing_ok (by rw [hsc]; exact sctlr_m) hp, hout]

/-- A fetch with the MMU on, from a memory that differs from the image only
in `Wb` and holds `bootK`. -/
theorem fetchOn {s0 : State} (h : BootPre s0) {p : Pt} {m : BitVec 64 → BitVec 8} (hag : Agree m s0.mem Wb)
    (hr : OnRegs (applySys p.sysw s0.sys)) (hkm : KernelMem m bootK) {N : Nat} (hN : p.pc = N) {w : BitVec 32}
    (hw : codeWord N = .some w) : Fetch s0 p m w := by
  obtain ⟨hrd, hal, hlo, hhi⟩ := code_word h hw
  unfold KSTART at hlo
  unfold SETUP at hhi
  rw [← hN] at hrd hal hlo hhi
  refine ⟨?_, hal, by omega, idT_on hr hkm (by omega) (by omega) (show 0x40080000 ≤ p.pc ∧ p.pc < 0x400ab000 by omega)⟩
  rw [readLE_of_agree hag p.pc 4 (by omega) (fun y h1 h2 hy => by
    unfold Wb DTB at hy
    omega)]
  exact hrd

end PtOs.Boot
