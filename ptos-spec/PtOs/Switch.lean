/-!
# `__pt_switch`, proved on the bytes of the kernel

`PtOs.Generated.PtSwitch` holds the 43 instruction words of
`__pt_switch` as extracted from the pt-os ELF; `PtOs.SwitchSteps`
symbolically executes them one by one. This module states what the
43 steps do.

* `pt_switch`: from any state satisfying `SwitchPre` (entered at the first
  instruction with the code in memory, at EL1 on `SP_EL1`, aligned
  non-overlapping frames, identity translation of the touched pages),
  exactly 43 steps of the model run without exception and end at the
  return address loaded from the incoming frame, with the callee-saved
  registers, `d8`–`d15`, FPCR/FPSR, `SP_EL0`, `TPIDR_EL0` and DAIF loaded
  from it, `SP = next_sp + 192`, `x0 = handoff`; the outgoing state is
  pushed as `saved x0` (the same `SwitchFrame` layout `init_stack`
  writes) at `SP - 192`, `*prev_sp = SP - 192`, and no other byte of
  memory changes.
* `pt_switch_round_trip`: switching back to a stack a previous switch
  saved (with its frame left intact) restores every AAPCS64 callee-saved
  register, SP, the return address and DAIF of the thread that switched
  out; FPCR/FPSR come back in their low 32 bits (the code saves them as
  32-bit words).
* `pt_switch_init`: switching to an `init_stack` frame enters
  `__pt_thread_entry` with `x19 = arg`, all of DAIF masked.

The SIMD&FP pairs (`stp/ldp d8..d15`) are executed by the conservative
extension `Arm64.FpExt` (the core model decodes them as UNDEFINED).
-/

import PtOs.SwitchSteps

namespace PtOs

open Arm64

/-- What 43 steps of `__pt_switch` from `x0` produce, when the incoming
frame at `next_sp` holds `fr`. -/
structure SwitchPost (x0 : XState) (fr : SwitchFrame) (x : XState) : Prop where
  pc : x.core.PC = fr.x30
  sp : x.core.SP_EL1 = BitVec.ofNat 64 (swN x0 + 192)
  ret : x.core.rX 0 = x0.core.rX 2
  x19 : x.core.rX 19 = fr.x19
  x20 : x.core.rX 20 = fr.x20
  x21 : x.core.rX 21 = fr.x21
  x22 : x.core.rX 22 = fr.x22
  x23 : x.core.rX 23 = fr.x23
  x24 : x.core.rX 24 = fr.x24
  x25 : x.core.rX 25 = fr.x25
  x26 : x.core.rX 26 = fr.x26
  x27 : x.core.rX 27 = fr.x27
  x28 : x.core.rX 28 = fr.x28
  x29 : x.core.rX 29 = fr.x29
  x30 : x.core.rX 30 = fr.x30
  d8 : x.rD 8 = fr.d8
  d9 : x.rD 9 = fr.d9
  d10 : x.rD 10 = fr.d10
  d11 : x.rD 11 = fr.d11
  d12 : x.rD 12 = fr.d12
  d13 : x.rD 13 = fr.d13
  d14 : x.rD 14 = fr.d14
  d15 : x.rD 15 = fr.d15
  fpcr : x.core.sys.FPCR = BitVec.ofNat 64 (fr.fpCtl.toNat % 2 ^ 32)
  fpsr : x.core.sys.FPSR = BitVec.ofNat 64 (fr.fpCtl.toNat / 2 ^ 32)
  spEl0 : x.core.SP_EL0 = fr.spEl0
  tpidrEl0 : x.core.sys.TPIDR_EL0 = fr.tpidrEl0
  /-- DAIF is bits 9:6 of the saved word. -/
  dbit : x.core.PSTATE.D = nbit (fld fr.daif 6 4) 3
  abit : x.core.PSTATE.A = nbit (fld fr.daif 6 4) 2
  ibit : x.core.PSTATE.I = nbit (fld fr.daif 6 4) 1
  fbit : x.core.PSTATE.F = nbit (fld fr.daif 6 4) 0
  /-- Still at EL1 on `SP_EL1`, with the same translation regime. -/
  el : x.core.PSTATE.EL = x0.core.PSTATE.EL
  spsel : x.core.PSTATE.SPSel = x0.core.PSTATE.SPSel
  sctlr : x.core.sys.SCTLR_EL1 = x0.core.sys.SCTLR_EL1
  tcr : x.core.sys.TCR_EL1 = x0.core.sys.TCR_EL1
  ttbr0 : x.core.sys.TTBR0_EL1 = x0.core.sys.TTBR0_EL1
  mair : x.core.sys.MAIR_EL1 = x0.core.sys.MAIR_EL1
  /-- The outgoing state, pushed at `SP - 192`. -/
  saved : FrameAt x.core.mem (swF x0) (saved x0)
  /-- `*prev_sp = SP - 192`. -/
  prev : readLE x.core.mem (BitVec.ofNat 64 (swP x0)) 8 = swF x0
  /-- No byte outside the outgoing frame and `*prev_sp` changes. -/
  frame : Agree x.core.mem x0.core.mem (swW x0)

section
variable (x0 : XState)

/-- The incoming frame's slot `i`, as loaded. -/
theorem sw_slot {fr : SwitchFrame} (hN : FrameAt x0.core.mem (swN x0) fr) (i : Nat) (hi : i < 24) :
    BitVec.ofNat 64 (nrd x0 (8 * i) 8) = fr.slot i := by
  unfold nrd
  rw [hN i hi, BitVec.ofNat_toNat]

theorem sw_halves {fr : SwitchFrame} (hN : FrameAt x0.core.mem (swN x0) fr) :
    nrd x0 168 4 = fr.fpCtl.toNat % 2 ^ 32 ∧ nrd x0 (168 + 4) 4 = fr.fpCtl.toNat / 2 ^ 32 :=
  readLE_halves x0.core.mem (swN x0 + 8 * 21) _ (hN 21 (by decide))

theorem setWidth_128 (v : BitVec 64) : BitVec.setWidth 64 (BitVec.setWidth 128 v) = v :=
  BitVec.setWidth_setWidth_of_le v (by decide)

/-- The register values of the final state. -/
theorem sw43_x (fr : SwitchFrame) (hN : FrameAt x0.core.mem (swN x0) fr) :
    (sw43 x0).core.rX 19 = fr.x19 ∧ (sw43 x0).core.rX 20 = fr.x20 ∧ (sw43 x0).core.rX 21 = fr.x21 ∧
    (sw43 x0).core.rX 22 = fr.x22 ∧ (sw43 x0).core.rX 23 = fr.x23 ∧ (sw43 x0).core.rX 24 = fr.x24 ∧
    (sw43 x0).core.rX 25 = fr.x25 ∧ (sw43 x0).core.rX 26 = fr.x26 ∧ (sw43 x0).core.rX 27 = fr.x27 ∧
    (sw43 x0).core.rX 28 = fr.x28 ∧ (sw43 x0).core.rX 29 = fr.x29 ∧ (sw43 x0).core.rX 30 = fr.x30 :=
  ⟨sw_slot x0 hN 0 (by decide), sw_slot x0 hN 1 (by decide), sw_slot x0 hN 2 (by decide),
   sw_slot x0 hN 3 (by decide), sw_slot x0 hN 4 (by decide), sw_slot x0 hN 5 (by decide),
   sw_slot x0 hN 6 (by decide), sw_slot x0 hN 7 (by decide), sw_slot x0 hN 8 (by decide),
   sw_slot x0 hN 9 (by decide), sw_slot x0 hN 10 (by decide), sw_slot x0 hN 11 (by decide)⟩

theorem sw43_d (fr : SwitchFrame) (hN : FrameAt x0.core.mem (swN x0) fr) :
    (sw43 x0).rD 8 = fr.d8 ∧ (sw43 x0).rD 9 = fr.d9 ∧ (sw43 x0).rD 10 = fr.d10 ∧ (sw43 x0).rD 11 = fr.d11 ∧
    (sw43 x0).rD 12 = fr.d12 ∧ (sw43 x0).rD 13 = fr.d13 ∧ (sw43 x0).rD 14 = fr.d14 ∧
    (sw43 x0).rD 15 = fr.d15 := by
  have e : ∀ i, i < 24 → BitVec.setWidth 64 (BitVec.setWidth 128 (BitVec.ofNat 64 (nrd x0 (8 * i) 8))) = fr.slot i :=
    fun i hi => by rw [setWidth_128, sw_slot x0 hN i hi]
  exact ⟨e 12 (by decide), e 13 (by decide), e 14 (by decide), e 15 (by decide), e 16 (by decide),
    e 17 (by decide), e 18 (by decide), e 19 (by decide)⟩

theorem sw43_sp : (sw43 x0).core.SP_EL1 = BitVec.ofNat 64 (swN x0 + 192) := by
  show BitVec.ofNat 64 (swN x0) + BitVec.ofNat 64 192 = _
  rw [ofNat_add_ofNat]

theorem sw43_fp (fr : SwitchFrame) (hN : FrameAt x0.core.mem (swN x0) fr) :
    (sw43 x0).core.sys.FPCR = BitVec.ofNat 64 (fr.fpCtl.toNat % 2 ^ 32) ∧
    (sw43 x0).core.sys.FPSR = BitVec.ofNat 64 (fr.fpCtl.toNat / 2 ^ 32) := by
  obtain ⟨hlo, hhi⟩ := sw_halves x0 hN
  constructor
  · show BitVec.ofNat 64 (nrd x0 168 4) = _
    rw [hlo]
  · show BitVec.ofNat 64 (nrd x0 (168 + 4) 4) = _
    rw [hhi]

theorem sw43_daif (fr : SwitchFrame) (hN : FrameAt x0.core.mem (swN x0) fr) :
    (sw43 x0).core.PSTATE.D = nbit (fld fr.daif 6 4) 3 ∧ (sw43 x0).core.PSTATE.A = nbit (fld fr.daif 6 4) 2 ∧
    (sw43 x0).core.PSTATE.I = nbit (fld fr.daif 6 4) 1 ∧ (sw43 x0).core.PSTATE.F = nbit (fld fr.daif 6 4) 0 := by
  have hdaif : BitVec.ofNat 64 (nrd x0 160 8) = fr.daif := sw_slot x0 hN 20 (by decide)
  show nbit (fld (BitVec.ofNat 64 (nrd x0 160 8)) 6 4) 3 = _ ∧ nbit (fld (BitVec.ofNat 64 (nrd x0 160 8)) 6 4) 2 = _ ∧
    nbit (fld (BitVec.ofNat 64 (nrd x0 160 8)) 6 4) 1 = _ ∧ nbit (fld (BitVec.ofNat 64 (nrd x0 160 8)) 6 4) 0 = _
  rw [hdaif]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem swM14_saved (h : SwitchPre x0) : FrameAt (swM14 x0) (swF x0) (saved x0) :=
  fun i hi => readLE_frame (pfM14 x0 h) i (by omega)

theorem swM14_prev (h : SwitchPre x0) : readLE (swM14 x0) (BitVec.ofNat 64 (swP x0)) 8 = swF x0 := by
  have hF : swF x0 + 192 ≤ 2 ^ 64 := sw_Flt (x0 := x0) h
  unfold swM14
  rw [readLE_writeLE_same _ _ _ 8 (by decide), toNat_ofNat_lt (A := swF x0) (by omega)]
  show swF x0 % 2 ^ 64 = swF x0
  exact Nat.mod_eq_of_lt (by omega)

theorem sw43_post (h : SwitchPre x0) (fr : SwitchFrame) (hN : FrameAt x0.core.mem (swN x0) fr) :
     SwitchPost x0 fr (sw43 x0) := by
  have hx := sw43_x x0 fr hN
  have hd := sw43_d x0 fr hN
  have hfp := sw43_fp x0 fr hN
  have hdaif := sw43_daif x0 fr hN
  have hs : FrameAt (sw43 x0).core.mem (swF x0) (saved x0) := swM14_saved x0 h
  have hp : readLE (sw43 x0).core.mem (BitVec.ofNat 64 (swP x0)) 8 = swF x0 := swM14_prev x0 h
  have ha : Agree (sw43 x0).core.mem x0.core.mem (swW x0) := agM14 x0 h
  have hr : (sw43 x0).core.rX 0 = x0.core.rX 2 := rfl
  have h7 : (sw43 x0).core.SP_EL0 = fr.spEl0 := sw_slot x0 hN 22 (by decide)
  have h8 : (sw43 x0).core.sys.TPIDR_EL0 = fr.tpidrEl0 := sw_slot x0 hN 23 (by decide)
  have h1 : (sw43 x0).core.PSTATE.EL = x0.core.PSTATE.EL := rfl
  have h2 : (sw43 x0).core.PSTATE.SPSel = x0.core.PSTATE.SPSel := rfl
  have h3 : (sw43 x0).core.sys.SCTLR_EL1 = x0.core.sys.SCTLR_EL1 := rfl
  have h4 : (sw43 x0).core.sys.TCR_EL1 = x0.core.sys.TCR_EL1 := rfl
  have h5 : (sw43 x0).core.sys.TTBR0_EL1 = x0.core.sys.TTBR0_EL1 := rfl
  have h6 : (sw43 x0).core.sys.MAIR_EL1 = x0.core.sys.MAIR_EL1 := rfl
  exact ⟨hx.2.2.2.2.2.2.2.2.2.2.2, sw43_sp x0, hr, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1,
    hx.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2.2.1,
    hx.2.2.2.2.2.2.2.2.2.2.2, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2, hfp.1, hfp.2, h7, h8, hdaif.1, hdaif.2.1,
    hdaif.2.2.1, hdaif.2.2.2, h1, h2, h3, h4, h5, h6, hs, hp, ha⟩
end

/-- **`__pt_switch` on the extracted bytes.** -/
theorem pt_switch (x0 : XState) (fr : SwitchFrame) (h : SwitchPre x0) (hN : FrameAt x0.core.mem (swN x0) fr) :
    ∃ x, xrun ptSwitchLen x0 = .normal x ∧ SwitchPost x0 fr x :=
  ⟨sw43 x0, sw_run x0 h, sw43_post x0 h fr hN⟩

/-! ## Corollaries -/

/-- DAIF survives being saved as `daifBits * 64` and restored from bits 9:6. -/
theorem daif_round_trip (d a i f : Bool) :
    nbit (fld (BitVec.ofNat 64 ((8 * b2n d + 4 * b2n a + 2 * b2n i + b2n f) * 2 ^ 6)) 6 4) 3 = d ∧
    nbit (fld (BitVec.ofNat 64 ((8 * b2n d + 4 * b2n a + 2 * b2n i + b2n f) * 2 ^ 6)) 6 4) 2 = a ∧
    nbit (fld (BitVec.ofNat 64 ((8 * b2n d + 4 * b2n a + 2 * b2n i + b2n f) * 2 ^ 6)) 6 4) 1 = i ∧
    nbit (fld (BitVec.ofNat 64 ((8 * b2n d + 4 * b2n a + 2 * b2n i + b2n f) * 2 ^ 6)) 6 4) 0 = f := by
  cases d <;> cases a <;> cases i <;> cases f <;> decide

/-- Stated for any `P` so that `omega` never sees a large numeral. -/
theorem halves_lt (P a b : Nat) (ha : a < P) (hb : b < P) : a + P * b < P * P := by
  have h : P * (b + 1) ≤ P * P := Nat.mul_le_mul_left P hb
  rw [Nat.mul_succ] at h
  omega

/-- The FP control word: the low 32 bits of FPCR and FPSR come back. -/
theorem fpCtl_halves (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 64 (a + 2 ^ 32 * b)).toNat % 2 ^ 32 = a ∧ (BitVec.ofNat 64 (a + 2 ^ 32 * b)).toNat / 2 ^ 32 = b := by
  have e : (BitVec.ofNat 64 (a + 2 ^ 32 * b)).toNat = a + 2 ^ 32 * b := by
    apply toNat_ofNat_lt
    rw [show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by decide]
    exact halves_lt _ _ _ ha hb
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 32),
    Nat.div_eq_of_lt ha, Nat.zero_add]
  exact ⟨rfl, rfl⟩

/-- **Round trip (AAPCS64).** A thread switches out in `x0`; later some
thread switches in (`y0`) to the stack pointer the first switch stored
in `*prev_sp`, with the frame it pushed left intact. The resumed thread
continues at its return address with its callee-saved registers
`x19`–`x30`, `d8`–`d15`, its SP, `SP_EL0`, `TPIDR_EL0`, DAIF and the low
32 bits of FPCR/FPSR as they were, and `x0 = handoff`. -/
theorem pt_switch_round_trip (x0 y0 : XState) (hx : SwitchPre x0) (hy : SwitchPre y0) (hN : swN y0 = swF x0)
    (hfr : FrameAt y0.core.mem (swF x0) (saved x0)) :
    ∃ y, xrun ptSwitchLen y0 = .normal y ∧
      y.core.PC = x0.core.rX 30 ∧ y.core.SP_EL1 = x0.core.SP_EL1 ∧ y.core.rX 0 = y0.core.rX 2 ∧
      y.core.rX 19 = x0.core.rX 19 ∧ y.core.rX 20 = x0.core.rX 20 ∧ y.core.rX 21 = x0.core.rX 21 ∧
      y.core.rX 22 = x0.core.rX 22 ∧ y.core.rX 23 = x0.core.rX 23 ∧ y.core.rX 24 = x0.core.rX 24 ∧
      y.core.rX 25 = x0.core.rX 25 ∧ y.core.rX 26 = x0.core.rX 26 ∧ y.core.rX 27 = x0.core.rX 27 ∧
      y.core.rX 28 = x0.core.rX 28 ∧ y.core.rX 29 = x0.core.rX 29 ∧ y.core.rX 30 = x0.core.rX 30 ∧
      y.rD 8 = x0.rD 8 ∧ y.rD 9 = x0.rD 9 ∧ y.rD 10 = x0.rD 10 ∧ y.rD 11 = x0.rD 11 ∧
      y.rD 12 = x0.rD 12 ∧ y.rD 13 = x0.rD 13 ∧ y.rD 14 = x0.rD 14 ∧ y.rD 15 = x0.rD 15 ∧
      y.core.SP_EL0 = x0.core.SP_EL0 ∧ y.core.sys.TPIDR_EL0 = x0.core.sys.TPIDR_EL0 ∧
      y.core.PSTATE.D = x0.core.PSTATE.D ∧ y.core.PSTATE.A = x0.core.PSTATE.A ∧
      y.core.PSTATE.I = x0.core.PSTATE.I ∧ y.core.PSTATE.F = x0.core.PSTATE.F ∧
      y.core.sys.FPCR.toNat = x0.core.sys.FPCR.toNat % 2 ^ 32 ∧
      y.core.sys.FPSR.toNat = x0.core.sys.FPSR.toNat % 2 ^ 32 := by
  have hN' : FrameAt y0.core.mem (swN y0) (saved x0) := by rw [hN]; exact hfr
  obtain ⟨y, hrun, p⟩ := pt_switch y0 (saved x0) hy hN'
  have hsp : y.core.SP_EL1 = x0.core.SP_EL1 := by
    rw [p.sp, hN, sw_F (x0 := x0) hx, BitVec.ofNat_toNat]
  have ha : x0.core.sys.FPCR.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hb : x0.core.sys.FPSR.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  obtain ⟨hlo, hhi⟩ := fpCtl_halves _ _ ha hb
  obtain ⟨dd, da, di, df⟩ := daif_round_trip x0.core.PSTATE.D x0.core.PSTATE.A x0.core.PSTATE.I x0.core.PSTATE.F
  have hlt : ∀ n, n % 2 ^ 32 < 2 ^ 64 := fun n =>
    Nat.lt_of_lt_of_le (Nat.mod_lt n (Nat.two_pow_pos 32)) (by decide)
  refine ⟨y, hrun, p.pc, hsp, p.ret, p.x19, p.x20, p.x21, p.x22, p.x23, p.x24, p.x25, p.x26, p.x27, p.x28, p.x29,
    p.x30, p.d8, p.d9, p.d10, p.d11, p.d12, p.d13, p.d14, p.d15, p.spEl0, p.tpidrEl0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [p.dbit]; exact dd
  · rw [p.abit]; exact da
  · rw [p.ibit]; exact di
  · rw [p.fbit]; exact df
  · rw [p.fpcr]
    show (BitVec.ofNat 64 ((BitVec.ofNat 64 (x0.core.sys.FPCR.toNat % 2 ^ 32 +
      2 ^ 32 * (x0.core.sys.FPSR.toNat % 2 ^ 32))).toNat % 2 ^ 32)).toNat = _
    rw [hlo]
    exact toNat_ofNat_lt (hlt _)
  · rw [p.fpsr]
    show (BitVec.ofNat 64 ((BitVec.ofNat 64 (x0.core.sys.FPCR.toNat % 2 ^ 32 +
      2 ^ 32 * (x0.core.sys.FPSR.toNat % 2 ^ 32))).toNat / 2 ^ 32)).toNat = _
    rw [hhi]
    exact toNat_ofNat_lt (hlt _)

/-- `init_stack` saves DAIF as `0x3c0`: D, A, I and F all set. -/
theorem init_daif (arg : BitVec 64) :
    nbit (fld (initFrame arg).daif 6 4) 3 = true ∧ nbit (fld (initFrame arg).daif 6 4) 2 = true ∧
    nbit (fld (initFrame arg).daif 6 4) 1 = true ∧ nbit (fld (initFrame arg).daif 6 4) 0 = true := by
  show nbit (fld (0x3c0 : BitVec 64) 6 4) 3 = true ∧ nbit (fld (0x3c0 : BitVec 64) 6 4) 2 = true ∧
    nbit (fld (0x3c0 : BitVec 64) 6 4) 1 = true ∧ nbit (fld (0x3c0 : BitVec 64) 6 4) 0 = true
  decide

/-- **A new thread.** Switching to the frame `init_stack(top, arg)` wrote
enters `__pt_thread_entry` with `x19 = arg`, `x29 = 0`, all of DAIF
masked, and the stack pointer at the top of that frame. -/
theorem pt_switch_init (y0 : XState) (arg : BitVec 64) (hy : SwitchPre y0)
    (hfr : FrameAt y0.core.mem (swN y0) (initFrame arg)) :
    ∃ y, xrun ptSwitchLen y0 = .normal y ∧
      y.core.PC = ptThreadEntryAddr ∧ y.core.rX 19 = arg ∧ y.core.rX 29 = 0 ∧
      y.core.SP_EL1 = BitVec.ofNat 64 (swN y0 + 192) ∧ y.core.rX 0 = y0.core.rX 2 ∧
      y.core.PSTATE.D = true ∧ y.core.PSTATE.A = true ∧ y.core.PSTATE.I = true ∧ y.core.PSTATE.F = true := by
  obtain ⟨y, hrun, p⟩ := pt_switch y0 (initFrame arg) hy hfr
  obtain ⟨hd, ha, hi, hf⟩ := init_daif arg
  exact ⟨y, hrun, p.pc, p.x19, p.x29, p.sp, p.ret, p.dbit.trans hd, p.abit.trans ha, p.ibit.trans hi,
    p.fbit.trans hf⟩

end PtOs
