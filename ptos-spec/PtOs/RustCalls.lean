/-!
# The compiled Rust calls of the EL1 IRQ path, on the bytes

`el1_irq_round_trip` (`PtOs/El1.lean`) assumes that the Rust functions
`__pt_irq_el1h` calls come back per AAPCS64 (`Returns`). Two of them are
small enough to run on their words, extracted from the same pinned ELF
(`PtOs/Generated/{IrqStackTop,KernelIrqExit}.lean`):

* `irq_stack_top` (`sched/percpu.rs:106-109`, 13 words): `ldr x0, [x0]`
  (`PerCpu::id`), `cmp x0, #3; b.hi` (the bounds check of
  `IRQ_STACKS.0[id]`, `MAX_CPUS = 4`), `nop`, `adr x8, IRQ_STACKS; add x8,
  x8, x0, lsl #14; add x0, x8, #0x4000; ret`, and a panic path
  (`panic_bounds_check`) from word 8. `ist_run`: if the id is below 4,
  the 8 instructions return to `x30` with `x0 = IRQ_STACKS + 16 KiB · (id
  + 1)`, having written only `x0`, `x8` and the flags (`CallOut`);
  `ist_panic`: otherwise the third instruction branches to the panic path.
* `kernel::irq_exit` (`kernel.rs:248-250`, with `sched::irq_exit` and
  `this_cpu` inlined, 6 words): `mrs x8, TPIDR_EL1; ldrb w8, [x8,
  #0xf1]` (`PerCpu::need_resched`), `cbz w8` to a `ret`, else `mov w0, #1;
  b schedule_impl`, a tail call. `kx_quiet`: if the byte is 0, 4 steps
  return to `x30` writing only `x8` (`CallOut`); `kx_tail`: otherwise 5
  steps reach `schedule_impl` with `x0 = 1` (`preempting = true`) and
  `x19`, `x30`, `SP`, memory and every system register as at the call
  (`TailOut`), so `schedule_impl` returns to `irq_exit`'s caller.

Tied to the translation (`PtOs/El1Rust.lean`):

* `irq_stack_top_bin`: given the layout fact that the 8 bytes at the
  `PerCpu` address are `PerCpu::id` (`st.PerCpu_id`), and
  `MAX_CPUS = 4`, `IRQ_STACKS = 0x40120030` (the symbol's address in the
  ELF, checked by `arm64/tests/extract.rs`), the binary returns exactly
  the value the translation returns (and changes no state the
  translation models), and panics exactly when the translation does.
* `kernel_irq_exit_bin`: given that the byte at `TPIDR_EL1 + 0xf1` is
  `PerCpu::need_resched` (0 or 1), the binary returns without effect
  exactly when the translation does (`need_resched` clear), and otherwise
  tail-calls `schedule_impl(true)` exactly when the translation calls
  `schedule_impl true`.

The layout facts (`id` at offset 0, `need_resched` at offset `0xf1` of
`PerCpu`, which is not `repr(C)`) are rustc's choices for this build, read
off the code; they are hypotheses (`ASSUMPTIONS.md`).

`returns_of_call` and `returns_tail` turn these into `Returns`, and
`el1_irq_round_trip_bin` is `el1_irq_round_trip` with the `Returns`
hypotheses of `irq_stack_top` discharged and that of `irq_exit` reduced
to `schedule_impl`'s (when `need_resched` is set); `irq_dispatch`'s
remains assumed.
-/

import PtOs.El1
import PtOs.El1Rust
import PtOs.Generated.IrqStackTop
import PtOs.Generated.KernelIrqExit

namespace PtOs

open Arm64

/-! ## Instruction forms -/

/-- `LDR Xt, [Xt, #off]` (base and destination the same register, no
writeback) loading the 8 bytes at `a`. -/
theorem exec_ldr_self (tr : Translator) (s : State) (t : Nat) (off a : BitVec 64) (ha : s.rXSP t + off = a)
    (hal : a.toNat % 8 = 0) (ht : ∃ d, tr .READ a = .ok a d) :
    exec false tr (.LDST .LOAD 3 false 64 t t (.imm off false false) false) s =
      .ok (s.wX t (BitVec.ofNat 64 (readLE s.mem a 8))).next := by
  show ((memRead tr s (s.rXSP t + off) 8 false).bind fun v =>
    Res.ok (State.next (if (t == t && t != 31) = true then s.wX t (loadExt 8 false 64 v) else s.wX t (loadExt 8 false 64 v)))) = _
  rw [ha, memRead_id tr s a _ hal ht]
  show Res.ok (State.next (if (t == t && t != 31) = true then s.wX t (loadExt 8 false 64 (readLE s.mem a 8))
    else s.wX t (loadExt 8 false 64 (readLE s.mem a 8)))) = _
  rw [loadExt_8']
  cases (t == t && t != 31) <;> rfl

/-- `LDRB Wt, [Xn, #off]` loading the byte at `a` (zero-extended). -/
theorem exec_ldrb (tr : Translator) (s : State) (t n : Nat) (off a : BitVec 64) (ha : s.rXSP n + off = a)
    (ht : ∃ d, tr .READ a = .ok a d) :
    exec false tr (.LDST .LOAD 0 false 32 t n (.imm off false false) false) s =
      .ok (s.wX t (BitVec.ofNat 64 (readLE s.mem a 1))).next := by
  show ((memRead tr s (s.rXSP n + off) 1 false).bind fun v =>
    Res.ok (State.next (if (n == t && n != 31) = true then s.wX t (loadExt 1 false 32 v) else s.wX t (loadExt 1 false 32 v)))) = _
  rw [ha, memRead_id tr s a _ (Nat.mod_one _) ht]
  have e : loadExt 1 false 32 (readLE s.mem a 1) = BitVec.ofNat 64 (readLE s.mem a 1) := by
    show BitVec.ofNat 64 (readLE s.mem a 1 % 2 ^ 8) = _
    rw [Nat.mod_eq_of_lt (readLE_lt s.mem 1 a)]
  show Res.ok (State.next (if (n == t && n != 31) = true then s.wX t (loadExt 1 false 32 (readLE s.mem a 1))
    else s.wX t (loadExt 1 false 32 (readLE s.mem a 1)))) = _
  rw [e]
  cases (n == t && n != 31) <;> rfl

/-- `CMP Xn, #imm` (`SUBS XZR, Xn, #imm`). -/
theorem exec_cmpImm (tr : Translator) (s : State) (n : Nat) (imm : BitVec 64) (hn : n < 31) :
    exec false tr (.ADD_SUB_IMM true true true 31 n imm) s =
      .ok { s.setNZCV (BitVec.adc (s.rX n) (~~~imm) true).2 with PC := s.PC + 4 } := by
  show Res.ok (State.next ((s.setNZCV (BitVec.adc (s.rXSP n) (~~~imm) true).2).wX 31 (BitVec.adc (s.rXSP n) (~~~imm) true).1)) = _
  rw [rXSP_lt s n hn]
  rfl

/-- `B.cond`, not taken. -/
theorem exec_bcond_not (tr : Translator) (s : State) (c : Nat) (off : BitVec 64) (h : condHolds c s = false) :
    exec false tr (.B_COND c off) s = .ok s.next := by
  show Res.ok (if condHolds c s then { s with PC := s.PC + off } else s.next) = _
  rw [h]
  rfl

/-- `B.cond`, taken. -/
theorem exec_bcond_taken (tr : Translator) (s : State) (c : Nat) (off : BitVec 64) (h : condHolds c s = true) :
    exec false tr (.B_COND c off) s = .ok { s with PC := s.PC + off } := by
  show Res.ok (if condHolds c s then { s with PC := s.PC + off } else s.next) = _
  rw [h]
  rfl

theorem exec_nop (tr : Translator) (s : State) : exec false tr .NOP s = .ok s.next := rfl

/-- `ADR Xd, label`. -/
theorem exec_adr (tr : Translator) (s : State) (d : Nat) (imm : BitVec 64) :
    exec false tr (.ADR false d imm) s = .ok (s.wX d (s.PC + imm)).next := rfl

/-- `ADD Xd, Xn, Xm, LSL #amt`. -/
theorem exec_addLsl (tr : Translator) (s : State) (d n m amt : Nat) :
    exec false tr (.ADD_SUB_SHIFT true false false d n m .LSL amt) s =
      .ok (s.wX d (s.rX n + BitVec.ofNat 64 (shiftW 64 (s.rX m).toNat .LSL amt))).next := rfl

/-- `ADD Xd, Xn, #imm` (`d`, `n` not SP). -/
theorem exec_addImm (tr : Translator) (s : State) (d n : Nat) (imm : BitVec 64) (hd : d < 31) (hn : n < 31) :
    exec false tr (.ADD_SUB_IMM true false false d n imm) s = .ok (s.wX d (s.rX n + imm)).next := by
  show Res.ok (State.next (s.wXSP d (BitVec.adc (s.rXSP n) imm false).1)) = _
  rw [rXSP_lt s n hn, wXSP_lt s d _ hd]
  rfl

/-- `MOV Wd, #imm` (`MOVZ`, 32-bit). -/
theorem exec_movzW (tr : Translator) (s : State) (d : Nat) (imm : BitVec 16) :
    exec false tr (.MOVE_WIDE false .Z d imm 0) s = .ok (s.wX d (BitVec.ofNat 64 imm.toNat)).next := by
  show Res.ok (State.next (s.wX d (BitVec.ofNat 64 (imm.toNat * 2 ^ 0)))) = _
  rw [Nat.pow_zero, Nat.mul_one]

/-- `CBZ Wt, off`, taken. -/
theorem exec_cbzW_zero (tr : Translator) (s : State) (t : Nat) (off : BitVec 64)
    (hz : (trunc false (s.rX t)).toNat = 0) : exec false tr (.CBZ false false t off) s = .ok { s with PC := s.PC + off } := by
  show Res.ok (if ((trunc false (s.rX t)).toNat == 0) != false then { s with PC := s.PC + off } else s.next) = _
  rw [hz]
  rfl

/-- `CBZ Wt, off`, not taken. -/
theorem exec_cbzW_ne (tr : Translator) (s : State) (t : Nat) (off : BitVec 64)
    (hz : (trunc false (s.rX t)).toNat ≠ 0) : exec false tr (.CBZ false false t off) s = .ok s.next := by
  show Res.ok (if ((trunc false (s.rX t)).toNat == 0) != false then { s with PC := s.PC + off } else s.next) = _
  have e : ((trunc false (s.rX t)).toNat == 0) = false := by
    cases h : ((trunc false (s.rX t)).toNat == 0)
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true _ _ h) hz
  rw [e]
  rfl

/-- `cmp x, #k; b.hi`: the branch is taken exactly when `x > k`. -/
theorem hi_cmpV (x k : BitVec 64) :
    ((BitVec.adc x (~~~k) true).2.c && !(BitVec.adc x (~~~k) true).2.z) = decide (k.toNat < x.toNat) := by
  rw [BitVec.adc_sub_c, BitVec.adc_sub_z]
  by_cases h : k.toNat < x.toNat
  · have h1 : x ≠ k := by
      intro e
      rw [e] at h
      exact Nat.lt_irrefl _ h
    rw [decide_eq_true (Nat.le_of_lt h), decide_eq_false h1, decide_eq_true h]
    rfl
  · rw [decide_eq_false h]
    by_cases h2 : k.toNat ≤ x.toNat
    · have e : x = k := by
        apply BitVec.eq_of_toNat_eq
        omega
      rw [decide_eq_true h2, decide_eq_true e]
      rfl
    · rw [decide_eq_false h2]
      rfl

/-- The same with `k` a literal. -/
theorem hi_cmp (x : BitVec 64) (k : Nat) (hk : k < 2 ^ 64) :
    ((BitVec.adc x (~~~(BitVec.ofNat 64 k)) true).2.c && !(BitVec.adc x (~~~(BitVec.ofNat 64 k)) true).2.z) =
      decide (k < x.toNat) := by
  have hk' : (BitVec.ofNat 64 k).toNat = k := toNat_ofNat_lt hk
  rw [BitVec.adc_sub_c, BitVec.adc_sub_z]
  by_cases h : k < x.toNat
  · have h1 : x ≠ BitVec.ofNat 64 k := by
      intro e
      rw [e, hk'] at h
      exact Nat.lt_irrefl k h
    have h2 : (BitVec.ofNat 64 k).toNat ≤ x.toNat := by rw [hk']; exact Nat.le_of_lt h
    rw [decide_eq_true h2, decide_eq_false h1, decide_eq_true h]
    rfl
  · rw [decide_eq_false h]
    by_cases h2 : (BitVec.ofNat 64 k).toNat ≤ x.toNat
    · have e : x = BitVec.ofNat 64 k := by
        apply BitVec.eq_of_toNat_eq
        rw [hk'] at h2 ⊢
        omega
      rw [decide_eq_true h2, decide_eq_true e]
      rfl
    · rw [decide_eq_false h2]
      rfl

/-! ## What a call leaves -/

/-- `z` is the state after a call entered in `y` that wrote only `x0`,
`x8` and the condition flags: everything else (the other registers, both
stack pointers, every system register, memory, the TLB, the SIMD&FP
registers, `PSTATE` but for `NZCV`) is as at the call. -/
structure CallOut (y z : XState) : Prop where
  x : ∀ i, i ≠ 0 → i ≠ 8 → z.core.rX i = y.core.rX i
  sp : z.core.SP_EL1 = y.core.SP_EL1
  sp0 : z.core.SP_EL0 = y.core.SP_EL0
  sys : z.core.sys = y.core.sys
  mem : z.core.mem = y.core.mem
  tlb : z.core.tlb = y.core.tlb
  el : z.core.PSTATE.EL = y.core.PSTATE.EL
  spsel : z.core.PSTATE.SPSel = y.core.PSTATE.SPSel
  il : z.core.PSTATE.IL = y.core.PSTATE.IL
  daif : z.core.PSTATE.D = y.core.PSTATE.D ∧ z.core.PSTATE.A = y.core.PSTATE.A ∧ z.core.PSTATE.I = y.core.PSTATE.I ∧
    z.core.PSTATE.F = y.core.PSTATE.F
  V : z.V = y.V

/-! The lemmas about the states below go through these generic ones
(stated for a variable state) rather than through definitional
unfolding of the concrete states: `checker2` would otherwise compare
two states field by field and try to evaluate their `PC`s. -/

/-- What a step that writes only general registers, flags and `PC` keeps. -/
structure Kept (a b : State) : Prop where
  sp : a.SP_EL1 = b.SP_EL1
  sp0 : a.SP_EL0 = b.SP_EL0
  sys : a.sys = b.sys
  mem : a.mem = b.mem
  tlb : a.tlb = b.tlb
  el : a.PSTATE.EL = b.PSTATE.EL
  spsel : a.PSTATE.SPSel = b.PSTATE.SPSel
  il : a.PSTATE.IL = b.PSTATE.IL
  daif : a.PSTATE.D = b.PSTATE.D ∧ a.PSTATE.A = b.PSTATE.A ∧ a.PSTATE.I = b.PSTATE.I ∧ a.PSTATE.F = b.PSTATE.F

theorem kept_refl (s : State) : Kept s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem kept_tr {a b c : State} (h1 : Kept a b) (h2 : Kept b c) : Kept a c :=
  ⟨h1.sp.trans h2.sp, h1.sp0.trans h2.sp0, h1.sys.trans h2.sys, h1.mem.trans h2.mem, h1.tlb.trans h2.tlb,
    h1.el.trans h2.el, h1.spsel.trans h2.spsel, h1.il.trans h2.il,
    ⟨h1.daif.1.trans h2.daif.1, h1.daif.2.1.trans h2.daif.2.1, h1.daif.2.2.1.trans h2.daif.2.2.1,
      h1.daif.2.2.2.trans h2.daif.2.2.2⟩⟩

theorem kept_pc (s : State) (p : BitVec 64) : Kept { s with PC := p } s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem kept_nzcv (s : State) (f : BitVec.Nzcv) : Kept (s.setNZCV f) s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem kept_wX (s : State) (n : Nat) (v : BitVec 64) : Kept (s.wX n v) s := by
  unfold State.wX
  by_cases hn : n < 31
  · rw [dif_pos hn]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
  · rw [dif_neg hn]
    exact kept_refl s

theorem rX_pc (s : State) (p : BitVec 64) (n : Nat) : ({ s with PC := p }).rX n = s.rX n := rfl

theorem rX_nzcv (s : State) (f : BitVec.Nzcv) (n : Nat) : (s.setNZCV f).rX n = s.rX n := rfl

theorem pc_pc (s : State) (p : BitVec 64) : ({ s with PC := p }).PC = p := rfl

theorem callOut_of {y z : XState} (hk : Kept z.core y.core)
    (hx : ∀ i, i ≠ 0 → i ≠ 8 → z.core.rX i = y.core.rX i) (hV : z.V = y.V) : CallOut y z :=
  ⟨hx, hk.sp, hk.sp0, hk.sys, hk.mem, hk.tlb, hk.el, hk.spsel, hk.il, hk.daif, hV⟩

/-- A call that returned (`PC = x30`) leaving `CallOut` comes back as
`Returns` says, in the translation context of the path. -/
theorem returns_of_call {r : State} {W : Nat → Prop} {y z : XState} {F : Nat} {f : TrapFrame}
    (hctx : Ctx r W y.core) (h1 : CodeOk r W irq1Lo ptIrqEl1hCode) (h2 : CodeOk r W trLo ptTrapReturnCode)
    (hrd : ∀ va : BitVec 64, frW F va.toNat → IdAt r W .READ va) (hfr : RestAt y.core.mem F f)
    (hil : y.core.PSTATE.IL = false) (hel : y.core.PSTATE.EL = .EL1) (hsp : y.core.PSTATE.SPSel = true)
    (hpc : z.core.PC = y.core.rX 30) (ho : CallOut y z) : Returns y z F f := by
  have hag : Agree z.core.mem y.core.mem W := by
    rw [ho.mem]
    exact agree_refl _ _
  have hc : Ctx r W z.core :=
    ctx_step hctx (by rw [ho.sys]) (by rw [ho.sys]) (by rw [ho.sys]) (by rw [ho.sys]) ho.el hag (fun _ hv => hv)
  refine ⟨⟨r, W, hc, h1, h2, hrd⟩, hpc, ho.il.trans hil, ho.el.trans hel, ho.spsel.trans hsp,
    ho.x 19 (by decide) (by decide), ho.sp, ?_⟩
  rw [ho.mem]
  exact hfr

/-- A tail call: if the callee entered in `z'` returns (`Returns`), and
`z'` has the `x19`, `x30` and `SP` of the call `z`, the call `z` returns
too. -/
theorem returns_tail {z z' z'' : XState} {F : Nat} {f : TrapFrame} (h19 : z'.core.rX 19 = z.core.rX 19)
    (h30 : z'.core.rX 30 = z.core.rX 30) (hsp : z'.core.SP_EL1 = z.core.SP_EL1) (hr : Returns z' z'' F f) :
    Returns z z'' F f :=
  ⟨hr.ctx, hr.pc.trans h30, hr.il, hr.el, hr.spsel, hr.x19.trans h19, hr.sp.trans hsp, hr.frame⟩

/-! ## `irq_stack_top` -/

/-- The address of `IRQ_STACKS` in the ELF (`arm64/tests/extract.rs`
checks the symbol). -/
def irqStacksAddr : Nat := 0x40120030

theorem irqStackTop_addr : irqStackTopAddr.toNat = irqStackTop := by decide

/-- `irq_stack_top` called (`bl`) in `y`: at its first word with its words
in memory, at EL1h, and `x0` (the `PerCpu` reference) 8-aligned and read
through the identity map. -/
structure IstPre (r : State) (W : Nat → Prop) (y : XState) : Prop where
  at0 : AtPre r W y irqStackTop irqStackTopCode 0
  rd : IdAt r W .READ (y.core.rX 0)
  al : (y.core.rX 0).toNat % 8 = 0

/-- What `ldr x0, [x0]` loads: `PerCpu::id`. -/
def istId (y : XState) : Nat := readLE y.core.mem (y.core.rX 0) 8

/-- The flags `cmp x0, #k` sets (`k = 3`). The states below take the
flags as a parameter `f`, instantiated with `istFlags k y` only where
the `cmp` is executed: a definitional unfolding that reaches the
flags would otherwise try to evaluate the 64-bit `adc` of the id, which
`checker2`'s depth limit does not allow. -/
def istFlags (k : BitVec 64) (y : XState) : BitVec.Nzcv := (BitVec.adc (BitVec.ofNat 64 (istId y)) (~~~k) true).2

def is1 (y : XState) : XState := ⟨{ y.core.wX 0 (BitVec.ofNat 64 (istId y)) with PC := y.core.PC + 4 }, y.V⟩
def is2 (f : BitVec.Nzcv) (y : XState) : XState := ⟨{ (is1 y).core.setNZCV f with PC := (is1 y).core.PC + 4 }, y.V⟩
def is3 (f : BitVec.Nzcv) (y : XState) : XState := ⟨{ (is2 f y).core with PC := (is2 f y).core.PC + 4 }, y.V⟩
def is4 (f : BitVec.Nzcv) (y : XState) : XState := ⟨{ (is3 f y).core with PC := (is3 f y).core.PC + 4 }, y.V⟩
def is5 (f : BitVec.Nzcv) (y : XState) : XState :=
  ⟨{ (is4 f y).core.wX 8 ((is4 f y).core.PC + BitVec.ofNat 64 607440) with PC := (is4 f y).core.PC + 4 }, y.V⟩
def is6 (f : BitVec.Nzcv) (y : XState) : XState :=
  ⟨{ (is5 f y).core.wX 8 ((is5 f y).core.rX 8 + BitVec.ofNat 64 (shiftW 64 ((is5 f y).core.rX 0).toNat .LSL 14))
      with PC := (is5 f y).core.PC + 4 }, y.V⟩
def is7 (f : BitVec.Nzcv) (y : XState) : XState :=
  ⟨{ (is6 f y).core.wX 0 ((is6 f y).core.rX 8 + BitVec.ofNat 64 16384) with PC := (is6 f y).core.PC + 4 }, y.V⟩
def is8 (f : BitVec.Nzcv) (y : XState) : XState := ⟨{ (is7 f y).core with PC := (is7 f y).core.rX 30 }, y.V⟩
/-- `b.hi` taken: the panic path (`panic_bounds_check`). -/
def isP (f : BitVec.Nzcv) (y : XState) : XState := ⟨{ (is2 f y).core with PC := (is2 f y).core.PC + BitVec.ofNat 64 24 }, y.V⟩

section
variable {r : State} {W : Nat → Prop} {y : XState} {f : BitVec.Nzcv} {k : BitVec 64}

theorem is1_core : (is1 y).core = { y.core.wX 0 (BitVec.ofNat 64 (istId y)) with PC := y.core.PC + 4 } := rfl
theorem is2_core : (is2 f y).core = { (is1 y).core.setNZCV f with PC := (is1 y).core.PC + 4 } := rfl
theorem is3_core : (is3 f y).core = { (is2 f y).core with PC := (is2 f y).core.PC + 4 } := rfl
theorem is4_core : (is4 f y).core = { (is3 f y).core with PC := (is3 f y).core.PC + 4 } := rfl
theorem is5_core : (is5 f y).core =
    { (is4 f y).core.wX 8 ((is4 f y).core.PC + BitVec.ofNat 64 607440) with PC := (is4 f y).core.PC + 4 } := rfl
theorem is6_core : (is6 f y).core =
    { (is5 f y).core.wX 8 ((is5 f y).core.rX 8 + BitVec.ofNat 64 (shiftW 64 ((is5 f y).core.rX 0).toNat .LSL 14))
      with PC := (is5 f y).core.PC + 4 } := rfl
theorem is7_core : (is7 f y).core =
    { (is6 f y).core.wX 0 ((is6 f y).core.rX 8 + BitVec.ofNat 64 16384) with PC := (is6 f y).core.PC + 4 } := rfl
theorem is8_core : (is8 f y).core = { (is7 f y).core with PC := (is7 f y).core.rX 30 } := rfl

theorem isC0 (h : IstPre r W y) : Ctx r W y.core := h.at0.ctx
theorem isC1 (h : IstPre r W y) : Ctx r W (is1 y).core := ctx_step h.at0.ctx rfl rfl rfl rfl rfl (agree_refl _ W) (fun _ hv => hv)
theorem isC2 (h : IstPre r W y) : Ctx r W (is2 f y).core := ctx_step h.at0.ctx rfl rfl rfl rfl rfl (agree_refl _ W) (fun _ hv => hv)
theorem isC3 (h : IstPre r W y) : Ctx r W (is3 f y).core := ctx_step h.at0.ctx rfl rfl rfl rfl rfl (agree_refl _ W) (fun _ hv => hv)
theorem isC4 (h : IstPre r W y) : Ctx r W (is4 f y).core := ctx_step h.at0.ctx rfl rfl rfl rfl rfl (agree_refl _ W) (fun _ hv => hv)
theorem isC5 (h : IstPre r W y) : Ctx r W (is5 f y).core := ctx_step h.at0.ctx rfl rfl rfl rfl rfl (agree_refl _ W) (fun _ hv => hv)
theorem isC6 (h : IstPre r W y) : Ctx r W (is6 f y).core := ctx_step h.at0.ctx rfl rfl rfl rfl rfl (agree_refl _ W) (fun _ hv => hv)
theorem isC7 (h : IstPre r W y) : Ctx r W (is7 f y).core := ctx_step h.at0.ctx rfl rfl rfl rfl rfl (agree_refl _ W) (fun _ hv => hv)

theorem isP0 (h : IstPre r W y) : y.core.PC = BitVec.ofNat 64 (irqStackTop + 4 * 0) := h.at0.pc
theorem isP1 (h : IstPre r W y) : (is1 y).core.PC = BitVec.ofNat 64 (irqStackTop + 4 * 1) :=
  pc_add4 y.core.PC irqStackTop 0 1 rfl (isP0 h)
theorem isP2 (h : IstPre r W y) : (is2 f y).core.PC = BitVec.ofNat 64 (irqStackTop + 4 * 2) :=
  pc_add4 (is1 y).core.PC irqStackTop 1 2 rfl (isP1 h)
theorem isP3 (h : IstPre r W y) : (is3 f y).core.PC = BitVec.ofNat 64 (irqStackTop + 4 * 3) :=
  pc_add4 (is2 f y).core.PC irqStackTop 2 3 rfl (isP2 h)
theorem isP4 (h : IstPre r W y) : (is4 f y).core.PC = BitVec.ofNat 64 (irqStackTop + 4 * 4) :=
  pc_add4 (is3 f y).core.PC irqStackTop 3 4 rfl (isP3 h)
theorem isP5 (h : IstPre r W y) : (is5 f y).core.PC = BitVec.ofNat 64 (irqStackTop + 4 * 5) :=
  pc_add4 (is4 f y).core.PC irqStackTop 4 5 rfl (isP4 h)
theorem isP6 (h : IstPre r W y) : (is6 f y).core.PC = BitVec.ofNat 64 (irqStackTop + 4 * 6) :=
  pc_add4 (is5 f y).core.PC irqStackTop 5 6 rfl (isP5 h)
theorem isP7 (h : IstPre r W y) : (is7 f y).core.PC = BitVec.ofNat 64 (irqStackTop + 4 * 7) :=
  pc_add4 (is6 f y).core.PC irqStackTop 6 7 rfl (isP6 h)
theorem isPP (h : IstPre r W y) : (isP f y).core.PC = BitVec.ofNat 64 (irqStackTop + 4 * 8) :=
  pc_jump (is2 f y).core.PC (BitVec.ofNat 64 24) irqStackTop 2 irqStackTop 8 (isP2 h) (by decide)

/-- `b.hi` after `cmp x0, #k` with `x0` the id: taken iff the id is above `k`. -/
theorem is_hi (k : BitVec 64) (y : XState) (hf : f = istFlags k y) :
    condHolds 8 (is2 f y).core = decide (k.toNat < istId y) := by
  have hlt : istId y < 2 ^ 64 := readLE_lt _ 8 _
  have e : condHolds 8 (is2 f y).core = (f.c && !f.z) := rfl
  rw [e, hf]
  exact (hi_cmpV (BitVec.ofNat 64 (istId y)) k).trans
    (congrArg (fun n => decide (k.toNat < n)) (toNat_ofNat_lt hlt))

theorem isS0 (h : IstPre r W y) : xstep y = .normal (is1 y) :=
  xstep_exec y 0xf9400000 (.LDST .LOAD 3 false 64 0 0 (.imm (BitVec.ofNat 64 0) false false) false) (is1 y).core
    (code_fetch h.at0.code (isC0 h) 0 (by decide) 0xf9400000 rfl (isP0 h))
    h.at0.il rfl rfl
    ((exec_ldr_self (translate y.core) y.core 0 (BitVec.ofNat 64 0) (y.core.rX 0)
      ((congrArg (· + BitVec.ofNat 64 0) (rXSP_lt y.core 0 (by decide))).trans (BitVec.add_zero _)) h.al
      (ctx_tr (isC0 h) h.rd)).trans (congrArg Res.ok (next_wX _ _ _)))

theorem isS1 (h : IstPre r W y) (hk : k = BitVec.ofNat 64 3) : xstep (is1 y) = .normal (is2 (istFlags k y) y) :=
  xstep_exec (is1 y) 0xf1000c1f (.ADD_SUB_IMM true true true 31 0 k) (is2 (istFlags k y) y).core
    (code_fetch h.at0.code (isC1 h) 1 (by decide) 0xf1000c1f rfl (isP1 h))
    h.at0.il rfl (by rw [hk]; rfl)
    (exec_cmpImm (translate (is1 y).core) (is1 y).core 0 k (by decide))

theorem isS2 (h : IstPre r W y) (hf : f = istFlags k y) (hk : k.toNat = 3) (hid : istId y < 4) : xstep (is2 f y) = .normal (is3 f y) :=
  xstep_exec (is2 f y) 0x540000c8 (.B_COND 8 (BitVec.ofNat 64 24)) (is3 f y).core
    (code_fetch h.at0.code (isC2 h) 2 (by decide) 0x540000c8 rfl (isP2 h))
    h.at0.il rfl rfl
    (exec_bcond_not (translate (is2 f y).core) (is2 f y).core 8 (BitVec.ofNat 64 24)
      ((is_hi k y hf).trans (decide_eq_false (by omega))))

theorem isS2P (h : IstPre r W y) (hf : f = istFlags k y) (hk : k.toNat = 3) (hid : 4 ≤ istId y) : xstep (is2 f y) = .normal (isP f y) :=
  xstep_exec (is2 f y) 0x540000c8 (.B_COND 8 (BitVec.ofNat 64 24)) (isP f y).core
    (code_fetch h.at0.code (isC2 h) 2 (by decide) 0x540000c8 rfl (isP2 h))
    h.at0.il rfl rfl
    (exec_bcond_taken (translate (is2 f y).core) (is2 f y).core 8 (BitVec.ofNat 64 24)
      ((is_hi k y hf).trans (decide_eq_true (by omega))))

theorem isS3 (h : IstPre r W y) : xstep (is3 f y) = .normal (is4 f y) :=
  xstep_exec (is3 f y) 0xd503201f .NOP (is4 f y).core
    (code_fetch h.at0.code (isC3 h) 3 (by decide) 0xd503201f rfl (isP3 h))
    h.at0.il rfl rfl
    (exec_nop (translate (is3 f y).core) (is3 f y).core)

theorem isS4 (h : IstPre r W y) : xstep (is4 f y) = .normal (is5 f y) :=
  xstep_exec (is4 f y) 0x104a2688 (.ADR false 8 (BitVec.ofNat 64 607440)) (is5 f y).core
    (code_fetch h.at0.code (isC4 h) 4 (by decide) 0x104a2688 rfl (isP4 h))
    h.at0.il rfl rfl
    ((exec_adr (translate (is4 f y).core) (is4 f y).core 8 (BitVec.ofNat 64 607440)).trans (congrArg Res.ok (next_wX _ _ _)))

theorem isS5 (h : IstPre r W y) : xstep (is5 f y) = .normal (is6 f y) :=
  xstep_exec (is5 f y) 0x8b003908 (.ADD_SUB_SHIFT true false false 8 8 0 .LSL 14) (is6 f y).core
    (code_fetch h.at0.code (isC5 h) 5 (by decide) 0x8b003908 rfl (isP5 h))
    h.at0.il rfl rfl
    ((exec_addLsl (translate (is5 f y).core) (is5 f y).core 8 8 0 14).trans (congrArg Res.ok (next_wX _ _ _)))

theorem isS6 (h : IstPre r W y) : xstep (is6 f y) = .normal (is7 f y) :=
  xstep_exec (is6 f y) 0x91401100 (.ADD_SUB_IMM true false false 0 8 (BitVec.ofNat 64 16384)) (is7 f y).core
    (code_fetch h.at0.code (isC6 h) 6 (by decide) 0x91401100 rfl (isP6 h))
    h.at0.il rfl rfl
    ((exec_addImm (translate (is6 f y).core) (is6 f y).core 0 8 (BitVec.ofNat 64 16384) (by decide) (by decide)).trans
      (congrArg Res.ok (next_wX _ _ _)))

theorem isS7 (h : IstPre r W y) : xstep (is7 f y) = .normal (is8 f y) :=
  xstep_exec (is7 f y) 0xd65f03c0 (.BRANCH_REG .RET 30) (is8 f y).core
    (code_fetch h.at0.code (isC7 h) 7 (by decide) 0xd65f03c0 rfl (isP7 h))
    h.at0.il rfl rfl
    (exec_ret (translate (is7 f y).core) (is7 f y).core)

/-- The 8 instructions of `irq_stack_top`'s return path. -/
theorem ist_steps (h : IstPre r W y) (hk : k = BitVec.ofNat 64 3) (hid : istId y < 4) : xrun 8 y = .normal (is8 (istFlags k y) y) :=
  (xrun_succ_of_step 7 (isS0 h)).trans ((xrun_succ_of_step 6 (isS1 h hk)).trans ((xrun_succ_of_step 5
    (isS2 h rfl (by rw [hk]; rfl) hid)).trans
    ((xrun_succ_of_step 4 (isS3 h)).trans ((xrun_succ_of_step 3 (isS4 h)).trans ((xrun_succ_of_step 2 (isS5 h)).trans
    ((xrun_succ_of_step 1 (isS6 h)).trans ((xrun_succ_of_step 0 (isS7 h)).trans (xrun_zero _))))))))

theorem is5_x8 (h : IstPre r W y) : (is5 f y).core.rX 8 = BitVec.ofNat 64 irqStacksAddr := by
  rw [is5_core, rX_pc, rX_wX_same _ _ _ (by decide), isP4 h, ofNat_add_ofNat]
  rfl

theorem is5_x0 (y : XState) : (is5 f y).core.rX 0 = BitVec.ofNat 64 (istId y) := by
  rw [is5_core, rX_pc, rX_wX_ne _ _ _ _ (by decide), is4_core, rX_pc, is3_core, rX_pc, is2_core, rX_pc, rX_nzcv,
    is1_core, rX_pc, rX_wX_same _ _ _ (by decide)]

theorem shiftW_lsl14 (n : Nat) (hn : n < 4) : shiftW 64 n .LSL 14 = 16384 * n := by
  show (BitVec.ofNat 64 n <<< (14 : Nat)).toNat = _
  rw [BitVec.toNat_shiftLeft, toNat_ofNat_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

theorem is6_x8 (h : IstPre r W y) (hid : istId y < 4) :
    (is6 f y).core.rX 8 = BitVec.ofNat 64 (irqStacksAddr + 16384 * istId y) := by
  rw [is6_core, rX_pc, rX_wX_same _ _ _ (by decide), is5_x8 h, is5_x0 y, toNat_ofNat_lt (show istId y < 2 ^ 64 by omega),
    shiftW_lsl14 _ hid, ofNat_add_ofNat]

/-- The value returned: the top of the id-th 16 KiB IRQ stack. -/
theorem is8_x0 (h : IstPre r W y) (hid : istId y < 4) :
    (is8 f y).core.rX 0 = BitVec.ofNat 64 (irqStacksAddr + 16384 * (istId y + 1)) := by
  rw [is8_core, rX_pc, is7_core, rX_pc, rX_wX_same _ _ _ (by decide), is6_x8 h hid, ofNat_add_ofNat]
  have e : irqStacksAddr + 16384 * istId y + 16384 = irqStacksAddr + 16384 * (istId y + 1) := by omega
  rw [e]

/-- `irq_stack_top` writes only `x0`, `x8` and the flags. -/
theorem is8_kept (y : XState) : Kept (is8 f y).core y.core := by
  rw [is8_core]
  refine kept_tr (kept_pc _ _) ?_
  rw [is7_core]
  refine kept_tr (kept_pc _ _) (kept_tr (kept_wX _ _ _) ?_)
  rw [is6_core]
  refine kept_tr (kept_pc _ _) (kept_tr (kept_wX _ _ _) ?_)
  rw [is5_core]
  refine kept_tr (kept_pc _ _) (kept_tr (kept_wX _ _ _) ?_)
  rw [is4_core]
  refine kept_tr (kept_pc _ _) ?_
  rw [is3_core]
  refine kept_tr (kept_pc _ _) ?_
  rw [is2_core]
  refine kept_tr (kept_pc _ _) (kept_tr (kept_nzcv _ _) ?_)
  rw [is1_core]
  exact kept_tr (kept_pc _ _) (kept_wX _ _ _)

theorem is8_x (y : XState) (i : Nat) (h0 : i ≠ 0) (h8 : i ≠ 8) : (is8 f y).core.rX i = y.core.rX i := by
  rw [is8_core, rX_pc, is7_core, rX_pc, rX_wX_ne _ _ _ _ h0, is6_core, rX_pc, rX_wX_ne _ _ _ _ h8, is5_core, rX_pc,
    rX_wX_ne _ _ _ _ h8, is4_core, rX_pc, is3_core, rX_pc, is2_core, rX_pc, rX_nzcv, is1_core, rX_pc,
    rX_wX_ne _ _ _ _ h0]

theorem is8_pc (y : XState) : (is8 f y).core.PC = (is8 f y).core.rX 30 := by
  rw [is8_core, pc_pc]
  exact (rX_pc _ _ 30).symm

/-- `irq_stack_top` writes only `x0`, `x8` and the flags. -/
theorem is8_out (y : XState) : CallOut y (is8 f y) := callOut_of (is8_kept y) (is8_x y) rfl

/-- **`irq_stack_top` on its bytes, the id in range**: 8 steps return to
`x30` with `x0 = IRQ_STACKS + 16 KiB · (id + 1)`, writing only `x0`,
`x8` and the flags. -/
theorem ist_run (h : IstPre r W y) (hk : k = BitVec.ofNat 64 3) (hid : istId y < 4) :
    xrun 8 y = .normal (is8 (istFlags k y) y) ∧ (is8 (istFlags k y) y).core.PC = y.core.rX 30 ∧
      (is8 (istFlags k y) y).core.rX 0 = BitVec.ofNat 64 (irqStacksAddr + 16384 * (istId y + 1)) ∧ CallOut y (is8 (istFlags k y) y) := by
  refine ⟨ist_steps h hk hid, ?_, is8_x0 (f := istFlags k y) h hid, is8_out (f := istFlags k y) y⟩
  exact (is8_pc (f := istFlags k y) y).trans (is8_x y 30 (by decide) (by decide))

/-- **`irq_stack_top` on its bytes, the id out of range**: the bounds
check branches to the panic path (`panic_bounds_check`, word 8). -/
theorem ist_panic (h : IstPre r W y) (hk : k = BitVec.ofNat 64 3) (hid : 4 ≤ istId y) :
    xrun 3 y = .normal (isP (istFlags k y) y) ∧ (isP (istFlags k y) y).core.PC = BitVec.ofNat 64 (irqStackTop + 4 * 8) :=
  ⟨(xrun_succ_of_step 2 (isS0 h)).trans ((xrun_succ_of_step 1 (isS1 h hk)).trans
    ((xrun_succ_of_step 0 (isS2P h rfl (by rw [hk]; rfl) hid)).trans (xrun_zero _))), isPP (f := istFlags k y) h⟩

end

/-! ## `kernel::irq_exit` -/

/-- The address of `schedule_impl` in the ELF (`arm64/tests/extract.rs`
checks the symbol). -/
def scheduleImplAddr : Nat := 0x40089220

theorem kernelIrqExit_addr : kernelIrqExitAddr.toNat = irqExit := by decide

/-- `kernel::irq_exit` called in `y`: at its first word with its words in
memory, at EL1h, the byte at `TPIDR_EL1 + 0xf1` (`PerCpu::need_resched`)
read through the identity map. -/
structure KxPre (r : State) (W : Nat → Prop) (y : XState) : Prop where
  at0 : AtPre r W y irqExit kernelIrqExitCode 0
  rd : IdAt r W .READ (y.core.sys.TPIDR_EL1 + BitVec.ofNat 64 0xf1)

/-- What `ldrb w8, [x8, #0xf1]` loads: `PerCpu::need_resched`. -/
def kxByte (y : XState) : Nat := readLE y.core.mem (y.core.sys.TPIDR_EL1 + BitVec.ofNat 64 0xf1) 1

def kx1 (y : XState) : XState := ⟨{ y.core.wX 8 y.core.sys.TPIDR_EL1 with PC := y.core.PC + 4 }, y.V⟩
def kx2 (y : XState) : XState := ⟨{ (kx1 y).core.wX 8 (BitVec.ofNat 64 (kxByte y)) with PC := (kx1 y).core.PC + 4 }, y.V⟩
/-- `cbz` taken: to the `ret`. -/
def kq3 (y : XState) : XState := ⟨{ (kx2 y).core with PC := (kx2 y).core.PC + BitVec.ofNat 64 12 }, y.V⟩
def kq4 (y : XState) : XState := ⟨{ (kq3 y).core with PC := (kq3 y).core.rX 30 }, y.V⟩
/-- `cbz` not taken: `mov w0, #1; b schedule_impl`. -/
def kr3 (y : XState) : XState := ⟨{ (kx2 y).core with PC := (kx2 y).core.PC + 4 }, y.V⟩
def kr4 (y : XState) : XState :=
  ⟨{ (kr3 y).core.wX 0 (BitVec.ofNat 64 (BitVec.ofNat 16 1).toNat) with PC := (kr3 y).core.PC + 4 }, y.V⟩
def kr5 (y : XState) : XState :=
  ⟨{ (kr4 y).core with PC := (kr4 y).core.PC + BitVec.ofNat 64 18446744073709523344 }, y.V⟩

section
variable {r : State} {W : Nat → Prop} {y : XState}

theorem kx1_core : (kx1 y).core = { y.core.wX 8 y.core.sys.TPIDR_EL1 with PC := y.core.PC + 4 } := rfl
theorem kx2_core : (kx2 y).core = { (kx1 y).core.wX 8 (BitVec.ofNat 64 (kxByte y)) with PC := (kx1 y).core.PC + 4 } := rfl
theorem kq3_core : (kq3 y).core = { (kx2 y).core with PC := (kx2 y).core.PC + BitVec.ofNat 64 12 } := rfl
theorem kq4_core : (kq4 y).core = { (kq3 y).core with PC := (kq3 y).core.rX 30 } := rfl
theorem kr3_core : (kr3 y).core = { (kx2 y).core with PC := (kx2 y).core.PC + 4 } := rfl
theorem kr4_core : (kr4 y).core =
    { (kr3 y).core.wX 0 (BitVec.ofNat 64 (BitVec.ofNat 16 1).toNat) with PC := (kr3 y).core.PC + 4 } := rfl
theorem kr5_core : (kr5 y).core =
    { (kr4 y).core with PC := (kr4 y).core.PC + BitVec.ofNat 64 18446744073709523344 } := rfl

theorem kxC0 (h : KxPre r W y) : Ctx r W y.core := h.at0.ctx
theorem kxC1 (h : KxPre r W y) : Ctx r W (kx1 y).core := ctx_step h.at0.ctx rfl rfl rfl rfl rfl (agree_refl _ W) (fun _ hv => hv)
theorem kxC2 (h : KxPre r W y) : Ctx r W (kx2 y).core := ctx_step h.at0.ctx rfl rfl rfl rfl rfl (agree_refl _ W) (fun _ hv => hv)
theorem kqC3 (h : KxPre r W y) : Ctx r W (kq3 y).core := ctx_step h.at0.ctx rfl rfl rfl rfl rfl (agree_refl _ W) (fun _ hv => hv)
theorem krC3 (h : KxPre r W y) : Ctx r W (kr3 y).core := ctx_step h.at0.ctx rfl rfl rfl rfl rfl (agree_refl _ W) (fun _ hv => hv)
theorem krC4 (h : KxPre r W y) : Ctx r W (kr4 y).core := ctx_step h.at0.ctx rfl rfl rfl rfl rfl (agree_refl _ W) (fun _ hv => hv)

theorem kxP0 (h : KxPre r W y) : y.core.PC = BitVec.ofNat 64 (irqExit + 4 * 0) := h.at0.pc
theorem kxP1 (h : KxPre r W y) : (kx1 y).core.PC = BitVec.ofNat 64 (irqExit + 4 * 1) :=
  pc_add4 y.core.PC irqExit 0 1 rfl (kxP0 h)
theorem kxP2 (h : KxPre r W y) : (kx2 y).core.PC = BitVec.ofNat 64 (irqExit + 4 * 2) :=
  pc_add4 (kx1 y).core.PC irqExit 1 2 rfl (kxP1 h)
theorem kqP3 (h : KxPre r W y) : (kq3 y).core.PC = BitVec.ofNat 64 (irqExit + 4 * 5) :=
  pc_jump (kx2 y).core.PC (BitVec.ofNat 64 12) irqExit 2 irqExit 5 (kxP2 h) (by decide)
theorem krP3 (h : KxPre r W y) : (kr3 y).core.PC = BitVec.ofNat 64 (irqExit + 4 * 3) :=
  pc_add4 (kx2 y).core.PC irqExit 2 3 rfl (kxP2 h)
theorem krP4 (h : KxPre r W y) : (kr4 y).core.PC = BitVec.ofNat 64 (irqExit + 4 * 4) :=
  pc_add4 (kr3 y).core.PC irqExit 3 4 rfl (krP3 h)
theorem krP5 (h : KxPre r W y) : (kr5 y).core.PC = BitVec.ofNat 64 (scheduleImplAddr + 4 * 0) :=
  pc_jump (kr4 y).core.PC (BitVec.ofNat 64 18446744073709523344) irqExit 4 scheduleImplAddr 0 (krP4 h) (by decide)

theorem kxS0 (h : KxPre r W y) : xstep y = .normal (kx1 y) :=
  xstep_exec y 0xd538d088 (.MRS 8 0xc684) (kx1 y).core
    (code_fetch h.at0.code (kxC0 h) 0 (by decide) 0xd538d088 rfl (kxP0 h))
    h.at0.il rfl rfl
    ((exec_mrs (translate y.core) y.core 8 0xc684 (y.core.sys.TPIDR_EL1) h.at0.el rfl).trans (congrArg Res.ok (next_wX _ _ _)))

theorem kxS1 (h : KxPre r W y) : xstep (kx1 y) = .normal (kx2 y) :=
  xstep_exec (kx1 y) 0x3943c508 (.LDST .LOAD 0 false 32 8 8 (.imm (BitVec.ofNat 64 0xf1) false false) false) (kx2 y).core
    (code_fetch h.at0.code (kxC1 h) 1 (by decide) 0x3943c508 rfl (kxP1 h))
    h.at0.il rfl rfl
    ((exec_ldrb (translate (kx1 y).core) (kx1 y).core 8 8 (BitVec.ofNat 64 0xf1) (y.core.sys.TPIDR_EL1 + BitVec.ofNat 64 0xf1)
      ((congrArg (· + BitVec.ofNat 64 0xf1) ((rXSP_lt _ 8 (by decide)).trans (rX_wX_same y.core 8 _ (by decide)))))
      (ctx_tr (kxC1 h) h.rd)).trans (congrArg Res.ok (next_wX _ _ _)))

theorem kx_w8 (y : XState) : (trunc false ((kx2 y).core.rX 8)).toNat = kxByte y := by
  have hb : kxByte y < 256 := readLE_lt _ 1 _
  rw [kx2_core, rX_pc, rX_wX_same _ _ _ (by decide)]
  show (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (kxByte y)))).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, toNat_ofNat_lt (by omega),
    Nat.mod_eq_of_lt (show kxByte y < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show kxByte y < 2 ^ 64 by omega)]

theorem kqS2 (h : KxPre r W y) (hz : kxByte y = 0) : xstep (kx2 y) = .normal (kq3 y) :=
  xstep_exec (kx2 y) 0x34000068 (.CBZ false false 8 (BitVec.ofNat 64 12)) (kq3 y).core
    (code_fetch h.at0.code (kxC2 h) 2 (by decide) 0x34000068 rfl (kxP2 h))
    h.at0.il rfl rfl
    (exec_cbzW_zero (translate (kx2 y).core) (kx2 y).core 8 (BitVec.ofNat 64 12) ((kx_w8 y).trans hz))

theorem kqS3 (h : KxPre r W y) : xstep (kq3 y) = .normal (kq4 y) :=
  xstep_exec (kq3 y) 0xd65f03c0 (.BRANCH_REG .RET 30) (kq4 y).core
    (code_fetch h.at0.code (kqC3 h) 5 (by decide) 0xd65f03c0 rfl (kqP3 h))
    h.at0.il rfl rfl
    (exec_ret (translate (kq3 y).core) (kq3 y).core)

theorem krS2 (h : KxPre r W y) (hz : kxByte y ≠ 0) : xstep (kx2 y) = .normal (kr3 y) :=
  xstep_exec (kx2 y) 0x34000068 (.CBZ false false 8 (BitVec.ofNat 64 12)) (kr3 y).core
    (code_fetch h.at0.code (kxC2 h) 2 (by decide) 0x34000068 rfl (kxP2 h))
    h.at0.il rfl rfl
    (exec_cbzW_ne (translate (kx2 y).core) (kx2 y).core 8 (BitVec.ofNat 64 12) (fun e => hz ((kx_w8 y).symm.trans e)))

theorem krS3 (h : KxPre r W y) : xstep (kr3 y) = .normal (kr4 y) :=
  xstep_exec (kr3 y) 0x52800020 (.MOVE_WIDE false .Z 0 (BitVec.ofNat 16 1) 0) (kr4 y).core
    (code_fetch h.at0.code (krC3 h) 3 (by decide) 0x52800020 rfl (krP3 h))
    h.at0.il rfl rfl
    ((exec_movzW (translate (kr3 y).core) (kr3 y).core 0 (BitVec.ofNat 16 1)).trans (congrArg Res.ok (next_wX _ _ _)))

theorem krS4 (h : KxPre r W y) : xstep (kr4 y) = .normal (kr5 y) :=
  xstep_exec (kr4 y) 0x17ffe464 (.B false (BitVec.ofNat 64 18446744073709523344)) (kr5 y).core
    (code_fetch h.at0.code (krC4 h) 4 (by decide) 0x17ffe464 rfl (krP4 h))
    h.at0.il rfl rfl
    (exec_b (translate (kr4 y).core) (kr4 y).core (BitVec.ofNat 64 18446744073709523344))

theorem kx2_kept (y : XState) : Kept (kx2 y).core y.core := by
  rw [kx2_core]
  refine kept_tr (kept_pc _ _) (kept_tr (kept_wX _ _ _) ?_)
  rw [kx1_core]
  exact kept_tr (kept_pc _ _) (kept_wX _ _ _)

theorem kx2_x (y : XState) (i : Nat) (h8 : i ≠ 8) : (kx2 y).core.rX i = y.core.rX i := by
  rw [kx2_core, rX_pc, rX_wX_ne _ _ _ _ h8, kx1_core, rX_pc, rX_wX_ne _ _ _ _ h8]

theorem kq4_out (y : XState) : CallOut y (kq4 y) := by
  refine callOut_of ?_ (fun i _ h8 => ?_) rfl
  · rw [kq4_core]
    refine kept_tr (kept_pc _ _) ?_
    rw [kq3_core]
    exact kept_tr (kept_pc _ _) (kx2_kept y)
  · rw [kq4_core, rX_pc, kq3_core, rX_pc]
    exact kx2_x y i h8

theorem kq4_pc (y : XState) : (kq4 y).core.PC = (kq4 y).core.rX 30 := by
  rw [kq4_core, pc_pc]
  exact (rX_pc _ _ 30).symm

/-- **`kernel::irq_exit` on its bytes, `need_resched` clear**: 4 steps
return to `x30`, writing only `x8`. -/
theorem kx_quiet (h : KxPre r W y) (hz : kxByte y = 0) :
    xrun 4 y = .normal (kq4 y) ∧ (kq4 y).core.PC = y.core.rX 30 ∧ CallOut y (kq4 y) := by
  refine ⟨(xrun_succ_of_step 3 (kxS0 h)).trans ((xrun_succ_of_step 2 (kxS1 h)).trans
    ((xrun_succ_of_step 1 (kqS2 h hz)).trans ((xrun_succ_of_step 0 (kqS3 h)).trans (xrun_zero _)))), ?_, kq4_out y⟩
  exact (kq4_pc y).trans ((kq4_out y).x 30 (by decide) (by decide))

/-- What a tail call leaves: the state at the callee's entry `z` has the
caller's `x19`–`x30`, stack pointers, system registers, memory, TLB,
SIMD&FP registers and `PSTATE` (but for `NZCV`); it wrote only `x0`
and `x8`. -/
abbrev TailOut (y z : XState) : Prop := CallOut y z

theorem kr5_out (y : XState) : TailOut y (kr5 y) := by
  refine callOut_of ?_ (fun i h0 h8 => ?_) rfl
  · rw [kr5_core]
    refine kept_tr (kept_pc _ _) ?_
    rw [kr4_core]
    refine kept_tr (kept_pc _ _) (kept_tr (kept_wX _ _ _) ?_)
    rw [kr3_core]
    exact kept_tr (kept_pc _ _) (kx2_kept y)
  · rw [kr5_core, rX_pc, kr4_core, rX_pc, rX_wX_ne _ _ _ _ h0, kr3_core, rX_pc]
    exact kx2_x y i h8

/-- **`kernel::irq_exit` on its bytes, `need_resched` set**: 5 steps
reach `schedule_impl` with `x0 = 1` (`preempting = true`), the caller's
`x30` (a tail call: `schedule_impl` returns to `irq_exit`'s caller) and
nothing else written but `x8`. -/
theorem kx_tail (h : KxPre r W y) (hz : kxByte y ≠ 0) :
    xrun 5 y = .normal (kr5 y) ∧ (kr5 y).core.PC = BitVec.ofNat 64 (scheduleImplAddr + 4 * 0) ∧
      (kr5 y).core.rX 0 = 1 ∧ TailOut y (kr5 y) := by
  refine ⟨(xrun_succ_of_step 4 (kxS0 h)).trans ((xrun_succ_of_step 3 (kxS1 h)).trans
    ((xrun_succ_of_step 2 (krS2 h hz)).trans ((xrun_succ_of_step 1 (krS3 h)).trans
    ((xrun_succ_of_step 0 (krS4 h)).trans (xrun_zero _))))), krP5 h, ?_, kr5_out y⟩
  rw [kr5_core, rX_pc, kr4_core, rX_pc, rX_wX_same _ _ _ (by decide)]
  rfl

end

/-! ## The binary against the translation -/

/-- **`irq_stack_top`: the binary agrees with its translation.** Called
with `x0` the `PerCpu` reference `pcpu`, whose first 8 bytes are
`PerCpu::id` (rustc's layout), `MAX_CPUS = 4` and `IRQ_STACKS` at its
address in the ELF: if the id is below 4, the translation returns `v`
leaving its state as it was, and the binary returns `v` in `x0` writing
nothing but `x0`, `x8` and the flags; otherwise both panic (the binary
branches to its `panic_bounds_check` path). -/
theorem irq_stack_top_bin {r : State} {W : Nat → Prop} {y : XState} (c : Percpu.Ctx) (st : Percpu.St) (pcpu : UInt64)
    (h : IstPre r W y) (hx0 : y.core.rX 0 = Rust.Arm.bv pcpu) (hmax : c.MAX_CPUS.toNat = 4)
    (hstk : c.IRQ_STACKS.toNat = irqStacksAddr)
    (hlay : readLE y.core.mem (Rust.Arm.bv pcpu) 8 = (st.PerCpu_id pcpu).toNat) :
    ((st.PerCpu_id pcpu).toNat < 4 → ∃ v, Percpu.irq_stack_top c pcpu st = .ok (v, st) ∧
        xrun 8 y = .normal (is8 (istFlags (BitVec.ofNat 64 3) y) y) ∧ (is8 (istFlags (BitVec.ofNat 64 3) y) y).core.PC = y.core.rX 30 ∧ (is8 (istFlags (BitVec.ofNat 64 3) y) y).core.rX 0 = Rust.Arm.bv v ∧
        CallOut y (is8 (istFlags (BitVec.ofNat 64 3) y) y)) ∧
    (4 ≤ (st.PerCpu_id pcpu).toNat → Percpu.irq_stack_top c pcpu st = .panic ∧
        xrun 3 y = .normal (isP (istFlags (BitVec.ofNat 64 3) y) y) ∧ (isP (istFlags (BitVec.ofNat 64 3) y) y).core.PC = BitVec.ofNat 64 (irqStackTop + 4 * 8)) := by
  have hid : istId y = (st.PerCpu_id pcpu).toNat := by
    unfold istId
    rw [hx0]
    exact hlay
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · obtain ⟨v, hv, hvn⟩ := El1Rust.irq_stack_top_ok c st pcpu (by rw [hmax]; exact hlt)
      (by rw [hstk]; unfold irqStacksAddr; omega)
    obtain ⟨hr, hpc, hx, ho⟩ := ist_run h rfl (by rw [hid]; exact hlt)
    refine ⟨v, hv, hr, hpc, ?_, ho⟩
    rw [hx]
    show BitVec.ofNat 64 (irqStacksAddr + 16384 * (istId y + 1)) = BitVec.ofNat 64 v.toNat
    rw [hvn, hstk, hid]
  · exact ⟨El1Rust.irq_stack_top_panic c st pcpu (by rw [hmax]; exact hge), ist_panic h rfl (by rw [hid]; exact hge)⟩

/-- `sched::irq_exit()` with `need_resched` set: one call of
`schedule_impl(true)`. -/
theorem sched_irq_exit_resched {c : Sched.Ctx} {sched : Bool → Sched.St → Rust.Out (Unit × Sched.St)} {st : Sched.St}
    (hn : st.PerCpu_need_resched c.percpu.TPIDR_EL1 = true) (h0 : c.percpu.TPIDR_EL1.toNat ≠ 0)
    (h8 : c.percpu.TPIDR_EL1.toNat % 8 = 0) :
    Sched.irq_exit c sched st = Rust.bind (sched true st) (fun t => .ok ((), t.2)) := by
  unfold Sched.irq_exit
  rw [El1Rust.this_cpu_ok h0 h8, Rust.bind_ok]
  show (if st.PerCpu_need_resched c.percpu.TPIDR_EL1 = true then _ else _) = _
  rw [hn]
  rfl

/-- **`kernel::irq_exit`: the binary agrees with its translation.** With
`TPIDR_EL1` the `PerCpu` address the translation reads (`this_cpu`) and
the byte at offset `0xf1` its `need_resched` (rustc's layout of a
`bool`: 0 or 1): if it is clear, the translation returns leaving its
state as it was and the binary returns writing nothing but `x8`; if it is
set, the translation is `schedule_impl(true)` and the binary tail-calls
`schedule_impl` with `w0 = 1` (`true`) and the caller's return address,
writing nothing else but `x8`. -/
theorem kernel_irq_exit_bin {r : State} {W : Nat → Prop} {y : XState} (c : Kernel.Ctx)
    (sched : Bool → Sched.St → Rust.Out (Unit × Sched.St)) (st : Kernel.St) (h : KxPre r W y)
    (htp : y.core.sys.TPIDR_EL1 = Rust.Arm.bv c.sched.percpu.TPIDR_EL1) (h0 : c.sched.percpu.TPIDR_EL1.toNat ≠ 0)
    (h8 : c.sched.percpu.TPIDR_EL1.toNat % 8 = 0)
    (hlay : readLE y.core.mem (Rust.Arm.bv c.sched.percpu.TPIDR_EL1 + BitVec.ofNat 64 0xf1) 1 =
      if st.PerCpu_need_resched c.sched.percpu.TPIDR_EL1 then 1 else 0) :
    (st.PerCpu_need_resched c.sched.percpu.TPIDR_EL1 = false → Kernel.irq_exit c sched st = .ok ((), st) ∧
        xrun 4 y = .normal (kq4 y) ∧ (kq4 y).core.PC = y.core.rX 30 ∧ CallOut y (kq4 y)) ∧
    (st.PerCpu_need_resched c.sched.percpu.TPIDR_EL1 = true →
        Kernel.irq_exit c sched st =
          Rust.bind (sched true (El1Rust.kernelToSched st)) (fun t => .ok ((), El1Rust.schedToKernel t.2)) ∧
        xrun 5 y = .normal (kr5 y) ∧ (kr5 y).core.PC = BitVec.ofNat 64 (scheduleImplAddr + 4 * 0) ∧
        (kr5 y).core.rX 0 = 1 ∧ TailOut y (kr5 y)) := by
  have hb : kxByte y = if st.PerCpu_need_resched c.sched.percpu.TPIDR_EL1 then 1 else 0 := by
    unfold kxByte
    rw [htp]
    exact hlay
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · have hq := El1Rust.irq_exit_quiet (c := c.sched) (sched := sched) (st := El1Rust.kernelToSched st) hn h0 h8
    refine ⟨?_, kx_quiet h (by rw [hb, hn]; rfl)⟩
    show Rust.bind (Sched.irq_exit c.sched sched (El1Rust.kernelToSched st)) _ = _
    rw [hq, Rust.bind_ok]
    cases st
    rfl
  · have hq := sched_irq_exit_resched (c := c.sched) (sched := sched) (st := El1Rust.kernelToSched st) hn h0 h8
    refine ⟨?_, kx_tail h (by rw [hb, hn]; decide)⟩
    show Rust.bind (Sched.irq_exit c.sched sched (El1Rust.kernelToSched st)) _ = _
    rw [hq]
    cases hs : sched true (El1Rust.kernelToSched st) with
    | ok a => rfl
    | panic => rfl
    | ub => rfl

/-! ## The EL1 IRQ round trip with these calls on their bytes -/

/-- The interrupted state `s` (SIMD&FP registers `V`) is resumed in `w`:
`x0`–`x30`, `q0`–`q31`, `FPCR`, `FPSR`, `PC`, `PSTATE` and `SP` as they
were. -/
def Resumed (s : State) (V : Fin 32 → BitVec 128) (w : XState) : Prop :=
  (∀ i, i < 31 → w.core.rX i = s.rX i) ∧ (∀ k, k < 32 → w.rQ k = (XState.mk s V).rQ k) ∧
    w.core.sys.FPCR = s.sys.FPCR ∧ w.core.sys.FPSR = s.sys.FPSR ∧ w.core.PC = s.PC ∧
    w.core.PSTATE = s.PSTATE ∧ w.core.SP_EL1 = s.SP_EL1

theorem resumed_of {r : State} {W : Nat → Prop} {s s' : State} {V : Fin 32 → BitVec 128} {w : XState}
    (hel : s.PSTATE.EL = .EL1) (hspsel : s.PSTATE.SPSel = true) (hil : s.PSTATE.IL = false)
    (hi : takeInterrupt s false = .some s') (hs : El1Stack r W s.SP_EL1.toNat) (hR : Restored1 w (restFrame ⟨s', V⟩))
    (hwsp : w.core.SP_EL1 = BitVec.ofNat 64 (enF ⟨s', V⟩ + 800))
    (hwp : ∀ p : PState, s'.sys.SPSR_EL1 = spsrOf p → p.EL = .EL1 → p.SPSel = true → p.IL = false → w.core.PSTATE = p) :
    Resumed s V w := by
  have es' := takeInterrupt_some s s' false hi
  have hR' : s'.R = s.R := by rw [es']
  have hspsr : s'.sys.SPSR_EL1 = spsrOf s.PSTATE := by rw [es']
  have hsp : s'.SP_EL1 = s.SP_EL1 := by rw [es']
  refine ⟨fun i hi' => (hR.x i hi').trans ?_, fun k hk => hR.q k hk, ?_, ?_, ?_, ?_, ?_⟩
  · show s'.rX i = s.rX i
    unfold State.rX
    rw [hR']
  · rw [hR.fpcr]
    show s'.sys.FPCR = _
    rw [es']
  · rw [hR.fpsr]
    show s'.sys.FPSR = _
    rw [es']
  · rw [hR.pc]
    show s'.sys.ELR_EL1 = _
    rw [es']
  · exact hwp s.PSTATE hspsr hel hspsel hil
  · rw [hwsp]
    show BitVec.ofNat 64 (s'.SP_EL1.toNat - 800 + 800) = _
    rw [hsp, Nat.sub_add_cancel hs.ge, BitVec.ofNat_toNat]

/-- The code of `kernel::irq_exit` in `z`'s memory, fetched through the
identity map, and `PerCpu::need_resched` read through it. -/
structure KxCode (z : XState) : Prop where
  code : CodeOk z.core (fun _ => False) irqExit kernelIrqExitCode
  rd : IdAt z.core (fun _ => False) .READ (z.core.sys.TPIDR_EL1 + BitVec.ofNat 64 0xf1)

/-- **An IRQ at EL1 comes back, with `irq_stack_top` and `irq_exit` run
on their bytes.** As `el1_irq_round_trip`, with `irq_stack_top`'s code
in memory and this core's `PerCpu::id` (the 8 bytes at `TPIDR_EL1`, not
written by the path) below 4: after `43 + 8 + 2` steps `irq_dispatch`
is called on the IRQ stack `IRQ_STACKS + 16 KiB · (id + 1)` (no
assumption on `irq_stack_top`). If `irq_dispatch` returns (`Returns`,
still assumed), `irq_exit` is called; with its code in memory, if
`need_resched` (the byte at `TPIDR_EL1 + 0xf1`) is clear the core is
back at the interrupted instruction after `4 + 41` more steps (no
assumption on `irq_exit`); if it is set, `schedule_impl` is entered with
`x0 = 1` and, if it returns (`Returns`, the one assumption left of
`irq_exit`'s), the core is back as well. -/
theorem el1_irq_round_trip_bin {r : State} {W : Nat → Prop} (s s' : State) (V : Fin 32 → BitVec 128)
    (hel : s.PSTATE.EL = .EL1) (hspsel : s.PSTATE.SPSel = true) (hil : s.PSTATE.IL = false)
    (hvbar : s.sys.VBAR_EL1 = ptVectorsAddr) (hi : takeInterrupt s false = .some s')
    (hs : El1Stack r W s.SP_EL1.toNat) (hctx : Ctx r W s') (hc : CodeOk r W irq1Lo ptIrqEl1hCode)
    (htr : CodeOk r W trLo ptTrapReturnCode)
    (hfrd : ∀ va : BitVec 64, frW (enF ⟨s', V⟩) va.toNat → IdAt r W .READ va)
    (hist : CodeOk r W irqStackTop irqStackTopCode) (hp : IdAt r W .READ s.sys.TPIDR_EL1)
    (hp8 : s.sys.TPIDR_EL1.toNat % 8 = 0)
    (hpW : ∀ v, s.sys.TPIDR_EL1.toNat ≤ v → v < s.sys.TPIDR_EL1.toNat + 8 → ¬ W v)
    (hid : readLE r.mem s.sys.TPIDR_EL1 8 < 4) :
    ∃ z3, xrun (43 + 8 + 2) ⟨s', V⟩ = .normal z3 ∧ IrqCall ⟨s', V⟩ z3 irqDispatch (irq1Lo + 4 * 42) ∧
      z3.core.SP_EL1 = BitVec.ofNat 64 (irqStacksAddr + 16384 * (readLE r.mem s.sys.TPIDR_EL1 8 + 1)) ∧
    ∀ (n2 : Nat) (z4 : XState), xrun n2 z3 = .normal z4 → Returns z3 z4 (enF ⟨s', V⟩) (restFrame ⟨s', V⟩) →
    ∃ z5, xrun 2 z4 = .normal z5 ∧ IrqCall ⟨s', V⟩ z5 irqExit (irq1Lo + 4 * 44) ∧
    (KxCode z5 →
      (kxByte z5 = 0 → ∃ w, xrun (43 + 8 + 2 + n2 + 2 + 4 + 41) ⟨s', V⟩ = .normal w ∧ Resumed s V w) ∧
      (kxByte z5 ≠ 0 → (kr5 z5).core.PC = BitVec.ofNat 64 (scheduleImplAddr + 4 * 0) ∧ (kr5 z5).core.rX 0 = 1 ∧
        ∀ (n3 : Nat) (z6 : XState), xrun n3 (kr5 z5) = .normal z6 →
          Returns (kr5 z5) z6 (enF ⟨s', V⟩) (restFrame ⟨s', V⟩) →
          ∃ w, xrun (43 + 8 + 2 + n2 + 2 + 5 + n3 + 41) ⟨s', V⟩ = .normal w ∧ Resumed s V w)) := by
  have es' := takeInterrupt_some s s' false hi
  have hpc : s'.PC = BitVec.ofNat 64 (vecLo + 4 * (32 * 5)) := by
    have := takeInterrupt_vector s s' false hvbar hi
    rw [this]
    unfold syncEntry
    rw [hel, if_pos hspsel]
    rfl
  have hps : s'.PSTATE = { s.PSTATE with EL := .EL1, SPSel := true, D := true, A := true, I := true, F := true,
      IL := false } := by rw [es']
  obtain ⟨i1, i2, i3, _, _⟩ := entered_el1h s' hps
  have hsp : s'.SP_EL1 = s.SP_EL1 := by rw [es']
  have hs' : El1Stack r W s'.SP_EL1.toNat := by rw [hsp]; exact hs
  have h : EntryPre r W ⟨s', V⟩ (32 * 5) := entry_pre hs' hctx hpc i1 i2 i3
  have hK := entry_K ⟨s', V⟩ h
  have htp : s'.sys.TPIDR_EL1 = s.sys.TPIDR_EL1 := by rw [es']
  obtain ⟨z1, hz1, hc1, hctx1, h0, _⟩ := el1_irq_enter h hc
  have hx0 : z1.core.rX 0 = s.sys.TPIDR_EL1 := h0.trans htp
  have hist1 : IstPre r W z1 := by
    refine ⟨⟨hctx1, hc1.pc, hist, hc1.il, hc1.el, hc1.spsel⟩, ?_, ?_⟩
    · rw [hx0]; exact hp
    · rw [hx0]; exact hp8
  have hlt : s.sys.TPIDR_EL1.toNat < 2 ^ 64 := s.sys.TPIDR_EL1.isLt
  have hid1 : istId z1 = readLE r.mem s.sys.TPIDR_EL1 8 := by
    unfold istId
    rw [hx0, ← BitVec.ofNat_toNat s.sys.TPIDR_EL1]
    exact readLE_of_agree hctx1.mem s.sys.TPIDR_EL1.toNat 8 (by omega) hpW
  obtain ⟨hr1, hpc1, hx1, ho1⟩ := ist_run (k := BitVec.ofNat 64 3) hist1 rfl (by rw [hid1]; exact hid)
  have hret1 : Returns z1 (is8 (istFlags (BitVec.ofNat 64 3) z1) z1) (enF ⟨s', V⟩) (restFrame ⟨s', V⟩) :=
    returns_of_call hctx1 hc htr hfrd hc1.frame hc1.il hc1.el hc1.spsel hpc1 ho1
  obtain ⟨z3, hz3, hc3, hsp3, _⟩ := el1_irq_dispatch hc1 hret1
  refine ⟨z3, xrun_comp (xrun_comp hz1 hr1) hz3, hc3, ?_, fun n2 z4 hz4 hr4 => ?_⟩
  · rw [hsp3, hx1, hid1]
  obtain ⟨z5, hz5, hc5, hsp5, hm5, _, hsys5⟩ := el1_irq_exit hc3 hr4
  refine ⟨z5, hz5, hc5, fun hk => ?_⟩
  have hkx : KxPre z5.core (fun _ => False) z5 := ⟨⟨ctx_refl _ _, hc5.pc, hk.code, hc5.il, hc5.el, hc5.spsel⟩, hk.rd⟩
  obtain ⟨r', W', hctx4, hco1, hco2, hrd'⟩ := hr4.ctx
  have hag5 : Agree z5.core.mem z4.core.mem W' := by
    rw [hm5]
    exact agree_refl _ _
  have hctx5 : Ctx r' W' z5.core :=
    ctx_step hctx4 (by rw [hsys5]) (by rw [hsys5]) (by rw [hsys5]) (by rw [hsys5]) (hc5.el.trans hr4.el.symm) hag5
      (fun _ hv => hv)
  have hpre : ∀ (n : Nat) (z6 : XState), xrun n z5 = .normal z6 → Returns z5 z6 (enF ⟨s', V⟩) (restFrame ⟨s', V⟩) →
      ∃ w, xrun (43 + 8 + 2 + n2 + 2 + n + 41) ⟨s', V⟩ = .normal w ∧ Resumed s V w := by
    intro n z6 hz6 hr6
    obtain ⟨w, hw, hR, hwsp, hwp, _⟩ := el1_irq_return hK hc5 hsp5 hr6
    refine ⟨w, xrun_comp (xrun_comp (xrun_comp (xrun_comp (xrun_comp (xrun_comp hz1 hr1) hz3) hz4) hz5) hz6) hw, ?_⟩
    exact resumed_of hel hspsel hil hi hs hR hwsp hwp
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨hq, hqpc, hqo⟩ := kx_quiet hkx hz
    have hret : Returns z5 (kq4 z5) (enF ⟨s', V⟩) (restFrame ⟨s', V⟩) :=
      returns_of_call hctx5 hco1 hco2 hrd' hc5.frame hc5.il hc5.el hc5.spsel hqpc hqo
    exact hpre 4 (kq4 z5) hq hret
  · obtain ⟨ht, htpc, ht0, hto⟩ := kx_tail hkx hz
    refine ⟨htpc, ht0, fun n3 z6 hz6 hr6 => ?_⟩
    have hret : Returns z5 z6 (enF ⟨s', V⟩) (restFrame ⟨s', V⟩) :=
      returns_tail (hto.x 19 (by decide) (by decide)) (hto.x 30 (by decide) (by decide)) hto.sp hr6
    obtain ⟨w, hw, hres⟩ := hpre (5 + n3) z6 (xrun_comp ht hz6) hret
    refine ⟨w, ?_, hres⟩
    have e : 43 + 8 + 2 + n2 + 2 + (5 + n3) + 41 = 43 + 8 + 2 + n2 + 2 + 5 + n3 + 41 := by omega
    rw [← e]
    exact hw

end PtOs
