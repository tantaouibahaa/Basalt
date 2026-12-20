/-!
# The EL0 IRQ path with its glue and its small Rust calls on the bytes

`el0_irq_enter` (`PtOs/Trap.lean`) runs an IRQ taken at EL0 up to the
call of `irq_stack_top` (word 43 of `__pt_el0_irq`), and
`el0_irq_resume` / `el0_irq_leave` run from word 49 (after
`el0_irq_leave` returned) back to EL0 or out of `run_user`. Between them
are the glue words 44–48 and four Rust calls:

```
44: mov sp, x0        ; the IRQ stack irq_stack_top returned
45: bl  irq_dispatch
46: mov sp, x19       ; back to the KCTX block
47: bl  irq_exit
48: bl  el0_irq_leave
```

This file proves them on the bytes:

* the glue words (`gm`: 44, 45; `gx`: 46, 47; `gl`: 48);
* `irq_stack_top` and `kernel::irq_exit` (`PtOs/RustCalls.lean`, reused);
* `arch::user::el0_irq_leave` (`sched::take_user_interrupt` inlined, 22
  words at `0x4008e250`, `PtOs/Generated/El0IrqLeave.lean`): `lv_run`,
  16 instructions that push `x30`, mask IRQs, load
  `PerCpu::current` (offset 8 of `TPIDR_EL1`), swap the current
  `Tcb`'s `user_interrupt` byte (offset `0xc2` of the `Arc`'s
  allocation) with 0 by `ldaxrb`/`stlxrb`, restore `DAIF`, return
  `w0 = (byte ≠ 0)`, pop `x30` and return; `lv_panic`: `PerCpu::current`
  `None` (0) branches to its `expect_failed` path. `el0_irq_leave_bin`
  ties it to the translation (`User.el0_irq_leave`).

What remains assumed of the Rust calls is `Returns0` for `irq_dispatch`
and, when `need_resched` is set, for `schedule_impl`: they come back to
`x30` at EL1h with `x19` (the `KCTX` block), `x20` (the trap frame),
`SP`, `TPIDR_EL1` and `PerCpu::current` as they were, without writing the
trap frame or the `KCTX` block, and with the identity map still mapping
the code the path runs next (`El0Code`). `el0_irq_round_trip_bin` is the
whole EL0 IRQ path under exactly these two hypotheses.
-/

import PtOs.RustCalls
import PtOs.Trap
import PtOs.Generated.El0IrqLeave

namespace PtOs

open Arm64

/-- The address of `arch::user::el0_irq_leave` (`arm64/tests/extract.rs`
checks the symbol). -/
def el0IrqLeave : Nat := 0x4008e250

theorem el0IrqLeave_addr : el0IrqLeaveAddr.toNat = el0IrqLeave := by decide

/-! ## The glue words 44–48 of `__pt_el0_irq` -/

/-- `mov sp, x0` (word 44). -/
def gm1 (y : XState) : XState := ⟨{ y.core with SP_EL1 := y.core.rX 0, PC := y.core.PC + 4 }, y.V⟩
/-- `bl irq_dispatch` (word 45). -/
def gm2 (y : XState) : XState :=
  ⟨{ (gm1 y).core.wX 30 ((gm1 y).core.PC + 4) with PC := (gm1 y).core.PC + BitVec.ofNat 64 54876 }, y.V⟩
/-- `mov sp, x19` (word 46). -/
def gx1 (y : XState) : XState := ⟨{ y.core with SP_EL1 := y.core.rX 19, PC := y.core.PC + 4 }, y.V⟩
/-- `bl irq_exit` (word 47). -/
def gx2 (y : XState) : XState :=
  ⟨{ (gx1 y).core.wX 30 ((gx1 y).core.PC + 4) with PC := (gx1 y).core.PC + BitVec.ofNat 64 58564 }, y.V⟩
/-- `bl el0_irq_leave` (word 48). -/
def gl1 (y : XState) : XState := ⟨{ y.core.wX 30 (y.core.PC + 4) with PC := y.core.PC + BitVec.ofNat 64 50544 }, y.V⟩

section
variable {r : State} {W : Nat → Prop} {y : XState}

theorem gm1_core : (gm1 y).core = { y.core with SP_EL1 := y.core.rX 0, PC := y.core.PC + 4 } := rfl
theorem gm2_core : (gm2 y).core =
    { (gm1 y).core.wX 30 ((gm1 y).core.PC + 4) with PC := (gm1 y).core.PC + BitVec.ofNat 64 54876 } := rfl
theorem gx1_core : (gx1 y).core = { y.core with SP_EL1 := y.core.rX 19, PC := y.core.PC + 4 } := rfl
theorem gx2_core : (gx2 y).core =
    { (gx1 y).core.wX 30 ((gx1 y).core.PC + 4) with PC := (gx1 y).core.PC + BitVec.ofNat 64 58564 } := rfl
theorem gl1_core : (gl1 y).core = { y.core.wX 30 (y.core.PC + 4) with PC := y.core.PC + BitVec.ofNat 64 50544 } := rfl

theorem gmC1 (h : AtPre r W y irqLo ptEl0IrqCode 44) : Ctx r W (gm1 y).core :=
  ctx_step h.ctx rfl rfl rfl rfl rfl (agree_refl _ W) (fun _ hv => hv)
theorem gxC1 (h : AtPre r W y irqLo ptEl0IrqCode 46) : Ctx r W (gx1 y).core :=
  ctx_step h.ctx rfl rfl rfl rfl rfl (agree_refl _ W) (fun _ hv => hv)

theorem gmP1 (h : AtPre r W y irqLo ptEl0IrqCode 44) : (gm1 y).core.PC = BitVec.ofNat 64 (irqLo + 4 * 45) :=
  pc_add4 y.core.PC irqLo 44 45 rfl h.pc
theorem gmP2 (h : AtPre r W y irqLo ptEl0IrqCode 44) : (gm2 y).core.PC = BitVec.ofNat 64 (irqDispatch + 4 * 0) :=
  pc_jump (gm1 y).core.PC (BitVec.ofNat 64 54876) irqLo 45 irqDispatch 0 (gmP1 h) (by decide)
theorem gxP1 (h : AtPre r W y irqLo ptEl0IrqCode 46) : (gx1 y).core.PC = BitVec.ofNat 64 (irqLo + 4 * 47) :=
  pc_add4 y.core.PC irqLo 46 47 rfl h.pc
theorem gxP2 (h : AtPre r W y irqLo ptEl0IrqCode 46) : (gx2 y).core.PC = BitVec.ofNat 64 (irqExit + 4 * 0) :=
  pc_jump (gx1 y).core.PC (BitVec.ofNat 64 58564) irqLo 47 irqExit 0 (gxP1 h) (by decide)
theorem glP1 (h : AtPre r W y irqLo ptEl0IrqCode 48) : (gl1 y).core.PC = BitVec.ofNat 64 (el0IrqLeave + 4 * 0) :=
  pc_jump y.core.PC (BitVec.ofNat 64 50544) irqLo 48 el0IrqLeave 0 h.pc (by decide)

theorem gmS0 (h : AtPre r W y irqLo ptEl0IrqCode 44) : xstep y = .normal (gm1 y) :=
  xstep_exec y 0x9100001f (.ADD_SUB_IMM true false false 31 0 0) (gm1 y).core
    (code_fetch h.code h.ctx 44 (by decide) 0x9100001f rfl h.pc) h.il rfl rfl
    (exec_movToSP (translate y.core) y.core 0 (by decide) h.el h.spsel)

theorem gmS1 (h : AtPre r W y irqLo ptEl0IrqCode 44) : xstep (gm1 y) = .normal (gm2 y) :=
  xstep_exec (gm1 y) 0x94003597 (.B true (BitVec.ofNat 64 54876)) (gm2 y).core
    (code_fetch h.code (gmC1 h) 45 (by decide) 0x94003597 rfl (gmP1 h)) h.il rfl rfl
    (exec_bl (translate (gm1 y).core) (gm1 y).core (BitVec.ofNat 64 54876))

theorem gxS0 (h : AtPre r W y irqLo ptEl0IrqCode 46) : xstep y = .normal (gx1 y) :=
  xstep_exec y 0x9100027f (.ADD_SUB_IMM true false false 31 19 0) (gx1 y).core
    (code_fetch h.code h.ctx 46 (by decide) 0x9100027f rfl h.pc) h.il rfl rfl
    (exec_movToSP (translate y.core) y.core 19 (by decide) h.el h.spsel)

theorem gxS1 (h : AtPre r W y irqLo ptEl0IrqCode 46) : xstep (gx1 y) = .normal (gx2 y) :=
  xstep_exec (gx1 y) 0x94003931 (.B true (BitVec.ofNat 64 58564)) (gx2 y).core
    (code_fetch h.code (gxC1 h) 47 (by decide) 0x94003931 rfl (gxP1 h)) h.il rfl rfl
    (exec_bl (translate (gx1 y).core) (gx1 y).core (BitVec.ofNat 64 58564))

theorem glS0 (h : AtPre r W y irqLo ptEl0IrqCode 48) : xstep y = .normal (gl1 y) :=
  xstep_exec y 0x9400315c (.B true (BitVec.ofNat 64 50544)) (gl1 y).core
    (code_fetch h.code h.ctx 48 (by decide) 0x9400315c rfl h.pc) h.il rfl rfl
    (exec_bl (translate y.core) y.core (BitVec.ofNat 64 50544))

/-- Words 44, 45: `mov sp, x0; bl irq_dispatch`. -/
theorem gm_run (h : AtPre r W y irqLo ptEl0IrqCode 44) : xrun 2 y = .normal (gm2 y) :=
  (xrun_succ_of_step 1 (gmS0 h)).trans ((xrun_succ_of_step 0 (gmS1 h)).trans (xrun_zero _))

/-- Words 46, 47: `mov sp, x19; bl irq_exit`. -/
theorem gx_run (h : AtPre r W y irqLo ptEl0IrqCode 46) : xrun 2 y = .normal (gx2 y) :=
  (xrun_succ_of_step 1 (gxS0 h)).trans ((xrun_succ_of_step 0 (gxS1 h)).trans (xrun_zero _))

/-- Word 48: `bl el0_irq_leave`. -/
theorem gl_run (h : AtPre r W y irqLo ptEl0IrqCode 48) : xrun 1 y = .normal (gl1 y) :=
  (xrun_succ_of_step 0 (glS0 h)).trans (xrun_zero _)

theorem gm2_x (i : Nat) (h0 : i ≠ 30) : (gm2 y).core.rX i = y.core.rX i := by
  rw [gm2_core, rX_pc, rX_wX_ne _ _ _ _ h0]
  rfl
theorem gx2_x (i : Nat) (h0 : i ≠ 30) : (gx2 y).core.rX i = y.core.rX i := by
  rw [gx2_core, rX_pc, rX_wX_ne _ _ _ _ h0]
  rfl
theorem gl1_x (i : Nat) (h0 : i ≠ 30) : (gl1 y).core.rX i = y.core.rX i := by
  rw [gl1_core, rX_pc, rX_wX_ne _ _ _ _ h0]

theorem gm2_sp : (gm2 y).core.SP_EL1 = y.core.rX 0 := rfl
theorem gm2_pstate : (gm2 y).core.PSTATE = y.core.PSTATE := rfl
theorem gx2_pstate : (gx2 y).core.PSTATE = y.core.PSTATE := rfl
theorem gx2_mem : (gx2 y).core.mem = y.core.mem := rfl
theorem gx2_sys : (gx2 y).core.sys = y.core.sys := rfl
theorem gx2_sp : (gx2 y).core.SP_EL1 = y.core.rX 19 := rfl
theorem gm2_mem : (gm2 y).core.mem = y.core.mem := rfl
theorem gm2_sys : (gm2 y).core.sys = y.core.sys := rfl

theorem gm2_x30 (h : AtPre r W y irqLo ptEl0IrqCode 44) : (gm2 y).core.rX 30 = BitVec.ofNat 64 (irqLo + 4 * 46) := by
  rw [gm2_core, rX_pc, rX_wX_same _ _ _ (by decide)]
  exact pc_add4 _ irqLo 45 46 rfl (gmP1 h)
theorem gx2_x30 (h : AtPre r W y irqLo ptEl0IrqCode 46) : (gx2 y).core.rX 30 = BitVec.ofNat 64 (irqLo + 4 * 48) := by
  rw [gx2_core, rX_pc, rX_wX_same _ _ _ (by decide)]
  exact pc_add4 _ irqLo 47 48 rfl (gxP1 h)
theorem gl1_x30 (h : AtPre r W y irqLo ptEl0IrqCode 48) : (gl1 y).core.rX 30 = BitVec.ofNat 64 (irqLo + 4 * 49) := by
  rw [gl1_core, rX_pc, rX_wX_same _ _ _ (by decide)]
  exact pc_add4 _ irqLo 48 49 rfl h.pc

end

/-! ## Instruction forms of `el0_irq_leave` -/

theorem wX_pstate (s : State) (n : Nat) (v : BitVec 64) : (s.wX n v).PSTATE = s.PSTATE := by
  unfold State.wX
  by_cases h : n < 31
  · rw [dif_pos h]
  · rw [dif_neg h]

theorem beq_self_bv {w : Nat} (x : BitVec w) : (x == x) = true := decide_eq_true rfl

/-- `STR Xt, [SP, #off]!` (pre-index) at EL1h. -/
theorem exec_strPre (tr : Translator) (s : State) (t : Nat) (off a : BitVec 64) (hEL : s.PSTATE.EL = .EL1)
    (hSP : s.PSTATE.SPSel = true) (ha : s.SP_EL1 + off = a) (hal : a.toNat % 8 = 0)
    (ht : ∃ d, tr .WRITE a = .ok a d) :
    exec false tr (.LDST .STORE 3 false 64 t 31 (.imm off true false) false) s =
      .ok { s with mem := writeLE s.mem a (s.rX t).toNat 8, SP_EL1 := a, PC := s.PC + 4 } := by
  have e1 : s.rXSP 31 + off = a := by rw [rXSP_31 s hEL hSP]; exact ha
  show ((memWrite tr s (s.rXSP 31 + off) (2 ^ 3) (storeVal s t (2 ^ 3)) false).bind fun s1 =>
    Res.ok (State.next (s1.wXSP 31 (s.rXSP 31 + off)))) = _
  rw [e1, memWrite_id tr s a _ _ hal ht]
  show Res.ok (State.next (({ s with mem := writeLE s.mem a (storeVal s t 8) 8 } : State).wXSP 31 a)) = _
  rw [wXSP_31_mem s _ a hEL hSP, storeVal_8]
  rfl

/-- `LDR Xt, [SP], #off` (post-index) at EL1h. -/
theorem exec_ldrPost (tr : Translator) (s : State) (t : Nat) (off : BitVec 64) (r1 : Nat) (ht31 : t < 31)
    (hEL : s.PSTATE.EL = .EL1) (hSP : s.PSTATE.SPSel = true) (hal : s.SP_EL1.toNat % 8 = 0)
    (ht : ∃ d, tr .READ s.SP_EL1 = .ok s.SP_EL1 d) (hr1 : readLE s.mem s.SP_EL1 8 = r1) :
    exec false tr (.LDST .LOAD 3 false 64 t 31 (.imm off true true) false) s =
      .ok { s.wX t (BitVec.ofNat 64 r1) with SP_EL1 := s.SP_EL1 + off, PC := s.PC + 4 } := by
  have e1 : s.rXSP 31 = s.SP_EL1 := rXSP_31 s hEL hSP
  show ((memRead tr s (s.rXSP 31) (2 ^ 3) false).bind fun v =>
    Res.ok (State.next (if (31 == t && 31 != 31) = true then s.wX t (loadExt (2 ^ 3) false 64 v)
      else (s.wX t (loadExt (2 ^ 3) false 64 v)).wXSP 31 (s.rXSP 31 + off)))) = _
  rw [e1, memRead_id tr s _ _ hal ht]
  have hc : (31 == t && 31 != 31) = false := by cases (31 == t) <;> rfl
  rw [hc]
  show Res.ok (State.next ((s.wX t (loadExt 8 false 64 (readLE s.mem s.SP_EL1 8))).wXSP 31 (s.SP_EL1 + off))) = _
  rw [loadExt_8', hr1]
  have h1 : (s.wX t (BitVec.ofNat 64 r1)).PSTATE.EL = .EL1 := by rw [wX_pstate]; exact hEL
  have h2 : (s.wX t (BitVec.ofNat 64 r1)).PSTATE.SPSel = true := by rw [wX_pstate]; exact hSP
  rw [wXSP_31 _ _ h1 h2]
  show Res.ok { s.wX t (BitVec.ofNat 64 r1) with SP_EL1 := s.SP_EL1 + off, PC := (s.wX t (BitVec.ofNat 64 r1)).PC + 4 } = _
  rw [wX_PC]

/-- `MSR DAIFSet, #imm` at EL1. -/
theorem exec_daifSet (tr : Translator) (s : State) (imm : Nat) (hEL : s.PSTATE.EL = .EL1) :
    exec false tr (.MSR_IMM .DAIFSet imm) s = .ok { s.setDAIF (s.daifBits ||| imm) with PC := s.PC + 4 } := by
  unfold exec sysGate
  rw [hEL]
  rfl

/-- `CBZ Xt, off`, not taken. -/
theorem exec_cbzX_ne (tr : Translator) (s : State) (t : Nat) (off : BitVec 64) (hz : (s.rX t).toNat ≠ 0) :
    exec false tr (.CBZ true false t off) s = .ok s.next := by
  show Res.ok (if ((s.rX t).toNat == 0) != false then { s with PC := s.PC + off } else s.next) = _
  have e : ((s.rX t).toNat == 0) = false := by
    cases h : ((s.rX t).toNat == 0)
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true _ _ h) hz
  rw [e]
  rfl

/-- `CBZ Xt, off`, taken. -/
theorem exec_cbzX_zero (tr : Translator) (s : State) (t : Nat) (off : BitVec 64) (hz : (s.rX t).toNat = 0) :
    exec false tr (.CBZ true false t off) s = .ok { s with PC := s.PC + off } := by
  show Res.ok (if ((s.rX t).toNat == 0) != false then { s with PC := s.PC + off } else s.next) = _
  rw [hz]
  rfl

theorem alignFault_byte (s : State) (va : BitVec 64) (acc : AccType) : alignFault s va 1 true acc = .none := by
  unfold alignFault
  rw [Nat.mod_one]
  rfl

/-- `LDXRB`/`LDAXRB Wt, [Xn]` through the identity: the byte, and the
monitor armed on it. -/
theorem exec_ldxrb (tr : Translator) (s : State) (t n : Nat) (a : BitVec 64) (hn : n < 31) (ha : s.rX n = a)
    (ht : ∃ d, tr .READ a = .ok a d) :
    exec false tr (.LDXR 0 t n) s = .ok ({ s.wX t (BitVec.ofNat 64 (readLE s.mem a 1)) with excl := .some (a, 1) }).next := by
  obtain ⟨d, hd⟩ := ht
  have e : s.rXSP n = a := (rXSP_lt s n hn).trans ha
  show (match alignFault s (s.rXSP n) (2 ^ 0) true .READ with
    | .some e => .exc e
    | .none =>
      match tr .READ (s.rXSP n) with
      | .fault f => .exc (.DATA_ABORT f)
      | .ok pa _ => Res.ok ({ s.wX t (BitVec.ofNat 64 (readLE s.mem pa (2 ^ 0))) with excl := .some (pa, 2 ^ 0) }).next) = _
  rw [e, alignFault_byte s a .READ, hd]

/-- `STXRB`/`STLXRB Ws, Wt, [Xn]` through the identity, the monitor armed
on that byte: the store succeeds (`Ws = 0`) and the monitor is cleared. -/
theorem exec_stxrb (tr : Translator) (s : State) (st t n : Nat) (a : BitVec 64) (hn : n < 31) (ha : s.rX n = a)
    (hex : s.excl = .some (a, 1)) (ht : ∃ d, tr .WRITE a = .ok a d) :
    exec false tr (.STXR 0 st t n) s =
      .ok ({ ({ s with mem := writeLE s.mem a (storeVal s t 1) 1 } : State).wX st (BitVec.ofNat 64 0) with
        excl := .none }).next := by
  obtain ⟨d, hd⟩ := ht
  have e : s.rXSP n = a := (rXSP_lt s n hn).trans ha
  show (match alignFault s (s.rXSP n) (2 ^ 0) true .WRITE with
    | .some e => .exc e
    | .none =>
      match s.excl with
      | .none => Res.ok ({ s.wX st (BitVec.ofNat 64 (b2n true)) with excl := .none }).next
      | .some (mpa, _) =>
        match tr .WRITE (s.rXSP n) with
        | .fault f => .exc (.DATA_ABORT f)
        | .ok pa _ =>
          if (pa == mpa && !false) = true then
            Res.ok ({ ({ s with mem := writeLE s.mem pa (storeVal s t (2 ^ 0)) (2 ^ 0) } : State).wX st
              (BitVec.ofNat 64 (b2n false)) with excl := .none }).next
          else Res.ok ({ s.wX st (BitVec.ofNat 64 (b2n true)) with excl := .none }).next) = _
  rw [e, alignFault_byte s a .WRITE, hex, hd]
  have hb : (a == a && !false) = true := by rw [beq_self_bv]; rfl
  show (if (a == a && !false) = true then _ else _) = _
  rw [if_pos hb]
  rfl

/-- `CMP Wn, #imm` (`SUBS WZR, Wn, #imm`). -/
theorem exec_cmpW (tr : Translator) (s : State) (n : Nat) (imm : BitVec 64) (hn : n < 31) :
    exec false tr (.ADD_SUB_IMM false true true 31 n imm) s =
      .ok { s.setNZCV (addWithCarry false (trunc false (s.rX n)) (~~~imm) true).2 with PC := s.PC + 4 } := by
  show Res.ok (State.next ((s.setNZCV (addWithCarry false (trunc false (s.rXSP n)) (~~~imm) true).2).wX 31
    (addWithCarry false (trunc false (s.rXSP n)) (~~~imm) true).1)) = _
  rw [rXSP_lt s n hn]
  rfl

/-- `CSET Wd, ne` (`CSINC Wd, WZR, WZR, eq`): 1 when `Z` is clear. -/
theorem exec_csetNe (tr : Translator) (s : State) (d : Nat) :
    exec false tr (.CSEL false false true d 31 31 0) s =
      .ok (s.wX d (BitVec.ofNat 64 (if s.PSTATE.Z then 0 else 1))).next := by
  show Res.ok (State.next (s.wX d (trunc false (if condHolds 0 s then s.rX 31 else s.rX 31 + 1)))) = _
  have e : condHolds 0 s = s.PSTATE.Z := rfl
  rw [e]
  cases s.PSTATE.Z <;> rfl

/-! ## `el0_irq_leave` on its bytes

Entered (`bl`) with `SP` at the `KCTX` block `C` (its 16-byte scratch
slot below is free), `TPIDR_EL1` the `PerCpu`, `PerCpu::current` (the
8 bytes at offset 8) the `Arc<Tcb>` pointer `Q`, and the current `Tcb`'s
`user_interrupt` byte at `Q + 0xc2` (rustc's layout, read off the code).
The states take the pointer `Q`, the byte `b` and the flags `f` of
`cmp w10, #0` as parameters; they are instantiated where the instruction
that produces them is executed. -/

/-- `el0_irq_leave` called in `y`. -/
structure LvPre (r : State) (W : Nat → Prop) (y : XState) (C Q : Nat) : Prop where
  at0 : AtPre r W y el0IrqLeave el0IrqLeaveCode 0
  sp : y.core.SP_EL1 = BitVec.ofNat 64 C
  c_ge : 16 ≤ C
  c_al : C % 16 = 0
  c_lt : C + 176 ≤ 2 ^ 64
  w_sc : ∀ v, scW (C - 16) v → W v
  wr_sc : ∀ va : BitVec 64, scW (C - 16) va.toNat → IdAt r W .WRITE va
  rd_sc : ∀ va : BitVec 64, scW (C - 16) va.toNat → IdAt r W .READ va
  tp_al : y.core.sys.TPIDR_EL1.toNat % 8 = 0
  tp_lt : y.core.sys.TPIDR_EL1.toNat + 16 ≤ 2 ^ 64
  rd_cur : IdAt r W .READ (BitVec.ofNat 64 (y.core.sys.TPIDR_EL1.toNat + 8))
  cur_sc : ∀ v, y.core.sys.TPIDR_EL1.toNat + 8 ≤ v → v < y.core.sys.TPIDR_EL1.toNat + 16 → ¬ scW (C - 16) v
  cur : readLE y.core.mem (BitVec.ofNat 64 (y.core.sys.TPIDR_EL1.toNat + 8)) 8 = Q
  q_lt : Q + 0xc2 < 2 ^ 64
  w_ui : W (Q + 0xc2)
  rd_ui : IdAt r W .READ (BitVec.ofNat 64 (Q + 0xc2))
  wr_ui : IdAt r W .WRITE (BitVec.ofNat 64 (Q + 0xc2))
  ui_sc : ¬ scW (C - 16) (Q + 0xc2)

/-- The `user_interrupt` byte `el0_irq_leave` reads. -/
def lvByte (y : XState) (Q : Nat) : Nat := readLE y.core.mem (BitVec.ofNat 64 (Q + 0xc2)) 1

/-- The flags `cmp w10, #0` sets for the byte `b`. -/
def lvFlags (b : Nat) : BitVec.Nzcv :=
  (addWithCarry false (trunc false (BitVec.ofNat 64 b)) (~~~(BitVec.ofNat 64 0)) true).2

section
variable (C Q b : Nat) (f : BitVec.Nzcv) (y : XState)

/-- `str x30, [sp, #-0x10]!` -/
def lv1 : XState :=
  ⟨{ y.core with mem := writeLE y.core.mem (BitVec.ofNat 64 (C - 16)) (y.core.rX 30).toNat 8,
      SP_EL1 := BitVec.ofNat 64 (C - 16), PC := y.core.PC + 4 }, y.V⟩
/-- `mrs x8, DAIF` -/
def lv2 : XState :=
  ⟨{ (lv1 C y).core.wX 8 (BitVec.ofNat 64 ((lv1 C y).core.daifBits * 2 ^ 6)) with PC := (lv1 C y).core.PC + 4 }, y.V⟩
/-- `msr DAIFSet, #2` -/
def lv3 : XState :=
  ⟨{ (lv2 C y).core.setDAIF ((lv2 C y).core.daifBits ||| 2) with PC := (lv2 C y).core.PC + 4 }, y.V⟩
/-- `mrs x9, TPIDR_EL1` -/
def lv4 : XState := ⟨{ (lv3 C y).core.wX 9 (lv3 C y).core.sys.TPIDR_EL1 with PC := (lv3 C y).core.PC + 4 }, y.V⟩
/-- `ldr x9, [x9, #8]` (`PerCpu::current`) -/
def lv5 : XState := ⟨{ (lv4 C y).core.wX 9 (BitVec.ofNat 64 Q) with PC := (lv4 C y).core.PC + 4 }, y.V⟩
/-- `cbz x9` not taken -/
def lv6 : XState := ⟨{ (lv5 C Q y).core with PC := (lv5 C Q y).core.PC + 4 }, y.V⟩
/-- `add x9, x9, #0xc2` -/
def lv7 : XState :=
  ⟨{ (lv6 C Q y).core.wX 9 ((lv6 C Q y).core.rX 9 + BitVec.ofNat 64 194) with PC := (lv6 C Q y).core.PC + 4 }, y.V⟩
/-- `nop` -/
def lv8 : XState := ⟨{ (lv7 C Q y).core with PC := (lv7 C Q y).core.PC + 4 }, y.V⟩
/-- `ldaxrb w10, [x9]` -/
def lv9 : XState :=
  ⟨{ (lv8 C Q y).core.wX 10 (BitVec.ofNat 64 b) with excl := .some (BitVec.ofNat 64 (Q + 0xc2), 1),
      PC := (lv8 C Q y).core.PC + 4 }, y.V⟩
/-- `stlxrb w11, wzr, [x9]` -/
def lv10 : XState :=
  ⟨{ ({ (lv9 C Q b y).core with mem := writeLE (lv9 C Q b y).core.mem (BitVec.ofNat 64 (Q + 0xc2)) 0 1 } : State).wX 11
      (BitVec.ofNat 64 0) with excl := .none, PC := (lv9 C Q b y).core.PC + 4 }, y.V⟩
/-- `cbnz w11` not taken -/
def lv11 : XState := ⟨{ (lv10 C Q b y).core with PC := (lv10 C Q b y).core.PC + 4 }, y.V⟩
/-- `msr DAIF, x8` -/
def lv12 : XState :=
  ⟨{ (lv11 C Q b y).core.setDAIF (fld ((lv11 C Q b y).core.rX 8) 6 4) with PC := (lv11 C Q b y).core.PC + 4 }, y.V⟩
/-- `cmp w10, #0` -/
def lv13 : XState := ⟨{ (lv12 C Q b y).core.setNZCV f with PC := (lv12 C Q b y).core.PC + 4 }, y.V⟩
/-- `cset w0, ne` -/
def lv14 : XState :=
  ⟨{ (lv13 C Q b f y).core.wX 0 (BitVec.ofNat 64 (if (lv13 C Q b f y).core.PSTATE.Z then 0 else 1)) with
      PC := (lv13 C Q b f y).core.PC + 4 }, y.V⟩
/-- `ldr x30, [sp], #0x10` -/
def lv15 : XState :=
  ⟨{ (lv14 C Q b f y).core.wX 30 (BitVec.ofNat 64 (y.core.rX 30).toNat) with
      SP_EL1 := (lv14 C Q b f y).core.SP_EL1 + BitVec.ofNat 64 16, PC := (lv14 C Q b f y).core.PC + 4 }, y.V⟩
/-- `ret` -/
def lv16 : XState := ⟨{ (lv15 C Q b f y).core with PC := (lv15 C Q b f y).core.rX 30 }, y.V⟩
/-- `cbz x9` taken (`PerCpu::current` is `None`): the `expect_failed` path. -/
def lvN : XState := ⟨{ (lv5 C Q y).core with PC := (lv5 C Q y).core.PC + BitVec.ofNat 64 44 }, y.V⟩

end

section
variable {r : State} {W : Nat → Prop} {y : XState} {C Q b : Nat} {f : BitVec.Nzcv}

/-- The memory after the push, and after the byte is cleared. -/
def lvM1 (C : Nat) (y : XState) : BitVec 64 → BitVec 8 := writeLE y.core.mem (BitVec.ofNat 64 (C - 16)) (y.core.rX 30).toNat 8
def lvM2 (C Q : Nat) (y : XState) : BitVec 64 → BitVec 8 := writeLE (lvM1 C y) (BitVec.ofNat 64 (Q + 0xc2)) 0 1

theorem lvM_1 : (lv1 C y).core.mem = lvM1 C y := rfl
theorem lvM_8 : (lv8 C Q y).core.mem = lvM1 C y := rfl
theorem lvM_9 : (lv9 C Q b y).core.mem = lvM1 C y := rfl
theorem lvM_14 : (lv14 C Q b f y).core.mem = lvM2 C Q y := rfl
theorem lvM_16 : (lv16 C Q b f y).core.mem = lvM2 C Q y := rfl

theorem lv_c16 (h : LvPre r W y C Q) : C - 16 + 16 ≤ 2 ^ 64 := by have := h.c_lt; omega

theorem lvA1 (h : LvPre r W y C Q) : Agree (lvM1 C y) y.core.mem (scW (C - 16)) :=
  agree_write (agree_refl _ _) (C - 16) _ 8 (by have := h.c_lt; omega) (fun v h1 h2 => ⟨h1, by omega⟩)

theorem lvA2 (h : LvPre r W y C Q) :
    Agree (lvM2 C Q y) y.core.mem (fun v => scW (C - 16) v ∨ v = Q + 0xc2) := by
  intro x hx
  have h1 : lvM2 C Q y x = lvM1 C y x := by
    apply writeLE_out _ _ _ _ _ (by have := h.q_lt; omega)
    by_cases e1 : x.toNat < Q + 0xc2
    · exact Or.inl e1
    · by_cases e2 : Q + 0xc2 + 1 ≤ x.toNat
      · exact Or.inr e2
      · exact absurd (Or.inr (by omega)) hx
  rw [h1]
  exact lvA1 h x (fun hs => hx (Or.inl hs))

theorem lvW1 (h : LvPre r W y C Q) : ∀ v, scW (C - 16) v → W v := h.w_sc
theorem lvW2 (h : LvPre r W y C Q) : ∀ v, (scW (C - 16) v ∨ v = Q + 0xc2) → W v := by
  intro v hv
  rcases hv with h1 | h2
  · exact h.w_sc v h1
  · rw [h2]; exact h.w_ui

theorem lvC0 (h : LvPre r W y C Q) : Ctx r W y.core := h.at0.ctx
theorem lvC1 (h : LvPre r W y C Q) : Ctx r W (lv1 C y).core := ctx_step h.at0.ctx rfl rfl rfl rfl rfl (lvA1 h) (lvW1 h)
theorem lvC2 (h : LvPre r W y C Q) : Ctx r W (lv2 C y).core := ctx_step h.at0.ctx rfl rfl rfl rfl rfl (lvA1 h) (lvW1 h)
theorem lvC3 (h : LvPre r W y C Q) : Ctx r W (lv3 C y).core := ctx_step h.at0.ctx rfl rfl rfl rfl rfl (lvA1 h) (lvW1 h)
theorem lvC4 (h : LvPre r W y C Q) : Ctx r W (lv4 C y).core := ctx_step h.at0.ctx rfl rfl rfl rfl rfl (lvA1 h) (lvW1 h)
theorem lvC5 (h : LvPre r W y C Q) : Ctx r W (lv5 C Q y).core := ctx_step h.at0.ctx rfl rfl rfl rfl rfl (lvA1 h) (lvW1 h)
theorem lvC6 (h : LvPre r W y C Q) : Ctx r W (lv6 C Q y).core := ctx_step h.at0.ctx rfl rfl rfl rfl rfl (lvA1 h) (lvW1 h)
theorem lvC7 (h : LvPre r W y C Q) : Ctx r W (lv7 C Q y).core := ctx_step h.at0.ctx rfl rfl rfl rfl rfl (lvA1 h) (lvW1 h)
theorem lvC8 (h : LvPre r W y C Q) : Ctx r W (lv8 C Q y).core := ctx_step h.at0.ctx rfl rfl rfl rfl rfl (lvA1 h) (lvW1 h)
theorem lvC9 (h : LvPre r W y C Q) : Ctx r W (lv9 C Q b y).core := ctx_step h.at0.ctx rfl rfl rfl rfl rfl (lvA1 h) (lvW1 h)
theorem lvC10 (h : LvPre r W y C Q) : Ctx r W (lv10 C Q b y).core := ctx_step h.at0.ctx rfl rfl rfl rfl rfl (lvA2 h) (lvW2 h)
theorem lvC11 (h : LvPre r W y C Q) : Ctx r W (lv11 C Q b y).core := ctx_step h.at0.ctx rfl rfl rfl rfl rfl (lvA2 h) (lvW2 h)
theorem lvC12 (h : LvPre r W y C Q) : Ctx r W (lv12 C Q b y).core := ctx_step h.at0.ctx rfl rfl rfl rfl rfl (lvA2 h) (lvW2 h)
theorem lvC13 (h : LvPre r W y C Q) : Ctx r W (lv13 C Q b f y).core := ctx_step h.at0.ctx rfl rfl rfl rfl rfl (lvA2 h) (lvW2 h)
theorem lvC14 (h : LvPre r W y C Q) : Ctx r W (lv14 C Q b f y).core := ctx_step h.at0.ctx rfl rfl rfl rfl rfl (lvA2 h) (lvW2 h)
theorem lvC15 (h : LvPre r W y C Q) : Ctx r W (lv15 C Q b f y).core := ctx_step h.at0.ctx rfl rfl rfl rfl rfl (lvA2 h) (lvW2 h)
theorem lvC16 (h : LvPre r W y C Q) : Ctx r W (lv16 C Q b f y).core := ctx_step h.at0.ctx rfl rfl rfl rfl rfl (lvA2 h) (lvW2 h)

theorem lvP0 (h : LvPre r W y C Q) : y.core.PC = BitVec.ofNat 64 (el0IrqLeave + 4 * 0) := h.at0.pc
theorem lvP1 (h : LvPre r W y C Q) : (lv1 C y).core.PC = BitVec.ofNat 64 (el0IrqLeave + 4 * 1) :=
  pc_add4 _ el0IrqLeave 0 1 rfl (lvP0 h)
theorem lvP2 (h : LvPre r W y C Q) : (lv2 C y).core.PC = BitVec.ofNat 64 (el0IrqLeave + 4 * 2) :=
  pc_add4 _ el0IrqLeave 1 2 rfl (lvP1 h)
theorem lvP3 (h : LvPre r W y C Q) : (lv3 C y).core.PC = BitVec.ofNat 64 (el0IrqLeave + 4 * 3) :=
  pc_add4 _ el0IrqLeave 2 3 rfl (lvP2 h)
theorem lvP4 (h : LvPre r W y C Q) : (lv4 C y).core.PC = BitVec.ofNat 64 (el0IrqLeave + 4 * 4) :=
  pc_add4 _ el0IrqLeave 3 4 rfl (lvP3 h)
theorem lvP5 (h : LvPre r W y C Q) : (lv5 C Q y).core.PC = BitVec.ofNat 64 (el0IrqLeave + 4 * 5) :=
  pc_add4 _ el0IrqLeave 4 5 rfl (lvP4 h)
theorem lvP6 (h : LvPre r W y C Q) : (lv6 C Q y).core.PC = BitVec.ofNat 64 (el0IrqLeave + 4 * 6) :=
  pc_add4 _ el0IrqLeave 5 6 rfl (lvP5 h)
theorem lvP7 (h : LvPre r W y C Q) : (lv7 C Q y).core.PC = BitVec.ofNat 64 (el0IrqLeave + 4 * 7) :=
  pc_add4 _ el0IrqLeave 6 7 rfl (lvP6 h)
theorem lvP8 (h : LvPre r W y C Q) : (lv8 C Q y).core.PC = BitVec.ofNat 64 (el0IrqLeave + 4 * 8) :=
  pc_add4 _ el0IrqLeave 7 8 rfl (lvP7 h)
theorem lvP9 (h : LvPre r W y C Q) : (lv9 C Q b y).core.PC = BitVec.ofNat 64 (el0IrqLeave + 4 * 9) :=
  pc_add4 (lv8 C Q y).core.PC el0IrqLeave 8 9 rfl (lvP8 h)
theorem lvP10 (h : LvPre r W y C Q) : (lv10 C Q b y).core.PC = BitVec.ofNat 64 (el0IrqLeave + 4 * 10) :=
  pc_add4 (lv9 C Q b y).core.PC el0IrqLeave 9 10 rfl (lvP9 h)
theorem lvP11 (h : LvPre r W y C Q) : (lv11 C Q b y).core.PC = BitVec.ofNat 64 (el0IrqLeave + 4 * 11) :=
  pc_add4 (lv10 C Q b y).core.PC el0IrqLeave 10 11 rfl (lvP10 h)
theorem lvP12 (h : LvPre r W y C Q) : (lv12 C Q b y).core.PC = BitVec.ofNat 64 (el0IrqLeave + 4 * 12) :=
  pc_add4 (lv11 C Q b y).core.PC el0IrqLeave 11 12 rfl (lvP11 h)
theorem lvP13 (h : LvPre r W y C Q) : (lv13 C Q b f y).core.PC = BitVec.ofNat 64 (el0IrqLeave + 4 * 13) :=
  pc_add4 (lv12 C Q b y).core.PC el0IrqLeave 12 13 rfl (lvP12 h)
theorem lvP14 (h : LvPre r W y C Q) : (lv14 C Q b f y).core.PC = BitVec.ofNat 64 (el0IrqLeave + 4 * 14) :=
  pc_add4 (lv13 C Q b f y).core.PC el0IrqLeave 13 14 rfl (lvP13 h)
theorem lvP15 (h : LvPre r W y C Q) : (lv15 C Q b f y).core.PC = BitVec.ofNat 64 (el0IrqLeave + 4 * 15) :=
  pc_add4 (lv14 C Q b f y).core.PC el0IrqLeave 14 15 rfl (lvP14 h)
theorem lvPN (h : LvPre r W y C Q) : (lvN C Q y).core.PC = BitVec.ofNat 64 (el0IrqLeave + 4 * 16) :=
  pc_jump (lv5 C Q y).core.PC (BitVec.ofNat 64 44) el0IrqLeave 5 el0IrqLeave 16 (lvP5 h) (by decide)

theorem next_excl (s : State) (t : Nat) (v : BitVec 64) (e : Option (BitVec 64 × Nat)) :
    ({ s.wX t v with excl := e } : State).next = { s.wX t v with excl := e, PC := s.PC + 4 } := by
  show ({ s.wX t v with excl := e, PC := (s.wX t v).PC + 4 } : State) = _
  rw [wX_PC]

theorem next_mem_excl (s : State) (m : BitVec 64 → BitVec 8) (t : Nat) (v : BitVec 64) (e : Option (BitVec 64 × Nat)) :
    ({ ({ s with mem := m } : State).wX t v with excl := e } : State).next =
      { ({ s with mem := m } : State).wX t v with excl := e, PC := s.PC + 4 } := by
  show ({ ({ s with mem := m } : State).wX t v with excl := e, PC := (({ s with mem := m } : State).wX t v).PC + 4 } : State) = _
  rw [wX_PC]

theorem next_daif (s : State) (v : Nat) : (s.setDAIF v).next = { s.setDAIF v with PC := s.PC + 4 } := rfl

theorem storeVal_zr (s : State) (n : Nat) : storeVal s 31 n = 0 := Nat.zero_mod _

theorem lv_slot (h : LvPre r W y C Q) :
    y.core.SP_EL1 + BitVec.ofNat 64 (2 ^ 64 - 16) = BitVec.ofNat 64 (C - 16) := by
  have hC : C < 2 ^ 64 := by have := h.c_lt; omega
  rw [h.sp]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hC,
    wrap_sub (2 ^ 64) C 16 hC h.c_ge (by decide), Nat.mod_eq_of_lt (by omega)]

theorem lv_slot_toNat (h : LvPre r W y C Q) : (BitVec.ofNat 64 (C - 16)).toNat = C - 16 :=
  toNat_ofNat_lt (by have := h.c_lt; omega)

theorem lv_slot_al (h : LvPre r W y C Q) : (BitVec.ofNat 64 (C - 16)).toNat % 8 = 0 := by
  rw [lv_slot_toNat h]
  have := h.c_al
  have := h.c_ge
  omega

theorem lv_slot_in (h : LvPre r W y C Q) : scW (C - 16) (BitVec.ofNat 64 (C - 16)).toNat := by
  rw [lv_slot_toNat h]
  exact ⟨Nat.le_refl _, by omega⟩

theorem lv_tp (y : XState) : y.core.sys.TPIDR_EL1 + BitVec.ofNat 64 8 = BitVec.ofNat 64 (y.core.sys.TPIDR_EL1.toNat + 8) := by
  rw [← ofNat_add_ofNat, BitVec.ofNat_toNat]

/-- `PerCpu::current` read after the push: the push is elsewhere. -/
theorem lv_cur (h : LvPre r W y C Q) : readLE (lvM1 C y) (BitVec.ofNat 64 (y.core.sys.TPIDR_EL1.toNat + 8)) 8 = Q := by
  unfold lvM1
  rw [readLE_writeLE_disj y.core.mem (C - 16) (y.core.rX 30).toNat 8 (y.core.sys.TPIDR_EL1.toNat + 8) 8
    (by have := h.c_lt; omega) h.tp_lt (by
    by_cases e : y.core.sys.TPIDR_EL1.toNat + 8 + 8 ≤ C - 16
    · exact Or.inl e
    · refine Or.inr ?_
      by_cases e2 : C - 16 + 8 ≤ y.core.sys.TPIDR_EL1.toNat + 8
      · exact e2
      · exfalso
        by_cases e3 : C - 16 ≤ y.core.sys.TPIDR_EL1.toNat + 8
        · exact h.cur_sc (y.core.sys.TPIDR_EL1.toNat + 8) (Nat.le_refl _) (by omega) ⟨e3, by omega⟩
        · exact h.cur_sc (C - 16) (by omega) (by omega) ⟨Nat.le_refl _, by omega⟩)]
  exact h.cur

/-- The `user_interrupt` byte read after the push. -/
theorem lv_ui (h : LvPre r W y C Q) : readLE (lvM1 C y) (BitVec.ofNat 64 (Q + 0xc2)) 1 = lvByte y Q := by
  unfold lvM1 lvByte
  rw [readLE_writeLE_disj y.core.mem (C - 16) (y.core.rX 30).toNat 8 (Q + 0xc2) 1 (by have := h.c_lt; omega) (by have := h.q_lt; omega) (by
    by_cases e : Q + 0xc2 + 1 ≤ C - 16
    · exact Or.inl e
    · refine Or.inr ?_
      by_cases e2 : C - 16 + 8 ≤ Q + 0xc2
      · exact e2
      · exact absurd ⟨by omega, by omega⟩ h.ui_sc)]

/-- The pushed `x30` read back before the pop. -/
theorem lv_pop (h : LvPre r W y C Q) : readLE (lvM2 C Q y) (BitVec.ofNat 64 (C - 16)) 8 = (y.core.rX 30).toNat := by
  unfold lvM2
  rw [readLE_writeLE_disj (lvM1 C y) (Q + 0xc2) 0 1 (C - 16) 8 (by have := h.q_lt; omega) (by have := h.c_lt; omega) (by
    by_cases e : C - 16 + 8 ≤ Q + 0xc2
    · exact Or.inl e
    · refine Or.inr ?_
      by_cases e2 : Q + 0xc2 + 1 ≤ C - 16
      · exact e2
      · exact absurd ⟨by omega, by omega⟩ h.ui_sc)]
  unfold lvM1
  rw [readLE_writeLE_same _ _ _ _ (by decide)]
  exact Nat.mod_eq_of_lt (y.core.rX 30).isLt

theorem lv1_x (i : Nat) : (lv1 C y).core.rX i = y.core.rX i := rfl
theorem lv4_x9 : (lv4 C y).core.rX 9 = y.core.sys.TPIDR_EL1 := by
  show ((lv3 C y).core.wX 9 (lv3 C y).core.sys.TPIDR_EL1).rX 9 = _
  rw [rX_wX_same _ _ _ (by decide)]
  rfl
theorem lv5_x9 : (lv5 C Q y).core.rX 9 = BitVec.ofNat 64 Q := by
  show ((lv4 C y).core.wX 9 (BitVec.ofNat 64 Q)).rX 9 = _
  rw [rX_wX_same _ _ _ (by decide)]
theorem lv6_x9 : (lv6 C Q y).core.rX 9 = BitVec.ofNat 64 Q := by
  show ((lv4 C y).core.wX 9 (BitVec.ofNat 64 Q)).rX 9 = _
  rw [rX_wX_same _ _ _ (by decide)]
theorem lv8_x9 : (lv8 C Q y).core.rX 9 = BitVec.ofNat 64 (Q + 0xc2) := by
  show ((lv6 C Q y).core.wX 9 ((lv6 C Q y).core.rX 9 + BitVec.ofNat 64 194)).rX 9 = _
  rw [rX_wX_same _ _ _ (by decide), lv6_x9, ofNat_add_ofNat]
theorem lv9_x9 : (lv9 C Q b y).core.rX 9 = BitVec.ofNat 64 (Q + 0xc2) := by
  show ((lv8 C Q y).core.wX 10 (BitVec.ofNat 64 b)).rX 9 = _
  rw [rX_wX_ne _ _ _ _ (by decide), lv8_x9]
theorem lv12_x10 : (lv12 C Q b y).core.rX 10 = BitVec.ofNat 64 b := by
  show ((({ (lv9 C Q b y).core with mem := lvM2 C Q y } : State).wX 11 (BitVec.ofNat 64 0))).rX 10 = _
  rw [rX_wX_ne _ _ _ _ (by decide)]
  show ((lv8 C Q y).core.wX 10 (BitVec.ofNat 64 b)).rX 10 = _
  rw [rX_wX_same _ _ _ (by decide)]
theorem lv11_x11 : (lv11 C Q b y).core.rX 11 = BitVec.ofNat 64 0 := by
  show ((({ (lv9 C Q b y).core with mem := lvM2 C Q y } : State).wX 11 (BitVec.ofNat 64 0))).rX 11 = _
  rw [rX_wX_same _ _ _ (by decide)]
theorem lv11_x8 : (lv11 C Q b y).core.rX 8 = BitVec.ofNat 64 (y.core.daifBits * 2 ^ 6) := by
  show ((({ (lv9 C Q b y).core with mem := lvM2 C Q y } : State).wX 11 (BitVec.ofNat 64 0))).rX 8 = _
  rw [rX_wX_ne _ _ _ _ (by decide)]
  show ((lv8 C Q y).core.wX 10 (BitVec.ofNat 64 b)).rX 8 = _
  rw [rX_wX_ne _ _ _ _ (by decide)]
  show ((lv6 C Q y).core.wX 9 ((lv6 C Q y).core.rX 9 + BitVec.ofNat 64 194)).rX 8 = _
  rw [rX_wX_ne _ _ _ _ (by decide)]
  show ((lv4 C y).core.wX 9 (BitVec.ofNat 64 Q)).rX 8 = _
  rw [rX_wX_ne _ _ _ _ (by decide)]
  show ((lv3 C y).core.wX 9 (lv3 C y).core.sys.TPIDR_EL1).rX 8 = _
  rw [rX_wX_ne _ _ _ _ (by decide)]
  show ((lv1 C y).core.wX 8 (BitVec.ofNat 64 ((lv1 C y).core.daifBits * 2 ^ 6))).rX 8 = _
  rw [rX_wX_same _ _ _ (by decide)]
  rfl

theorem lv_el (h : LvPre r W y C Q) {s : State} (hs : s.PSTATE.EL = y.core.PSTATE.EL) : s.PSTATE.EL = .EL1 :=
  hs.trans h.at0.el
theorem lv_spsel (h : LvPre r W y C Q) {s : State} (hs : s.PSTATE.SPSel = y.core.PSTATE.SPSel) :
    s.PSTATE.SPSel = true := hs.trans h.at0.spsel

theorem lvS0 (h : LvPre r W y C Q) : xstep y = .normal (lv1 C y) :=
  xstep_exec y 0xf81f0ffe (.LDST .STORE 3 false 64 30 31 (.imm (BitVec.ofNat 64 (2 ^ 64 - 16)) true false) false) (lv1 C y).core
    (code_fetch h.at0.code (lvC0 h) 0 (by decide) 0xf81f0ffe rfl (lvP0 h)) h.at0.il rfl rfl
    (exec_strPre (translate y.core) y.core 30 _ _ h.at0.el h.at0.spsel (lv_slot h) (lv_slot_al h)
      (ctx_tr (lvC0 h) (h.wr_sc _ (lv_slot_in h))))

theorem lvS1 (h : LvPre r W y C Q) : xstep (lv1 C y) = .normal (lv2 C y) :=
  xstep_exec (lv1 C y) 0xd53b4228 (.MRS 8 (sreg 3 3 4 2 1)) (lv2 C y).core
    (code_fetch h.at0.code (lvC1 h) 1 (by decide) 0xd53b4228 rfl (lvP1 h)) h.at0.il rfl rfl
    ((exec_mrs (translate (lv1 C y).core) (lv1 C y).core 8 (sreg 3 3 4 2 1) _ (lv_el h rfl) rfl).trans
      (congrArg Res.ok (next_wX _ _ _)))

theorem lvS2 (h : LvPre r W y C Q) : xstep (lv2 C y) = .normal (lv3 C y) :=
  xstep_exec (lv2 C y) 0xd50342df (.MSR_IMM .DAIFSet 2) (lv3 C y).core
    (code_fetch h.at0.code (lvC2 h) 2 (by decide) 0xd50342df rfl (lvP2 h)) h.at0.il rfl rfl
    (exec_daifSet (translate (lv2 C y).core) (lv2 C y).core 2 (lv_el h rfl))

theorem lvS3 (h : LvPre r W y C Q) : xstep (lv3 C y) = .normal (lv4 C y) :=
  xstep_exec (lv3 C y) 0xd538d089 (.MRS 9 0xc684) (lv4 C y).core
    (code_fetch h.at0.code (lvC3 h) 3 (by decide) 0xd538d089 rfl (lvP3 h)) h.at0.il rfl rfl
    ((exec_mrs (translate (lv3 C y).core) (lv3 C y).core 9 0xc684 _ (lv_el h rfl) rfl).trans
      (congrArg Res.ok (next_wX _ _ _)))

theorem lvS4 (h : LvPre r W y C Q) : xstep (lv4 C y) = .normal (lv5 C Q y) :=
  xstep_exec (lv4 C y) 0xf9400529 (.LDST .LOAD 3 false 64 9 9 (.imm (BitVec.ofNat 64 8) false false) false) (lv5 C Q y).core
    (code_fetch h.at0.code (lvC4 h) 4 (by decide) 0xf9400529 rfl (lvP4 h)) h.at0.il rfl rfl
    (by
      have e := exec_ldr_self (translate (lv4 C y).core) (lv4 C y).core 9 (BitVec.ofNat 64 8)
        (BitVec.ofNat 64 (y.core.sys.TPIDR_EL1.toNat + 8))
        (by rw [rXSP_lt _ 9 (by decide), lv4_x9]; exact lv_tp y)
        (by rw [toNat_ofNat_lt (by have := h.tp_lt; omega)]; have := h.tp_al; omega)
        (ctx_tr (lvC4 h) h.rd_cur)
      rw [e]
      show Res.ok ((lv4 C y).core.wX 9 (BitVec.ofNat 64 (readLE (lvM1 C y) (BitVec.ofNat 64 (y.core.sys.TPIDR_EL1.toNat + 8)) 8))).next = _
      rw [lv_cur h, next_wX]
      rfl)

theorem lvS5 (h : LvPre r W y C Q) (hq : Q ≠ 0) : xstep (lv5 C Q y) = .normal (lv6 C Q y) :=
  xstep_exec (lv5 C Q y) 0xb4000169 (.CBZ true false 9 (BitVec.ofNat 64 44)) (lv6 C Q y).core
    (code_fetch h.at0.code (lvC5 h) 5 (by decide) 0xb4000169 rfl (lvP5 h)) h.at0.il rfl rfl
    (exec_cbzX_ne (translate (lv5 C Q y).core) (lv5 C Q y).core 9 (BitVec.ofNat 64 44)
      (by rw [lv5_x9, toNat_ofNat_lt (by have := h.q_lt; omega)]; exact hq))

theorem lvS5N (h : LvPre r W y C Q) (hq : Q = 0) : xstep (lv5 C Q y) = .normal (lvN C Q y) :=
  xstep_exec (lv5 C Q y) 0xb4000169 (.CBZ true false 9 (BitVec.ofNat 64 44)) (lvN C Q y).core
    (code_fetch h.at0.code (lvC5 h) 5 (by decide) 0xb4000169 rfl (lvP5 h)) h.at0.il rfl rfl
    (exec_cbzX_zero (translate (lv5 C Q y).core) (lv5 C Q y).core 9 (BitVec.ofNat 64 44)
      (by rw [lv5_x9, hq]; rfl))

theorem lvS6 (h : LvPre r W y C Q) : xstep (lv6 C Q y) = .normal (lv7 C Q y) :=
  xstep_exec (lv6 C Q y) 0x91030929 (.ADD_SUB_IMM true false false 9 9 (BitVec.ofNat 64 194)) (lv7 C Q y).core
    (code_fetch h.at0.code (lvC6 h) 6 (by decide) 0x91030929 rfl (lvP6 h)) h.at0.il rfl rfl
    ((exec_addImm (translate (lv6 C Q y).core) (lv6 C Q y).core 9 9 (BitVec.ofNat 64 194) (by decide) (by decide)).trans
      (congrArg Res.ok (next_wX _ _ _)))

theorem lvS7 (h : LvPre r W y C Q) : xstep (lv7 C Q y) = .normal (lv8 C Q y) :=
  xstep_exec (lv7 C Q y) 0xd503201f .NOP (lv8 C Q y).core
    (code_fetch h.at0.code (lvC7 h) 7 (by decide) 0xd503201f rfl (lvP7 h)) h.at0.il rfl rfl
    (exec_nop (translate (lv7 C Q y).core) (lv7 C Q y).core)

theorem lvS8 (h : LvPre r W y C Q) (hb : lvByte y Q = b) : xstep (lv8 C Q y) = .normal (lv9 C Q b y) :=
  xstep_exec (lv8 C Q y) 0x085ffd2a (.LDXR 0 10 9) (lv9 C Q b y).core
    (code_fetch h.at0.code (lvC8 h) 8 (by decide) 0x085ffd2a rfl (lvP8 h)) h.at0.il rfl rfl
    (by
      rw [exec_ldxrb (translate (lv8 C Q y).core) (lv8 C Q y).core 10 9 _ (by decide) lv8_x9 (ctx_tr (lvC8 h) h.rd_ui)]
      show Res.ok ({ (lv8 C Q y).core.wX 10 (BitVec.ofNat 64 (readLE (lvM1 C y) (BitVec.ofNat 64 (Q + 0xc2)) 1)) with
        excl := .some (BitVec.ofNat 64 (Q + 0xc2), 1) } : State).next = _
      rw [lv_ui h, hb, next_excl]
      rfl)

theorem lvS9 (h : LvPre r W y C Q) : xstep (lv9 C Q b y) = .normal (lv10 C Q b y) :=
  xstep_exec (lv9 C Q b y) 0x080bfd3f (.STXR 0 11 31 9) (lv10 C Q b y).core
    (code_fetch h.at0.code (lvC9 h) 9 (by decide) 0x080bfd3f rfl (lvP9 h)) h.at0.il rfl rfl
    ((exec_stxrb (translate (lv9 C Q b y).core) (lv9 C Q b y).core 11 31 9 _ (by decide) lv9_x9 rfl
      (ctx_tr (lvC9 h) h.wr_ui)).trans (by rw [storeVal_zr, next_mem_excl]; rfl))

theorem lvS10 (h : LvPre r W y C Q) : xstep (lv10 C Q b y) = .normal (lv11 C Q b y) :=
  xstep_exec (lv10 C Q b y) 0x35ffffcb (.CBZ false true 11 (BitVec.ofNat 64 (2 ^ 64 - 8))) (lv11 C Q b y).core
    (code_fetch h.at0.code (lvC10 h) 10 (by decide) 0x35ffffcb rfl (lvP10 h)) h.at0.il rfl rfl
    (exec_cbnzW_zero (translate (lv10 C Q b y).core) (lv10 C Q b y).core 11 _ (by
      show (trunc false ((lv11 C Q b y).core.rX 11)).toNat = 0
      rw [lv11_x11]
      rfl))

theorem lvS11 (h : LvPre r W y C Q) : xstep (lv11 C Q b y) = .normal (lv12 C Q b y) :=
  xstep_exec (lv11 C Q b y) 0xd51b4228 (.MSR_REG (sreg 3 3 4 2 1) 8) (lv12 C Q b y).core
    (code_fetch h.at0.code (lvC11 h) 11 (by decide) 0xd51b4228 rfl (lvP11 h)) h.at0.il rfl rfl
    ((exec_msr (translate (lv11 C Q b y).core) (lv11 C Q b y).core _ 8 (sreg 3 3 4 2 1) (lv_el h rfl) rfl).trans
      (by rw [next_daif]; rfl))

theorem lvS12 (h : LvPre r W y C Q) (hf : f = lvFlags b) : xstep (lv12 C Q b y) = .normal (lv13 C Q b f y) :=
  xstep_exec (lv12 C Q b y) 0x7100015f (.ADD_SUB_IMM false true true 31 10 (BitVec.ofNat 64 0)) (lv13 C Q b f y).core
    (code_fetch h.at0.code (lvC12 h) 12 (by decide) 0x7100015f rfl (lvP12 h)) h.at0.il rfl rfl
    (by
      rw [exec_cmpW (translate (lv12 C Q b y).core) (lv12 C Q b y).core 10 _ (by decide), lv12_x10, hf]
      rfl)

theorem lvS13 (h : LvPre r W y C Q) : xstep (lv13 C Q b f y) = .normal (lv14 C Q b f y) :=
  xstep_exec (lv13 C Q b f y) 0x1a9f07e0 (.CSEL false false true 0 31 31 0) (lv14 C Q b f y).core
    (code_fetch h.at0.code (lvC13 h) 13 (by decide) 0x1a9f07e0 rfl (lvP13 h)) h.at0.il rfl rfl
    ((exec_csetNe (translate (lv13 C Q b f y).core) (lv13 C Q b f y).core 0).trans (congrArg Res.ok (next_wX _ _ _)))

theorem lv14_sp : (lv14 C Q b f y).core.SP_EL1 = BitVec.ofNat 64 (C - 16) := rfl

theorem lvS14 (h : LvPre r W y C Q) : xstep (lv14 C Q b f y) = .normal (lv15 C Q b f y) :=
  xstep_exec (lv14 C Q b f y) 0xf84107fe (.LDST .LOAD 3 false 64 30 31 (.imm (BitVec.ofNat 64 16) true true) false)
    (lv15 C Q b f y).core
    (code_fetch h.at0.code (lvC14 h) 14 (by decide) 0xf84107fe rfl (lvP14 h)) h.at0.il rfl rfl
    (exec_ldrPost (translate (lv14 C Q b f y).core) (lv14 C Q b f y).core 30 (BitVec.ofNat 64 16) _ (by decide)
      (lv_el h rfl) (lv_spsel h rfl) (by rw [lv14_sp]; exact lv_slot_al h)
      (by rw [lv14_sp]; exact ctx_tr (lvC14 h) (h.rd_sc _ (lv_slot_in h))) (by rw [lv14_sp]; exact lv_pop h))

theorem lvS15 (h : LvPre r W y C Q) : xstep (lv15 C Q b f y) = .normal (lv16 C Q b f y) :=
  xstep_exec (lv15 C Q b f y) 0xd65f03c0 (.BRANCH_REG .RET 30) (lv16 C Q b f y).core
    (code_fetch h.at0.code (lvC15 h) 15 (by decide) 0xd65f03c0 rfl (lvP15 h)) h.at0.il rfl rfl
    (exec_ret (translate (lv15 C Q b f y).core) (lv15 C Q b f y).core)

/-- The 16 instructions of `el0_irq_leave`'s return path. -/
theorem lv_steps (h : LvPre r W y C Q) (hq : Q ≠ 0) :
    xrun 16 y = .normal (lv16 C Q (lvByte y Q) (lvFlags (lvByte y Q)) y) :=
  (xrun_succ_of_step 15 (lvS0 h)).trans ((xrun_succ_of_step 14 (lvS1 h)).trans ((xrun_succ_of_step 13 (lvS2 h)).trans
  ((xrun_succ_of_step 12 (lvS3 h)).trans ((xrun_succ_of_step 11 (lvS4 h)).trans ((xrun_succ_of_step 10 (lvS5 h hq)).trans
  ((xrun_succ_of_step 9 (lvS6 h)).trans ((xrun_succ_of_step 8 (lvS7 h)).trans ((xrun_succ_of_step 7 (lvS8 h rfl)).trans
  ((xrun_succ_of_step 6 (lvS9 h)).trans ((xrun_succ_of_step 5 (lvS10 h)).trans ((xrun_succ_of_step 4 (lvS11 h)).trans
  ((xrun_succ_of_step 3 (lvS12 h rfl)).trans ((xrun_succ_of_step 2 (lvS13 h)).trans ((xrun_succ_of_step 1 (lvS14 h)).trans
  ((xrun_succ_of_step 0 (lvS15 h)).trans (xrun_zero _))))))))))))))))

/-- `PerCpu::current` is `None`: `cbz` goes to the `expect_failed` path
(word 16) after 6 steps. -/
theorem lv_panic (h : LvPre r W y C Q) (hq : Q = 0) :
    xrun 6 y = .normal (lvN C Q y) ∧ (lvN C Q y).core.PC = BitVec.ofNat 64 (el0IrqLeave + 4 * 16) :=
  ⟨(xrun_succ_of_step 5 (lvS0 h)).trans ((xrun_succ_of_step 4 (lvS1 h)).trans ((xrun_succ_of_step 3 (lvS2 h)).trans
    ((xrun_succ_of_step 2 (lvS3 h)).trans ((xrun_succ_of_step 1 (lvS4 h)).trans
    ((xrun_succ_of_step 0 (lvS5N h hq)).trans (xrun_zero _)))))), lvPN h⟩

theorem lv1_core : (lv1 C y).core =
    { y.core with mem := writeLE y.core.mem (BitVec.ofNat 64 (C - 16)) (y.core.rX 30).toNat 8,
      SP_EL1 := BitVec.ofNat 64 (C - 16), PC := y.core.PC + 4 } := rfl
theorem lv2_core : (lv2 C y).core =
    { (lv1 C y).core.wX 8 (BitVec.ofNat 64 ((lv1 C y).core.daifBits * 2 ^ 6)) with PC := (lv1 C y).core.PC + 4 } := rfl
theorem lv3_core : (lv3 C y).core =
    { (lv2 C y).core.setDAIF ((lv2 C y).core.daifBits ||| 2) with PC := (lv2 C y).core.PC + 4 } := rfl
theorem lv4_core : (lv4 C y).core = { (lv3 C y).core.wX 9 (lv3 C y).core.sys.TPIDR_EL1 with PC := (lv3 C y).core.PC + 4 } := rfl
theorem lv5_core : (lv5 C Q y).core = { (lv4 C y).core.wX 9 (BitVec.ofNat 64 Q) with PC := (lv4 C y).core.PC + 4 } := rfl
theorem lv6_core : (lv6 C Q y).core = { (lv5 C Q y).core with PC := (lv5 C Q y).core.PC + 4 } := rfl
theorem lv7_core : (lv7 C Q y).core =
    { (lv6 C Q y).core.wX 9 ((lv6 C Q y).core.rX 9 + BitVec.ofNat 64 194) with PC := (lv6 C Q y).core.PC + 4 } := rfl
theorem lv8_core : (lv8 C Q y).core = { (lv7 C Q y).core with PC := (lv7 C Q y).core.PC + 4 } := rfl
theorem lv9_core : (lv9 C Q b y).core =
    { (lv8 C Q y).core.wX 10 (BitVec.ofNat 64 b) with excl := .some (BitVec.ofNat 64 (Q + 0xc2), 1),
      PC := (lv8 C Q y).core.PC + 4 } := rfl
theorem lv10_core : (lv10 C Q b y).core =
    { ({ (lv9 C Q b y).core with mem := writeLE (lv9 C Q b y).core.mem (BitVec.ofNat 64 (Q + 0xc2)) 0 1 } : State).wX 11
      (BitVec.ofNat 64 0) with excl := .none, PC := (lv9 C Q b y).core.PC + 4 } := rfl
theorem lv11_core : (lv11 C Q b y).core = { (lv10 C Q b y).core with PC := (lv10 C Q b y).core.PC + 4 } := rfl
theorem lv12_core : (lv12 C Q b y).core =
    { (lv11 C Q b y).core.setDAIF (fld ((lv11 C Q b y).core.rX 8) 6 4) with PC := (lv11 C Q b y).core.PC + 4 } := rfl
theorem lv13_core : (lv13 C Q b f y).core = { (lv12 C Q b y).core.setNZCV f with PC := (lv12 C Q b y).core.PC + 4 } := rfl

theorem rX_excl_pc (s : State) (e : Option (BitVec 64 × Nat)) (p : BitVec 64) (n : Nat) :
    ({ s with excl := e, PC := p }).rX n = s.rX n := rfl
theorem rX_mem (s : State) (m : BitVec 64 → BitVec 8) (n : Nat) : ({ s with mem := m }).rX n = s.rX n := rfl
theorem rX_daif (s : State) (v : Nat) (n : Nat) : (s.setDAIF v).rX n = s.rX n := rfl
theorem rX_mem_sp_pc (s : State) (m : BitVec 64 → BitVec 8) (a p : BitVec 64) (n : Nat) :
    ({ s with mem := m, SP_EL1 := a, PC := p }).rX n = s.rX n := rfl

theorem lv14_core : (lv14 C Q b f y).core =
    { (lv13 C Q b f y).core.wX 0 (BitVec.ofNat 64 (if (lv13 C Q b f y).core.PSTATE.Z then 0 else 1)) with
      PC := (lv13 C Q b f y).core.PC + 4 } := rfl
theorem lv15_core : (lv15 C Q b f y).core =
    { (lv14 C Q b f y).core.wX 30 (BitVec.ofNat 64 (y.core.rX 30).toNat) with
      SP_EL1 := (lv14 C Q b f y).core.SP_EL1 + BitVec.ofNat 64 16, PC := (lv14 C Q b f y).core.PC + 4 } := rfl
theorem lv16_core : (lv16 C Q b f y).core = { (lv15 C Q b f y).core with PC := (lv15 C Q b f y).core.rX 30 } := rfl
theorem lv13_z : (lv13 C Q b f y).core.PSTATE.Z = f.z := rfl

theorem rX_sp_pc (s : State) (a p : BitVec 64) (n : Nat) : ({ s with SP_EL1 := a, PC := p }).rX n = s.rX n := rfl
theorem rX_next (s : State) (n : Nat) : s.next.rX n = s.rX n := rfl

theorem lv16_x (i : Nat) (h0 : i ≠ 0) (h8 : i ≠ 8) (h9 : i ≠ 9) (h10 : i ≠ 10) (h11 : i ≠ 11) (h30 : i ≠ 30) :
    (lv16 C Q b f y).core.rX i = y.core.rX i := by
  rw [lv16_core, rX_pc, lv15_core, rX_sp_pc, rX_wX_ne _ _ _ _ h30, lv14_core, rX_pc, rX_wX_ne _ _ _ _ h0, lv13_core,
    rX_pc, rX_nzcv, lv12_core, rX_pc, rX_daif, lv11_core, rX_pc, lv10_core, rX_excl_pc, rX_wX_ne _ _ _ _ h11, rX_mem,
    lv9_core, rX_excl_pc, rX_wX_ne _ _ _ _ h10, lv8_core, rX_pc, lv7_core, rX_pc, rX_wX_ne _ _ _ _ h9, lv6_core, rX_pc,
    lv5_core, rX_pc, rX_wX_ne _ _ _ _ h9, lv4_core, rX_pc, rX_wX_ne _ _ _ _ h9, lv3_core, rX_pc, rX_daif, lv2_core,
    rX_pc, rX_wX_ne _ _ _ _ h8, lv1_core, rX_mem_sp_pc]


theorem lv16_x30 : (lv16 C Q b f y).core.rX 30 = y.core.rX 30 := by
  rw [lv16_core, rX_pc, lv15_core, rX_sp_pc, rX_wX_same _ _ _ (by decide), BitVec.ofNat_toNat]

theorem lv16_x0 : (lv16 C Q b f y).core.rX 0 = BitVec.ofNat 64 (if f.z then 0 else 1) := by
  rw [lv16_core, rX_pc, lv15_core, rX_sp_pc, rX_wX_ne _ _ _ _ (by decide), lv14_core, rX_pc,
    rX_wX_same _ _ _ (by decide), lv13_z]

theorem lv16_pc : (lv16 C Q b f y).core.PC = y.core.rX 30 := by
  rw [lv16_core, pc_pc, lv15_core, rX_sp_pc, rX_wX_same _ _ _ (by decide), BitVec.ofNat_toNat]

theorem lv16_sp (h : LvPre r W y C Q) : (lv16 C Q b f y).core.SP_EL1 = y.core.SP_EL1 := by
  show BitVec.ofNat 64 (C - 16) + BitVec.ofNat 64 16 = _
  rw [ofNat_add_ofNat, Nat.sub_add_cancel h.c_ge, h.sp]

theorem lv16_sys : (lv16 C Q b f y).core.sys = y.core.sys := rfl
theorem lv16_tlb : (lv16 C Q b f y).core.tlb = y.core.tlb := rfl
theorem lv16_sp0 : (lv16 C Q b f y).core.SP_EL0 = y.core.SP_EL0 := rfl
theorem lv16_V : (lv16 C Q b f y).V = y.V := rfl
theorem lv16_el : (lv16 C Q b f y).core.PSTATE.EL = y.core.PSTATE.EL := rfl
theorem lv16_spsel : (lv16 C Q b f y).core.PSTATE.SPSel = y.core.PSTATE.SPSel := rfl
theorem lv16_il : (lv16 C Q b f y).core.PSTATE.IL = y.core.PSTATE.IL := rfl

/-- The 4-bit `DAIF` value `mrs Xt, DAIF` reads, back through `msr DAIF`. -/
theorem daif_back (d a i f : Bool) :
    nbit (fld (BitVec.ofNat 64 ((8 * b2n d + 4 * b2n a + 2 * b2n i + b2n f) * 2 ^ 6)) 6 4) 3 = d ∧
    nbit (fld (BitVec.ofNat 64 ((8 * b2n d + 4 * b2n a + 2 * b2n i + b2n f) * 2 ^ 6)) 6 4) 2 = a ∧
    nbit (fld (BitVec.ofNat 64 ((8 * b2n d + 4 * b2n a + 2 * b2n i + b2n f) * 2 ^ 6)) 6 4) 1 = i ∧
    nbit (fld (BitVec.ofNat 64 ((8 * b2n d + 4 * b2n a + 2 * b2n i + b2n f) * 2 ^ 6)) 6 4) 0 = f := by
  cases d <;> cases a <;> cases i <;> cases f <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- `DAIF` is restored. -/
theorem lv16_daif : (lv16 C Q b f y).core.PSTATE.D = y.core.PSTATE.D ∧ (lv16 C Q b f y).core.PSTATE.A = y.core.PSTATE.A ∧
    (lv16 C Q b f y).core.PSTATE.I = y.core.PSTATE.I ∧ (lv16 C Q b f y).core.PSTATE.F = y.core.PSTATE.F := by
  have e : ∀ k, nbit (fld ((lv11 C Q b y).core.rX 8) 6 4) k =
      nbit (fld (BitVec.ofNat 64 ((8 * b2n y.core.PSTATE.D + 4 * b2n y.core.PSTATE.A + 2 * b2n y.core.PSTATE.I +
        b2n y.core.PSTATE.F) * 2 ^ 6)) 6 4) k := by
    intro k
    rw [lv11_x8]
    rfl
  obtain ⟨d1, d2, d3, d4⟩ := daif_back y.core.PSTATE.D y.core.PSTATE.A y.core.PSTATE.I y.core.PSTATE.F
  exact ⟨(e 3).trans d1, (e 2).trans d2, (e 1).trans d3, (e 0).trans d4⟩

/-- `cmp w10, #0` on a byte: `Z` is set exactly when it is 0. -/
theorem lvFlags_z (b : Nat) (hb : b < 256) : (lvFlags b).z = decide (b = 0) := by
  have e1 : BitVec.setWidth 32 (~~~(BitVec.ofNat 64 0)) = ~~~(0 : BitVec 32) := by decide
  show (BitVec.adc (BitVec.setWidth 32 (trunc false (BitVec.ofNat 64 b))) (BitVec.setWidth 32 (~~~(BitVec.ofNat 64 0)))
    true).2.z = _
  rw [e1, BitVec.adc_sub_z]
  have e2 : (BitVec.setWidth 32 (trunc false (BitVec.ofNat 64 b))).toNat = b := by
    show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 b)))).toNat = b
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth, toNat_ofNat_lt (by omega),
      Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega)]
  by_cases hb0 : b = 0
  · rw [decide_eq_true hb0, decide_eq_true (BitVec.eq_of_toNat_eq (e2.trans (hb0.trans rfl)))]
  · rw [decide_eq_false hb0, decide_eq_false (fun e => hb0 (e2.symm.trans (congrArg BitVec.toNat e)))]

/-- What `el0_irq_leave` leaves, called in `y`: back at `x30` with
`w0 = (byte ≠ 0)`, the byte cleared, the pushed slot below `SP` written
(`lvM2`), `x8`–`x11` written and every other general register, `SP`,
`SP_EL0`, the system registers, `PSTATE` (but for `NZCV`), the TLB and the
SIMD&FP registers as at the call. -/
structure LvOut (y z : XState) (C Q : Nat) : Prop where
  pc : z.core.PC = y.core.rX 30
  x0 : z.core.rX 0 = BitVec.ofNat 64 (if lvByte y Q = 0 then 0 else 1)
  x : ∀ i, i ≠ 0 → i ≠ 8 → i ≠ 9 → i ≠ 10 → i ≠ 11 → z.core.rX i = y.core.rX i
  sp : z.core.SP_EL1 = y.core.SP_EL1
  sp0 : z.core.SP_EL0 = y.core.SP_EL0
  sys : z.core.sys = y.core.sys
  mem : z.core.mem = lvM2 C Q y
  tlb : z.core.tlb = y.core.tlb
  el : z.core.PSTATE.EL = y.core.PSTATE.EL
  spsel : z.core.PSTATE.SPSel = y.core.PSTATE.SPSel
  il : z.core.PSTATE.IL = y.core.PSTATE.IL
  daif : z.core.PSTATE.D = y.core.PSTATE.D ∧ z.core.PSTATE.A = y.core.PSTATE.A ∧ z.core.PSTATE.I = y.core.PSTATE.I ∧
    z.core.PSTATE.F = y.core.PSTATE.F
  V : z.V = y.V

theorem lvByte_lt (y : XState) (Q : Nat) : lvByte y Q < 256 := readLE_lt _ 1 _

/-- **`el0_irq_leave` on its bytes**: with `PerCpu::current` non-null,
16 steps return to `x30` with `w0 = 1` exactly when the current `Tcb`'s
`user_interrupt` byte was set, the byte cleared, and only `x8`–`x11`,
`NZCV` and the 16 bytes below `SP` (the pushed `x30`) written; the path's
translation context is kept (`Ctx r W`). -/
theorem lv_run (h : LvPre r W y C Q) (hq : Q ≠ 0) :
    ∃ z, xrun 16 y = .normal z ∧ LvOut y z C Q ∧ Ctx r W z.core := by
  refine ⟨_, lv_steps h hq, ⟨lv16_pc, ?_, fun i h0 h8 h9 h10 h11 => ?_, lv16_sp h, lv16_sp0, lv16_sys,
    rfl, lv16_tlb, lv16_el, lv16_spsel, lv16_il, lv16_daif, lv16_V⟩, lvC16 h⟩
  · rw [lv16_x0, lvFlags_z _ (lvByte_lt y Q)]
    by_cases e : lvByte y Q = 0
    · rw [decide_eq_true e, if_pos e]
      rfl
    · rw [decide_eq_false e, if_neg e]
      rfl
  · by_cases h30 : i = 30
    · rw [h30]
      exact lv16_x30
    · exact lv16_x i h0 h8 h9 h10 h11 h30

end

/-- **`el0_irq_leave`: the binary agrees with its translation.** If the
translation (`User.el0_irq_leave`: `take_user_interrupt`, the current
thread's `user_interrupt` swapped with `false`) returns `b` and the
state `st'`, and memory holds `PerCpu::current` as the pointer `Q` to the
current `Tcb` `t` and its `user_interrupt` as a byte at `Q + 0xc2`
(rustc's layout, `ASSUMPTIONS.md`), then the binary returns `w0 = b` and
leaves the byte encoding `st'`'s `user_interrupt` (cleared). -/
theorem el0_irq_leave_bin {r : State} {W : Nat → Prop} {y : XState} {C Q : Nat} (c : User.Ctx) (st st' : User.St)
    (b : Bool) (t : UInt64) (h : LvPre r W y C Q) (hres : User.el0_irq_leave c st = .ok (b, st'))
    (hcur : st.PerCpu_current c.sched.percpu.TPIDR_EL1 = .some t) (hQ0 : Q ≠ 0)
    (hlay : lvByte y Q = if st.Tcb_user_interrupt t then 1 else 0) :
    ∃ z, xrun 16 y = .normal z ∧ LvOut y z C Q ∧ z.core.rX 0 = BitVec.ofNat 64 (if b then 1 else 0) ∧
      readLE z.core.mem (BitVec.ofNat 64 (Q + 0xc2)) 1 = (if st'.Tcb_user_interrupt t then 1 else 0) := by
  obtain ⟨t', ht', hb, hs⟩ := El1Rust.el0_irq_leave_ok hres
  have et : t' = t := by
    rw [hcur] at ht'
    cases ht'
    rfl
  rw [et] at hb hs
  obtain ⟨z, hz, ho, _⟩ := lv_run h hQ0
  refine ⟨z, hz, ho, ?_, ?_⟩
  · rw [ho.x0, hlay, hb]
    cases st.Tcb_user_interrupt t <;> rfl
  · rw [ho.mem, hs]
    show readLE (writeLE (lvM1 C y) (BitVec.ofNat 64 (Q + 0xc2)) 0 1) (BitVec.ofNat 64 (Q + 0xc2)) 1 =
      (if Rust.Field.set st.Tcb_user_interrupt t false t = true then 1 else 0)
    rw [readLE_writeLE_same _ _ _ _ (by decide), Rust.Field.set_same]
    rfl

/-! ## The contract of the Rust calls -/

/-- What the code after a Rust call of `__pt_el0_irq` needs of the
translation context `r`, `W`: the code it runs (`__pt_el0_irq`,
`__pt_eret_to_user`, `__pt_leave_user`, `kernel::irq_exit`,
`el0_irq_leave`) in memory and fetched through the identity map; the trap
frame `F = k.frame` and the `KCTX` block `C` read through it; the scratch
slot below `C` (where `el0_irq_leave` pushes `x30`) read and written
through it and in `W`; `PerCpu::need_resched` (`P + 0xf1`) and
`PerCpu::current` (`P + 8`) read through it; and the current `Tcb`'s
`user_interrupt` byte (`Q + 0xc2`) read and written through it and in
`W`. -/
structure El0Code (r : State) (W : Nat → Prop) (C : Nat) (k : Kctx) (P Q : Nat) : Prop where
  irq : CodeOk r W irqLo ptEl0IrqCode
  eret : CodeOk r W eretLo ptEretToUserCode
  leave : CodeOk r W leaveLo ptLeaveUserCode
  kx : CodeOk r W irqExit kernelIrqExitCode
  lv : CodeOk r W el0IrqLeave el0IrqLeaveCode
  rd_fr : ∀ va : BitVec 64, frW k.frame.toNat va.toNat → IdAt r W .READ va
  rd_kc : ∀ va : BitVec 64, kcW C va.toNat → IdAt r W .READ va
  w_sc : ∀ v, scW (C - 16) v → W v
  wr_sc : ∀ va : BitVec 64, scW (C - 16) va.toNat → IdAt r W .WRITE va
  rd_sc : ∀ va : BitVec 64, scW (C - 16) va.toNat → IdAt r W .READ va
  rd_nr : IdAt r W .READ (BitVec.ofNat 64 P + BitVec.ofNat 64 0xf1)
  rd_cur : IdAt r W .READ (BitVec.ofNat 64 (P + 8))
  w_ui : W (Q + 0xc2)
  rd_ui : IdAt r W .READ (BitVec.ofNat 64 (Q + 0xc2))
  wr_ui : IdAt r W .WRITE (BitVec.ofNat 64 (Q + 0xc2))

/-- Where the objects the path touches lie (layout facts, `ASSUMPTIONS.md`):
the `PerCpu` at `P` (8-aligned), its `current` slot not in the scratch
slot; this thread's `Arc<Tcb>` at `Q` (non-null: the core has a current
thread), its `user_interrupt` byte at `Q + 0xc2` in none of the scratch
slot, the trap frame and the `KCTX` block (the `Tcb` is on the heap,
those are on the thread's kernel stack). -/
structure El0Lay (C : Nat) (k : Kctx) (P Q : Nat) : Prop where
  p_al : P % 8 = 0
  p_lt : P + 256 ≤ 2 ^ 64
  cur_sc : ∀ v, P + 8 ≤ v → v < P + 16 → ¬ scW (C - 16) v
  q0 : Q ≠ 0
  q_lt : Q + 0xc2 < 2 ^ 64
  ui_sc : ¬ scW (C - 16) (Q + 0xc2)
  ui_fr : ¬ frW k.frame.toNat (Q + 0xc2)
  ui_kc : ¬ kcW C (Q + 0xc2)

/-- The state at a `bl` of `__pt_el0_irq` into Rust (`target`, returning
to `ret`): `x19` the `KCTX` block, `x20` the trap frame, both in memory. -/
structure El0Call (C : Nat) (k : Kctx) (f : TrapFrame) (z : XState) (target ret : Nat) : Prop where
  pc : z.core.PC = BitVec.ofNat 64 (target + 4 * 0)
  x30 : z.core.rX 30 = BitVec.ofNat 64 ret
  x19 : z.core.rX 19 = BitVec.ofNat 64 C
  x20 : z.core.rX 20 = k.frame
  il : z.core.PSTATE.IL = false
  el : z.core.PSTATE.EL = .EL1
  spsel : z.core.PSTATE.SPSel = true
  frame : TrapAt z.core.mem k.frame.toNat f
  kctx : KctxAt z.core.mem C k

/-- **What is assumed of `irq_dispatch` and `schedule_impl`** called by
`__pt_el0_irq` in `z` (AAPCS64, single core, and the thread owning its
kernel stack): the call comes back (`z'`) to `x30` at EL1h with the
callee-saved `x19`, `x20` and `SP` as they were, `TPIDR_EL1` still this
core's `PerCpu` `P` and `PerCpu::current` this thread's `Tcb` `Q`
(`schedule_impl` returns only when this thread runs again), without
having written the trap frame or the `KCTX` block (they are on this
thread's kernel stack, above the Rust frames), and with the identity map
still mapping what the path uses next (`El0Code`, in a possibly larger
written set: other threads may have run). -/
structure Returns0 (z z' : XState) (C : Nat) (k : Kctx) (f : TrapFrame) (P Q : Nat) : Prop where
  ctx : ∃ r W, Ctx r W z'.core ∧ El0Code r W C k P Q
  pc : z'.core.PC = z.core.rX 30
  il : z'.core.PSTATE.IL = false
  el : z'.core.PSTATE.EL = .EL1
  spsel : z'.core.PSTATE.SPSel = true
  x19 : z'.core.rX 19 = z.core.rX 19
  x20 : z'.core.rX 20 = z.core.rX 20
  sp : z'.core.SP_EL1 = z.core.SP_EL1
  tpidr : z'.core.sys.TPIDR_EL1 = BitVec.ofNat 64 P
  cur : readLE z'.core.mem (BitVec.ofNat 64 (P + 8)) 8 = Q
  frame : TrapAt z'.core.mem k.frame.toNat f
  kctx : KctxAt z'.core.mem C k

/-- The state after `kernel::irq_exit` (or the `schedule_impl` it
tail-calls) came back to word 48. -/
structure At48 (C : Nat) (k : Kctx) (f : TrapFrame) (P Q : Nat) (y : XState) : Prop where
  ctx : ∃ r W, Ctx r W y.core ∧ El0Code r W C k P Q
  pc : y.core.PC = BitVec.ofNat 64 (irqLo + 4 * 48)
  il : y.core.PSTATE.IL = false
  el : y.core.PSTATE.EL = .EL1
  spsel : y.core.PSTATE.SPSel = true
  x19 : y.core.rX 19 = BitVec.ofNat 64 C
  x20 : y.core.rX 20 = k.frame
  sp : y.core.SP_EL1 = BitVec.ofNat 64 C
  tpidr : y.core.sys.TPIDR_EL1 = BitVec.ofNat 64 P
  cur : readLE y.core.mem (BitVec.ofNat 64 (P + 8)) 8 = Q
  frame : TrapAt y.core.mem k.frame.toNat f
  kctx : KctxAt y.core.mem C k

/-- Back in user mode with the trap frame's state. -/
def El0Back (f : TrapFrame) (p : PState) (w : XState) : Prop := Restored w f ∧ w.core.PSTATE = userPState p

/-- Out of `run_user` with `LEAVE_IRQ` and the kernel context of the
`KCTX` block. -/
def El0Left (C : Nat) (k : Kctx) (w : XState) : Prop :=
  w.core.PC = k.x 30 ∧ w.core.rX 0 = 1 ∧ (∀ i, 19 ≤ i → i < 19 + 12 → w.core.rX i = k.x i) ∧
    (∀ i, 8 ≤ i → i < 8 + 8 → w.rD i = k.d i) ∧ w.core.SP_EL1 = BitVec.ofNat 64 (C + 176) ∧ w.core.sys.FPCR = k.fpcr

/-! ## From word 48 to EL0 or out of `run_user` -/

/-- **The end of the EL0 IRQ path on the bytes**: from word 48, `bl
el0_irq_leave` (1 step), `el0_irq_leave` (16 steps), then back to EL0
with the frame's state if the `user_interrupt` byte was clear (43 steps),
or out of `run_user` with `LEAVE_IRQ` (18 steps). -/
theorem el0_irq_tail {r0 : State} {W0 : Nat → Prop} {C : Nat} {k : Kctx} {f : TrapFrame} {P Q : Nat} {y : XState}
    (p : PState) (hu : UserRun r0 W0 C k) (hl : El0Lay C k P Q) (hy : At48 C k f P Q y)
    (hp : f.spsr = spsrOf (userPState p)) :
    ∃ w, (readLE y.core.mem (BitVec.ofNat 64 (Q + 0xc2)) 1 = 0 ∧ xrun (1 + 16 + 43) y = .normal w ∧ El0Back f p w) ∨
      (readLE y.core.mem (BitVec.ofNat 64 (Q + 0xc2)) 1 ≠ 0 ∧ xrun (1 + 16 + 18) y = .normal w ∧ El0Left C k w) := by
  obtain ⟨r, W, hc, hcode⟩ := hy.ctx
  have h48 : AtPre r W y irqLo ptEl0IrqCode 48 := ⟨hc, hy.pc, hcode.irq, hy.il, hy.el, hy.spsel⟩
  have hPlt : P < 2 ^ 64 := by have := hl.p_lt; omega
  have etp : (gl1 y).core.sys.TPIDR_EL1.toNat = P := by
    show y.core.sys.TPIDR_EL1.toNat = P
    rw [hy.tpidr]
    exact toNat_ofNat_lt hPlt
  have hlv : LvPre r W (gl1 y) C Q := by
    refine ⟨⟨ctx_step hc rfl rfl rfl rfl rfl (agree_refl _ W) (fun _ hv => hv), glP1 h48, hcode.lv, hy.il, hy.el,
      hy.spsel⟩, hy.sp, hu.c_ge, hu.c_al, hu.c_lt, hcode.w_sc, hcode.wr_sc, hcode.rd_sc, ?_, ?_, ?_, ?_, ?_, hl.q_lt,
      hcode.w_ui, hcode.rd_ui, hcode.wr_ui, hl.ui_sc⟩
    · rw [etp]; exact hl.p_al
    · rw [etp]; have := hl.p_lt; omega
    · rw [etp]; exact hcode.rd_cur
    · rw [etp]; exact hl.cur_sc
    · rw [etp]; exact hy.cur
  obtain ⟨z, hz, ho, hcz⟩ := lv_run hlv hl.q0
  have hrun := xrun_comp (gl_run h48) hz
  have hres : ResPre r W z := ⟨hcz, ho.pc.trans (gl1_x30 h48), hcode.irq, ho.il.trans hy.il, ho.el.trans hy.el⟩
  have hd := hu.disj
  have hag : Agree z.core.mem y.core.mem (fun v => scW (C - 16) v ∨ v = Q + 0xc2) := by
    rw [ho.mem]
    exact lvA2 hlv
  have hfr : TrapAt z.core.mem k.frame.toNat f := by
    refine trap_agree hy.frame hag (fun v h1 h2 hv => ?_) hu.f_lt
    rcases hv with hs | he
    · have := hs.1
      have := hs.2
      have := hu.c_ge
      omega
    · rw [he] at h1 h2
      exact hl.ui_fr ⟨h1, h2⟩
  have hkc : KctxAt z.core.mem C k := by
    refine kctx_agree hy.kctx hag (fun v h1 h2 hv => ?_) hu.c_lt
    rcases hv with hs | he
    · have := hs.2
      have := hu.c_ge
      omega
    · rw [he] at h1 h2
      exact hl.ui_kc ⟨h1, h2⟩
  have h20 : z.core.rX 20 = k.frame := (ho.x 20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    ((gl1_x 20 (by decide)).trans hy.x20)
  have hsp : z.core.SP_EL1 = BitVec.ofNat 64 C := ho.sp.trans hy.sp
  have hb : lvByte (gl1 y) Q = readLE y.core.mem (BitVec.ofNat 64 (Q + 0xc2)) 1 := rfl
  by_cases e : readLE y.core.mem (BitVec.ofNat 64 (Q + 0xc2)) 1 = 0
  · have hz0 : (trunc false (z.core.rX 0)).toNat = 0 := by
      rw [ho.x0, hb, if_pos e]
      rfl
    have harg : ResumeArg r W z f := by
      refine ⟨hcode.eret, ho.spsel.trans hy.spsel, ?_, ?_, ?_, ?_⟩
      · rw [h20]; exact hu.f_al
      · rw [h20]; exact hu.f_lt
      · rw [h20]; exact hfr
      · rw [h20]; exact hcode.rd_fr
    obtain ⟨w, hw, hR, hps, _⟩ := el0_irq_resume p hres harg hz0 hp
    exact ⟨w, Or.inl ⟨e, xrun_comp hrun hw, hR, hps⟩⟩
  · have hz0 : (trunc false (z.core.rX 0)).toNat ≠ 0 := by
      rw [ho.x0, hb, if_neg e]
      decide
    have harg : LeaveArg r W z C k :=
      ⟨hcode.leave, ho.spsel.trans hy.spsel, hsp, hu.c_al, hu.c_lt, hkc, hcode.rd_kc⟩
    obtain ⟨w, hw, h1, h2, h3, h4, h5, h6, _⟩ := el0_irq_leave hres harg hz0
    exact ⟨w, Or.inr ⟨e, xrun_comp hrun hw, h1, h2, h3, h4, h5, h6⟩⟩

/-! ## The whole EL0 IRQ path -/

/-- `el0_irq_enter` with the translation context of the state it reaches. -/
theorem el0_irq_enter_ctx {r : State} {W : Nat → Prop} {C : Nat} {k : Kctx} {x : XState}
    (hu : UserRun r W C k) (ht : Trapped r W x C k vecIrqIdx) :
    ∃ z, xrun 47 x = .normal z ∧ Ctx r W z.core ∧ TrapAt z.core.mem k.frame.toNat (savedFrame x) ∧
      KctxAt z.core.mem C k ∧ z.core.PC = BitVec.ofNat 64 (irqStackTop + 4 * 0) ∧
      z.core.rX 30 = BitVec.ofNat 64 (irqLo + 4 * 44) ∧ z.core.rX 20 = k.frame ∧ z.core.rX 19 = BitVec.ofNat 64 C ∧
      z.core.rX 0 = x.core.sys.TPIDR_EL1 ∧ z.core.SP_EL1 = BitVec.ofNat 64 C ∧ z.core.PSTATE = x.core.PSTATE ∧
      z.core.sys.TPIDR_EL1 = x.core.sys.TPIDR_EL1 := by
  have hv := trapped_vec hu ht
  have hs := irq_save hu ht
  have hi : ICallPre r W (sa40 (vi3 x k.frame) irqLo ptEl0IrqCode (x.core.rX 0) (x.core.rX 1)) :=
    ⟨saC40 hs, saP40 hs, hu.irq, ht.il, ht.el, ht.spsel⟩
  have e := veC_eq hu ht
  have hC : (sa40 (vi3 x k.frame) irqLo ptEl0IrqCode (x.core.rX 0) (x.core.rX 1)).core.SP_EL1 = BitVec.ofNat 64 C := by
    show BitVec.ofNat 64 (veC x - 16 + 0) + BitVec.ofNat 64 16 = _
    rw [ofNat_add_ofNat, e]
    have := hu.c_ge
    exact congrArg (BitVec.ofNat 64) (by omega)
  refine ⟨ic4 (sa40 (vi3 x k.frame) irqLo ptEl0IrqCode (x.core.rX 0) (x.core.rX 1)),
    xrun_comp (xrun_comp (vi_run hv) (sa_run hs)) (ic_run hi), icC4 hi, ?_, ?_, icP4 hi,
    pc_add4 _ irqLo 43 44 rfl (icP3 hi), rfl, hC, rfl, hC, rfl, rfl⟩
  · exact trapAt_congr (saF34 hs) (userFrame_saved_irq x k.frame) (fun _ _ => rfl)
  · exact kctx_after hu ht (saA34 hs) (viA1 hv)

/-- Where the whole path ends, `A` steps after the call of `irq_exit`
returned to word 48: back in user mode (`A + 60` steps) or out of
`run_user` (`A + 35` steps). -/
def El0Done (x : XState) (C : Nat) (k : Kctx) (p : PState) (A : Nat) (w : XState) : Prop :=
  (xrun (A + (1 + 16 + 43)) x = .normal w ∧ El0Back (savedFrame x) p w) ∨
    (xrun (A + (1 + 16 + 18)) x = .normal w ∧ El0Left C k w)

theorem el0_done {x y : XState} {C : Nat} {k : Kctx} {p : PState} {A : Nat} {P Q : Nat} {r0 : State} {W0 : Nat → Prop}
    (hx : xrun A x = .normal y) (hu : UserRun r0 W0 C k) (hl : El0Lay C k P Q) (hy : At48 C k (savedFrame x) P Q y)
    (hp : (savedFrame x).spsr = spsrOf (userPState p)) : ∃ w, El0Done x C k p A w := by
  obtain ⟨w, hw⟩ := el0_irq_tail p hu hl hy hp
  rcases hw with ⟨_, hr, hb⟩ | ⟨_, hr, hb⟩
  · exact ⟨w, Or.inl ⟨xrun_comp hx hr, hb⟩⟩
  · exact ⟨w, Or.inr ⟨xrun_comp hx hr, hb⟩⟩

/-- **An IRQ taken at EL0, on the bytes.** `x` is the IRQ vector entry
taken from user mode (`Trapped`, `UserRun`: `SP_EL1` at the `KCTX` block
`C` of `__pt_run_user`, the trap frame `k.frame`), `P` this core's
`PerCpu` (`TPIDR_EL1`, its id below 4 in memory), `Q` the current
thread's `Arc<Tcb>`, with the code and the objects the path touches
mapped (`El0Code`) and laid out as `El0Lay` says. Then `47 + 8 + 2`
steps (`el0_irq_enter`, `irq_stack_top` on its bytes, words 44–45) call
`irq_dispatch` on the IRQ stack `IRQ_STACKS + 16 KiB · (id + 1)`. If it
returns (`Returns0`, assumed), words 46–47 call `irq_exit`, run on its
bytes: if `need_resched` is clear it returns, otherwise it tail-calls
`schedule_impl(true)`, which, if it returns (`Returns0`, assumed), returns
to word 48. Either way word 48 and `el0_irq_leave` (on its bytes) follow,
and the path ends back in user mode with every register of the interrupted
user state (`El0Back`: `x0`–`x30`, `SP_EL0`, `ELR`, `SPSR`, `FPCR`,
`FPSR`, `q0`–`q31`, `PC` and `PSTATE`) or out of `run_user` with
`LEAVE_IRQ` (`El0Left`). The assumptions on the Rust code are exactly the
two `Returns0`. -/
theorem el0_irq_round_trip_bin {r : State} {W : Nat → Prop} {C : Nat} {k : Kctx} {x : XState} {P Q : Nat}
    (p : PState) (hu : UserRun r W C k) (ht : Trapped r W x C k vecIrqIdx) (hcode : El0Code r W C k P Q)
    (hl : El0Lay C k P Q) (hist : CodeOk r W irqStackTop irqStackTopCode)
    (htp : x.core.sys.TPIDR_EL1 = BitVec.ofNat 64 P) (hrdp : IdAt r W .READ (BitVec.ofNat 64 P))
    (hpW : ∀ v, P ≤ v → v < P + 8 → ¬ W v) (hid : readLE r.mem (BitVec.ofNat 64 P) 8 < 4)
    (hp : (savedFrame x).spsr = spsrOf (userPState p)) :
    ∃ z3, xrun (47 + 8 + 2) x = .normal z3 ∧ El0Call C k (savedFrame x) z3 irqDispatch (irqLo + 4 * 46) ∧
      z3.core.SP_EL1 = BitVec.ofNat 64 (irqStacksAddr + 16384 * (readLE r.mem (BitVec.ofNat 64 P) 8 + 1)) ∧
      z3.core.sys.TPIDR_EL1 = BitVec.ofNat 64 P ∧ Agree z3.core.mem r.mem W ∧
    ∀ (n2 : Nat) (z4 : XState), xrun n2 z3 = .normal z4 → Returns0 z3 z4 C k (savedFrame x) P Q →
    ∃ z5, xrun 2 z4 = .normal z5 ∧ El0Call C k (savedFrame x) z5 irqExit (irqLo + 4 * 48) ∧
      z5.core.sys = z4.core.sys ∧ z5.core.mem = z4.core.mem ∧
      (kxByte z5 = 0 → ∃ w, El0Done x C k p (47 + 8 + 2 + n2 + 2 + 4) w) ∧
      (kxByte z5 ≠ 0 → (kr5 z5).core.PC = BitVec.ofNat 64 (scheduleImplAddr + 4 * 0) ∧ (kr5 z5).core.rX 0 = 1 ∧
        ∀ (n3 : Nat) (z6 : XState), xrun n3 (kr5 z5) = .normal z6 → Returns0 (kr5 z5) z6 C k (savedFrame x) P Q →
          ∃ w, El0Done x C k p (47 + 8 + 2 + n2 + 2 + 5 + n3) w) := by
  have hPlt : P < 2 ^ 64 := by have := hl.p_lt; omega
  obtain ⟨z, hz, hc, hfr, hkc, hpc, h30, h20, h19, h0, _, hps, htpz⟩ := el0_irq_enter_ctx hu ht
  have hx0 : z.core.rX 0 = BitVec.ofNat 64 P := h0.trans htp
  have hist1 : IstPre r W z := by
    refine ⟨⟨hc, hpc, hist, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hps]; exact ht.il
    · rw [hps]; exact ht.el
    · rw [hps]; exact ht.spsel
    · rw [hx0]; exact hrdp
    · rw [hx0, toNat_ofNat_lt hPlt]; exact hl.p_al
  have hid1 : istId z = readLE r.mem (BitVec.ofNat 64 P) 8 := by
    unfold istId
    rw [hx0]
    exact readLE_of_agree hc.mem P 8 (by have := hl.p_lt; omega) hpW
  obtain ⟨hr1, hpc1, hx1, ho1⟩ := ist_run (k := BitVec.ofNat 64 3) hist1 rfl (by rw [hid1]; exact hid)
  have hil : z.core.PSTATE.IL = false := by rw [hps]; exact ht.il
  have hel : z.core.PSTATE.EL = .EL1 := by rw [hps]; exact ht.el
  have hspsel : z.core.PSTATE.SPSel = true := by rw [hps]; exact ht.spsel
  have hag1 : Agree (is8 (istFlags (BitVec.ofNat 64 3) z) z).core.mem z.core.mem W := by
    rw [ho1.mem]
    exact agree_refl _ _
  have hc1 : Ctx r W (is8 (istFlags (BitVec.ofNat 64 3) z) z).core :=
    ctx_step hc (by rw [ho1.sys]) (by rw [ho1.sys]) (by rw [ho1.sys]) (by rw [ho1.sys]) ho1.el hag1 (fun _ hv => hv)
  have h44 : AtPre r W (is8 (istFlags (BitVec.ofNat 64 3) z) z) irqLo ptEl0IrqCode 44 :=
    ⟨hc1, hpc1.trans h30, hu.irq, ho1.il.trans hil, ho1.el.trans hel, ho1.spsel.trans hspsel⟩
  have hcall3 : El0Call C k (savedFrame x) (gm2 (is8 (istFlags (BitVec.ofNat 64 3) z) z)) irqDispatch (irqLo + 4 * 46) := by
    refine ⟨gmP2 h44, gm2_x30 h44, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [gm2_x 19 (by decide), ho1.x 19 (by decide) (by decide)]; exact h19
    · rw [gm2_x 20 (by decide), ho1.x 20 (by decide) (by decide)]; exact h20
    · rw [gm2_pstate]; exact ho1.il.trans hil
    · rw [gm2_pstate]; exact ho1.el.trans hel
    · rw [gm2_pstate]; exact ho1.spsel.trans hspsel
    · rw [gm2_mem, ho1.mem]; exact hfr
    · rw [gm2_mem, ho1.mem]; exact hkc
  have htp3 : (gm2 (is8 (istFlags (BitVec.ofNat 64 3) z) z)).core.sys.TPIDR_EL1 = BitVec.ofNat 64 P := by
    rw [gm2_sys, ho1.sys, htpz]
    exact htp
  have hag3 : Agree (gm2 (is8 (istFlags (BitVec.ofNat 64 3) z) z)).core.mem r.mem W := by
    rw [gm2_mem, ho1.mem]
    exact hc.mem
  refine ⟨_, xrun_comp (xrun_comp hz hr1) (gm_run h44), hcall3, ?_, htp3, hag3, fun n2 z4 hz4 hr4 => ?_⟩
  · rw [gm2_sp, hx1, hid1]
  obtain ⟨r', W', hc4, hcode4⟩ := hr4.ctx
  have h46 : AtPre r' W' z4 irqLo ptEl0IrqCode 46 := ⟨hc4, hr4.pc.trans hcall3.x30, hcode4.irq, hr4.il, hr4.el, hr4.spsel⟩
  have h19' : z4.core.rX 19 = BitVec.ofNat 64 C := hr4.x19.trans hcall3.x19
  have h20' : z4.core.rX 20 = k.frame := hr4.x20.trans hcall3.x20
  have hcall5 : El0Call C k (savedFrame x) (gx2 z4) irqExit (irqLo + 4 * 48) := by
    refine ⟨gxP2 h46, gx2_x30 h46, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [gx2_x 19 (by decide)]; exact h19'
    · rw [gx2_x 20 (by decide)]; exact h20'
    · rw [gx2_pstate]; exact hr4.il
    · rw [gx2_pstate]; exact hr4.el
    · rw [gx2_pstate]; exact hr4.spsel
    · rw [gx2_mem]; exact hr4.frame
    · rw [gx2_mem]; exact hr4.kctx
  refine ⟨gx2 z4, gx_run h46, hcall5, gx2_sys, gx2_mem, ?_⟩
  have hsp5 : (gx2 z4).core.SP_EL1 = BitVec.ofNat 64 C := by rw [gx2_sp]; exact h19'
  have hc5 : Ctx r' W' (gx2 z4).core :=
    ctx_step hc4 (by rw [gx2_sys]) (by rw [gx2_sys]) (by rw [gx2_sys]) (by rw [gx2_sys]) (by rw [gx2_pstate])
      (by rw [gx2_mem]; exact agree_refl _ W') (fun _ hv => hv)
  have hkx : KxPre r' W' (gx2 z4) := by
    refine ⟨⟨hc5, gxP2 h46, hcode4.kx, ?_, ?_, ?_⟩, ?_⟩
    · rw [gx2_pstate]; exact hr4.il
    · rw [gx2_pstate]; exact hr4.el
    · rw [gx2_pstate]; exact hr4.spsel
    · rw [gx2_sys, hr4.tpidr]
      exact hcode4.rd_nr
  have hrun5 : xrun (47 + 8 + 2 + n2 + 2) x = .normal (gx2 z4) :=
    xrun_comp (xrun_comp (xrun_comp (xrun_comp hz hr1) (gm_run h44)) hz4) (gx_run h46)
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨hq4, hqpc, hqo⟩ := kx_quiet hkx hq
    have hag : Agree (kq4 (gx2 z4)).core.mem (gx2 z4).core.mem W' := by
      rw [hqo.mem]
      exact agree_refl _ _
    have hy : At48 C k (savedFrame x) P Q (kq4 (gx2 z4)) := by
      refine ⟨⟨r', W', ctx_step hc5 (by rw [hqo.sys]) (by rw [hqo.sys]) (by rw [hqo.sys]) (by rw [hqo.sys]) hqo.el hag
          (fun _ hv => hv), hcode4⟩, hqpc.trans hcall5.x30, hqo.il.trans hcall5.il, hqo.el.trans hcall5.el,
        hqo.spsel.trans hcall5.spsel, (hqo.x 19 (by decide) (by decide)).trans hcall5.x19,
        (hqo.x 20 (by decide) (by decide)).trans hcall5.x20, hqo.sp.trans hsp5, ?_, ?_, ?_, ?_⟩
      · rw [hqo.sys, gx2_sys]; exact hr4.tpidr
      · rw [hqo.mem, gx2_mem]; exact hr4.cur
      · rw [hqo.mem, gx2_mem]; exact hr4.frame
      · rw [hqo.mem, gx2_mem]; exact hr4.kctx
    exact el0_done (xrun_comp hrun5 hq4) hu hl hy hp
  · obtain ⟨ht5, htpc, ht0, hto⟩ := kx_tail hkx hq
    refine ⟨htpc, ht0, fun n3 z6 hz6 hr6 => ?_⟩
    obtain ⟨r'', W'', hc6, hcode6⟩ := hr6.ctx
    have hy : At48 C k (savedFrame x) P Q z6 :=
      ⟨⟨r'', W'', hc6, hcode6⟩, hr6.pc.trans ((hto.x 30 (by decide) (by decide)).trans hcall5.x30), hr6.il, hr6.el,
        hr6.spsel, hr6.x19.trans ((hto.x 19 (by decide) (by decide)).trans hcall5.x19),
        hr6.x20.trans ((hto.x 20 (by decide) (by decide)).trans hcall5.x20), hr6.sp.trans (hto.sp.trans hsp5),
        hr6.tpidr, hr6.cur, hr6.frame, hr6.kctx⟩
    have e : 47 + 8 + 2 + n2 + 2 + 5 + n3 = 47 + 8 + 2 + n2 + 2 + (5 + n3) := by omega
    obtain ⟨w, hw⟩ := el0_done (xrun_comp hrun5 (xrun_comp ht5 hz6)) hu hl hy hp
    rw [← e] at hw
    exact ⟨w, hw⟩

end PtOs
