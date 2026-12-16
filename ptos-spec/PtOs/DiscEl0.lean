/-!
# The EL0 IRQ path with `irq_dispatch` and `schedule_impl` on their bytes

`el0_irq_round_trip_bin` (`PtOs/El0IrqBin.lean`) runs an IRQ taken at EL0
back to user mode or out of `run_user`, assuming of `irq_dispatch` and of
the `schedule_impl` that `irq_exit` tail-calls only `Returns0`: they come
back to `x30` at EL1h with `x19`, `x20`, `SP`, `TPIDR_EL1` (this core's
`PerCpu` `P`) and `PerCpu::current` (this thread's `Arc<Tcb>` `Q`) as they
were, the trap frame and the `KCTX` block unchanged, and the code the path
runs next still mapped.

`returns0_of_disc` derives `Returns0` from the discipline of
`PtOs/Disc.lean`: the certificates check that both functions restore `SP`
and `x19`–`x29`, never write `TPIDR_EL1` (no `MSR` of it is accepted),
and leave `PerCpu::current` as they found it: `irq_dispatch` never writes
it, and `schedule_impl` writes it only at `TPIDR_EL1 + 8` (`take()`, then
`Some(prev)` back on the path where it keeps running, or `Some(next)`
before `__pt_switch`, whose contract returns with it set back to this
thread). `el0_irq_round_trip_disc` is `el0_irq_round_trip_bin` with both
`Returns0` so discharged, under the entry context, A1 and A2 of each call
(`DispatchEntry`/`DispatchSafe`, `ScheduleEntry`/`ScheduleSafe`, with the
trap frame and the `KCTX` block kept), and `PerCpu::current` holding `Q`
when the IRQ is taken (`hcur`, outside the bytes the path writes).
-/

import PtOs.DiscCalls
import PtOs.El0IrqBin

namespace PtOs

open Arm64
open PtOs.Disc

/-- What a Rust call of `__pt_el0_irq` keeps: the trap frame and the
`KCTX` block (on the thread's kernel stack). -/
def keep0 (C : Nat) (k : Kctx) (a : Nat) : Prop := frW k.frame.toNat a ∨ kcW C a

/-- What `__pt_el0_irq` needs mapped after a Rust call. -/
def H0 (C : Nat) (k : Kctx) (P Q : Nat) (r : State) (W : Nat → Prop) : Prop := El0Code r W C k P Q

/-- **`Returns0` from the discipline**: a call of a checked function
entered in `z` with `TPIDR_EL1 = P`, `PerCpu::current = Q`, the trap frame
and the `KCTX` block in memory and kept, comes back as `Returns0` says. -/
theorem returns0_of_disc {Fc : Fn} {X : Nat → Prop} {H : State → (Nat → Prop) → Prop} {z : XState} {C : Nat} {k : Kctx}
    {f : TrapFrame} {P Q : Nat}
    (hchk : checkList Fc Fc.cert = true) (h0 : lookAS Fc.cert Fc.B = .some entryAS)
    (hz : z.core.PC = BitVec.ofNat 64 Fc.B) (hel : z.core.PSTATE.EL = .EL1) (hsp : z.core.PSTATE.SPSel = true)
    (hil : z.core.PSTATE.IL = false) (hF : k.frame.toNat + 800 ≤ 2 ^ 64) (hC : C + 176 ≤ 2 ^ 64) (hP : P < 2 ^ 64)
    (htp : z.core.sys.TPIDR_EL1 = BitVec.ofNat 64 P) (hcur : readLE z.core.mem (BitVec.ofNat 64 (P + 8)) 8 = Q)
    (hfr : TrapAt z.core.mem k.frame.toNat f) (hkc : KctxAt z.core.mem C k)
    (hH : ∀ r W, H r W → H0 C k P Q r W) (he : CallEntry Fc (keep0 C k) X H z) :
    ∀ (n : Nat) (y : XState), xrun n z = .normal y → CallSafe Fc (keep0 C k) X H z n →
      y.core.PC = z.core.rX 30 → Returns0 z y C k f P Q := by
  intro n y hr hs hyR
  have hpost := post_of_disc hchk h0 he.rb hz hel hsp hil he.lay he.ctx he.con n y hr hs hyR
  obtain ⟨r, W, hc, hG⟩ := hpost.good
  have hPe : (envOf z Fc.D).P = P := by
    rw [envOf_P, htp]
    exact toNat_ofNat_lt hP
  have hag : Agree y.core.mem z.core.mem (fun a => ¬ keep0 C k a) := by
    intro v hv
    by_cases h : keep0 C k v.toNat
    · exact hpost.keep v h
    · exact absurd h hv
  refine ⟨⟨r, W, hc, hH r W hG.2.2.2.2.2.2⟩, hyR, hpost.il, hpost.el, hpost.spsel, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpost.cs 19 (by decide) (by decide)]
    exact envOf_x (by decide)
  · rw [hpost.cs 20 (by decide) (by decide)]
    exact envOf_x (by decide)
  · rw [hpost.sp]
    exact BitVec.ofNat_toNat _
  · rw [hpost.tp, envOf_tp]
    exact htp
  · have h := hpost.cell
    have hPe' : (envF Fc z).P = P := hPe
    rw [envOf_cur, hPe, hPe'] at h
    exact h.trans hcur
  · exact trap_agree hfr hag (fun a h1 h2 h3 => h3 (Or.inl ⟨h1, h2⟩)) hF
  · exact kctx_agree hkc hag (fun a h1 h2 h3 => h3 (Or.inr ⟨h1, h2⟩)) hC

/-- **An IRQ taken at EL0, with `irq_dispatch` and `schedule_impl` on
their bytes**: `el0_irq_round_trip_bin` with both `Returns0` replaced by
the discipline (`returns0_of_disc`). `x` is the IRQ vector entry taken
from user mode, `P` this core's `PerCpu`, `Q` the current thread's
`Arc<Tcb>`, which `PerCpu::current` holds (`hcur`, in bytes the path does
not write: `hcW`). After `47 + 8 + 2` steps `irq_dispatch` is called; for
every run of it from its entry context (`DispatchEntry`, keeping the trap
frame and the `KCTX` block) that reaches its return address with its own
steps satisfying A1 and A2 (`DispatchSafe`), `irq_exit` follows on its
bytes; if `need_resched` is clear the path ends back in user mode or out
of `run_user` (`El0Done`), otherwise `schedule_impl(true)` is tail-called,
and for every such run of it (`ScheduleEntry`, `ScheduleSafe`) the path
ends the same way. -/
theorem el0_irq_round_trip_disc {r : State} {W : Nat → Prop} {C : Nat} {k : Kctx} {x : XState} {P Q : Nat}
    (X : Nat → Prop) (p : PState) (hu : UserRun r W C k) (ht : Trapped r W x C k vecIrqIdx)
    (hcode : El0Code r W C k P Q) (hl : El0Lay C k P Q) (hist : CodeOk r W irqStackTop irqStackTopCode)
    (htp : x.core.sys.TPIDR_EL1 = BitVec.ofNat 64 P) (hrdp : IdAt r W .READ (BitVec.ofNat 64 P))
    (hpW : ∀ v, P ≤ v → v < P + 8 → ¬ W v) (hid : readLE r.mem (BitVec.ofNat 64 P) 8 < 4)
    (hp : (savedFrame x).spsr = spsrOf (userPState p))
    (hcur : readLE r.mem (BitVec.ofNat 64 (P + 8)) 8 = Q) (hcW : ∀ v, P + 8 ≤ v → v < P + 16 → ¬ W v) :
    ∃ z3, xrun (47 + 8 + 2) x = .normal z3 ∧ El0Call C k (savedFrame x) z3 irqDispatch (irqLo + 4 * 46) ∧
      z3.core.SP_EL1 = BitVec.ofNat 64 (irqStacksAddr + 16384 * (readLE r.mem (BitVec.ofNat 64 P) 8 + 1)) ∧
    (DispatchEntry (keep0 C k) X (H0 C k P Q) z3 →
    ∀ (n2 : Nat) (z4 : XState), xrun n2 z3 = .normal z4 → DispatchSafe (keep0 C k) X (H0 C k P Q) z3 n2 →
      z4.core.PC = z3.core.rX 30 →
    ∃ z5, xrun 2 z4 = .normal z5 ∧ El0Call C k (savedFrame x) z5 irqExit (irqLo + 4 * 48) ∧
      (kxByte z5 = 0 → ∃ w, El0Done x C k p (47 + 8 + 2 + n2 + 2 + 4) w) ∧
      (kxByte z5 ≠ 0 → (kr5 z5).core.PC = BitVec.ofNat 64 (scheduleImplAddr + 4 * 0) ∧ (kr5 z5).core.rX 0 = 1 ∧
        (ScheduleEntry (keep0 C k) X (H0 C k P Q) (kr5 z5) →
        ∀ (n3 : Nat) (z6 : XState), xrun n3 (kr5 z5) = .normal z6 →
          ScheduleSafe (keep0 C k) X (H0 C k P Q) (kr5 z5) n3 → z6.core.PC = (kr5 z5).core.rX 30 →
          ∃ w, El0Done x C k p (47 + 8 + 2 + n2 + 2 + 5 + n3) w))) := by
  obtain ⟨z3, hz3, hc3, hsp3, htp3, hag3, hk⟩ := el0_irq_round_trip_bin p hu ht hcode hl hist htp hrdp hpW hid hp
  have hF := hu.f_lt
  have hC := hu.c_lt
  have hPl := hl.p_lt
  have hP : P < 2 ^ 64 := by omega
  have hcur3 : readLE z3.core.mem (BitVec.ofNat 64 (P + 8)) 8 = Q := by
    rw [readLE_of_agree hag3 (P + 8) 8 (by omega) (fun v h1 h2 => hcW v h1 (by omega))]
    exact hcur
  refine ⟨z3, hz3, hc3, hsp3, fun he n2 z4 hz4 hs4 hpc4 => ?_⟩
  have hr4 := returns0_of_disc irqDispatch_check irqDispatch_entry hc3.pc hc3.el hc3.spsel hc3.il hF hC hP htp3 hcur3
    hc3.frame hc3.kctx (fun _ _ h => h) he n2 z4 hz4 hs4 hpc4
  obtain ⟨z5, hz5, hc5, hsys5, hmem5, hq, ht5⟩ := hk n2 z4 hz4 hr4
  refine ⟨z5, hz5, hc5, hq, fun hne => ?_⟩
  obtain ⟨hpc, h0, hk6⟩ := ht5 hne
  refine ⟨hpc, h0, fun hse n3 z6 hz6 hs6 hpc6 => hk6 n3 z6 hz6 ?_⟩
  have ho := kr5_out z5
  exact returns0_of_disc scheduleImpl_check scheduleImpl_entry hpc (ho.el.trans hc5.el) (ho.spsel.trans hc5.spsel)
    (ho.il.trans hc5.il) hF hC hP (by rw [ho.sys, hsys5]; exact hr4.tpidr) (by rw [ho.mem, hmem5]; exact hr4.cur)
    (by rw [ho.mem]; exact hc5.frame) (by rw [ho.mem]; exact hc5.kctx) (fun _ _ h => h) hse n3 z6 hz6 hs6 hpc6

end PtOs
