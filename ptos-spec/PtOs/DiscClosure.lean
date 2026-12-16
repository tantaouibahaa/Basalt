/-!
# `irq_dispatch` and `schedule_impl` with the functions they call, on their bytes

`PtOs/DiscCalls.lean` and `PtOs/DiscEl0.lean` derive the `Returns` and
`Returns0` of `irq_dispatch` and `schedule_impl` from their certificates
under contracts for every function they call. Here the functions of their
call closure that have certificates of their own (`PtOs/Generated/Disc/`:
`make_ready`, `finish_switch`, `pop_where`/`try_steal_work`,
`allocate_first_fit`, `deallocate`, `memmove` and `compiler_builtins`'
`memmove`, `memcpy`, `Arc<Tcb>::drop_slow`, `VecDeque::grow`/`remove`,
`finish_grow` and both `grow_one`s, all of them) discharge those contracts
(`PtOs/DiscCompose.lean`, `PtOs/Generated/Disc/Closure.lean`): a call of a
checked function needs only its obligations (`Obl`: A1 and A2 on its own
steps, against its own protected set, which includes its caller's kept
bytes and its caller's frame outside the out-parameters of the call; and
those of the functions it calls, recursively).

What remains a contract (`Kids`' `none` branch) are the calls of functions
without a certificate: `__pt_switch` (the switch contract, from
`schedule_impl`), the indirect calls (`blr x19` in `irq_dispatch`, the
UART handler; `blr x8` in `Arc<Tcb>::drop_slow`, the drop glue of the
thread's boxed entry closure, through its vtable) and the sinks (the
`core::panicking` functions, `expect_failed`, `unwrap_failed`,
`handle_error`), which must never return.

`RootEntry` is `CallEntry` with the contracts replaced by those obligations
(`Kids`), the return address outside the closure's code, and the closure's
code mapped (`CodeAll`, in what the caller needs, `H1c`/`H0c`);
`callEntry_of_root` derives `CallEntry`. `el1_irq_round_trip_comp` and
`el0_irq_round_trip_comp` are the two IRQ round trips under it.
-/

import PtOs.Generated.Disc.Closure
import PtOs.DiscEl0

namespace PtOs

open Arm64
open PtOs.Disc

/-- **The entry of a call of a checked function with its callees
composed**: its return address outside the code of the closure (`D`: the
function's descendant ranges), the layout, the translation context (the
caller needing the closure's code mapped), and the obligations of the calls
it makes (`Kids`: those of the checked callees, the contracts of the
others). -/
structure RootEntry (Fc : Fn) (kids : List (Nat × ObT)) (D : List (Nat × Nat)) (keep X : Nat → Prop)
    (H : State → (Nat → Prop) → Prop) (z : XState) : Prop where
  rb : inR D (z.core.rX 30).toNat = false
  lay : Lay (envF Fc z) keep X
  ctx : ∃ r W, Ctx r W z.core ∧ GF Fc keep X H z r W
  code : ∀ r W, H r W → CodeAll r W
  kids : Kids Fc (kidOf kids) keep X H (fun _ => False) z

/-- **`CallEntry` from the composed obligations.** -/
theorem callEntry_of_root {Fc : Fn} {kids : List (Nat × ObT)} {D : List (Nat × Nat)} {keep X : Nat → Prop}
    {H : State → (Nat → Prop) → Prop} {z : XState} (hchk : checkList Fc Fc.cert = true)
    (hcode : subR (codeR Fc) D = true) (hlt : Fc.B + 4 * Fc.ws.length < 2 ^ 64)
    (hkc : ∀ t ob, kidOf kids t = .some ob → KidCall Fc CodeAll D t ob)
    (hkt : ∀ t ob, kidOf kids (.some t) = .some ob → KidTail Fc CodeAll D t ob)
    (h : RootEntry Fc kids D keep X H z) : CallEntry Fc keep X H z := by
  refine ⟨fun pc a hl he => ?_, h.lay, h.ctx, contracts_of_obl hkc hkt h.lay h.code (fun p hp => ?_) h.kids⟩
  · have h1 := cert_in hchk hcode hlt hl
    rw [he, h.rb] at h1
    cases h1
  · rcases hp with hp | hp
    · rw [hp]
      exact h.rb
    · exact hp.elim

/-- The composed entry of `irq_dispatch`. -/
def DispatchRoot (keep X : Nat → Prop) (H : State → (Nat → Prop) → Prop) (z : XState) : Prop :=
  RootEntry irqDispatchFn irqDispatchKids irqDispatchDesc keep X H z

/-- The composed entry of `schedule_impl`. -/
def ScheduleRoot (keep X : Nat → Prop) (H : State → (Nat → Prop) → Prop) (z : XState) : Prop :=
  RootEntry scheduleImplFn scheduleImplKids scheduleImplDesc keep X H z

theorem dispatchEntry_of_root {keep X : Nat → Prop} {H : State → (Nat → Prop) → Prop} {z : XState}
    (h : DispatchRoot keep X H z) : DispatchEntry keep X H z :=
  callEntry_of_root irqDispatch_check (by decide) (by decide) irqDispatch_kc irqDispatch_kt h

theorem scheduleEntry_of_root {keep X : Nat → Prop} {H : State → (Nat → Prop) → Prop} {z : XState}
    (h : ScheduleRoot keep X H z) : ScheduleEntry keep X H z :=
  callEntry_of_root scheduleImpl_check (by decide) (by decide) scheduleImpl_kc scheduleImpl_kt h

/-- What `__pt_irq_el1h` needs mapped after a Rust call, and the code of
the closure. -/
def H1c (F : Nat) (r : State) (W : Nat → Prop) : Prop := H1 F r W ∧ CodeAll r W

/-- What `__pt_el0_irq` needs mapped after a Rust call, and the code of the
closure. -/
def H0c (C : Nat) (k : Kctx) (P Q : Nat) (r : State) (W : Nat → Prop) : Prop := H0 C k P Q r W ∧ CodeAll r W

/-- **An IRQ at EL1 comes back, with `irq_dispatch`, `schedule_impl` and the
functions they call on their bytes**: `el1_irq_round_trip_disc` with the
contracts of every checked callee replaced by its obligations
(`DispatchRoot`, `ScheduleRoot`). -/
theorem el1_irq_round_trip_comp {r : State} {W : Nat → Prop} (X : Nat → Prop) (s s' : State)
    (V : Fin 32 → BitVec 128)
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
    (DispatchRoot (frW (enF ⟨s', V⟩)) X (H1c (enF ⟨s', V⟩)) z3 →
    ∀ (n2 : Nat) (z4 : XState), xrun n2 z3 = .normal z4 → DispatchSafe (frW (enF ⟨s', V⟩)) X (H1c (enF ⟨s', V⟩)) z3 n2 →
      z4.core.PC = z3.core.rX 30 →
    ∃ z5, xrun 2 z4 = .normal z5 ∧ IrqCall ⟨s', V⟩ z5 irqExit (irq1Lo + 4 * 44) ∧
    (KxCode z5 →
      (kxByte z5 = 0 → ∃ w, xrun (43 + 8 + 2 + n2 + 2 + 4 + 41) ⟨s', V⟩ = .normal w ∧ Resumed s V w) ∧
      (kxByte z5 ≠ 0 → (kr5 z5).core.PC = BitVec.ofNat 64 (scheduleImplAddr + 4 * 0) ∧ (kr5 z5).core.rX 0 = 1 ∧
        (ScheduleRoot (frW (enF ⟨s', V⟩)) X (H1c (enF ⟨s', V⟩)) (kr5 z5) →
        ∀ (n3 : Nat) (z6 : XState), xrun n3 (kr5 z5) = .normal z6 →
          ScheduleSafe (frW (enF ⟨s', V⟩)) X (H1c (enF ⟨s', V⟩)) (kr5 z5) n3 → z6.core.PC = (kr5 z5).core.rX 30 →
          ∃ w, xrun (43 + 8 + 2 + n2 + 2 + 5 + n3 + 41) ⟨s', V⟩ = .normal w ∧ Resumed s V w)))) := by
  obtain ⟨z3, hz3, hc3, hsp3, hk⟩ :=
    el1_irq_round_trip_bin s s' V hel hspsel hil hvbar hi hs hctx hc htr hfrd hist hp hp8 hpW hid
  have hF : enF ⟨s', V⟩ + 800 ≤ 2 ^ 64 := by
    have := s'.SP_EL1.isLt
    unfold enF
    show s'.SP_EL1.toNat - 800 + 800 ≤ 2 ^ 64
    omega
  refine ⟨z3, hz3, hc3, hsp3, fun he n2 z4 hz4 hsafe hpc4 => ?_⟩
  obtain ⟨z5, hz5, hc5, hk5⟩ := hk n2 z4 hz4 (returns_of_disc irqDispatch_check irqDispatch_entry hc3.pc hc3.el hc3.spsel hc3.il hF
    hc3.frame (fun r W (h : H1c (enF ⟨s', V⟩) r W) => h.1) (dispatchEntry_of_root he) n2 z4 hz4 hsafe hpc4)
  refine ⟨z5, hz5, hc5, fun hkx => ⟨(hk5 hkx).1, fun hq => ?_⟩⟩
  obtain ⟨hpc, h0, hk6⟩ := (hk5 hkx).2 hq
  refine ⟨hpc, h0, fun hse n3 z6 hz6 hsafe6 hpc6 => hk6 n3 z6 hz6 ?_⟩
  have ho := kr5_out z5
  exact returns_of_disc scheduleImpl_check scheduleImpl_entry hpc (ho.el.trans hc5.el) (ho.spsel.trans hc5.spsel)
    (ho.il.trans hc5.il) hF (by rw [ho.mem]; exact hc5.frame) (fun r W (h : H1c (enF ⟨s', V⟩) r W) => h.1) (scheduleEntry_of_root hse) n3 z6 hz6
    hsafe6 hpc6


/-- **An IRQ taken at EL0, with `irq_dispatch`, `schedule_impl` and the
functions they call on their bytes**: `el0_irq_round_trip_disc` with the
contracts of every checked callee replaced by its obligations. -/
theorem el0_irq_round_trip_comp {r : State} {W : Nat → Prop} {C : Nat} {k : Kctx} {x : XState} {P Q : Nat}
    (X : Nat → Prop) (p : PState) (hu : UserRun r W C k) (ht : Trapped r W x C k vecIrqIdx)
    (hcode : El0Code r W C k P Q) (hl : El0Lay C k P Q) (hist : CodeOk r W irqStackTop irqStackTopCode)
    (htp : x.core.sys.TPIDR_EL1 = BitVec.ofNat 64 P) (hrdp : IdAt r W .READ (BitVec.ofNat 64 P))
    (hpW : ∀ v, P ≤ v → v < P + 8 → ¬ W v) (hid : readLE r.mem (BitVec.ofNat 64 P) 8 < 4)
    (hp : (savedFrame x).spsr = spsrOf (userPState p))
    (hcur : readLE r.mem (BitVec.ofNat 64 (P + 8)) 8 = Q) (hcW : ∀ v, P + 8 ≤ v → v < P + 16 → ¬ W v) :
    ∃ z3, xrun (47 + 8 + 2) x = .normal z3 ∧ El0Call C k (savedFrame x) z3 irqDispatch (irqLo + 4 * 46) ∧
      z3.core.SP_EL1 = BitVec.ofNat 64 (irqStacksAddr + 16384 * (readLE r.mem (BitVec.ofNat 64 P) 8 + 1)) ∧
    (DispatchRoot (keep0 C k) X (H0c C k P Q) z3 →
    ∀ (n2 : Nat) (z4 : XState), xrun n2 z3 = .normal z4 → DispatchSafe (keep0 C k) X (H0c C k P Q) z3 n2 →
      z4.core.PC = z3.core.rX 30 →
    ∃ z5, xrun 2 z4 = .normal z5 ∧ El0Call C k (savedFrame x) z5 irqExit (irqLo + 4 * 48) ∧
      (kxByte z5 = 0 → ∃ w, El0Done x C k p (47 + 8 + 2 + n2 + 2 + 4) w) ∧
      (kxByte z5 ≠ 0 → (kr5 z5).core.PC = BitVec.ofNat 64 (scheduleImplAddr + 4 * 0) ∧ (kr5 z5).core.rX 0 = 1 ∧
        (ScheduleRoot (keep0 C k) X (H0c C k P Q) (kr5 z5) →
        ∀ (n3 : Nat) (z6 : XState), xrun n3 (kr5 z5) = .normal z6 →
          ScheduleSafe (keep0 C k) X (H0c C k P Q) (kr5 z5) n3 → z6.core.PC = (kr5 z5).core.rX 30 →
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
    hc3.frame hc3.kctx (fun r W (h : H0c C k P Q r W) => h.1) (dispatchEntry_of_root he) n2 z4 hz4 hs4 hpc4
  obtain ⟨z5, hz5, hc5, hsys5, hmem5, hq, ht5⟩ := hk n2 z4 hz4 hr4
  refine ⟨z5, hz5, hc5, hq, fun hne => ?_⟩
  obtain ⟨hpc, h0, hk6⟩ := ht5 hne
  refine ⟨hpc, h0, fun hse n3 z6 hz6 hs6 hpc6 => hk6 n3 z6 hz6 ?_⟩
  have ho := kr5_out z5
  exact returns0_of_disc scheduleImpl_check scheduleImpl_entry hpc (ho.el.trans hc5.el) (ho.spsel.trans hc5.spsel)
    (ho.il.trans hc5.il) hF hC hP (by rw [ho.sys, hsys5]; exact hr4.tpidr) (by rw [ho.mem, hmem5]; exact hr4.cur)
    (by rw [ho.mem]; exact hc5.frame) (by rw [ho.mem]; exact hc5.kctx) (fun r W (h : H0c C k P Q r W) => h.1) (scheduleEntry_of_root hse) n3 z6 hz6 hs6 hpc6


end PtOs
