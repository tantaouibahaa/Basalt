/-!
# pt-os's interrupt dispatch, as `basalt-rust` translates it

`PtOs.Generated.Irq` is `irq_dispatch` (`kernel.rs:220-244`) and what it
calls on the timer and GIC paths of the QEMU `virt` board, translated from
ten pinned files: the GICv2 driver's acknowledge and end-of-interrupt
(MMIO, `Rust.mmioRead32`/`mmioWrite32` on `St.dev`), `dispatch_irqs`'s
loop while the GIC answers (measured by the device reads left,
`Rust.Dev.left`), the closure `irq_dispatch` passes it, the scheduler's
tick `on_tick` (the timer's `CNTP_*` writes as instructions, the counter
as a device read), the sleep queue's `wake_expired`, `wake`,
`make_ready`, `select_cpu` and the run queue. The UART's interrupt
(`console::uart_irq`) is a parameter.

* `Kept st₀ st`: from `st₀` to `st` the logged instructions write no
  TTBR0 (`AllNoTtbr`), the Rust memory is unchanged, and every device
  access is below RAM (`AllDev`). One lemma per translated function says
  it keeps `Kept`; loops by invariants (`loopN_ok`, `forList_ok`, and the
  iterators' `anyM_ok`, `filterFindM_ok`, `filterMinByKeyM_ok`).
* `irq_dispatch_kept`: every run of `irq_dispatch()` that returns is
  `Kept`, given that of `uart_irq`. Hence `irq_dispatch_accepted` (the
  instructions and memory are `Accepted` in every abstract state),
  `irq_dispatch_steps` and `irq_dispatch_rel` (on the machine, `Steps`
  keeping the abstract state and `Mmu.Rel`).
* `dev_not_protected`: the device addresses lie in no protected frame and
  no process's frame.
* `irq_dispatch_sched`, `irq_dispatch_exit`, `irq_dispatch_exit_steps`:
  on the scheduler's state `irq_dispatch` is `SchedOk`, never clears
  `need_resched`, and composes with `irq_exit`.
* Total correctness (`OkP`): `select_cpu_total`, `make_ready_total`,
  `wake_total`, `wake_expired_total`, `on_tick_total` (with the tick
  count, `Ticked`), `dispatch_irqs_total` and `irq_dispatch_total`:
  in the release build, from a state with `TInv` in which the GIC
  quiets (`GicQuiets`), `irq_dispatch()` returns, given that the UART's
  handler does (`UartTotal`).
-/

import PtOs.Generated.Irq
import PtOs.SchedRust

namespace PtOs.IrqRust

open Arm64
open PtOs.MmuBits
open PtOs.El1Rust

abbrev S := Irq.St

/-! ## What a run of the interrupt path may do -/

/-- An instruction other than a TTBR0 write: accepted in every abstract
state (`InsOk`). -/
def NoTtbr : Rust.Arm.Insn → Prop
  | .msrTtbr0 _ => False
  | _ => True

def AllNoTtbr : List Rust.Arm.Insn → Prop
  | [] => True
  | i :: is => NoTtbr i ∧ AllNoTtbr is

theorem allNoTtbr_append : ∀ (a b : List Rust.Arm.Insn), AllNoTtbr a → AllNoTtbr b → AllNoTtbr (a ++ b)
  | [], _, _, hb => hb
  | _ :: is, b, ha, hb => ⟨ha.1, allNoTtbr_append is b ha.2 hb⟩

theorem noTtbr_insOk (σ : Sys) : ∀ (i : Rust.Arm.Insn), NoTtbr i → InsOk σ i
  | .msrTtbr0 _, h => h.elim
  | .dsbIshst, _ => True.intro
  | .dsbIsh, _ => True.intro
  | .isb, _ => True.intro
  | .tlbiVae1is _, _ => True.intro
  | .tlbiAside1is _, _ => True.intro
  | .tlbiVmalle1is, _ => True.intro
  | .dcCvau _, _ => True.intro
  | .icIalluis, _ => True.intro
  | .daifSet _, _ => True.intro
  | .daifClr _, _ => True.intro
  | .msrDaif _, _ => True.intro
  | .msrCntpCval _, _ => True.intro
  | .msrCntpCtl _, _ => True.intro
  | .msrTpidr _, _ => True.intro

theorem allNoTtbr_allOk (σ : Sys) : ∀ (ins : List Rust.Arm.Insn), AllNoTtbr ins → AllOk σ ins
  | [], _ => True.intro
  | i :: is, h => ⟨noTtbr_insOk σ i h.1, allNoTtbr_allOk σ is h.2⟩

/-- The address of a device access. -/
def accAddr : Rust.DevAccess → UInt64
  | .read32 a _ => a
  | .write32 a _ => a

/-- An address of `virt`'s first GiB (flash, the GIC, the UART, ...: all
MMIO, `virt.rs:31`), below RAM (`RAM_START = 0x4000_0000`). -/
def DevAddr (a : UInt64) : Prop := a.toNat < 0x40000000

def AllDev : List Rust.DevAccess → Prop
  | [] => True
  | x :: l => DevAddr (accAddr x) ∧ AllDev l

theorem allDev_append : ∀ (a b : List Rust.DevAccess), AllDev a → AllDev b → AllDev (a ++ b)
  | [], _, _, hb => hb
  | _ :: l, b, ha, hb => ⟨ha.1, allDev_append l b ha.2 hb⟩

/-- A run from `st₀` to `st` the isolation theorem accepts: its
instructions write no TTBR0, the Rust memory is unchanged, and its device
accesses are below RAM. Besides, what `irq_exit` reads next: the cores'
ids and current threads are unchanged, and a core's `need_resched` is
never cleared (only set). -/
structure Kept (st0 st : S) : Prop where
  log : ∃ ins, st.asm = st0.asm ++ ins ∧ AllNoTtbr ins
  mem : st.mem = st0.mem
  dev : ∃ acc, st.dev.log = st0.dev.log ++ acc ∧ AllDev acc
  id : st.PerCpu_id = st0.PerCpu_id
  cur : st.PerCpu_current = st0.PerCpu_current
  resched : ∀ p, st0.PerCpu_need_resched p = true → st.PerCpu_need_resched p = true

theorem kept_refl (st : S) : Kept st st :=
  ⟨⟨[], (List.append_nil _).symm, True.intro⟩, rfl, ⟨[], (List.append_nil _).symm, True.intro⟩, rfl, rfl, fun _ h => h⟩

theorem kept_trans {st1 st2 st3 : S} (h1 : Kept st1 st2) (h2 : Kept st2 st3) : Kept st1 st3 := by
  obtain ⟨a, ha, aa⟩ := h1.log
  obtain ⟨b, hb, ab⟩ := h2.log
  obtain ⟨x, hx, ax⟩ := h1.dev
  obtain ⟨y, hy, ay⟩ := h2.dev
  refine ⟨⟨a ++ b, ?_, allNoTtbr_append a b aa ab⟩, h2.mem.trans h1.mem, ⟨x ++ y, ?_, allDev_append x y ax ay⟩,
    h2.id.trans h1.id, h2.cur.trans h1.cur, fun p hp => h2.resched p (h1.resched p hp)⟩
  · rw [hb, ha, List.append_assoc]
  · rw [hy, hx, List.append_assoc]

/-- A step that changes none of what `Kept` looks at. -/
theorem kept_upd {st0 st st' : S} (k : Kept st0 st) (ha : st'.asm = st.asm) (hm : st'.mem = st.mem)
    (hd : st'.dev.log = st.dev.log) (hi : st'.PerCpu_id = st.PerCpu_id) (hc : st'.PerCpu_current = st.PerCpu_current)
    (hn : st'.PerCpu_need_resched = st.PerCpu_need_resched) : Kept st0 st' := by
  obtain ⟨ins, hi', hn'⟩ := k.log
  obtain ⟨acc, hx, hacc⟩ := k.dev
  refine ⟨⟨ins, ?_, hn'⟩, hm.trans k.mem, ⟨acc, ?_, hacc⟩, hi.trans k.id, hc.trans k.cur, ?_⟩
  · rw [ha]
    exact hi'
  · rw [hd]
    exact hx
  · intro p hp
    rw [hn]
    exact k.resched p hp

/-- A step that sets a core's `need_resched` and changes nothing else
`Kept` looks at. -/
theorem kept_set {st0 st st' : S} (k : Kept st0 st) (q : UInt64) (ha : st'.asm = st.asm) (hm : st'.mem = st.mem)
    (hd : st'.dev.log = st.dev.log) (hi : st'.PerCpu_id = st.PerCpu_id) (hc : st'.PerCpu_current = st.PerCpu_current)
    (hn : st'.PerCpu_need_resched = Rust.Field.set st.PerCpu_need_resched q true) : Kept st0 st' := by
  obtain ⟨ins, hi', hn'⟩ := k.log
  obtain ⟨acc, hx, hacc⟩ := k.dev
  refine ⟨⟨ins, ?_, hn'⟩, hm.trans k.mem, ⟨acc, ?_, hacc⟩, hi.trans k.id, hc.trans k.cur, ?_⟩
  · rw [ha]
    exact hi'
  · rw [hd]
    exact hx
  · intro p hp
    rw [hn]
    by_cases e : p = q
    · rw [e, Rust.Field.set_same]
    · rw [Rust.Field.set_other _ _ e]
      exact k.resched p hp

/-- A step that logs instructions other than TTBR0 writes. -/
theorem kept_log {st0 st st' : S} (k : Kept st0 st) (ins : List Rust.Arm.Insn) (ha : st'.asm = st.asm ++ ins)
    (hi : AllNoTtbr ins) (hm : st'.mem = st.mem) (hd : st'.dev.log = st.dev.log) (hi2 : st'.PerCpu_id = st.PerCpu_id)
    (hc : st'.PerCpu_current = st.PerCpu_current) (hn : st'.PerCpu_need_resched = st.PerCpu_need_resched) :
    Kept st0 st' := by
  refine kept_trans k ⟨⟨ins, ha, hi⟩, hm, ⟨[], by rw [hd, List.append_nil], True.intro⟩, hi2, hc, ?_⟩
  intro p hp
  rw [hn]
  exact hp

/-- A step that makes device accesses below RAM. -/
theorem kept_acc {st0 st st' : S} (k : Kept st0 st) (acc : List Rust.DevAccess) (hd : st'.dev.log = st.dev.log ++ acc)
    (hacc : AllDev acc) (ha : st'.asm = st.asm) (hm : st'.mem = st.mem) (hi : st'.PerCpu_id = st.PerCpu_id)
    (hc : st'.PerCpu_current = st.PerCpu_current) (hn : st'.PerCpu_need_resched = st.PerCpu_need_resched) :
    Kept st0 st' := by
  refine kept_trans k ⟨⟨[], by rw [ha, List.append_nil], True.intro⟩, hm, ⟨acc, hd, hacc⟩, hi, hc, ?_⟩
  intro p hp
  rw [hn]
  exact hp

/-! ## Loops and iterators -/

theorem loopN_ok {σ ρ : Type} {m : σ → Nat} {I : σ → Prop} {J : ρ → Prop} {body : σ → Rust.Out (Rust.Ctl σ ρ)}
    (hb : ∀ s r, I s → body s = .ok r → SchedRust.CtlOk I J r) (n : Nat) :
    ∀ (s : σ) (r : Rust.Ctl σ ρ), I s → Rust.loopN m n s body = .ok r → SchedRust.CtlOk I J r := by
  induction n with
  | zero =>
    intro s r _ h
    cases h
  | succ n ih =>
    intro s r hs h
    obtain ⟨c1, h1, h2⟩ := Rust.bind_eq_ok h
    have hc := hb s c1 hs h1
    cases c1 with
    | next s' =>
      rcases SchedRust.ite_ok h2 with h3 | h3
      · exact ih s' r hc h3
      · cases h3
    | brk s' =>
      cases h2
      exact hc
    | ret x =>
      cases h2
      exact hc

theorem loopDec_ok {σ ρ : Type} {m : σ → Nat} {I : σ → Prop} {J : ρ → Prop} {body : σ → Rust.Out (Rust.Ctl σ ρ)}
    {s : σ} {r : Rust.Ctl σ ρ} (h : Rust.loopDec m s body = .ok r) (hs : I s)
    (hb : ∀ s r, I s → body s = .ok r → SchedRust.CtlOk I J r) : SchedRust.CtlOk I J r :=
  loopN_ok hb _ s r hs h

theorem forList_ok {σ ρ α : Type} {I : σ → Prop} {J : ρ → Prop} {body : α → σ → Rust.Out (Rust.Ctl σ ρ)}
    (hb : ∀ a s r, I s → body a s = .ok r → SchedRust.CtlOk I J r) (l : List α) :
    ∀ (s : σ) (r : Rust.Ctl σ ρ), I s → Rust.forList l s body = .ok r → SchedRust.CtlOk I J r := by
  induction l with
  | nil =>
    intro s r hs h
    cases h
    exact hs
  | cons a l ih =>
    intro s r hs h
    obtain ⟨c1, h1, h2⟩ := Rust.bind_eq_ok h
    have hc := hb a s c1 hs h1
    cases c1 with
    | next s' => exact ih s' r hc h2
    | brk s' =>
      cases h2
      exact hc
    | ret x =>
      cases h2
      exact hc

theorem forList_kept {σ ρ α : Type} {I : σ → Prop} {J : ρ → Prop} {body : α → σ → Rust.Out (Rust.Ctl σ ρ)}
    {l : List α} {s : σ} {r : Rust.Ctl σ ρ} (h : Rust.forList l s body = .ok r) (hs : I s)
    (hb : ∀ a s r, I s → body a s = .ok r → SchedRust.CtlOk I J r) : SchedRust.CtlOk I J r :=
  forList_ok hb l s r hs h

theorem anyM_ok {α σ : Type} {I : σ → Prop} {f : α → σ → Rust.Out (Bool × σ)}
    (hf : ∀ a s r, I s → f a s = .ok r → I r.2) (l : List α) :
    ∀ (s : σ) (r : Bool × σ), I s → Rust.anyM f l s = .ok r → I r.2 := by
  induction l with
  | nil =>
    intro s r hs h
    cases h
    exact hs
  | cons a l ih =>
    intro s r hs h
    obtain ⟨x, hx, h2⟩ := Rust.bind_eq_ok h
    have k1 := hf a s x hs hx
    rcases SchedRust.ite_ok h2 with h3 | h3
    · cases h3
      exact k1
    · exact ih x.2 r k1 h3

theorem anyM_kept {α σ : Type} {I : σ → Prop} {f : α → σ → Rust.Out (Bool × σ)} {l : List α} {s : σ}
    {r : Bool × σ} (h : Rust.anyM f l s = .ok r) (hs : I s) (hf : ∀ a s r, I s → f a s = .ok r → I r.2) : I r.2 :=
  anyM_ok hf l s r hs h

theorem filterFindM_ok {α σ : Type} {I : σ → Prop} {f g : α → σ → Rust.Out (Bool × σ)}
    (hf : ∀ a s r, I s → f a s = .ok r → I r.2) (hg : ∀ a s r, I s → g a s = .ok r → I r.2) (l : List α) :
    ∀ (s : σ) (r : Option α × σ), I s → Rust.filterFindM f g l s = .ok r → I r.2 := by
  induction l with
  | nil =>
    intro s r hs h
    cases h
    exact hs
  | cons a l ih =>
    intro s r hs h
    obtain ⟨x, hx, h2⟩ := Rust.bind_eq_ok h
    have k1 := hf a s x hs hx
    rcases SchedRust.ite_ok h2 with h3 | h3
    · obtain ⟨q, hq, h4⟩ := Rust.bind_eq_ok h3
      have k2 := hg a x.2 q k1 hq
      rcases SchedRust.ite_ok h4 with h5 | h5
      · cases h5
        exact k2
      · exact ih q.2 r k2 h5
    · exact ih x.2 r k1 h3

theorem filterMinByKeyM_ok {α κ σ : Type} {I : σ → Prop} {f : α → σ → Rust.Out (Bool × σ)}
    {g : α → σ → Rust.Out (κ × σ)} {lt : κ → κ → Bool}
    (hf : ∀ a s r, I s → f a s = .ok r → I r.2) (hg : ∀ a s r, I s → g a s = .ok r → I r.2) (l : List α) :
    ∀ (best : Option (α × κ)) (s : σ) (r : Option α × σ), I s → Rust.filterMinByKeyM f g lt best l s = .ok r → I r.2 := by
  induction l with
  | nil =>
    intro best s r hs h
    cases h
    exact hs
  | cons a l ih =>
    intro best s r hs h
    obtain ⟨x, hx, h2⟩ := Rust.bind_eq_ok h
    have k1 := hf a s x hs hx
    rcases SchedRust.ite_ok h2 with h3 | h3
    · obtain ⟨q, hq, h4⟩ := Rust.bind_eq_ok h3
      exact ih _ q.2 r (hg a x.2 q k1 hq) h4
    · exact ih best x.2 r k1 h3

theorem mapOptM_ok {α β σ : Type} {I : σ → Prop} {f : α → σ → Rust.Out (β × σ)}
    (hf : ∀ a s r, I s → f a s = .ok r → I r.2) {o : Option α} {s : σ} {r : Option β × σ}
    (hs : I s) (h : Rust.mapOptM f o s = .ok r) : I r.2 := by
  cases o with
  | none =>
    cases h
    exact hs
  | some a =>
    obtain ⟨x, hx, h2⟩ := Rust.bind_eq_ok h
    cases h2
    exact hf a s x hs hx

/-! ## The functions -/

section
variable {c : Irq.Ctx}

theorem irq_save_kept {st0 st : S} {r : UInt64 × S} (h : Irq.irq_save c st = .ok r) (k : Kept st0 st) :
    Kept st0 r.2 := by
  unfold Irq.irq_save at h
  cases h
  exact kept_log k [.daifSet 2] rfl ⟨True.intro, True.intro⟩ rfl rfl rfl rfl rfl

theorem irq_restore_kept {v : UInt64} {st0 st : S} {r : Unit × S} (h : Irq.irq_restore c v st = .ok r)
    (k : Kept st0 st) : Kept st0 r.2 := by
  unfold Irq.irq_restore at h
  cases h
  exact kept_log k [.msrDaif v] rfl ⟨True.intro, True.intro⟩ rfl rfl rfl rfl rfl

theorem counter_kept {st0 st : S} {r : UInt64 × S} (h : Irq.counter c st = .ok r) (k : Kept st0 st) :
    Kept st0 r.2 := by
  unfold Irq.counter at h
  cases h
  exact kept_log k [.isb] rfl ⟨True.intro, True.intro⟩ rfl rfl rfl rfl rfl

theorem set_deadline_kept {d : UInt64} {st0 st : S} {r : Unit × S} (h : Irq.set_deadline c d st = .ok r)
    (k : Kept st0 st) : Kept st0 r.2 := by
  unfold Irq.set_deadline at h
  cases h
  exact kept_log k [.msrCntpCval d, .msrCntpCtl 1, .isb] rfl ⟨True.intro, True.intro, True.intro, True.intro⟩ rfl rfl rfl rfl rfl

theorem priority_kept {p : UInt64} {st0 st : S} {r : UInt8 × S} (h : Irq.Tcb.priority c p st = .ok r)
    (k : Kept st0 st) : Kept st0 r.2 := by
  unfold Irq.Tcb.priority at h
  cases h
  exact k

theorem push_kept {rq : Irq.RunQueue} {p : UInt64} {st0 st : S} {r : Unit × Irq.RunQueue × S}
    (h : Irq.RunQueue.push c rq p st = .ok r) (k : Kept st0 st) : Kept st0 r.2.2 := by
  unfold Irq.RunQueue.push at h
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have k1 := priority_kept h1 k
  obtain ⟨t2, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t3, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨hp, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨a, _, h⟩ := Rust.bind_eq_ok h
  cases h
  exact kept_upd k1 rfl rfl rfl rfl rfl rfl

theorem should_preempt_kept {cpu : UInt64} {prio : UInt8} {st0 st : S} {r : Bool × S}
    (h : Irq.should_preempt c cpu prio st = .ok r) (k : Kept st0 st) : Kept st0 r.2 := by
  unfold Irq.should_preempt at h
  obtain ⟨t, _, h⟩ := Rust.bind_eq_ok h
  cases h
  exact k

theorem kick_kept {cpu : UInt64} {st0 st : S} {r : Unit × S} (h : Irq.kick c cpu st = .ok r) (k : Kept st0 st) :
    Kept st0 r.2 := by
  unfold Irq.kick at h
  obtain ⟨t, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have k1 := irq_save_kept h1 (kept_set k t rfl rfl rfl rfl rfl rfl)
  obtain ⟨t2, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
  have k3 := irq_restore_kept h3 k1
  rcases SchedRust.ite_ok h with h | h
  · obtain ⟨t4, _, h⟩ := Rust.bind_eq_ok h
    cases h
    exact k3
  · cases h
    exact k3

/-- A closure that only reads the state. -/
theorem reads_kept {α β : Type} {st0 : S} (v : α → S → β) :
    ∀ (a : α) (s : S) (r : β × S), Kept st0 s → (fun a s => (Rust.Out.ok (v a s, s) : Rust.Out (β × S))) a s = .ok r →
      Kept st0 r.2 := by
  intro a s r hs h
  cases h
  exact hs

theorem select_cpu_kept {t : UInt64} {st0 st : S} {r : UInt64 × S} (h : Irq.select_cpu c t st = .ok r)
    (k : Kept st0 st) : Kept st0 r.2 := by
  unfold Irq.select_cpu at h
  rcases SchedRust.opt_ok h with ⟨x, _, h⟩ | ⟨_, h⟩
  · cases h
    exact k
  · obtain ⟨t1, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t4, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t7, _, h⟩ := Rust.bind_eq_ok h
    rcases SchedRust.ite_ok h with h | h
    · cases h
      exact k
    · obtain ⟨t8, h8, h⟩ := Rust.bind_eq_ok h
      have k8 := filterFindM_ok (reads_kept _) (reads_kept _) _ _ _ k h8
      rcases SchedRust.opt_ok h with ⟨y, _, h⟩ | ⟨_, h⟩
      · cases h
        exact k8
      · obtain ⟨t9, h9, h⟩ := Rust.bind_eq_ok h
        have k9 := filterMinByKeyM_ok (reads_kept _) (reads_kept _) _ _ _ _ k8 h9
        obtain ⟨t10, h10, h⟩ := Rust.bind_eq_ok h
        have k10 := mapOptM_ok (reads_kept _) k9 h10
        cases h
        exact k10

theorem kept_ite {st0 st a : S} {p : Prop} [Decidable p] (k : Kept st0 st) (ka : Kept st0 a) :
    Kept st0 (if p then a else st) := by
  by_cases hp : p
  · rw [if_pos hp]
    exact ka
  · rw [if_neg hp]
    exact k

theorem make_ready_kept {t : UInt64} {st0 st : S} {r : Unit × S} (h : Irq.make_ready c t st = .ok r)
    (k : Kept st0 st) : Kept st0 r.2 := by
  unfold Irq.make_ready at h
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have k1 := select_cpu_kept h1 k
  obtain ⟨t2, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
  have k3 := priority_kept h3 (kept_upd k1 rfl rfl rfl rfl rfl rfl)
  obtain ⟨t4, h4, h⟩ := Rust.bind_eq_ok h
  have k4 := push_kept h4 k3
  obtain ⟨t5, h5, h⟩ := Rust.bind_eq_ok h
  have k5 := should_preempt_kept h5 (kept_upd k4 rfl rfl rfl rfl rfl rfl)
  rcases SchedRust.ite_ok h with h | h
  · obtain ⟨t6, h6, h⟩ := Rust.bind_eq_ok h
    have k6 := kick_kept h6 k5
    cases h
    exact k6
  · cases h
    exact k5

theorem wake_kept {t : UInt64} {st0 st : S} {r : Bool × S} (h : Irq.wake c t st = .ok r) (k : Kept st0 st) :
    Kept st0 r.2 := by
  unfold Irq.wake at h
  have k1 : ∀ b : Bool, Kept st0 (if b = true then { st with Tcb_state := Rust.Field.set st.Tcb_state t (Irq.READY c) } else st) := by
    intro b
    cases b
    · exact k
    · exact kept_upd k rfl rfl rfl rfl rfl rfl
  rcases SchedRust.ite_ok h with h | h
  · obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
    have k2 := make_ready_kept h1 (k1 (decide (st.Tcb_state t = Irq.BLOCKED c)))
    cases h
    exact k2
  · obtain ⟨r1, _, h⟩ := Rust.bind_eq_ok h
    cases h
    exact kept_upd (k1 (decide (st.Tcb_state t = Irq.BLOCKED c))) rfl rfl rfl rfl rfl rfl

theorem wake_expired_kept {now : UInt64} {st0 st : S} {r : Unit × S} (h : Irq.wake_expired c now st = .ok r)
    (k : Kept st0 st) : Kept st0 r.2 := by
  unfold Irq.wake_expired at h
  rcases SchedRust.ite_ok h with h | h
  · cases h
    exact k
  · obtain ⟨n, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t1, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨hp, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
    have k3 : SchedRust.CtlOk (Kept st0) (fun x : Unit × S => Kept st0 x.2) t3 := by
      refine forList_kept h3 (kept_upd k rfl rfl rfl rfl rfl rfl) ?_
      intro a s r hs hb
      obtain ⟨t2, h2, hb⟩ := Rust.bind_eq_ok hb
      have k2 := wake_kept h2 hs
      cases hb
      exact k2
    refine SchedRust.loopThen_ok (P := fun x : Unit × S => Kept st0 x.2) h k3 ?_ ?_
    · intro s r hs hk
      cases hk
      exact hs
    · intro x r hx hr
      cases hr
      exact hx

theorem on_tick_kept {st0 st : S} {r : Unit × S} (h : Irq.on_tick c st = .ok r) (k : Kept st0 st) :
    Kept st0 r.2 := by
  unfold Irq.on_tick at h
  obtain ⟨cpu, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have k1 := counter_kept h1 k
  rcases SchedRust.ite_ok h with h | h
  · obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
    have k2 := set_deadline_kept h2 k1
    cases h
    exact k2
  · obtain ⟨t3, _, h⟩ := Rust.bind_eq_ok h
    rcases SchedRust.ite_ok h with h | h
    · obtain ⟨t4, _, h⟩ := Rust.bind_eq_ok h
      obtain ⟨t5, h5, h⟩ := Rust.bind_eq_ok h
      have k5 := set_deadline_kept h5 (kept_upd k1 rfl rfl rfl rfl rfl rfl)
      obtain ⟨t6, h6, h⟩ := Rust.bind_eq_ok h
      have k6 := wake_expired_kept h6 (kept_upd k5 rfl rfl rfl rfl rfl rfl)
      obtain ⟨cur, _, h⟩ := Rust.bind_eq_ok h
      rcases SchedRust.ite_ok h with h | h
      · obtain ⟨t8, h8, h⟩ := Rust.bind_eq_ok h
        have k8 := anyM_kept (I := Kept st0) h8 (kept_upd k6 rfl rfl rfl rfl rfl rfl) (reads_kept _)
        rcases SchedRust.ite_ok h with h | h
        · cases h
          exact kept_set k8 cpu rfl rfl rfl rfl rfl rfl
        · cases h
          exact k8
      · rcases SchedRust.ite_ok h with h | h
        · rcases SchedRust.ite_ok h with h | h
          · obtain ⟨t10, h10, h⟩ := Rust.bind_eq_ok h
            have k10 : Kept st0 t10.2 := by
              rcases SchedRust.ite_ok h10 with h10 | h10
              · cases h10
                exact kept_upd k6 rfl rfl rfl rfl rfl rfl
              · obtain ⟨t9, h9, h10⟩ := Rust.bind_eq_ok h10
                have k9 := anyM_kept (I := Kept st0) h9 (kept_upd k6 rfl rfl rfl rfl rfl rfl) (reads_kept _)
                cases h10
                exact k9
            rcases SchedRust.ite_ok h with h | h
            · cases h
              exact kept_set k10 cpu rfl rfl rfl rfl rfl rfl
            · cases h
              exact k10
          · obtain ⟨t11, _, h⟩ := Rust.bind_eq_ok h
            cases h
            exact kept_upd k6 rfl rfl rfl rfl rfl rfl
        · cases h
          exact k6
    · obtain ⟨t5, h5, h⟩ := Rust.bind_eq_ok h
      have k5 := set_deadline_kept h5 (kept_upd k1 rfl rfl rfl rfl rfl rfl)
      obtain ⟨t6, h6, h⟩ := Rust.bind_eq_ok h
      have k6 := wake_expired_kept h6 (kept_upd k5 rfl rfl rfl rfl rfl rfl)
      obtain ⟨cur, _, h⟩ := Rust.bind_eq_ok h
      rcases SchedRust.ite_ok h with h | h
      · obtain ⟨t8, h8, h⟩ := Rust.bind_eq_ok h
        have k8 := anyM_kept (I := Kept st0) h8 (kept_upd k6 rfl rfl rfl rfl rfl rfl) (reads_kept _)
        rcases SchedRust.ite_ok h with h | h
        · cases h
          exact kept_set k8 cpu rfl rfl rfl rfl rfl rfl
        · cases h
          exact k8
      · rcases SchedRust.ite_ok h with h | h
        · rcases SchedRust.ite_ok h with h | h
          · obtain ⟨t10, h10, h⟩ := Rust.bind_eq_ok h
            have k10 : Kept st0 t10.2 := by
              rcases SchedRust.ite_ok h10 with h10 | h10
              · cases h10
                exact kept_upd k6 rfl rfl rfl rfl rfl rfl
              · obtain ⟨t9, h9, h10⟩ := Rust.bind_eq_ok h10
                have k9 := anyM_kept (I := Kept st0) h9 (kept_upd k6 rfl rfl rfl rfl rfl rfl) (reads_kept _)
                cases h10
                exact k9
            rcases SchedRust.ite_ok h with h | h
            · cases h
              exact kept_set k10 cpu rfl rfl rfl rfl rfl rfl
            · cases h
              exact k10
          · obtain ⟨t11, _, h⟩ := Rust.bind_eq_ok h
            cases h
            exact kept_upd k6 rfl rfl rfl rfl rfl rfl
        · cases h
          exact k6

/-! ### The GIC -/

theorem add_val {ov : Rust.Overflow} {a b t : UInt64} (h : Rust.add ov a b = .ok t) : t = a + b := by
  unfold Rust.add at h
  rcases SchedRust.ite_ok h with h | h
  · exact (Rust.ok_inj h).symm
  · cases ov with
    | panic => cases h
    | wrap => exact (Rust.ok_inj h).symm

theorem mmioRead32_log {d : Rust.Dev} {a : UInt64} {r : UInt32 × Rust.Dev} (h : Rust.mmioRead32 d a = .ok r) :
    r.2.log = d.log ++ [.read32 a r.1] := by
  unfold Rust.mmioRead32 at h
  rcases SchedRust.ite_ok h with h | h
  · cases h
    rfl
  · cases h

theorem mmioWrite32_log {d d' : Rust.Dev} {a : UInt64} {v : UInt32} (h : Rust.mmioWrite32 d a v = .ok d') :
    d'.log = d.log ++ [.write32 a v] := by
  unfold Rust.mmioWrite32 at h
  rcases SchedRust.ite_ok h with h | h
  · cases h
    rfl
  · cases h

/-- `rd(a)` (`gic.rs:40-43`) reads the device register at `a`, logged;
nothing else changes. -/
theorem rd_log {a : UInt64} {st : S} {r : UInt32 × S} (h : Irq.rd c a st = .ok r) :
    ∃ d, r.2 = { st with dev := d } ∧ d.log = st.dev.log ++ [.read32 a r.1] := by
  unfold Irq.rd at h
  obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
  cases h
  exact ⟨t.2, rfl, mmioRead32_log ht⟩

theorem wr_log {a : UInt64} {v : UInt32} {st : S} {r : Unit × S} (h : Irq.wr c a v st = .ok r) :
    ∃ d, r.2 = { st with dev := d } ∧ d.log = st.dev.log ++ [.write32 a v] := by
  unfold Irq.wr at h
  obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
  cases h
  exact ⟨t, rfl, mmioWrite32_log ht⟩

/-- The GIC's CPU interface registers `ack` and `eoi` use: `GICC_IAR` at
`0x0801_000c`, `GICC_EOIR` at `0x0801_0010`. -/
def GICC_IAR_ADDR : UInt64 := 0x0801000c
def GICC_EOIR_ADDR : UInt64 := 0x08010010

/-- `ack()` (`gic.rs:86-93`): one read of `GICC_IAR`; `None` if it is
spurious (1023 in its low 10 bits), the value otherwise. -/
theorem ack_spec {st : S} {r : Option UInt32 × S} (h : Irq.ack c st = .ok r) :
    ∃ v d, r.2 = { st with dev := d } ∧ d.log = st.dev.log ++ [.read32 GICC_IAR_ADDR v] ∧
      r.1 = (if (v &&& (1023 : UInt32)) = (1023 : UInt32) then .none else .some v) := by
  unfold Irq.ack at h
  obtain ⟨a, ha, h⟩ := Rust.bind_eq_ok h
  have ea := add_val ha
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  obtain ⟨d, e1, l1⟩ := rd_log h1
  cases h
  refine ⟨t1.1, d, e1, ?_, ?_⟩
  · rw [l1, ea]
    rfl
  · show (if decide ((t1.1 &&& (1023 : UInt32)) = (1023 : UInt32)) = true then Option.none else Option.some t1.1) = _
    by_cases e : (t1.1 &&& (1023 : UInt32)) = (1023 : UInt32)
    · rw [if_pos (decide_eq_true e), if_pos e]
    · rw [if_neg (fun x => e (of_decide_eq_true x)), if_neg e]

theorem ack_kept {st0 st : S} {r : Option UInt32 × S} (h : Irq.ack c st = .ok r) (k : Kept st0 st) :
    Kept st0 r.2 := by
  obtain ⟨v, d, e, hl, _⟩ := ack_spec h
  rw [e]
  exact kept_acc k [.read32 GICC_IAR_ADDR v] hl ⟨by show (0x0801000c : UInt64).toNat < 0x40000000; decide, True.intro⟩ rfl rfl
    rfl rfl rfl

/-- `eoi(iar)` (`gic.rs:96-98`): one write of `iar` to `GICC_EOIR`. -/
theorem eoi_spec {iar : UInt32} {st : S} {r : Unit × S} (h : Irq.eoi c iar st = .ok r) :
    ∃ d, r.2 = { st with dev := d } ∧ d.log = st.dev.log ++ [.write32 GICC_EOIR_ADDR iar] := by
  unfold Irq.eoi at h
  obtain ⟨a, ha, h⟩ := Rust.bind_eq_ok h
  have ea := add_val ha
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  obtain ⟨d, e1, l1⟩ := wr_log h1
  cases h
  refine ⟨d, e1, ?_⟩
  rw [l1, ea]
  rfl

theorem eoi_kept {iar : UInt32} {st0 st : S} {r : Unit × S} (h : Irq.eoi c iar st = .ok r) (k : Kept st0 st) :
    Kept st0 r.2 := by
  obtain ⟨d, e, hl⟩ := eoi_spec h
  rw [e]
  exact kept_acc k [.write32 GICC_EOIR_ADDR iar] hl ⟨by show (0x08010010 : UInt64).toNat < 0x40000000; decide, True.intro⟩ rfl
    rfl rfl rfl rfl

/-! ### The dispatch -/

/-- `dispatch_irqs(handler)` (`virt.rs:105-118`) is `Kept` if each call of
`handler` is. -/
theorem dispatch_irqs_kept {handler : Irq.Irq → S → Rust.Out (Unit × S)} {st0 st : S} {r : Unit × S}
    (hh : ∀ i s r, Kept st0 s → handler i s = .ok r → Kept st0 r.2) (h : Irq.dispatch_irqs c handler st = .ok r)
    (k : Kept st0 st) : Kept st0 r.2 := by
  unfold Irq.dispatch_irqs at h
  obtain ⟨t9, h9, h⟩ := Rust.bind_eq_ok h
  have c9 : SchedRust.CtlOk (Kept st0) (fun x : Unit × S => Kept st0 x.2) t9 := by
    refine loopDec_ok h9 k ?_
    intro s r hs hb
    obtain ⟨t, ht, hb⟩ := Rust.bind_eq_ok hb
    have kt := ack_kept ht hs
    rcases SchedRust.opt_ok hb with ⟨iar, _, hb⟩ | ⟨_, hb⟩
    · rcases SchedRust.ite_ok hb with hb | hb
      · obtain ⟨t1, h1, hb⟩ := Rust.bind_eq_ok hb
        obtain ⟨t2, h2, hb⟩ := Rust.bind_eq_ok hb
        have k2 := eoi_kept h2 (hh _ _ _ kt h1)
        cases hb
        exact k2
      · rcases SchedRust.ite_ok hb with hb | hb
        · obtain ⟨t1, h1, hb⟩ := Rust.bind_eq_ok hb
          obtain ⟨t2, h2, hb⟩ := Rust.bind_eq_ok hb
          have k2 := eoi_kept h2 (hh _ _ _ kt h1)
          cases hb
          exact k2
        · rcases SchedRust.ite_ok hb with hb | hb
          · obtain ⟨t1, h1, hb⟩ := Rust.bind_eq_ok hb
            obtain ⟨t2, h2, hb⟩ := Rust.bind_eq_ok hb
            have k2 := eoi_kept h2 (hh _ _ _ kt h1)
            cases hb
            exact k2
          · obtain ⟨t1, h1, hb⟩ := Rust.bind_eq_ok hb
            obtain ⟨t2, h2, hb⟩ := Rust.bind_eq_ok hb
            have k2 := eoi_kept h2 (hh _ _ _ kt h1)
            cases hb
            exact k2
    · cases hb
      exact kt
  refine SchedRust.loopThen_ok (P := fun x : Unit × S => Kept st0 x.2) h c9 ?_ ?_
  · intro s r hs hk
    cases hk
    exact hs
  · intro x r hx hr
    cases hr
    exact hx

/-- What is assumed of the UART's interrupt handler (`console::uart_irq`,
not translated): a call that returns is `Kept` (its instructions write no
TTBR0, it changes no memory of the model, its device accesses are below
RAM: the PL011 is at `0x0900_0000`). -/
def UartOk (uart : S → Rust.Out (Unit × S)) : Prop := ∀ s r, uart s = .ok r → Kept s r.2

theorem j_kept {uart : S → Rust.Out (Unit × S)} {st0 st : S} {r : Unit × S} (hu : UartOk uart)
    (h : Irq.irq_dispatch.j c uart st = .ok r) (k : Kept st0 st) : Kept st0 r.2 := by
  unfold Irq.irq_dispatch.j at h
  obtain ⟨t5, h5, h⟩ := Rust.bind_eq_ok h
  have k5 : Kept st0 t5.2 := by
    refine dispatch_irqs_kept ?_ h5 k
    intro i s r hs hr
    cases i with
    | Timer =>
      obtain ⟨t, ht, hr⟩ := Rust.bind_eq_ok hr
      have kt := on_tick_kept ht hs
      obtain ⟨t1, _, hr⟩ := Rust.bind_eq_ok hr
      rcases SchedRust.ite_ok hr with hr | hr
      · obtain ⟨t2, _, hr⟩ := Rust.bind_eq_ok hr
        cases hr
        exact kt
      · cases hr
        exact kt
    | Reschedule =>
      obtain ⟨t3, _, hr⟩ := Rust.bind_eq_ok hr
      cases hr
      exact kept_set hs t3 rfl rfl rfl rfl rfl rfl
    | Uart =>
      obtain ⟨t4, h4, hr⟩ := Rust.bind_eq_ok hr
      have k4 := kept_trans hs (hu s t4 h4)
      cases hr
      exact k4
    | Other x =>
      cases hr
      exact kept_upd hs rfl rfl rfl rfl rfl rfl
  rcases SchedRust.ite_ok h with h | h
  · obtain ⟨t6, h6, _⟩ := Rust.bind_eq_ok h
    cases h6
  · cases h
    exact k5

/-- **Every run of `irq_dispatch()` that returns is `Kept`**: its
instructions write no TTBR0 (they are `DAIF` writes, the timer's
`CNTP_CVAL_EL0`/`CNTP_CTL_EL0` writes and barriers), it changes no memory
of the model, and its device accesses are below RAM; given that the
UART's handler is so too. -/
theorem irq_dispatch_kept {uart : S → Rust.Out (Unit × S)} {st : S} {r : Unit × S} (hu : UartOk uart)
    (h : Irq.irq_dispatch c uart st = .ok r) : Kept st r.2 := by
  unfold Irq.irq_dispatch at h
  rcases SchedRust.ite_ok h with h | h
  · obtain ⟨t7, h7, _⟩ := Rust.bind_eq_ok h
    cases h7
  · exact j_kept hu h (kept_refl st)

end

/-! ## Accepted by the isolation theorem -/

/-- **`irq_dispatch()` is accepted**, in every abstract state: the
instructions it executes are `InsOk` and it changes no protected byte
(no byte at all) of the Rust memory. -/
theorem irq_dispatch_accepted (σ : Sys) {c : Irq.Ctx} {uart : S → Rust.Out (Unit × S)} {st : S} {r : Unit × S}
    (hu : UartOk uart) (h : Irq.irq_dispatch c uart st = .ok r) :
    ∃ ins, r.2.asm = st.asm ++ ins ∧ Accepted σ ins st.mem r.2.mem ∧ r.2.mem = st.mem := by
  have k := irq_dispatch_kept hu h
  obtain ⟨ins, hi, hn⟩ := k.log
  refine ⟨ins, hi, ⟨allNoTtbr_allOk σ ins hn, ?_⟩, k.mem⟩
  intro x _
  rw [k.mem]

/-- On the machine: from a state whose memory is the Rust memory, the
state after `irq_dispatch()` is reached by `Steps` that keep the abstract
state. -/
theorem irq_dispatch_steps {σ : Sys} {c : Irq.Ctx} {uart : S → Rust.Out (Unit × S)} {st : S} {r : Unit × S}
    {s : State} (hu : UartOk uart) (hm : s.mem = armMem st.mem) (h : Irq.irq_dispatch c uart st = .ok r) :
    ∃ ins, r.2.asm = st.asm ++ ins ∧ Steps σ s σ (land ins s r.2.mem) := by
  obtain ⟨ins, hi, ha, _⟩ := irq_dispatch_accepted σ hu h
  exact ⟨ins, hi, accepted_steps ha hm⟩

/-! ## Device registers are not memory the isolation theorem looks at -/

theorem isTable_belongs : ∀ (o : Owner), o.isTable = true → ∃ q, o.belongs q = true
  | .free, h => by cases h
  | .kernel, h => by cases h
  | .l1 p, _ => ⟨p, belongs_self_l1 p⟩
  | .l2 p, _ => ⟨p, belongs_self_l2 p⟩
  | .l3 p j, _ => ⟨p, belongs_self_l3 p j⟩
  | .user _, h => by cases h

/-- **A device address lies in no protected frame and in no process's
frame** (its tables or its pages): under `Mmu.Rel` every frame a process
owns was handed out by the frame allocator, whose pool starts at
`RAM_START`, which is `0x4000_0000` on `virt`; the kernel's own tables
are in the kernel image, in RAM too (`hK`: the boot path leaves them at
frames `0x40118`-`0x4011a`, `PtOs.Boot.bootK`). So the device accesses
`Kept` allows (`AllDev`) touch nothing the isolation theorem depends on;
that they touch no RAM at all (device registers are not memory) is the
hardware assumption `ASSUMPTIONS.md` states. -/
theorem dev_not_protected {cm : Mmu.Ctx} {σ : Sys} {mt : Mmu.St} {s : State} (hr : Mmu.Rel cm σ mt s)
    (hram : cm.frame.RAM_START.toNat = 0x40000000) (hK : 0x40000 ≤ σ.K.l1f ∧ 0x40000 ≤ σ.K.l2f ∧ 0x40000 ≤ σ.K.l3f)
    {a : UInt64} (ha : DevAddr a) : ¬Protected σ (a.toNat / 4096) ∧ ∀ q, (σ.owner (a.toNat / 4096)).belongs q = false := by
  have hx : a.toNat / 4096 < 0x40000 := by
    have : a.toNat < 0x40000000 := ha
    omega
  have hb : ∀ q, (σ.owner (a.toNat / 4096)).belongs q = false := by
    intro q
    cases e : (σ.owner (a.toNat / 4096)).belongs q with
    | false => rfl
    | true =>
      have hl := hr.live _ q e
      have h1 := hl.1.2.1
      have h2 := hr.pool.start_ram
      rw [hram] at h2
      omega
  refine ⟨?_, hb⟩
  intro hp
  rcases hp with e | e | e | e
  · omega
  · omega
  · omega
  · obtain ⟨q, hq⟩ := isTable_belongs _ e
    rw [hb q] at hq
    cases hq

/-! ## Composing with `irq_exit`

`irq_exit` (`PtOs.Generated.Sched`) runs on a state with the fields
`irq_dispatch` shares with it (the cores' ids, current threads and
`need_resched`, memory, the instruction log, `DAIF`) and others it does
not touch (the threads' saved TTBR0, the cores' cached TTBR0, the frame
and ASID allocators). -/

/-- `x` with the fields it shares with `irq_dispatch`'s state taken from `st`. -/
def toSched (st : S) (x : Sched.St) : Sched.St :=
  { x with PerCpu_id := st.PerCpu_id, PerCpu_current := st.PerCpu_current,
           PerCpu_need_resched := st.PerCpu_need_resched, mem := st.mem, asm := st.asm, daif := st.daif }

/-- `st` and `x` agree on the fields they share. -/
def Agree (st : S) (x : Sched.St) : Prop :=
  st.PerCpu_id = x.PerCpu_id ∧ st.PerCpu_current = x.PerCpu_current ∧
    st.PerCpu_need_resched = x.PerCpu_need_resched ∧ st.mem = x.mem ∧ st.asm = x.asm

/-- **`irq_dispatch()` is `SchedOk` on the scheduler's state**, and what
it does there: the cores' ids and current threads are those `irq_exit`
saw before, `need_resched` is never cleared, and the threads' saved
TTBR0 (`TcbTtbrOk`) are untouched. -/
theorem irq_dispatch_sched (σ : Sys) {c : Irq.Ctx} {uart : S → Rust.Out (Unit × S)} {st : S} {r : Unit × S}
    {x : Sched.St} (hu : UartOk uart) (hag : Agree st x) (h : Irq.irq_dispatch c uart st = .ok r) :
    SchedOk σ x (toSched r.2 x) ∧ (toSched r.2 x).PerCpu_id = x.PerCpu_id ∧
      (toSched r.2 x).PerCpu_current = x.PerCpu_current ∧
      (∀ p, x.PerCpu_need_resched p = true → (toSched r.2 x).PerCpu_need_resched p = true) ∧
      (toSched r.2 x).Tcb_ttbr0 = x.Tcb_ttbr0 ∧ (TcbTtbrOk σ x → TcbTtbrOk σ (toSched r.2 x)) := by
  have k := irq_dispatch_kept hu h
  obtain ⟨hid, hcur, hnr, hmem, hasm⟩ := hag
  obtain ⟨ins, hi, hn⟩ := k.log
  refine ⟨⟨⟨ins, ?_, ⟨allNoTtbr_allOk σ ins hn, ?_⟩⟩, rfl, rfl⟩, k.id.trans hid, k.cur.trans hcur, ?_, rfl, fun ht => ht⟩
  · show r.2.asm = x.asm ++ ins
    rw [hi, hasm]
  · intro y _
    show r.2.mem y = x.mem y
    rw [k.mem, hmem]
  · intro p hp
    rw [← hnr] at hp
    exact k.resched p hp

/-- **`irq_dispatch()` on the machine keeps `Mmu.Rel`**: from a state in
the page-table refinement relation with the scheduler's state, the call is
a run of `Steps` keeping the abstract state, after which the relation
holds with the scheduler's state `irq_exit` then runs on. -/
theorem irq_dispatch_rel {σ : Sys} {c : Irq.Ctx} {cm : Mmu.Ctx} {uart : S → Rust.Out (Unit × S)} {st : S}
    {r : Unit × S} {x : Sched.St} {s : State} (hu : UartOk uart) (hag : Agree st x) (hr : Mmu.Rel cm σ (mmuSt x) s)
    (h : Irq.irq_dispatch c uart st = .ok r) :
    ∃ ins, r.2.asm = st.asm ++ ins ∧ Steps σ s σ (land ins s r.2.mem) ∧
      Mmu.Rel cm σ (mmuSt (toSched r.2 x)) (land ins s r.2.mem) := by
  obtain ⟨ins, hi, hs, hrel⟩ := schedOk_rel hr (irq_dispatch_sched σ hu hag h).1
  refine ⟨ins, ?_, hs, hrel⟩
  show (toSched r.2 x).asm = st.asm ++ ins
  rw [hi, hag.2.2.2.2]

/-- **The EL1 IRQ path's Rust calls, `irq_dispatch(); irq_exit()`, are
accepted**: if the `schedule_impl(true)` `irq_exit` may call is (as
`SchedRust.schedOf_true` proves of the translated one), the two calls in a
row are `SchedOk` from the scheduler's state before them. -/
theorem irq_dispatch_exit (σ : Sys) {c : Irq.Ctx} {cs : Sched.Ctx} {uart : S → Rust.Out (Unit × S)}
    {sched : Bool → Sched.St → Rust.Out (Unit × Sched.St)} {st : S} {r : Unit × S} {x x' : Sched.St} {u : Unit}
    (hu : UartOk uart) (hag : Agree st x) (hd : Irq.irq_dispatch c uart st = .ok r)
    (hs : ∀ y, sched true (toSched r.2 x) = .ok ((), y) → SchedOk σ (toSched r.2 x) y)
    (he : Sched.irq_exit cs sched (toSched r.2 x) = .ok (u, x')) : SchedOk σ x x' :=
  schedOk_trans (irq_dispatch_sched σ hu hag hd).1 (irq_exit_sched hs he)

/-- The same on the machine, with the translated `schedule_impl`
(`SchedRust.schedOf`, under the switch contract `SwitchOk`): from a state
in `Mmu.Rel` with the scheduler's state, `irq_dispatch(); irq_exit()` is a
run of `Steps` that keeps the abstract state and `Mmu.Rel`. -/
theorem irq_dispatch_exit_steps {σ : Sys} {c : Irq.Ctx} {cs : Sched.Ctx} {csc : Schedule.Ctx}
    {sw : UInt64 → UInt64 → UInt64 → Schedule.St → Rust.Out (UInt64 × Schedule.St)} {y : Schedule.St}
    {uart : S → Rust.Out (Unit × S)} {st : S} {r : Unit × S} {x x' : Sched.St} {s : State} {u : Unit}
    (hu : UartOk uart) (hag : Agree st x) (hr : Mmu.Rel cs.mmu σ (mmuSt x) s) (hm : csc.mmu = cs.mmu)
    (hsw : SchedRust.SwitchOk σ sw) (ht : TcbTtbrOk σ x) (hd : Irq.irq_dispatch c uart st = .ok r)
    (he : Sched.irq_exit cs (SchedRust.schedOf csc sw y) (toSched r.2 x) = .ok (u, x')) :
    ∃ s', Steps σ s σ s' ∧ Mmu.Rel cs.mmu σ (mmuSt x') s' := by
  obtain ⟨hok, _, _, _, _, htt⟩ := irq_dispatch_sched σ hu hag hd
  obtain ⟨ins1, _, hs1, hr1⟩ := schedOk_rel hr hok
  obtain ⟨ins2, _, hs2, hr2⟩ := SchedRust.irq_exit_steps_sched (c := csc) hr1 hm hsw (htt ht) he
  exact ⟨_, Mmu.steps_trans hs1 hs2, hr2⟩

/-! ## Total correctness

`OkP x P`: `x` returns (no panic, no undefined behaviour) a value with
`P`. The lemmas below compute through the translation, branch by branch. -/

def OkP {α : Type} (x : Rust.Out α) (P : α → Prop) : Prop := ∃ a, x = .ok a ∧ P a

theorem okP_ok {α : Type} {a : α} {P : α → Prop} (h : P a) : OkP (.ok a) P := ⟨a, rfl, h⟩

theorem okP_bind {α β : Type} {x : Rust.Out α} {f : α → Rust.Out β} {Q : α → Prop} {P : β → Prop}
    (hx : OkP x Q) (hf : ∀ a, Q a → OkP (f a) P) : OkP (Rust.bind x f) P := by
  obtain ⟨a, ha, hq⟩ := hx
  rw [ha, Rust.bind_ok]
  exact hf a hq

theorem okP_ite {β : Type} {b : Bool} {x y : Rust.Out β} {P : β → Prop} (hx : b = true → OkP x P)
    (hy : b = false → OkP y P) : OkP (if b = true then x else y) P := by
  cases b with
  | false =>
    rw [if_neg (fun e => by cases e)]
    exact hy rfl
  | true =>
    rw [if_pos rfl]
    exact hx rfl

theorem okP_opt {α β : Type} {o : Option α} {f : α → Rust.Out β} {g : Rust.Out β} {P : β → Prop}
    (hs : ∀ a, o = .some a → OkP (f a) P) (hn : o = .none → OkP g P) :
    OkP (@Option.rec α (fun _ => Rust.Out β) g f o) P := by
  cases o with
  | none => exact hn rfl
  | some a => exact hs a rfl

theorem okP_mono {α : Type} {x : Rust.Out α} {P Q : α → Prop} (h : OkP x P) (hpq : ∀ a, P a → Q a) : OkP x Q := by
  obtain ⟨a, ha, hp⟩ := h
  exact ⟨a, ha, hpq a hp⟩

theorem okP_index {α : Type} {n : Nat} {a : Rust.Arr α} {i : UInt64} (h : i.toNat < n) :
    OkP (Rust.index n a i) (fun v => v = a i.toNat) :=
  ⟨a i.toNat, Rust.index_ok a h, rfl⟩

theorem okP_add_wrap {a b : UInt64} : OkP (Rust.add .wrap a b) (fun v => v = a + b) :=
  ⟨a + b, Rust.add_wrap a b, rfl⟩

theorem okP_true {α : Type} {x : Rust.Out α} {P : α → Prop} (h : OkP x P) : OkP x (fun _ => True) :=
  okP_mono h (fun _ _ => True.intro)

/-- The addresses `S.iter()` gives for a `static` array of `n` objects are
its first `n` elements. -/
theorem mem_listFrom {α : Type} {a : Rust.Arr α} {x : α} : ∀ (k i : Nat), List.Mem x (Rust.Arr.listFrom a i k) →
    ∃ j, i ≤ j ∧ j < i + k ∧ x = a j
  | 0, _, h => by cases h
  | k + 1, i, h => by
    cases h with
    | head => exact ⟨i, Nat.le_refl i, by omega, rfl⟩
    | tail _ h' =>
      obtain ⟨j, h1, h2, h3⟩ := mem_listFrom k (i + 1) h'
      exact ⟨j, by omega, by omega, h3⟩

theorem mem_toList {α : Type} {a : Rust.Arr α} {n : Nat} {x : α} (h : List.Mem x (Rust.Arr.toList a n)) :
    ∃ j, j < n ∧ x = a j := by
  obtain ⟨j, _, h2, h3⟩ := mem_listFrom n 0 h
  exact ⟨j, by omega, h3⟩

/-! ### Iterators whose closures only read the state -/

theorem anyM_pure {α σ : Type} (v : α → σ → Bool) (s : σ) :
    ∀ (l : List α), OkP (Rust.anyM (fun a s => (Rust.Out.ok (v a s, s) : Rust.Out (Bool × σ))) l s) (fun r => r.2 = s)
  | [] => okP_ok rfl
  | a :: l => by
    unfold Rust.anyM
    rw [Rust.bind_ok]
    cases e : v a s with
    | true =>
      rw [if_pos rfl]
      exact okP_ok rfl
    | false =>
      rw [if_neg (fun h => by cases h)]
      exact anyM_pure v s l

theorem filterFindM_pure {α σ : Type} (f g : α → σ → Bool) (s : σ) :
    ∀ (l : List α), OkP (Rust.filterFindM (fun a s => (Rust.Out.ok (f a s, s) : Rust.Out (Bool × σ)))
      (fun a s => (Rust.Out.ok (g a s, s) : Rust.Out (Bool × σ))) l s)
      (fun r => r.2 = s ∧ ∀ x, r.1 = .some x → List.Mem x l)
  | [] => okP_ok ⟨rfl, fun _ h => by cases h⟩
  | a :: l => by
    unfold Rust.filterFindM
    rw [Rust.bind_ok]
    have ih := filterFindM_pure f g s l
    have ih' : OkP (Rust.filterFindM (fun a s => (Rust.Out.ok (f a s, s) : Rust.Out (Bool × σ)))
        (fun a s => (Rust.Out.ok (g a s, s) : Rust.Out (Bool × σ))) l s)
        (fun r => r.2 = s ∧ ∀ x, r.1 = .some x → List.Mem x (a :: l)) :=
      okP_mono ih (fun r hr => ⟨hr.1, fun x hx => List.Mem.tail a (hr.2 x hx)⟩)
    cases e : f a s with
    | true =>
      rw [if_pos rfl, Rust.bind_ok]
      cases e2 : g a s with
      | true =>
        rw [if_pos rfl]
        exact okP_ok ⟨rfl, fun x hx => by cases hx; exact List.Mem.head l⟩
      | false =>
        rw [if_neg (fun h => by cases h)]
        exact ih'
    | false =>
      rw [if_neg (fun h => by cases h)]
      exact ih'

theorem filterMinByKeyM_pure {α κ σ : Type} (f : α → σ → Bool) (k : α → σ → κ) (lt : κ → κ → Bool) (s : σ)
    (L : List α) (l : List α) : ∀ (best : Option (α × κ)), (∀ b, best = .some b → List.Mem b.1 L) →
      (∀ x, List.Mem x l → List.Mem x L) →
      OkP (Rust.filterMinByKeyM (fun a s => (Rust.Out.ok (f a s, s) : Rust.Out (Bool × σ)))
        (fun a s => (Rust.Out.ok (k a s, s) : Rust.Out (κ × σ))) lt best l s)
        (fun r => r.2 = s ∧ ∀ x, r.1 = .some x → List.Mem x L) := by
  induction l with
  | nil =>
    intro best hb _
    refine okP_ok ⟨rfl, fun x hx => ?_⟩
    cases best with
    | none => cases hx
    | some b =>
      have e : b.1 = x := Option.some.inj hx
      rw [← e]
      exact hb b rfl
  | cons a l ih =>
    intro best hb hl
    have hl' : ∀ x, List.Mem x l → List.Mem x L := fun x hx => hl x (List.Mem.tail a hx)
    unfold Rust.filterMinByKeyM
    rw [Rust.bind_ok]
    cases e : f a s with
    | true =>
      rw [if_pos rfl, Rust.bind_ok]
      refine ih _ ?_ hl'
      intro b hbe
      cases best with
      | none =>
        cases hbe
        exact hl a (List.Mem.head l)
      | some b0 =>
        have hbe' : (if lt (k a s) b0.2 = true then Option.some (a, k a s) else Option.some b0) = Option.some b := hbe
        by_cases hlt : lt (k a s) b0.2 = true
        · rw [if_pos hlt] at hbe'
          cases hbe'
          exact hl a (List.Mem.head l)
        · rw [if_neg hlt] at hbe'
          cases hbe'
          exact hb b0 rfl
    | false =>
      rw [if_neg (fun h => by cases h)]
      exact ih best hb hl'

theorem mapOptM_pure {α β σ : Type} (f : α → σ → β) (o : Option α) (s : σ) :
    OkP (Rust.mapOptM (fun a s => (Rust.Out.ok (f a s, s) : Rust.Out (β × σ))) o s)
      (fun r => r.2 = s ∧ ∀ y, r.1 = .some y → ∃ x, o = .some x ∧ y = f x s) := by
  cases o with
  | none => exact okP_ok ⟨rfl, fun _ h => by cases h⟩
  | some x =>
    unfold Rust.mapOptM
    rw [Rust.bind_ok]
    exact okP_ok ⟨rfl, fun y hy => ⟨x, rfl, (Option.some.inj hy).symm⟩⟩

/-! ### The context and the state the interrupt path needs -/

/-- What total correctness needs of the context: overflow wraps (pt-os's
release build, the pinned ELF's), `TPIDR_EL1` holds a valid `PerCpu`
address (`this_cpu`), there is a core. -/
structure CtxOk (c : Irq.Ctx) : Prop where
  wrap : c.ov = .wrap
  tp0 : c.TPIDR_EL1.toNat ≠ 0
  tp8 : c.TPIDR_EL1.toNat % 8 = 0
  cpus : 0 < c.MAX_CPUS.toNat

/-- Every core's id is a core (`PERCPU[i].id = i` at boot). -/
def IdsOk (c : Irq.Ctx) (st : S) : Prop :=
  ∀ i, i < c.MAX_CPUS.toNat → (st.PerCpu_id (c.PERCPU i)).toNat < c.MAX_CPUS.toNat

/-- A thread's affinity and last core are cores (`Builder::spawn` checks
the affinity; `last_cpu` is a core's id). -/
def TcbCores (c : Irq.Ctx) (st : S) (t : UInt64) : Prop :=
  (∀ a, st.Tcb_affinity t = .some a → a.toNat < c.MAX_CPUS.toNat) ∧ (st.Tcb_last_cpu t).toNat < c.MAX_CPUS.toNat

section total
variable {c : Irq.Ctx}

theorem this_cpu_eq (hc : CtxOk c) : Irq.this_cpu c = .ok c.TPIDR_EL1 := by
  unfold Irq.this_cpu
  rw [objRef_ok hc.tp0 hc.tp8]
  rfl

/-- **`select_cpu(t)` returns a core** (and changes nothing), if `t`'s
affinity and last core are cores and so are the cores' ids. -/
theorem select_cpu_total {t : UInt64} {st : S} (hc : CtxOk c) (hi : IdsOk c st) (ht : TcbCores c st t) :
    OkP (Irq.select_cpu c t st) (fun r => r.2 = st ∧ r.1.toNat < c.MAX_CPUS.toNat) := by
  unfold Irq.select_cpu
  apply okP_opt
  · intro a ha
    exact okP_ok ⟨rfl, ht.1 a ha⟩
  · intro _
    refine okP_bind (okP_index ht.2) ?_
    intro t1 _
    refine okP_bind (Q := fun _ => True) ?_ ?_
    · apply okP_ite
      · intro _
        exact okP_bind (okP_index ht.2) (fun _ _ => okP_ok True.intro)
      · intro _
        exact okP_ok True.intro
    intro t4 _
    refine okP_bind (Q := fun _ => True) ?_ ?_
    · apply okP_ite
      · intro _
        exact okP_bind (okP_index ht.2) (fun _ _ => okP_ok True.intro)
      · intro _
        exact okP_ok True.intro
    intro t7 _
    apply okP_ite
    · intro _
      exact okP_ok ⟨rfl, ht.2⟩
    · intro _
      refine okP_bind (filterFindM_pure _ _ st _) ?_
      intro t8 h8
      apply okP_opt
      · intro x hx
        refine okP_ok ⟨h8.1, ?_⟩
        obtain ⟨j, hj, e⟩ := mem_toList (h8.2 x hx)
        rw [h8.1, e]
        exact hi j hj
      · intro _
        refine okP_bind (filterMinByKeyM_pure _ _ _ _ (Rust.Arr.toList c.PERCPU c.MAX_CPUS.toNat) _ _
          (fun b hb => by cases hb) (fun x hx => hx)) ?_
        intro t9 h9
        refine okP_bind (mapOptM_pure _ _ _) ?_
        intro t10 h10
        refine okP_ok ⟨h10.1.trans (h9.1.trans h8.1), ?_⟩
        cases e : t10.1 with
        | none =>
          show (Rust.unwrapOr Option.none (0 : UInt64)).toNat < c.MAX_CPUS.toNat
          exact hc.cpus
        | some y =>
          show y.toNat < c.MAX_CPUS.toNat
          obtain ⟨x, hx, hy⟩ := h10.2 y e
          obtain ⟨j, hj, ej⟩ := mem_toList (h9.2 x hx)
          rw [hy, h9.1, h8.1, ej]
          exact hi j hj

/-- What waking a thread leaves alone: the sleep queue, the threads'
affinities and last cores, `PANICKED`, the devices, and which
allocations fail (it may allocate). -/
structure Frame (st st' : S) : Prop where
  sleepers : st'.SLEEPERS = st.SLEEPERS
  aff : st'.Tcb_affinity = st.Tcb_affinity
  last : st'.Tcb_last_cpu = st.Tcb_last_cpu
  panicked : st'.PANICKED = st.PANICKED
  dev : st'.dev = st.dev
  fails : st'.heap.fails = st.heap.fails
  tries : st.heap.tries ≤ st'.heap.tries
  ticks : st'.PerCpu_ticks = st.PerCpu_ticks

theorem frame_refl (st : S) : Frame st st := ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl⟩

theorem frame_trans {a b d : S} (h1 : Frame a b) (h2 : Frame b d) : Frame a d :=
  ⟨h2.sleepers.trans h1.sleepers, h2.aff.trans h1.aff, h2.last.trans h1.last, h2.panicked.trans h1.panicked,
    h2.dev.trans h1.dev, h2.fails.trans h1.fails, Nat.le_trans h1.tries h2.tries, h2.ticks.trans h1.ticks⟩

/-- No allocation fails from now on (the heap is not exhausted). -/
def HeapOk (st : S) : Prop := ∀ i, st.heap.tries ≤ i → st.heap.fails i = false

theorem heapOk_frame {st st' : S} (h : HeapOk st) (f : Frame st st') : HeapOk st' := by
  intro i hi
  rw [f.fails]
  exact h i (Nat.le_trans f.tries hi)

theorem okP_grow {hp : Rust.Heap} (h : hp.fails hp.tries = false) :
    OkP (Rust.Heap.grow hp) (fun h' => h'.fails = hp.fails ∧ h'.tries = hp.tries + 1) := by
  unfold Rust.Heap.grow
  rw [h, if_neg (fun e => by cases e)]
  exact okP_ok ⟨rfl, rfl⟩

theorem band_total {p : UInt8} : OkP (Irq.band c p) (fun b => b.toNat < 4) := by
  unfold Irq.band
  apply okP_ite
  · intro _
    exact okP_ok (by decide)
  · intro _
    apply okP_ite
    · intro _
      exact okP_ok (by decide)
    · intro _
      apply okP_ite
      · intro _
        exact okP_ok (by decide)
      · intro _
        exact okP_ok (by decide)

theorem priority_eq {p : UInt64} {st : S} : Irq.Tcb.priority c p st = .ok (st.Tcb_prio p, st) := rfl

theorem push_total {rq : Irq.RunQueue} {p : UInt64} {st : S} (hh : HeapOk st) :
    OkP (Irq.RunQueue.push c rq p st) (fun r => Frame st r.2.2 ∧ r.2.2.Tcb_strong = st.Tcb_strong) := by
  unfold Irq.RunQueue.push
  refine okP_bind (⟨_, priority_eq, rfl⟩ : OkP (Irq.Tcb.priority c p st) (fun r => r = (st.Tcb_prio p, st))) ?_
  intro t1 e1
  subst e1
  refine okP_bind band_total ?_
  intro b hb
  refine okP_bind (okP_index (n := (Irq.BANDS c).toNat) hb) ?_
  intro t3 _
  refine okP_bind (okP_grow (hh _ (Nat.le_refl _))) ?_
  intro h' hg
  refine okP_bind (P := fun (r : Unit × Irq.RunQueue × S) => Frame st r.2.2 ∧ r.2.2.Tcb_strong = st.Tcb_strong)
    (Q := fun _ => True) ?_ ?_
  · exact ⟨_, Rust.update_ok _ _ hb, True.intro⟩
  intro a _
  refine okP_ok ⟨⟨rfl, rfl, rfl, rfl, rfl, hg.1, ?_, rfl⟩, rfl⟩
  show st.heap.tries ≤ h'.tries
  rw [hg.2]
  exact Nat.le_succ _

theorem should_preempt_total {p : UInt64} {prio : UInt8} {st : S} :
    OkP (Irq.should_preempt c p prio st) (fun r => r.2 = st) := by
  unfold Irq.should_preempt
  refine okP_bind (Q := fun _ => True) ?_ ?_
  · apply okP_ite
    · intro _
      exact okP_ok True.intro
    · intro _
      exact okP_bind band_total (fun _ _ => okP_bind band_total (fun _ _ => okP_ok True.intro))
  intro _ _
  exact okP_ok rfl

theorem kick_total {cpu : UInt64} {st : S} (hc : CtxOk c) (hcpu : cpu.toNat < c.MAX_CPUS.toNat) :
    OkP (Irq.kick c cpu st) (fun r => Frame st r.2 ∧ r.2.Tcb_strong = st.Tcb_strong) := by
  unfold Irq.kick
  refine okP_bind (okP_index hcpu) ?_
  intro t _
  refine okP_bind (okP_ok (P := fun (r : UInt64 × S) => r.2.dev = st.dev ∧ r.2.heap = st.heap ∧ r.2.SLEEPERS = st.SLEEPERS ∧
      r.2.Tcb_affinity = st.Tcb_affinity ∧ r.2.Tcb_last_cpu = st.Tcb_last_cpu ∧ r.2.PANICKED = st.PANICKED ∧
      r.2.Tcb_strong = st.Tcb_strong ∧ r.2.PerCpu_ticks = st.PerCpu_ticks) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) ?_
  intro t1 h1
  refine okP_bind (⟨_, this_cpu_eq hc, rfl⟩ : OkP (Irq.this_cpu c) (fun x => x = c.TPIDR_EL1)) ?_
  · intro t2 _
    refine okP_bind (okP_ok (P := fun (r : Unit × S) => r.2 = { t1.2 with asm := t1.2.asm ++ [Rust.Arm.Insn.msrDaif t1.1],
      daif := Rust.Arm.msrDaifVal t1.1 }) rfl) ?_
    intro t3 e3
    have f3 : Frame st t3.2 ∧ t3.2.Tcb_strong = st.Tcb_strong := by
      rw [e3]
      obtain ⟨d, hp, sl, af, la, pa, sg, tk⟩ := h1
      exact ⟨⟨sl, af, la, pa, d, by rw [hp], by rw [hp], tk⟩, sg⟩
    apply okP_ite
    · intro _
      exact okP_bind (okP_ok (P := fun _ => True) True.intro) (fun _ _ => okP_ok f3)
    · intro _
      exact okP_ok f3

theorem priority_okP {p : UInt64} {s : S} : OkP (Irq.Tcb.priority c p s) (fun r => r = (s.Tcb_prio p, s)) :=
  ⟨_, rfl, rfl⟩

/-- **`make_ready(t)` returns**, if `t`'s cores are cores, so are the
cores' ids, and allocations succeed; it changes no strong count. -/
theorem make_ready_total {t : UInt64} {st : S} (hc : CtxOk c) (hi : IdsOk c st) (ht : TcbCores c st t)
    (hh : HeapOk st) : OkP (Irq.make_ready c t st) (fun r => Frame st r.2 ∧ r.2.Tcb_strong = st.Tcb_strong) := by
  unfold Irq.make_ready
  refine okP_bind (select_cpu_total hc hi ht) ?_
  intro t1 h1
  obtain ⟨e1, hcpu⟩ := h1
  refine okP_bind (okP_index hcpu) ?_
  intro t2 _
  refine okP_bind priority_okP ?_
  intro t3 e3
  subst e3
  refine okP_bind (push_total (by rw [e1]; exact hh)) ?_
  intro t4 h4
  refine okP_bind should_preempt_total ?_
  intro t5 e5
  have f5 : Frame st t5.2 ∧ t5.2.Tcb_strong = st.Tcb_strong := by
    rw [e5]
    have f0 : Frame st { t1.2 with Tcb_rq_cpu := Rust.Field.set t1.2.Tcb_rq_cpu t t1.1 } := by
      rw [e1]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl⟩
    have f4 := frame_trans f0 h4.1
    exact ⟨⟨f4.sleepers, f4.aff, f4.last, f4.panicked, f4.dev, f4.fails, f4.tries, f4.ticks⟩, by rw [← e1]; exact h4.2⟩
  apply okP_ite
  · intro _
    refine okP_bind (kick_total hc hcpu) ?_
    intro t6 h6
    exact okP_ok ⟨frame_trans f5.1 h6.1, h6.2.trans f5.2⟩
  · intro _
    exact okP_ok f5

theorem okP_drop {n : Rust.Field Nat} {hp : Rust.Heap} {p : UInt64} (h : n p ≠ 0) :
    OkP (Rust.Arc.drop n hp p) (fun r => r.1 = Rust.Field.set n p (n p - 1) ∧ r.2.fails = hp.fails ∧ r.2.tries = hp.tries) := by
  unfold Rust.Arc.drop
  rw [if_neg h]
  by_cases e : n p = 1
  · rw [if_pos e]
    refine okP_ok ⟨?_, rfl, rfl⟩
    show Rust.Field.set n p 0 = Rust.Field.set n p (n p - 1)
    rw [e]
  · rw [if_neg e]
    exact okP_ok ⟨rfl, rfl, rfl⟩

/-- **`wake(t)` returns**, under `make_ready`'s conditions and if `t`'s
strong count is positive (the sleeper's reference); its strong count is
unchanged (queued) or one less (not blocked: the reference is dropped). -/
theorem wake_total {t : UInt64} {st : S} (hc : CtxOk c) (hi : IdsOk c st) (ht : TcbCores c st t) (hh : HeapOk st)
    (hs : st.Tcb_strong t ≠ 0) :
    OkP (Irq.wake c t st) (fun r => Frame st r.2 ∧
      (r.2.Tcb_strong = st.Tcb_strong ∨ r.2.Tcb_strong = Rust.Field.set st.Tcb_strong t (st.Tcb_strong t - 1))) := by
  unfold Irq.wake
  have E : ∀ b : Bool, (if b = true then { st with Tcb_state := Rust.Field.set st.Tcb_state t (Irq.READY c) } else st) =
      { st with Tcb_state := if b = true then Rust.Field.set st.Tcb_state t (Irq.READY c) else st.Tcb_state } := by
    intro b
    cases b <;> rfl
  rw [E]
  apply okP_ite
  · intro _
    refine okP_bind (make_ready_total hc hi ht hh) ?_
    intro t1 h1
    exact okP_ok ⟨⟨h1.1.sleepers, h1.1.aff, h1.1.last, h1.1.panicked, h1.1.dev, h1.1.fails, h1.1.tries, h1.1.ticks⟩, Or.inl h1.2⟩
  · intro _
    refine okP_bind (okP_drop hs) ?_
    intro r hr
    exact okP_ok ⟨⟨rfl, rfl, rfl, rfl, rfl, hr.2.1, by show st.heap.tries ≤ r.2.tries; rw [hr.2.2], rfl⟩, Or.inr hr.1⟩

end total

/-! ### The sleep queue -/

/-- Deadlines in order (`sleep_until` inserts at the `partition_point`). -/
def Sorted : List (UInt64 × UInt64) → Prop
  | [] => True
  | a :: l => (∀ b, List.Mem b l → a.1 ≤ b.1) ∧ Sorted l

/-- How many entries of `l` hold a reference to thread `t`. -/
def occ (t : UInt64) : List (UInt64 × UInt64) → Nat
  | [] => 0
  | x :: l => (if x.2 = t then 1 else 0) + occ t l

theorem occ_append (t : UInt64) : ∀ (a b : List (UInt64 × UInt64)), occ t (a ++ b) = occ t a + occ t b
  | [], b => by show occ t b = 0 + occ t b; omega
  | x :: a, b => by
    show (if x.2 = t then 1 else 0) + occ t (a ++ b) = ((if x.2 = t then 1 else 0) + occ t a) + occ t b
    rw [occ_append t a b]
    omega

theorem mem_take {α : Type} {x : α} : ∀ (n : Nat) (l : List α), List.Mem x (l.take n) → List.Mem x l
  | 0, _, h => by cases h
  | _ + 1, [], h => h
  | n + 1, a :: l, h => by
    cases h with
    | head => exact List.Mem.head l
    | tail _ h' => exact List.Mem.tail _ (mem_take n l h')

theorem mem_drop {α : Type} {x : α} : ∀ (n : Nat) (l : List α), List.Mem x (l.drop n) → List.Mem x l
  | 0, _, h => h
  | _ + 1, [], h => h
  | n + 1, a :: l, h => List.Mem.tail a (mem_drop n l h)

theorem sorted_drop : ∀ (n : Nat) (l : List (UInt64 × UInt64)), Sorted l → Sorted (l.drop n)
  | 0, _, h => h
  | _ + 1, [], h => h
  | n + 1, _ :: l, h => sorted_drop n l h.2

theorem noneSat_of {α : Type} {p : α → Bool} : ∀ (l : List α), (∀ b, List.Mem b l → p b = false) → Rust.noneSat p l = true
  | [], _ => rfl
  | a :: l, h => by
    unfold Rust.noneSat
    rw [h a (List.Mem.head l), if_neg (fun e => by cases e)]
    exact noneSat_of l (fun b hb => h b (List.Mem.tail a hb))

/-- A sorted queue is partitioned by "expired at `now`". -/
theorem partitioned_sorted (now : UInt64) : ∀ (l : List (UInt64 × UInt64)), Sorted l →
    Rust.partitioned (fun (x : UInt64 × UInt64) => decide (x.1 ≤ now)) l = true
  | [], _ => rfl
  | a :: l, h => by
    unfold Rust.partitioned
    by_cases e : a.1 ≤ now
    · rw [if_pos (decide_eq_true e)]
      exact partitioned_sorted now l h.2
    · rw [if_neg (fun x => e (of_decide_eq_true x))]
      refine noneSat_of l ?_
      intro b hb
      have h1 := h.1 b hb
      cases e2 : decide (b.1 ≤ now) with
      | false => rfl
      | true =>
        have h2 := of_decide_eq_true e2
        exact absurd (Nat.le_trans h1 h2) e

theorem prefixLen_le {α : Type} (p : α → Bool) : ∀ (l : List α), Rust.prefixLen p l ≤ l.length
  | [] => Nat.le_refl 0
  | a :: l => by
    unfold Rust.prefixLen
    by_cases e : p a = true
    · rw [if_pos e]
      have := prefixLen_le p l
      show Rust.prefixLen p l + 1 ≤ l.length + 1
      omega
    · rw [if_neg e]
      exact Nat.zero_le _

/-- What the sleep queue needs: deadlines in order, each sleeper's cores
cores, and each entry one of its thread's strong references. -/
structure SleepOk (c : Irq.Ctx) (st : S) : Prop where
  sorted : Sorted st.SLEEPERS
  cores : ∀ x, List.Mem x st.SLEEPERS → TcbCores c st x.2
  refs : ∀ t, occ t st.SLEEPERS ≤ st.Tcb_strong t

theorem forList_total {σ ρ α : Type} {body : α → σ → Rust.Out (Rust.Ctl σ ρ)} (P : List α → σ → Prop)
    (hstep : ∀ a l s, P (a :: l) s → ∃ s', body a s = .ok (.next s') ∧ P l s') :
    ∀ (l : List α) (s : σ), P l s → OkP (Rust.forList l s body) (fun r => ∃ s', r = .next s' ∧ P [] s')
  | [], s, h => okP_ok ⟨s, rfl, h⟩
  | a :: l, s, h => by
    obtain ⟨s', hb, hp⟩ := hstep a l s h
    unfold Rust.forList
    rw [hb, Rust.bind_ok]
    exact forList_total P hstep l s' hp

section total
variable {c : Irq.Ctx}

theorem tcbCores_frame {st st' : S} {t : UInt64} (f : Frame st st') (h : TcbCores c st t) : TcbCores c st' t := by
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [f.aff] at ha
    exact h.1 a ha
  · rw [f.last]
    exact h.2

/-- **`wake_expired(now)` returns**, if the sleep queue is in order, its
threads' cores are cores and its entries are references, the cores' ids
are cores and allocations succeed; it keeps all that. -/
theorem wake_expired_total {now : UInt64} {st : S} (hc : CtxOk c) (hi : IdsOk c st) (hh : HeapOk st)
    (hs : SleepOk c st) :
    OkP (Irq.wake_expired c now st) (fun r => IdsOk c r.2 ∧ HeapOk r.2 ∧ SleepOk c r.2 ∧ r.2.dev = st.dev ∧
      r.2.PANICKED = st.PANICKED ∧ r.2.PerCpu_ticks = st.PerCpu_ticks) := by
  unfold Irq.wake_expired
  apply okP_ite
  · intro _
    exact okP_ok ⟨hi, hh, hs, rfl, rfl, rfl⟩
  · intro _
    refine okP_bind (Q := fun (n : UInt64) => n.toNat ≤ st.SLEEPERS.length) ?_ ?_
    · refine ⟨UInt64.ofNat (Rust.prefixLen (fun (x : UInt64 × UInt64) => decide (x.1 ≤ now)) st.SLEEPERS), ?_, ?_⟩
      · unfold Rust.partitionPoint
        rw [partitioned_sorted now _ hs.sorted, if_pos rfl]
      · show (UInt64.ofNat (Rust.prefixLen _ st.SLEEPERS)).toNat ≤ st.SLEEPERS.length
        rw [UInt64.toNat_ofNat]
        exact Nat.le_trans (Nat.mod_le _ _) (prefixLen_le _ _)
    intro n hn
    refine okP_bind (Q := fun (r : List (UInt64 × UInt64) × List (UInt64 × UInt64)) =>
      r = (st.SLEEPERS.take n.toNat, st.SLEEPERS.drop n.toNat)) ?_ ?_
    · refine ⟨(st.SLEEPERS.take n.toNat, st.SLEEPERS.drop n.toNat), ?_, rfl⟩
      unfold Rust.drainTo
      rw [if_pos hn]
    intro t1 e1
    subst e1
    refine okP_bind (Q := fun (h' : Rust.Heap) => h'.fails = st.heap.fails ∧ st.heap.tries ≤ h'.tries) ?_ ?_
    · unfold Rust.Heap.collect
      by_cases e0 : n = 0
      · rw [if_pos e0]
        exact okP_ok ⟨rfl, Nat.le_refl _⟩
      · rw [if_neg e0]
        refine okP_mono (okP_grow (hh _ (Nat.le_refl _))) ?_
        intro h' hg
        refine ⟨hg.1, ?_⟩
        rw [hg.2]
        exact Nat.le_succ _
    intro h' hg
    -- the state the loop starts from
    let s3 : S := { st with heap := h',
      EARLIEST := Rust.firstMapOr (st.SLEEPERS.drop n.toNat) (18446744073709551615 : UInt64) (fun (x_1 : UInt64 × UInt64) => x_1.1),
      SLEEPERS := st.SLEEPERS.drop n.toNat }
    let P : List (UInt64 × UInt64) → S → Prop := fun l s =>
      Frame s3 s ∧ IdsOk c s ∧ HeapOk s ∧ s.PerCpu_id = st.PerCpu_id ∧ (∀ x, List.Mem x l → TcbCores c s3 x.2) ∧
        (∀ t, occ t l + occ t s3.SLEEPERS ≤ s.Tcb_strong t)
    have hP0 : P (st.SLEEPERS.take n.toNat) s3 := by
      refine ⟨frame_refl s3, hi, ?_, rfl, ?_, ?_⟩
      · intro i hi'
        rw [hg.1]
        exact hh i (Nat.le_trans hg.2 hi')
      · intro x hx
        exact hs.cores x (mem_take _ _ hx)
      · intro t
        show occ t (st.SLEEPERS.take n.toNat) + occ t (st.SLEEPERS.drop n.toNat) ≤ st.Tcb_strong t
        rw [← occ_append, List.take_append_drop]
        exact hs.refs t
    have hstep : ∀ a l s, P (a :: l) s → ∃ s', (fun (x_2 : UInt64 × UInt64) (s : S) =>
        Rust.bind (Irq.wake c x_2.2 s) (fun t_2 => (Rust.Out.ok (Rust.Ctl.next t_2.2) : Rust.Out (Rust.Ctl S (Unit × S))))) a s =
        .ok (.next s') ∧ P l s' := by
      intro a l s hp
      obtain ⟨f, hi2, hh2, hid, hco, hre⟩ := hp
      have hcore : TcbCores c s a.2 := tcbCores_frame f (hco a (List.Mem.head l))
      have hpos : s.Tcb_strong a.2 ≠ 0 := by
        have h1 := hre a.2
        have h2 : occ a.2 (a :: l) = 1 + occ a.2 l := by
          show (if a.2 = a.2 then 1 else 0) + occ a.2 l = 1 + occ a.2 l
          rw [if_pos rfl]
        omega
      obtain ⟨r, hr, hf, hsg⟩ := wake_total hc hi2 hcore hh2 hpos
      refine ⟨r.2, ?_, frame_trans f hf, ?_, heapOk_frame hh2 hf, ?_, ?_, ?_⟩
      · show Rust.bind (Irq.wake c a.2 s) _ = _
        rw [hr, Rust.bind_ok]
      · have hk := wake_kept hr (kept_refl s)
        intro i hi'
        rw [hk.id]
        exact hi2 i hi'
      · rw [(wake_kept hr (kept_refl s)).id]
        exact hid
      · intro x hx
        exact hco x (List.Mem.tail a hx)
      · intro t
        have h1 := hre t
        have h2 : occ t (a :: l) = (if a.2 = t then 1 else 0) + occ t l := rfl
        rcases hsg with e | e
        · rw [e]
          omega
        · rw [e]
          by_cases ht : t = a.2
          · subst ht
            rw [Rust.Field.set_same]
            rw [if_pos rfl] at h2
            omega
          · rw [Rust.Field.set_other _ _ ht]
            rw [if_neg (fun (e : a.2 = t) => ht e.symm)] at h2
            omega
    refine okP_bind (forList_total P hstep _ s3 hP0) ?_
    intro t3 h3
    obtain ⟨s', e3, hp⟩ := h3
    subst e3
    obtain ⟨f, hi2, hh2, hid, _, hre⟩ := hp
    refine okP_ok ⟨hi2, hh2, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [f.sleepers]
      exact sorted_drop _ _ hs.sorted
    · intro x hx
      rw [f.sleepers] at hx
      have hcx := hs.cores x (mem_drop _ _ hx)
      refine ⟨?_, ?_⟩
      · intro a ha
        rw [f.aff] at ha
        exact hcx.1 a ha
      · rw [f.last]
        exact hcx.2
    · intro t
      rw [f.sleepers]
      have := hre t
      show occ t s3.SLEEPERS ≤ s'.Tcb_strong t
      have e0 : occ t [] = 0 := rfl
      omega
    · exact f.dev
    · exact f.panicked
    · exact f.ticks

end total

/-! ### The tick -/

/-- What the interrupt path keeps and needs of the state: the cores' ids
are cores, this core has a current thread, allocations succeed, the sleep
queue is as `wake_expired` needs it, and no core has panicked. -/
structure TInv (c : Irq.Ctx) (st : S) : Prop where
  ids : IdsOk c st
  cur : st.PerCpu_current c.TPIDR_EL1 ≠ .none
  heap : HeapOk st
  sleep : SleepOk c st
  panicked : st.PANICKED = false

/-- `st'` agrees with `st` on everything `TInv` looks at. -/
structure Stable (st st' : S) : Prop where
  id : st'.PerCpu_id = st.PerCpu_id
  cur : st'.PerCpu_current = st.PerCpu_current
  heap : st'.heap = st.heap
  sleepers : st'.SLEEPERS = st.SLEEPERS
  aff : st'.Tcb_affinity = st.Tcb_affinity
  last : st'.Tcb_last_cpu = st.Tcb_last_cpu
  strong : st'.Tcb_strong = st.Tcb_strong
  panicked : st'.PANICKED = st.PANICKED

/-- The device reads and the loop bound are unchanged. -/
structure DevSame (st st' : S) : Prop where
  n : st'.dev.n = st.dev.n
  cnt : st'.dev.cnt = st.dev.cnt
  mmio : st'.dev.mmio = st.dev.mmio
  bound : st'.dev.bound = st.dev.bound

section total
variable {c : Irq.Ctx}

theorem tinv_stable {st st' : S} (h : TInv c st) (s : Stable st st') : TInv c st' := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    rw [s.id]
    exact h.ids i hi
  · rw [s.cur]
    exact h.cur
  · intro i hi
    rw [s.heap] at hi ⊢
    exact h.heap i hi
  · rw [s.sleepers]
    exact h.sleep.sorted
  · intro x hx
    rw [s.sleepers] at hx
    have hcx := h.sleep.cores x hx
    refine ⟨?_, ?_⟩
    · intro a ha
      rw [s.aff] at ha
      exact hcx.1 a ha
    · rw [s.last]
      exact hcx.2
  · intro t
    rw [s.sleepers, s.strong]
    exact h.sleep.refs t
  · rw [s.panicked]
    exact h.panicked

theorem stable_trans {a b d : S} (h1 : Stable a b) (h2 : Stable b d) : Stable a d :=
  ⟨h2.id.trans h1.id, h2.cur.trans h1.cur, h2.heap.trans h1.heap, h2.sleepers.trans h1.sleepers, h2.aff.trans h1.aff,
    h2.last.trans h1.last, h2.strong.trans h1.strong, h2.panicked.trans h1.panicked⟩

theorem tinv_cur {st : S} (h : TInv c st) : ∃ v, st.PerCpu_current c.TPIDR_EL1 = .some v := by
  cases e : st.PerCpu_current c.TPIDR_EL1 with
  | none => exact absurd e h.cur
  | some v => exact ⟨v, rfl⟩

/-- `wake_expired`, with what `on_tick` needs after it. -/
theorem wake_expired_total' {now : UInt64} {st : S} (hc : CtxOk c) (hinv : TInv c st) :
    OkP (Irq.wake_expired c now st) (fun r => TInv c r.2 ∧ r.2.dev = st.dev ∧ r.2.PerCpu_current = st.PerCpu_current ∧
      r.2.PerCpu_ticks = st.PerCpu_ticks) := by
  obtain ⟨r, hr, hi, hh, hs, hd, hp, htk⟩ := wake_expired_total (now := now) hc hinv.ids hinv.heap hinv.sleep
  have k := wake_expired_kept hr (kept_refl st)
  refine ⟨r, hr, ⟨hi, ?_, hh, hs, ?_⟩, hd, k.cur, htk⟩
  · rw [k.cur]
    exact hinv.cur
  · rw [hp]
    exact hinv.panicked

theorem okP_ite' {β : Type} {p : Prop} [Decidable p] {x y : Rust.Out β} {P : β → Prop} (hx : p → OkP x P)
    (hy : ¬p → OkP y P) : OkP (if p then x else y) P := by
  by_cases h : p
  · rw [if_pos h]
    exact hx h
  · rw [if_neg h]
    exact hy h

theorem set_deadline_okP {d : UInt64} {s : S} :
    OkP (Irq.set_deadline c d s) (fun r => r = ((), { s with asm := s.asm ++ [Rust.Arm.Insn.msrCntpCval d,
      Rust.Arm.Insn.msrCntpCtl 1, Rust.Arm.Insn.isb] })) := ⟨_, rfl, rfl⟩

/-- What `on_tick` does after `wake_expired`, as translated
(`Irq.on_tick`'s continuation, word for word): the current thread's idle
tick or time slice, and `need_resched`. -/
def tickTail (c : Irq.Ctx) (cpu : UInt64) : Unit × S → Rust.Out (Unit × S) :=
fun t_6 =>
    let st_6 := t_6.2
    Rust.bind (Rust.expect (st_6.PerCpu_current cpu)) (fun t_7 =>
    let cur := t_7
    (if (st_6.Tcb_is_idle cur) = true then
      let old_1 := st_6.PerCpu_idle_ticks cpu
      let st_7 := { st_6 with PerCpu_idle_ticks := Rust.Field.set st_6.PerCpu_idle_ticks cpu ((st_6.PerCpu_idle_ticks cpu) + (1 : UInt64)) }
      Rust.bind (@Rust.anyM UInt64 Irq.St (fun c_1 st_8 =>
        .ok (decide ((0 : UInt64) < (st_8.PerCpu_nr_queued c_1)), st_8)) (Rust.Arr.toList c.PERCPU c.MAX_CPUS.toNat) st_7) (fun t_8 =>
      let st_9 := t_8.2
      (if t_8.1 = true then
        let st_10 := { st_9 with PerCpu_need_resched := Rust.Field.set st_9.PerCpu_need_resched cpu true }
        .ok ((), st_10)
      else
        .ok ((), st_9)))
    else
      (if (!st_6.POLICY_FIFO) = true then
        let left := st_6.Tcb_slice_left cur
        (if (decide (left ≤ (1 : UInt32))) = true then
          let st_11 := { st_6 with Tcb_slice_left := Rust.Field.set st_6.Tcb_slice_left cur st_6.TIME_SLICE }
          Rust.bind (if (decide ((0 : UInt64) < (st_11.PerCpu_nr_queued cpu))) = true then .ok (true, st_11)
          else
          Rust.bind (@Rust.anyM UInt64 Irq.St (fun c_2 st_12 =>
            .ok ((decide ((st_12.PerCpu_id c_2) ≠ (st_12.PerCpu_id cpu))) && (decide ((1 : UInt64) < (st_12.PerCpu_nr_queued c_2))), st_12)) (Rust.Arr.toList c.PERCPU c.MAX_CPUS.toNat) st_11) (fun t_9 =>
          let st_13 := t_9.2
          .ok (t_9.1, st_13))) (fun t_10 =>
          let st_14 := t_10.2
          let competing := t_10.1
          (if competing = true then
            let st_15 := { st_14 with PerCpu_need_resched := Rust.Field.set st_14.PerCpu_need_resched cpu true }
            .ok ((), st_15)
          else
            .ok ((), st_14)))
        else
          Rust.bind (Rust.sub32 c.ov left (1 : UInt32)) (fun t_11 =>
          let st_16 := { st_6 with Tcb_slice_left := Rust.Field.set st_6.Tcb_slice_left cur t_11 }
          .ok ((), st_16)))
      else
        .ok ((), st_6))))

theorem tickTail_total {u : Unit} {s : S} (hinv : TInv c s) :
    OkP (tickTail c c.TPIDR_EL1 (u, s)) (fun r => TInv c r.2 ∧ r.2.dev = s.dev ∧ r.2.PerCpu_ticks = s.PerCpu_ticks) := by
  unfold tickTail
  obtain ⟨v, hv⟩ := tinv_cur hinv
  refine okP_bind (Q := fun x => x = v) ⟨v, by show Rust.expect (s.PerCpu_current c.TPIDR_EL1) = _; rw [hv]; rfl, rfl⟩ ?_
  intro cur ecur
  subst ecur
  have fin : ∀ (st' : S), Stable s st' → st'.dev = s.dev ∧ st'.PerCpu_ticks = s.PerCpu_ticks →
      TInv c st' ∧ st'.dev = s.dev ∧ st'.PerCpu_ticks = s.PerCpu_ticks :=
    fun st' hs hd => ⟨tinv_stable hinv hs, hd⟩
  apply okP_ite
  · intro _
    refine okP_bind (anyM_pure _ _ _) ?_
    intro t8 h8
    apply okP_ite
    · intro _
      refine okP_ok (fin _ ?_ ?_)
      · rw [h8]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [h8]
        exact ⟨rfl, rfl⟩
    · intro _
      refine okP_ok (fin _ ?_ ?_)
      · rw [h8]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [h8]
        exact ⟨rfl, rfl⟩
  · intro _
    apply okP_ite
    · intro _
      apply okP_ite
      · intro _
        refine okP_bind (Q := fun (r : Bool × S) => Stable s r.2 ∧ r.2.dev = s.dev ∧ r.2.PerCpu_ticks = s.PerCpu_ticks) ?_ ?_
        · apply okP_ite
          · intro _
            exact okP_ok ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
          · intro _
            refine okP_bind (anyM_pure _ _ _) ?_
            intro t9 h9
            exact okP_ok (by rw [h9]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩)
        intro t10 h10
        obtain ⟨s10, d10⟩ := h10
        apply okP_ite
        · intro _
          refine okP_ok (fin _ ?_ ?_)
          · exact ⟨s10.id, s10.cur, s10.heap, s10.sleepers, s10.aff, s10.last, s10.strong, s10.panicked⟩
          · exact d10
        · intro _
          exact okP_ok (fin _ s10 d10)
      · intro hl
        refine okP_bind (Q := fun _ => True) ?_ ?_
        · unfold Rust.sub32
          apply okP_ite'
          · intro _
            exact okP_ok True.intro
          · intro h
            exfalso
            have h1 : ¬(s.Tcb_slice_left cur ≤ 1) := fun e => by
              rw [decide_eq_true e] at hl
              cases hl
            apply h1
            show (s.Tcb_slice_left cur).toNat ≤ (1 : UInt32).toNat
            have e1 : (1 : UInt32).toNat = 1 := rfl
            rw [e1] at h ⊢
            omega
        intro t11 _
        refine okP_ok (fin _ ?_ ?_)
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
    · intro _
      refine okP_ok (fin _ ?_ ?_)
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl⟩

theorem okP_add {a b : UInt64} (hc : CtxOk c) : OkP (Rust.add c.ov a b) (fun _ => True) := by
  rw [hc.wrap]
  exact okP_true okP_add_wrap

/-- The tick count after `on_tick`: this core's one more, or (an early
tick, which only re-arms the timer) unchanged. -/
def Ticked (c : Irq.Ctx) (st st' : S) : Prop :=
  st'.PerCpu_ticks = st.PerCpu_ticks ∨
    st'.PerCpu_ticks = Rust.Field.set st.PerCpu_ticks c.TPIDR_EL1 (st.PerCpu_ticks c.TPIDR_EL1 + 1)

/-- **`on_tick()` returns** in pt-os's release build, from a state with
`TInv`, and keeps `TInv`; it reads the counter but no MMIO register, and
adds one to this core's tick count unless the tick is early. -/
theorem on_tick_total {st : S} (hc : CtxOk c) (hinv : TInv c st) :
    OkP (Irq.on_tick c st) (fun r => TInv c r.2 ∧ DevSame st r.2 ∧ Ticked c st r.2) := by
  unfold Irq.on_tick
  refine okP_bind (⟨_, this_cpu_eq hc, rfl⟩ : OkP (Irq.this_cpu c) (fun x => x = c.TPIDR_EL1)) ?_
  intro cpu ecpu
  subst ecpu
  refine okP_bind (Q := fun (r : UInt64 × S) => r = ((Rust.Dev.readReg st.dev).1, { st with dev := (Rust.Dev.readReg st.dev).2,
    asm := st.asm ++ [Rust.Arm.Insn.isb] })) ⟨_, rfl, rfl⟩ ?_
  intro t1 e1
  have s1 : Stable st t1.2 := by
    rw [e1]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have d1 : t1.2.dev = (Rust.Dev.readReg st.dev).2 := by
    rw [e1]
  have k1 : t1.2.PerCpu_ticks = st.PerCpu_ticks := by
    rw [e1]
  have post : ∀ (t6 : Unit × S), TInv c t6.2 ∧ t6.2.dev = (Rust.Dev.readReg st.dev).2 ∧ Ticked c st t6.2 →
      OkP (tickTail c c.TPIDR_EL1 t6) (fun r => TInv c r.2 ∧ DevSame st r.2 ∧ Ticked c st r.2) := by
    intro t6 h6
    refine okP_mono (tickTail_total (u := t6.1) h6.1) ?_
    intro r hr
    have e := hr.2.1.trans h6.2.1
    refine ⟨hr.1, ⟨congrArg Rust.Dev.n e, congrArg Rust.Dev.cnt e, congrArg Rust.Dev.mmio e, congrArg Rust.Dev.bound e⟩, ?_⟩
    rcases h6.2.2 with h | h
    · exact Or.inl (hr.2.2.trans h)
    · exact Or.inr (hr.2.2.trans h)
  apply okP_ite
  · intro _
    refine okP_bind set_deadline_okP ?_
    intro t2 e2
    have s2 : Stable t1.2 t2.2 := by
      rw [e2]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have d2 : t2.2.dev = t1.2.dev := by
      rw [e2]
    have k2 : t2.2.PerCpu_ticks = t1.2.PerCpu_ticks := by
      rw [e2]
    have e := d2.trans d1
    exact okP_ok ⟨tinv_stable hinv (stable_trans s1 s2), ⟨congrArg Rust.Dev.n e, congrArg Rust.Dev.cnt e,
      congrArg Rust.Dev.mmio e, congrArg Rust.Dev.bound e⟩, Or.inl (k2.trans k1)⟩
  · intro _
    refine okP_bind (okP_add hc) ?_
    intro t3 _
    apply okP_ite
    · intro _
      refine okP_bind (okP_add hc) ?_
      intro t4 _
      refine okP_bind set_deadline_okP ?_
      intro t5 e5
      have s5 : Stable t1.2 t5.2 := by
        rw [e5]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have d5 : t5.2.dev = t1.2.dev := by
        rw [e5]
      have k5 : t5.2.PerCpu_ticks = st.PerCpu_ticks := by
        rw [e5]
        exact k1
      refine okP_bind (wake_expired_total' hc ?_) ?_
      · exact tinv_stable hinv (stable_trans (stable_trans s1 s5) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      intro t6 h6
      refine post t6 ⟨h6.1, h6.2.1.trans (d5.trans d1), Or.inr ?_⟩
      rw [h6.2.2.2]
      show Rust.Field.set t5.2.PerCpu_ticks c.TPIDR_EL1 (t5.2.PerCpu_ticks c.TPIDR_EL1 + 1) = _
      rw [k5]
    · intro _
      refine okP_bind set_deadline_okP ?_
      intro t5 e5
      have s5 : Stable t1.2 t5.2 := by
        rw [e5]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have d5 : t5.2.dev = t1.2.dev := by
        rw [e5]
      have k5 : t5.2.PerCpu_ticks = st.PerCpu_ticks := by
        rw [e5]
        exact k1
      refine okP_bind (wake_expired_total' hc ?_) ?_
      · exact tinv_stable hinv (stable_trans (stable_trans s1 s5) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      intro t6 h6
      refine post t6 ⟨h6.1, h6.2.1.trans (d5.trans d1), Or.inr ?_⟩
      rw [h6.2.2.2]
      show Rust.Field.set t5.2.PerCpu_ticks c.TPIDR_EL1 (t5.2.PerCpu_ticks c.TPIDR_EL1 + 1) = _
      rw [k5]

end total

/-! ### The GIC loop and the dispatch -/

/-- What the loop body may do, for a `loopDec` that returns `brk`. -/
def StepOk {σ ρ : Type} (m : σ → Nat) (P Q : σ → Prop) (s : σ) (c : Rust.Ctl σ ρ) : Prop :=
  match c with
  | .next s' => P s' ∧ m s' < m s
  | .brk s' => Q s'
  | .ret _ => False

theorem loopN_brk {σ ρ : Type} (m : σ → Nat) (P Q : σ → Prop) (body : σ → Rust.Out (Rust.Ctl σ ρ))
    (hstep : ∀ s, P s → OkP (body s) (StepOk m P Q s)) :
    ∀ (n : Nat) (s : σ), m s < n → P s → ∃ s', Rust.loopN m n s body = .ok (.brk s') ∧ Q s' := by
  intro n
  induction n with
  | zero =>
    intro s hm _
    exact absurd hm (by omega)
  | succ n ih =>
    intro s hm hP
    obtain ⟨c, hc, hcs⟩ := hstep s hP
    unfold Rust.loopN
    rw [hc, Rust.bind_ok]
    cases c with
    | next s' =>
      obtain ⟨hP', hlt⟩ := hcs
      show ∃ s'', (if m s' < m s then Rust.loopN m n s' body else .ub) = .ok (.brk s'') ∧ Q s''
      rw [if_pos hlt]
      exact ih s' (by omega) hP'
    | brk s' => exact ⟨s', rfl, hcs⟩
    | ret r => exact hcs.elim

section total
variable {c : Irq.Ctx}

theorem loopDec_okP {σ ρ : Type} {m : σ → Nat} {P Q : σ → Prop} {body : σ → Rust.Out (Rust.Ctl σ ρ)} {s : σ}
    (hstep : ∀ s, P s → OkP (body s) (StepOk m P Q s)) (hP : P s) :
    OkP (Rust.loopDec m s body) (fun r => ∃ s', r = .brk s' ∧ Q s') := by
  obtain ⟨s', hl, hQ⟩ := loopN_brk m P Q body hstep (m s + 1) s (by omega) hP
  exact ⟨_, hl, s', rfl, hQ⟩

/-- The address of `GICC_IAR` as `ack` computes it. -/
theorem iar_addr : Irq.GICC c + Irq.GICC_IAR c = GICC_IAR_ADDR := by decide
theorem eoir_addr : Irq.GICC c + Irq.GICC_EOIR c = GICC_EOIR_ADDR := by decide

theorem okP_add_eq {a b : UInt64} (hc : CtxOk c) : OkP (Rust.add c.ov a b) (fun v => v = a + b) := by
  rw [hc.wrap]
  exact okP_add_wrap

/-- `ack()`, computed: the next value of `GICC_IAR`, `None` if it is
spurious. -/
theorem ack_okP {s : S} (hc : CtxOk c) :
    OkP (Irq.ack c s) (fun r =>
      r.1 = (if decide ((s.dev.mmio GICC_IAR_ADDR (s.dev.cnt GICC_IAR_ADDR) &&& (1023 : UInt32)) = Irq.SPURIOUS c) = true
        then .none else .some (s.dev.mmio GICC_IAR_ADDR (s.dev.cnt GICC_IAR_ADDR))) ∧
      Stable s r.2 ∧ r.2.dev.n = s.dev.n + 1 ∧
      r.2.dev.cnt = Rust.Field.set s.dev.cnt GICC_IAR_ADDR (s.dev.cnt GICC_IAR_ADDR + 1) ∧
      r.2.dev.mmio = s.dev.mmio ∧ r.2.dev.bound = s.dev.bound) := by
  unfold Irq.ack
  refine okP_bind (okP_add_eq hc) ?_
  intro a ea
  rw [ea, iar_addr]
  unfold Irq.rd Rust.mmioRead32
  rw [if_pos (by decide : GICC_IAR_ADDR.toNat % 4 = 0 ∧ GICC_IAR_ADDR.toNat ≠ 0), Rust.bind_ok, Rust.bind_ok]
  exact okP_ok ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

theorem eoi_okP {iar : UInt32} {s : S} (hc : CtxOk c) :
    OkP (Irq.eoi c iar s) (fun r => Stable s r.2 ∧ DevSame s r.2) := by
  unfold Irq.eoi
  refine okP_bind (okP_add_eq hc) ?_
  intro a ea
  rw [ea, eoir_addr]
  unfold Irq.wr Rust.mmioWrite32
  rw [if_pos (by decide : GICC_EOIR_ADDR.toNat % 4 = 0 ∧ GICC_EOIR_ADDR.toNat ≠ 0), Rust.bind_ok, Rust.bind_ok]
  exact okP_ok ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- The GIC answers spurious within the run's bound: for some `k`, the
`k`-th read of `GICC_IAR` from now is spurious and the bound leaves room
for `k + 1` reads. -/
def GicQuiets (s : S) : Prop :=
  ∃ k, s.dev.n + k < s.dev.bound ∧
    (s.dev.mmio GICC_IAR_ADDR (s.dev.cnt GICC_IAR_ADDR + k) &&& (1023 : UInt32)) = (1023 : UInt32)

/-- **`dispatch_irqs(handler)` returns** if the GIC quiets and each call
of `handler` returns, keeping `TInv` and making no MMIO read. -/
theorem dispatch_irqs_total {handler : Irq.Irq → S → Rust.Out (Unit × S)} {st : S} (hc : CtxOk c)
    (hh : ∀ i s, TInv c s → OkP (handler i s) (fun r => TInv c r.2 ∧ DevSame s r.2)) (hinv : TInv c st)
    (hq : GicQuiets st) : OkP (Irq.dispatch_irqs c handler st) (fun r => TInv c r.2) := by
  unfold Irq.dispatch_irqs
  let P : S → Prop := fun s => TInv c s ∧ GicQuiets s
  refine okP_bind (loopDec_okP (P := P) (Q := TInv c) ?_ ⟨hinv, hq⟩) ?_
  · intro s hp
    obtain ⟨hinv, k, hk, hsp⟩ := hp
    refine okP_bind (ack_okP hc) ?_
    intro t ht
    obtain ⟨e1, hs1, hn1, hc1, hm1, hb1⟩ := ht
    have hinv1 := tinv_stable hinv hs1
    rw [e1]
    by_cases hsp0 : (s.dev.mmio GICC_IAR_ADDR (s.dev.cnt GICC_IAR_ADDR) &&& (1023 : UInt32)) = Irq.SPURIOUS c
    · rw [if_pos (decide_eq_true hsp0)]
      exact okP_ok hinv1
    · rw [if_neg (fun e => hsp0 (of_decide_eq_true e))]
      -- `k > 0`: the read just made was not spurious
      have hk0 : k ≠ 0 := by
        intro e
        rw [e, Nat.add_zero] at hsp
        exact hsp0 hsp
      have hbr : ∀ (i : Irq.Irq), OkP (Rust.bind (handler i t.2)
          (fun t_1 => Rust.bind (Irq.eoi c (s.dev.mmio GICC_IAR_ADDR (s.dev.cnt GICC_IAR_ADDR)) t_1.2)
            (fun t_2 => (Rust.Out.ok (Rust.Ctl.next t_2.2) : Rust.Out (Rust.Ctl S (Unit × S))))))
          (StepOk (fun s => Rust.Dev.left s.dev) P (TInv c) s) := by
        intro i
        refine okP_bind (hh i t.2 hinv1) ?_
        intro t1 h1
        refine okP_bind (eoi_okP hc) ?_
        intro t2 h2
        refine okP_ok ⟨⟨tinv_stable h1.1 h2.1, k - 1, ?_, ?_⟩, ?_⟩
        · rw [h2.2.n, h1.2.n, h2.2.bound, h1.2.bound, hn1, hb1]
          omega
        · rw [h2.2.cnt, h1.2.cnt, h2.2.mmio, h1.2.mmio, hc1, hm1, Rust.Field.set_same]
          have e : s.dev.cnt GICC_IAR_ADDR + 1 + (k - 1) = s.dev.cnt GICC_IAR_ADDR + k := by omega
          rw [e]
          exact hsp
        · show t2.2.dev.bound - t2.2.dev.n < s.dev.bound - s.dev.n
          rw [h2.2.n, h1.2.n, h2.2.bound, h1.2.bound, hn1, hb1]
          omega
      apply okP_ite
      · intro _
        exact hbr _
      · intro _
        apply okP_ite
        · intro _
          exact hbr _
        · intro _
          apply okP_ite
          · intro _
            exact hbr _
          · intro _
            exact hbr _
  intro r hr
  obtain ⟨s', e, hQ⟩ := hr
  subst e
  exact okP_ok hQ

/-- What is assumed of the UART's interrupt handler for total correctness:
it returns, keeps `TInv`, and makes no read of the GIC (nor changes the
device inputs). -/
def UartTotal (c : Irq.Ctx) (uart : S → Rust.Out (Unit × S)) : Prop :=
  ∀ s, TInv c s → OkP (uart s) (fun r => TInv c r.2 ∧ DevSame s r.2)

/-- **`irq_dispatch()` returns** (no panic, no undefined behaviour, the
GIC loop terminates) in pt-os's release build, from a state with `TInv`
in which the GIC quiets, given that the UART's handler returns. -/
theorem irq_dispatch_total {uart : S → Rust.Out (Unit × S)} {st : S} (hc : CtxOk c) (hu : UartTotal c uart)
    (hinv : TInv c st) (hq : GicQuiets st) : OkP (Irq.irq_dispatch c uart st) (fun r => TInv c r.2) := by
  unfold Irq.irq_dispatch
  rw [hinv.panicked, if_neg (fun e => by cases e)]
  unfold Irq.irq_dispatch.j
  refine okP_bind (dispatch_irqs_total hc ?_ hinv hq) ?_
  · intro i s hs
    cases i with
    | Timer =>
      refine okP_bind (on_tick_total hc hs) ?_
      intro t ht'
      have ht : TInv c t.2 ∧ DevSame s t.2 := ⟨ht'.1, ht'.2.1⟩
      refine okP_bind (⟨_, this_cpu_eq hc, rfl⟩ : OkP (Irq.this_cpu c) (fun x => x = c.TPIDR_EL1)) ?_
      intro t1 _
      apply okP_ite
      · intro _
        exact okP_bind (okP_ok (P := fun _ => True) True.intro) (fun _ _ => okP_ok ht)
      · intro _
        exact okP_ok ht
    | Reschedule =>
      refine okP_bind (⟨_, this_cpu_eq hc, rfl⟩ : OkP (Irq.this_cpu c) (fun x => x = c.TPIDR_EL1)) ?_
      intro t3 _
      exact okP_ok ⟨tinv_stable hs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
    | Uart =>
      refine okP_bind (hu s hs) ?_
      intro t4 h4
      exact okP_ok h4
    | Other x =>
      exact okP_ok ⟨tinv_stable hs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
  intro t5 h5
  rw [h5.panicked, if_neg (fun e => by cases e)]
  exact okP_ok h5

end total

end PtOs.IrqRust
