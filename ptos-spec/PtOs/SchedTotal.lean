/-!
# The scheduler core returns: `schedule_impl` is totally correct

`PtOs.SchedRust` proves what every run of the translated `schedule_impl`
(`sched/mod.rs:589-655`) that *returns* does. This file proves that it
returns: no panic (`expect`, the canary check, a failed allocation, an
index out of bounds, an arithmetic overflow, the `debug_assert!`) and no
undefined behaviour (an `Arc` operation on a freed `Tcb`, a misaligned or
null read), in both build profiles, under stated conditions:

* `CtxOk c`: `TPIDR_EL1` holds a `PerCpu` pointer (nonzero, 8-aligned:
  `this_cpu`), and there are between 1 and 8 cores (pt-os has 4,
  `platform/mod.rs:39`; `1 << cpu.id` is a `u8` shift).
* `SInv c st` (the calling core's state), field by field:
  - `irqs`: in debug builds, IRQs are masked (`debug_assert!`; every caller,
    `schedule` and `irq_exit`, runs with them masked: an invariant);
  - `id`: this core's id is a core (`PERCPU[i].id = i` at boot: an
    invariant);
  - `cur`: this core has a current thread (`expect("no current thread")`),
    whose strong count is at least 1 (the `current` slot holds a
    reference: an invariant) and at most `2^63 - 3` (`Arc::clone` aborts
    past `isize::MAX`: environmental, the count is bounded by memory);
  - `canary`: if the current thread is not the idle thread and has a
    stack, the stack's first word is readable and holds `CANARY`
    (otherwise pt-os panics on purpose, "stack overflow": environmental,
    no kernel stack overflowed);
  - `idle`: this core has an idle thread (`expect("no idle thread")`; the
    boot path's `init_idle_thread`: an invariant), with a strong count
    between 1 and `2^63 - 3` (as for `cur`);
  - `heap`: no allocation fails from now on (`HeapOk`: environmental, the
    kernel heap is not exhausted; `RunQueue::push` may grow the queue).
* `SwitchTotal c sw`: the contract of `switch_context`, as the calling
  thread sees it (it returns when some thread switches back to it): it
  returns, and hands `finish_switch` a raw `Arc<Tcb>` whose strong count
  is not zero (the reference `Arc::into_raw` gave up in that thread's
  `schedule_impl`), whose `rq_cpu` is a core (it was set from a core's
  id), whose stack, if any, has a size `Layout::from_size_align` accepts
  (`size + 15 ≤ isize::MAX`: thread stacks are a few pages), with the heap
  still able to allocate. It is asked only of calls whose handoff has a
  nonzero strong count, from a state where allocations succeed, which
  `schedule_impl`'s own code is proved to provide.

`schedule_impl_total` is the result; one lemma per function
(`pop_where_pure`, `try_steal_work_total`, `pick_next_total`,
`push_total`, `release_total`, `reap_total`, `finish_switch_total`,
`load_ttbr0_total`, the join points `j_1`..`j_4`).

What `schedule_impl`'s own code needs is proved, not assumed: the
`current` slot it empties stays empty until the switch (so both
`Option<Arc>` drops of it are no-ops), no strong count goes down before
the switch (so the handoff's count is the current thread's, at least 1),
and the counts it clones (`prev` when it is requeued, the idle thread
when nothing else is ready) stay below `isize::MAX`. Only the strong
counts of `prev` and the idle thread are needed: no `Arc` popped from a
run queue is dropped before the switch (it becomes `current`), except
when it is `prev` itself, whose count is at least 1.
-/

import PtOs.IrqRust

namespace PtOs.SchedTotal

open PtOs.SchedRust (CtlOk)
open PtOs.IrqRust (OkP okP_ok okP_bind okP_ite okP_opt okP_mono okP_index okP_grow okP_drop okP_ite')

abbrev S := Schedule.St

/-! ## Conditions -/

structure CtxOk (c : Schedule.Ctx) : Prop where
  tp0 : c.TPIDR_EL1.toNat ≠ 0
  tp8 : c.TPIDR_EL1.toNat % 8 = 0
  cpus : 0 < c.MAX_CPUS.toNat
  cpus8 : c.MAX_CPUS.toNat ≤ 8

/-- No allocation fails from now on (the kernel heap is not exhausted). -/
def HeapOk (st : S) : Prop := ∀ i, st.heap.tries ≤ i → st.heap.fails i = false

/-- What a call leaves alone: this and the other cores' `current`, idle
thread and id, and which allocations fail (it may allocate). -/
structure Fr (st st' : S) : Prop where
  cur : st'.PerCpu_current = st.PerCpu_current
  idle : st'.PerCpu_idle = st.PerCpu_idle
  id : st'.PerCpu_id = st.PerCpu_id
  fails : st'.heap.fails = st.heap.fails
  tries : st.heap.tries ≤ st'.heap.tries

theorem fr_refl (st : S) : Fr st st := ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem fr_trans {a b d : S} (h1 : Fr a b) (h2 : Fr b d) : Fr a d :=
  ⟨h2.cur.trans h1.cur, h2.idle.trans h1.idle, h2.id.trans h1.id, h2.fails.trans h1.fails, Nat.le_trans h1.tries h2.tries⟩

theorem fr_trans' {a b d : S} (h2 : Fr b d) (h1 : Fr a b) : Fr a d := fr_trans h1 h2

theorem heapOk_fr {st st' : S} (h : HeapOk st) (f : Fr st st') : HeapOk st' := by
  intro i hi
  rw [f.fails]
  exact h i (Nat.le_trans f.tries hi)

/-- What `finish_switch` needs of the thread `t` that switched out and the
state the switch returns in. -/
structure FinishOk (c : Schedule.Ctx) (st : S) (t : UInt64) : Prop where
  strong : st.Tcb_strong t ≠ 0
  rq : (st.Tcb_rq_cpu t).toNat < c.MAX_CPUS.toNat
  stack : ∀ sk, st.Tcb_stack t = .some sk → sk.size.toNat + 15 ≤ 2 ^ 63 - 1
  heap : HeapOk st

/-- The contract of `switch_context(prev_sp, next_sp, handoff)`: called
with a handoff whose strong count is not zero, from a state where
allocations succeed, it returns (when a thread switches back to the
caller) the raw `Arc<Tcb>` of the thread that switched out, which
`finish_switch` can take back. -/
def SwitchTotal (c : Schedule.Ctx) (sw : UInt64 → UInt64 → UInt64 → S → Rust.Out (UInt64 × S)) : Prop :=
  ∀ (a b h : UInt64) (st : S), st.Tcb_strong h ≠ 0 → HeapOk st → OkP (sw a b h st) (fun r => FinishOk c r.2 r.1)

/-- The calling core's state (`c.TPIDR_EL1` is its `PerCpu`). -/
structure SInv (c : Schedule.Ctx) (st : S) : Prop where
  irqs : c.ov = .panic → (st.daif &&& ((1 : UInt64) <<< (7 : UInt64))) ≠ 0
  id : (st.PerCpu_id c.TPIDR_EL1).toNat < c.MAX_CPUS.toNat
  cur : ∃ p, st.PerCpu_current c.TPIDR_EL1 = .some p ∧ st.Tcb_strong p ≠ 0 ∧ st.Tcb_strong p ≤ 2 ^ 63 - 3
  canary : ∀ p sk, st.PerCpu_current c.TPIDR_EL1 = .some p → st.Tcb_is_idle p = false → st.Tcb_stack p = .some sk →
    Rust.readUsize st.mem sk.base = .ok (Schedule.CANARY c)
  idle : ∃ i, st.PerCpu_idle c.TPIDR_EL1 = .some i ∧ st.Tcb_strong i ≠ 0 ∧ st.Tcb_strong i ≤ 2 ^ 63 - 3
  heap : HeapOk st

/-! ## Generic shapes -/

theorem okP_loopThen {α ρ β : Type} {I : α → Prop} {J : ρ → Prop} {P : β → Prop} {c : Rust.Ctl α ρ}
    {k : α → Rust.Out β} {ret : ρ → Rust.Out β} (hc : CtlOk I J c) (hk : ∀ s, I s → OkP (k s) P)
    (hr : ∀ x, J x → OkP (ret x) P) : OkP (Rust.loopThen c k ret) P := by
  cases c with
  | next s => exact hk s hc
  | brk s => exact hk s hc
  | ret x => exact hr x hc

theorem okP_ov {β : Type} {ov : Rust.Overflow} {a b : Rust.Out β} {P : β → Prop} (ha : ov = .panic → OkP a P)
    (hb : ov = .wrap → OkP b P) : OkP (@Rust.Overflow.rec (fun _ => Rust.Out β) a b ov) P := by
  cases ov with
  | panic => exact ha rfl
  | wrap => exact hb rfl

theorem forN_okP {α ρ : Type} {I : α → Prop} {J : ρ → Prop} {body : UInt64 → α → Rust.Out (Rust.Ctl α ρ)} {B : Nat}
    (hB : B < 2 ^ 64) (hb : ∀ (i : UInt64) (s : α), I s → i.toNat < B → OkP (body i s) (CtlOk I J)) (n : Nat) :
    ∀ (i : UInt64) (s : α), I s → i.toNat + n ≤ B → OkP (Rust.forN n i s body) (CtlOk I J) := by
  induction n with
  | zero =>
    intro i s hs _
    exact okP_ok hs
  | succ n ih =>
    intro i s hs hi
    refine okP_bind (hb i s hs (by omega)) ?_
    intro c1 hc1
    cases c1 with
    | next s' =>
      have e : (i + 1).toNat = i.toNat + 1 := Frame.u64_add (by show i.toNat + 1 < 2 ^ 64; omega)
      exact ih (i + 1) s' hc1 (by rw [e]; omega)
    | brk s' => exact okP_ok hc1
    | ret x => exact okP_ok hc1

theorem forNRev_okP {α ρ : Type} {I : α → Prop} {J : ρ → Prop} {body : UInt64 → α → Rust.Out (Rust.Ctl α ρ)} {B : Nat}
    (hb : ∀ (i : UInt64) (s : α), I s → i.toNat < B → OkP (body i s) (CtlOk I J)) (n : Nat) :
    ∀ (i : UInt64) (s : α), I s → n ≤ i.toNat → i.toNat ≤ B → OkP (Rust.forNRev n i s body) (CtlOk I J) := by
  induction n with
  | zero =>
    intro i s hs _ _
    exact okP_ok hs
  | succ n ih =>
    intro i s hs hn hi
    have e : (i - 1).toNat = i.toNat - 1 := Frame.u64_sub (by have e1 : (1 : UInt64).toNat = 1 := rfl; rw [e1]; omega)
    refine okP_bind (hb (i - 1) s hs (by rw [e]; omega)) ?_
    intro c1 hc1
    cases c1 with
    | next s' => exact ih (i - 1) s' hc1 (by rw [e]; omega) (by rw [e]; omega)
    | brk s' => exact okP_ok hc1
    | ret x => exact okP_ok hc1

theorem positionM_pure {α : Type} {f : α → S → Rust.Out (Bool × S)} (hf : ∀ a s, OkP (f a s) (fun r => r.2 = s)) :
    ∀ (l : List α) (s : S), OkP (Rust.positionM f l s) (fun r => r.2 = s) := by
  intro l
  induction l with
  | nil =>
    intro s
    exact okP_ok rfl
  | cons a l ih =>
    intro s
    show OkP (Rust.bind (f a s) (fun r => if r.1 = true then .ok (.some 0, r.2)
      else Rust.bind (Rust.positionM f l r.2) (fun q => .ok (Option.map (fun (i : UInt64) => i + 1) q.1, q.2)))) _
    refine okP_bind (hf a s) ?_
    intro r hr
    apply okP_ite
    · intro _
      exact okP_ok hr
    · intro _
      refine okP_bind (ih r.2) ?_
      intro q hq
      exact okP_ok (hq.trans hr)


theorem okP_expect {α : Type} {o : Option α} {a : α} (h : o = .some a) : OkP (Rust.expect o) (fun x => x = a) := by
  rw [h]
  exact okP_ok rfl

/-! ## The functions -/

section total
variable {c : Schedule.Ctx}

theorem this_cpu_eq (hc : CtxOk c) : Schedule.this_cpu c = .ok c.TPIDR_EL1 := by
  unfold Schedule.this_cpu
  rw [El1Rust.objRef_ok hc.tp0 hc.tp8]
  rfl

theorem this_cpu_okP (hc : CtxOk c) : OkP (Schedule.this_cpu c) (fun x => x = c.TPIDR_EL1) :=
  ⟨_, this_cpu_eq hc, rfl⟩

theorem band_total {p : UInt8} : OkP (Schedule.band c p) (fun b => b.toNat < 4) := by
  unfold Schedule.band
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

theorem priority_okP {p : UInt64} {s : S} : OkP (Schedule.Tcb.priority c p s) (fun r => r = (s.Tcb_prio p, s)) :=
  ⟨_, rfl, rfl⟩

theorem allowed_on_pure {p cpu : UInt64} {st : S} :
    OkP (Schedule.Tcb.allowed_on c p cpu st) (fun r => r.2 = st) := by
  unfold Schedule.Tcb.allowed_on
  refine okP_bind (Q := fun (r : Bool × S) => r.2 = st) ?_ ?_
  · unfold Rust.isNoneOrM
    apply okP_opt
    · intro a _
      exact okP_ok rfl
    · intro _
      exact okP_ok rfl
  · intro t ht
    exact okP_ok ht

/-- `pop_where(ok)` returns, with the state unchanged, if `ok` does. -/
theorem pop_where_pure {rq : Schedule.RunQueue} {ok : UInt64 → S → Rust.Out (Bool × S)} {st : S}
    (hok : ∀ t s, OkP (ok t s) (fun r => r.2 = s)) :
    OkP (Schedule.RunQueue.pop_where c rq ok st) (fun r => r.2.2 = st) := by
  unfold Schedule.RunQueue.pop_where
  refine okP_bind (Q := CtlOk (fun s => s = st) (fun x : Option UInt64 × Schedule.RunQueue × S => x.2.2 = st)) ?_ ?_
  · show OkP (Rust.forNRev ((Schedule.BANDS c).toNat - (0 : UInt64).toNat) (Schedule.BANDS c) st _) _
    refine forNRev_okP (B := 4) ?_ _ _ _ rfl (by show 4 - 0 ≤ 4; decide) (by show 4 ≤ 4; decide)
    intro i s hs hi
    have hi' : i.toNat < (Schedule.BANDS c).toNat := hi
    refine okP_bind (okP_index hi') ?_
    intro t _
    refine okP_bind (positionM_pure hok t s) ?_
    intro t1 h1
    apply okP_opt
    · intro x _
      refine okP_bind (okP_index hi') ?_
      intro t2 _
      refine okP_bind (Q := fun _ => True) ⟨_, Rust.update_ok _ _ hi', True.intro⟩ ?_
      intro a _
      exact okP_ok (h1.trans hs)
    · intro _
      exact okP_ok (h1.trans hs)
  · intro t3 h3
    exact okP_loopThen h3 (fun s hs => okP_ok hs) (fun x hx => okP_ok hx)

theorem publish_current_total {cpu t : UInt64} {st : S} :
    OkP (Schedule.publish_current c cpu t st) (fun r => Fr st r.2 ∧ r.2.Tcb_strong = st.Tcb_strong) := by
  unfold Schedule.publish_current
  refine okP_bind priority_okP ?_
  intro t1 e1
  subst e1
  exact okP_ok ⟨⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩, rfl⟩

/-- **`try_steal_work(cpu)` returns**, if `cpu`'s id is a core; it
changes no strong count and no `current`/idle slot. -/
theorem try_steal_work_total {cpu : UInt64} {st : S} (hc : CtxOk c) (hid : (st.PerCpu_id cpu).toNat < c.MAX_CPUS.toNat) :
    OkP (Schedule.try_steal_work c cpu st) (fun r => Fr st r.2 ∧ r.2.Tcb_strong = st.Tcb_strong) := by
  unfold Schedule.try_steal_work
  have e1 : (1 : UInt64).toNat = 1 := rfl
  have hM := hc.cpus
  have hM8 := hc.cpus8
  refine okP_bind (Q := CtlOk (fun s : S => Fr st s ∧ s.Tcb_strong = st.Tcb_strong)
    (fun x : Option UInt64 × S => Fr st x.2 ∧ x.2.Tcb_strong = st.Tcb_strong)) ?_ ?_
  · show OkP (Rust.forN (c.MAX_CPUS.toNat - (1 : UInt64).toNat) 1 st _) _
    refine forN_okP (B := c.MAX_CPUS.toNat) (Frame.u64_lt _) ?_ _ _ _ ⟨fr_refl st, rfl⟩ (by rw [e1]; omega)
    intro i s hs hi
    have hid' : (s.PerCpu_id cpu).toNat < c.MAX_CPUS.toNat := by rw [hs.1.id]; exact hid
    refine okP_bind (Q := fun (t : UInt64) => t = s.PerCpu_id cpu + i)
      ⟨_, Rust.add_ok c.ov (show (s.PerCpu_id cpu).toNat + i.toNat < 2 ^ 64 by omega), rfl⟩ ?_
    intro t _
    refine okP_bind (Q := fun (t1 : UInt64) => t1.toNat < c.MAX_CPUS.toNat) ?_ ?_
    · unfold Rust.rem
      rw [if_neg (by omega)]
      exact okP_ok (by rw [UInt64.toNat_mod]; exact Nat.mod_lt _ hM)
    intro t1 ht1
    refine okP_bind (okP_index ht1) ?_
    intro victim _
    apply okP_ite
    · intro _
      exact okP_ok hs
    · intro _
      refine okP_bind (pop_where_pure (fun t3 st2 => okP_bind allowed_on_pure (fun t4 h4 => okP_ok h4))) ?_
      intro t5 h5
      have k : Fr st t5.2.2 ∧ t5.2.2.Tcb_strong = st.Tcb_strong := by
        rw [h5]
        exact hs
      apply okP_opt
      · intro x _
        exact okP_ok ⟨⟨k.1.cur, k.1.idle, k.1.id, k.1.fails, k.1.tries⟩, k.2⟩
      · intro _
        exact okP_ok ⟨⟨k.1.cur, k.1.idle, k.1.id, k.1.fails, k.1.tries⟩, k.2⟩
  · intro t7 h7
    exact okP_loopThen h7 (fun s hs => okP_ok hs) (fun x hx => okP_ok hx)

/-- **`pick_next(cpu, prev)` returns**, if `cpu`'s id is a core and `cpu`
has an idle thread; it changes no strong count and no `current`/idle
slot. -/
theorem pick_next_total {cpu prev : UInt64} {st : S} (hc : CtxOk c) (hid : (st.PerCpu_id cpu).toNat < c.MAX_CPUS.toNat)
    (hidle : st.PerCpu_idle cpu ≠ .none) :
    OkP (Schedule.pick_next c cpu prev st) (fun r => Fr st r.2 ∧ r.2.Tcb_strong = st.Tcb_strong) := by
  unfold Schedule.pick_next
  refine okP_bind (pop_where_pure (fun t s => okP_ok rfl)) ?_
  intro t1 h1
  obtain ⟨o, rq', s1⟩ := t1
  have h1' : s1 = st := h1
  subst h1'
  apply okP_opt
  · intro t2 _
    refine okP_bind publish_current_total ?_
    intro t3 h3
    exact okP_ok ⟨fr_trans' h3.1 ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩, h3.2⟩
  · intro _
    obtain ⟨i, hi⟩ : ∃ i, s1.PerCpu_idle cpu = .some i := by
      cases e : s1.PerCpu_idle cpu with
      | none => exact absurd e hidle
      | some i => exact ⟨i, rfl⟩
    refine okP_bind (okP_expect hi) ?_
    intro idle _
    refine okP_bind publish_current_total ?_
    intro t5 h5
    have f5 : Fr s1 t5.2 := fr_trans' h5.1 ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
    have g5 : t5.2.Tcb_strong = s1.Tcb_strong := h5.2
    refine okP_bind (try_steal_work_total hc (by rw [f5.id]; exact hid)) ?_
    intro t6 h6
    apply okP_opt
    · intro x _
      refine okP_bind publish_current_total ?_
      intro t8 h8
      exact okP_ok ⟨fr_trans f5 (fr_trans h6.1 h8.1), h8.2.trans (h6.2.trans g5)⟩
    · intro _
      exact okP_ok ⟨fr_trans f5 h6.1, h6.2.trans g5⟩

theorem push_total {rq : Schedule.RunQueue} {p : UInt64} {st : S} (hh : HeapOk st) :
    OkP (Schedule.RunQueue.push c rq p st) (fun r => Fr st r.2.2 ∧ r.2.2.Tcb_strong = st.Tcb_strong) := by
  unfold Schedule.RunQueue.push
  refine okP_bind priority_okP ?_
  intro t1 e1
  subst e1
  refine okP_bind band_total ?_
  intro b hb
  refine okP_bind (okP_index (n := (Schedule.BANDS c).toNat) hb) ?_
  intro t3 _
  refine okP_bind (okP_grow (hh _ (Nat.le_refl _))) ?_
  intro h' hg
  refine okP_bind (P := fun (r : Unit × Schedule.RunQueue × S) => Fr st r.2.2 ∧ r.2.2.Tcb_strong = st.Tcb_strong)
    (Q := fun _ => True) ⟨_, Rust.update_ok _ _ hb, True.intro⟩ ?_
  intro a _
  refine okP_ok ⟨⟨rfl, rfl, rfl, hg.1, ?_⟩, rfl⟩
  show st.heap.tries ≤ h'.tries
  rw [hg.2]
  exact Nat.le_succ _

theorem should_preempt_total {p : UInt64} {prio : UInt8} {st : S} :
    OkP (Schedule.should_preempt c p prio st) (fun r => r.2 = st) := by
  unfold Schedule.should_preempt
  refine okP_bind (Q := fun _ => True) ?_ ?_
  · apply okP_ite
    · intro _
      exact okP_ok True.intro
    · intro _
      exact okP_bind band_total (fun _ _ => okP_bind band_total (fun _ _ => okP_ok True.intro))
  intro _ _
  exact okP_ok rfl

theorem kick_total {cpu : UInt64} {st : S} (hc : CtxOk c) (hcpu : cpu.toNat < c.MAX_CPUS.toNat) :
    OkP (Schedule.kick c cpu st) (fun r => r.2.Tcb_strong = st.Tcb_strong) := by
  unfold Schedule.kick
  refine okP_bind (okP_index hcpu) ?_
  intro t _
  refine okP_bind (okP_ok (P := fun (r : UInt64 × S) => r.2.Tcb_strong = st.Tcb_strong) rfl) ?_
  intro t1 h1
  refine okP_bind (this_cpu_okP hc) ?_
  intro t2 _
  refine okP_bind (okP_ok (P := fun (r : Unit × S) => r.2.Tcb_strong = st.Tcb_strong) h1) ?_
  intro t3 h3
  apply okP_ite
  · intro _
    exact okP_bind (okP_ok (P := fun _ => True) True.intro) (fun _ _ => okP_ok h3)
  · intro _
    exact okP_ok h3

theorem maybe_preempt_total {cpu : UInt64} {prio : UInt8} {st : S} (hc : CtxOk c) (hcpu : cpu.toNat < c.MAX_CPUS.toNat) :
    OkP (Schedule.maybe_preempt c cpu prio st) (fun r => r.2.Tcb_strong = st.Tcb_strong) := by
  unfold Schedule.maybe_preempt
  refine okP_bind (okP_index hcpu) ?_
  intro t _
  refine okP_bind should_preempt_total ?_
  intro t1 e1
  apply okP_ite
  · intro _
    refine okP_bind (kick_total hc hcpu) ?_
    intro t2 h2
    exact okP_ok (by rw [h2, e1])
  · intro _
    exact okP_ok (by rw [e1])

theorem release_total {pool : UInt64} {sk : Schedule.Stack} {st : S} (hh : HeapOk st)
    (hs : sk.size.toNat + 15 ≤ 2 ^ 63 - 1) :
    OkP (Schedule.StackPool.release c pool sk st) (fun r => r.2.Tcb_strong = st.Tcb_strong) := by
  unfold Schedule.StackPool.release
  apply okP_ite
  · intro _
    refine okP_bind (okP_grow (hh _ (Nat.le_refl _))) ?_
    intro h' _
    exact okP_ok rfl
  · intro _
    have hl : Rust.Layout.fromSizeAlign sk.size (Schedule.STACK_ALIGN c) = .ok ⟨sk.size, Schedule.STACK_ALIGN c⟩ := by
      have hc' : Schedule.STACK_ALIGN c ≠ 0 ∧ (Schedule.STACK_ALIGN c &&& (Schedule.STACK_ALIGN c - 1)) = 0 ∧
          sk.size.toNat + ((Schedule.STACK_ALIGN c).toNat - 1) ≤ 2 ^ 63 - 1 :=
        ⟨(by decide : (16 : UInt64) ≠ 0), (by decide : ((16 : UInt64) &&& ((16 : UInt64) - 1)) = 0),
          (show sk.size.toNat + ((16 : UInt64).toNat - 1) ≤ 2 ^ 63 - 1 from hs)⟩
      unfold Rust.Layout.fromSizeAlign
      rw [if_pos hc']
    refine okP_bind (Q := fun _ => True) ?_ ?_
    · unfold Schedule.Stack.layout
      rw [hl]
      exact okP_ok True.intro
    intro t _
    refine okP_bind (Q := fun _ => True) ⟨_, rfl, True.intro⟩ ?_
    intro h' _
    exact okP_ok rfl

theorem reap_total {t : UInt64} {st : S} (hh : HeapOk st) (hs : st.Tcb_strong t ≠ 0)
    (hsk : ∀ sk, st.Tcb_stack t = .some sk → sk.size.toNat + 15 ≤ 2 ^ 63 - 1) :
    OkP (Schedule.reap c t st) (fun _ => True) := by
  unfold Schedule.reap
  have hj : ∀ s : S, s.Tcb_strong t ≠ 0 → OkP (Schedule.reap.j c t s) (fun _ => True) := by
    intro s h0
    unfold Schedule.reap.j
    exact okP_bind (okP_drop h0) (fun _ _ => okP_ok True.intro)
  apply okP_opt
  · intro sk hsk'
    refine okP_bind (release_total hh (hsk sk hsk')) ?_
    intro t1 h1
    exact hj _ (by rw [h1]; exact hs)
  · intro _
    refine hj _ ?_
    exact hs

/-- **`finish_switch(from)` returns** on what the switch hands it. -/
theorem finish_switch_total {p : UInt64} {st : S} (hc : CtxOk c) (hf : FinishOk c st p) :
    OkP (Schedule.finish_switch c p st) (fun _ => True) := by
  unfold Schedule.finish_switch
  refine okP_bind (Q := fun x => x = p) ⟨p, by unfold Rust.Arc.fromRaw; rw [if_neg hf.strong], rfl⟩ ?_
  intro q hq
  subst hq
  have hj : ∀ s : S, s.Tcb_strong q ≠ 0 → OkP (Schedule.finish_switch.j c q s) (fun _ => True) := by
    intro s h0
    unfold Schedule.finish_switch.j
    exact okP_bind (okP_drop h0) (fun _ _ => okP_ok True.intro)
  apply okP_ite
  · intro _
    refine okP_bind (reap_total hf.heap hf.strong hf.stack) ?_
    intro _ _
    exact okP_ok True.intro
  · intro _
    apply okP_ite
    · intro _
      refine okP_bind (this_cpu_okP hc) ?_
      intro t2 _
      apply okP_ite
      · intro _
        refine okP_bind priority_okP ?_
        intro t3 e3
        subst e3
        refine okP_bind (maybe_preempt_total hc hf.rq) ?_
        intro t4 h4
        exact hj _ (by rw [h4]; exact hf.strong)
      · intro _
        refine hj _ ?_
        exact hf.strong
    · intro _
      exact okP_bind (okP_drop hf.strong) (fun _ _ => okP_ok True.intro)

theorem load_ttbr0_total {cpu v : UInt64} {st : S} :
    OkP (Schedule.load_ttbr0 c cpu v st) (fun r => Fr st r.2 ∧ r.2.Tcb_strong = st.Tcb_strong) := by
  have hj : ∀ x : UInt64, OkP (Schedule.load_ttbr0.j c cpu v x st) (fun r => Fr st r.2 ∧ r.2.Tcb_strong = st.Tcb_strong) := by
    intro x
    unfold Schedule.load_ttbr0.j
    exact okP_bind (Q := fun _ => True) ⟨_, rfl, True.intro⟩
      (fun _ _ => okP_ok ⟨⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩, rfl⟩)
  unfold Schedule.load_ttbr0
  apply okP_ite
  · intro _
    apply okP_ite
    · intro _
      exact okP_bind (Q := fun _ => True) ⟨_, rfl, True.intro⟩ (fun x _ => hj x)
    · intro _
      exact hj v
  · intro _
    exact okP_ok ⟨fr_refl st, rfl⟩

/-! ## The join points of `schedule_impl` -/

/-- What the code after the pick needs: `prev`'s strong count is not
zero, allocations succeed, the `current` slot `schedule_impl` emptied is
still empty, and the core's id is a core. -/
structure JOk (c : Schedule.Ctx) (cpu prev : UInt64) (st : S) : Prop where
  prev : st.Tcb_strong prev ≠ 0
  heap : HeapOk st
  cur : st.PerCpu_current cpu = .none
  id : (st.PerCpu_id cpu).toNat < c.MAX_CPUS.toNat

theorem jok_same {cpu prev : UInt64} {st st' : S} (h : JOk c cpu prev st) (e1 : st'.Tcb_strong = st.Tcb_strong)
    (e2 : st'.heap = st.heap) (e3 : st'.PerCpu_current = st.PerCpu_current) (e4 : st'.PerCpu_id = st.PerCpu_id) :
    JOk c cpu prev st' := by
  refine ⟨by rw [e1]; exact h.prev, ?_, by rw [e3]; exact h.cur, by rw [e4]; exact h.id⟩
  intro i hi
  rw [e2] at hi ⊢
  exact h.heap i hi

theorem jok_fr {cpu prev : UInt64} {st st' : S} (h : JOk c cpu prev st) (f : Fr st st')
    (e1 : st'.Tcb_strong = st.Tcb_strong) : JOk c cpu prev st' :=
  ⟨by rw [e1]; exact h.prev, heapOk_fr h.heap f, by rw [f.cur]; exact h.cur, by rw [f.id]; exact h.id⟩

theorem set_succ_ne {f : Rust.Field Nat} {i p : UInt64} (h : f p ≠ 0) : Rust.Field.set f i (f i + 1) p ≠ 0 := by
  unfold Rust.Field.set
  by_cases e : p = i
  · rw [if_pos e]
    omega
  · rw [if_neg e]
    exact h

theorem okP_shl8 {ov : Rust.Overflow} {a : UInt8} {b : UInt64} (h : b.toNat < 8) : OkP (Rust.shl8 ov a b) (fun _ => True) := by
  unfold Rust.shl8
  rw [if_pos h]
  exact okP_ok True.intro

theorem okP_clone {n : Rust.Field Nat} {p : UInt64} (h0 : n p ≠ 0) (h1 : n p ≤ 2 ^ 63 - 1) :
    OkP (Rust.Arc.clone n p) (fun m => m = Rust.Field.set n p (n p + 1)) := by
  unfold Rust.Arc.clone
  rw [if_neg h0, if_neg (by omega)]
  exact okP_ok rfl

theorem j_3_total {sw : UInt64 → UInt64 → UInt64 → S → Rust.Out (UInt64 × S)} {cpu prev next : UInt64} {st : S}
    (hc : CtxOk c) (hsw : SwitchTotal c sw) (h : JOk c cpu prev st) :
    OkP (Schedule.schedule_impl.j_3 c sw cpu prev next st) (fun _ => True) := by
  unfold Schedule.schedule_impl.j_3
  refine okP_bind load_ttbr0_total ?_
  intro t7 h7
  have k7 := jok_fr h h7.1 h7.2
  refine okP_bind (Q := fun (r : Rust.Field Nat × Rust.Heap) => r.1 = t7.2.Tcb_strong ∧ r.2 = t7.2.heap) ?_ ?_
  · show OkP (Rust.Arc.dropOpt t7.2.Tcb_strong t7.2.heap (t7.2.PerCpu_current cpu)) _
    rw [k7.cur]
    exact okP_ok ⟨rfl, rfl⟩
  intro r hr
  refine okP_bind (hsw _ _ _ _ ?_ ?_) ?_
  · show r.1 prev ≠ 0
    rw [hr.1]
    exact k7.prev
  · show ∀ i, r.2.tries ≤ i → r.2.fails i = false
    rw [hr.2]
    exact k7.heap
  intro t8 h8
  exact okP_bind (finish_switch_total hc h8) (fun _ _ => okP_ok True.intro)

theorem j_2_total {sw : UInt64 → UInt64 → UInt64 → S → Rust.Out (UInt64 × S)} {pre : Bool} {cpu prev next : UInt64}
    {ps : UInt8} {st : S} (hc : CtxOk c) (hsw : SwitchTotal c sw) (h : JOk c cpu prev st) :
    OkP (Schedule.schedule_impl.j_2 c sw pre cpu prev ps next st) (fun _ => True) := by
  unfold Schedule.schedule_impl.j_2
  apply okP_ite
  · intro he
    have e : next = prev := of_decide_eq_true he
    refine okP_bind (Q := fun (r : Unit × S) => JOk c cpu prev r.2) (okP_ok (jok_same h rfl rfl rfl rfl)) ?_
    intro t3 h3
    refine okP_bind (Q := fun (r : Rust.Field Nat × Rust.Heap) => r.1 = t3.2.Tcb_strong) ?_ ?_
    · show OkP (Rust.Arc.dropOpt t3.2.Tcb_strong t3.2.heap (t3.2.PerCpu_current cpu)) _
      rw [h3.cur]
      exact okP_ok rfl
    intro r hr
    refine okP_bind (okP_drop ?_) (fun _ _ => okP_ok True.intro)
    show r.1 next ≠ 0
    rw [hr, e]
    exact h3.prev
  · intro _
    refine okP_bind (Q := fun (r : UInt64 × S) => JOk c cpu prev r.2) (okP_ok (jok_same h rfl rfl rfl rfl)) ?_
    intro t4 h4
    have h8 := hc.cpus8
    have hid := h4.id
    refine okP_bind (okP_shl8 (show (t4.2.PerCpu_id cpu).toNat < 8 by omega)) ?_
    intro t5 _
    refine okP_bind (Q := fun (r : Unit × S) => JOk c cpu prev r.2) (okP_ok (jok_same h4 rfl rfl rfl rfl)) ?_
    intro t6 h6
    apply okP_ite
    · intro _
      exact j_3_total hc hsw (jok_same h6 rfl rfl rfl rfl)
    · intro _
      exact j_3_total hc hsw (jok_same h6 rfl rfl rfl rfl)

theorem j_1_total {sw : UInt64 → UInt64 → UInt64 → S → Rust.Out (UInt64 × S)} {pre : Bool} {cpu prev : UInt64}
    {ps : UInt8} {st : S} (hc : CtxOk c) (hsw : SwitchTotal c sw) (h : JOk c cpu prev st)
    (hidle : ∃ i, st.PerCpu_idle cpu = .some i ∧ st.Tcb_strong i ≠ 0 ∧ st.Tcb_strong i ≤ 2 ^ 63 - 2) :
    OkP (Schedule.schedule_impl.j_1 c sw pre cpu prev ps st) (fun _ => True) := by
  obtain ⟨i, hi, hi0, hi1⟩ := hidle
  unfold Schedule.schedule_impl.j_1
  refine okP_bind (pick_next_total hc h.id (fun e => by rw [hi] at e; cases e)) ?_
  intro t2 h2
  have k2 := jok_fr h h2.1 h2.2
  apply okP_opt
  · intro t10 _
    exact j_2_total hc hsw k2
  · intro _
    have ei : t2.2.PerCpu_idle cpu = .some i := by rw [h2.1.idle]; exact hi
    refine okP_bind (Q := fun (n : Rust.Field Nat) => n = Rust.Field.set t2.2.Tcb_strong i (t2.2.Tcb_strong i + 1)) ?_ ?_
    · show OkP (Rust.Arc.cloneOpt t2.2.Tcb_strong (t2.2.PerCpu_idle cpu)) _
      rw [ei]
      show OkP (Rust.Arc.clone t2.2.Tcb_strong i) _
      exact okP_clone (by rw [h2.2]; exact hi0) (by rw [h2.2]; omega)
    intro n hn
    refine okP_bind (okP_expect (o := t2.2.PerCpu_idle cpu) ei) ?_
    intro t11 _
    refine j_2_total hc hsw ⟨?_, k2.heap, k2.cur, k2.id⟩
    show n prev ≠ 0
    rw [hn]
    exact set_succ_ne k2.prev

theorem j_4_total {sw : UInt64 → UInt64 → UInt64 → S → Rust.Out (UInt64 × S)} {pre : Bool} {cpu prev : UInt64}
    {ps : UInt8} {st : S} (hc : CtxOk c) (hsw : SwitchTotal c sw) (h : JOk c cpu prev st)
    (hp : st.Tcb_strong prev ≤ 2 ^ 63 - 3)
    (hidle : ∃ i, st.PerCpu_idle cpu = .some i ∧ st.Tcb_strong i ≠ 0 ∧ st.Tcb_strong i ≤ 2 ^ 63 - 3) :
    OkP (Schedule.schedule_impl.j_4 c sw pre cpu prev ps st) (fun _ => True) := by
  obtain ⟨i, hi, hi0, hi1⟩ := hidle
  unfold Schedule.schedule_impl.j_4
  apply okP_ite
  · intro _
    refine okP_bind (Q := fun (r : Unit × S) => r.2.Tcb_strong = st.Tcb_strong ∧ r.2.heap = st.heap ∧
      r.2.PerCpu_current = st.PerCpu_current ∧ r.2.PerCpu_id = st.PerCpu_id ∧ r.2.PerCpu_idle = st.PerCpu_idle)
      (okP_ok ⟨rfl, rfl, rfl, rfl, rfl⟩) ?_
    intro t12 h12
    refine okP_bind (Q := fun (n : Rust.Field Nat) => n = Rust.Field.set t12.2.Tcb_strong prev (t12.2.Tcb_strong prev + 1)) ?_ ?_
    · show OkP (Rust.Arc.clone t12.2.Tcb_strong prev) _
      exact okP_clone (by rw [h12.1]; exact h.prev) (by rw [h12.1]; omega)
    intro n hn
    have hh30 : HeapOk { { t12.2 with Tcb_rq_cpu := Rust.Field.set t12.2.Tcb_rq_cpu prev (t12.2.PerCpu_id cpu) } with
        Tcb_strong := n } := by
      show ∀ j, t12.2.heap.tries ≤ j → t12.2.heap.fails j = false
      rw [h12.2.1]
      exact h.heap
    refine okP_bind (push_total hh30) ?_
    intro t13 h13
    have f13 := h13.1
    have g13 : t13.2.2.Tcb_strong = n := h13.2
    refine j_1_total hc hsw ⟨?_, ?_, ?_, ?_⟩ ⟨i, ?_, ?_, ?_⟩
    · show t13.2.2.Tcb_strong prev ≠ 0
      rw [g13, hn]
      exact set_succ_ne (by rw [h12.1]; exact h.prev)
    · have ef : t13.2.2.heap.fails = t12.2.heap.fails := f13.fails
      have et : t12.2.heap.tries ≤ t13.2.2.heap.tries := f13.tries
      intro j hj
      rw [ef]
      rw [h12.2.1] at et ⊢
      exact h.heap j (Nat.le_trans et hj)
    · show t13.2.2.PerCpu_current cpu = .none
      rw [f13.cur]
      show t12.2.PerCpu_current cpu = .none
      rw [h12.2.2.1]
      exact h.cur
    · show (t13.2.2.PerCpu_id cpu).toNat < _
      rw [f13.id]
      show (t12.2.PerCpu_id cpu).toNat < _
      rw [h12.2.2.2.1]
      exact h.id
    · show t13.2.2.PerCpu_idle cpu = .some i
      rw [f13.idle]
      show t12.2.PerCpu_idle cpu = .some i
      rw [h12.2.2.2.2]
      exact hi
    · show t13.2.2.Tcb_strong i ≠ 0
      rw [g13, hn]
      exact set_succ_ne (by rw [h12.1]; exact hi0)
    · show t13.2.2.Tcb_strong i ≤ 2 ^ 63 - 2
      rw [g13, hn, h12.1]
      unfold Rust.Field.set
      by_cases e : i = prev
      · rw [if_pos e]
        omega
      · rw [if_neg e]
        omega
  · intro _
    exact j_1_total hc hsw h ⟨i, hi, hi0, by omega⟩

theorem j_total {sw : UInt64 → UInt64 → UInt64 → S → Rust.Out (UInt64 × S)} {pre : Bool} {st : S}
    (hc : CtxOk c) (hsw : SwitchTotal c sw) (hi : SInv c st) :
    OkP (Schedule.schedule_impl.j c sw pre st) (fun _ => True) := by
  unfold Schedule.schedule_impl.j
  refine okP_bind (this_cpu_okP hc) ?_
  intro cpu e
  subst e
  obtain ⟨p, hp, hp0, hp1⟩ := hi.cur
  obtain ⟨i, hi', hi0, hi1⟩ := hi.idle
  refine okP_bind (okP_expect (o := st.PerCpu_current c.TPIDR_EL1) hp) ?_
  intro prev ep
  subst ep
  have h3 : JOk c c.TPIDR_EL1 prev { { st with PerCpu_need_resched := Rust.Field.set st.PerCpu_need_resched c.TPIDR_EL1 false }
      with PerCpu_current := Rust.Field.set st.PerCpu_current c.TPIDR_EL1 Option.none } :=
    ⟨hp0, hi.heap, Rust.Field.set_same _ _ _, hi.id⟩
  apply okP_ite
  · intro hni
    have hni' : (!(st.Tcb_is_idle prev)) = true := hni
    have hidl : st.Tcb_is_idle prev = false := by
      cases e : st.Tcb_is_idle prev with
      | false => rfl
      | true =>
        rw [e] at hni'
        cases hni'
    apply okP_opt
    · intro sk hsk
      have hr := hi.canary prev sk hp hidl hsk
      refine okP_bind (Q := fun (r : Bool × S) => r.1 = true ∧ JOk c c.TPIDR_EL1 prev r.2 ∧
        r.2.Tcb_strong = st.Tcb_strong ∧ r.2.PerCpu_idle = st.PerCpu_idle) ?_ ?_
      · unfold Schedule.Stack.canary_ok
        refine okP_bind (Q := fun v => v = Schedule.CANARY c) ⟨_, hr, rfl⟩ ?_
        intro v ev
        subst ev
        exact okP_ok ⟨decide_eq_true rfl, h3, rfl, rfl⟩
      intro t14 h14
      apply okP_ite
      · intro hb
        rw [h14.1] at hb
        cases hb
      · intro _
        exact j_4_total hc hsw h14.2.1 (by rw [h14.2.2.1]; exact hp1)
          ⟨i, by rw [h14.2.2.2]; exact hi', by rw [h14.2.2.1]; exact hi0, by rw [h14.2.2.1]; exact hi1⟩
    · intro _
      exact j_4_total hc hsw h3 hp1 ⟨i, hi', hi0, hi1⟩
  · intro _
    exact j_1_total hc hsw h3 ⟨i, hi', hi0, (show st.Tcb_strong i ≤ 2 ^ 63 - 2 by omega)⟩

/-- **`schedule_impl(preempting)` returns** (no panic, no undefined
behaviour), in both build profiles and for both values of `preempting`,
from a core state with `SInv`, given the switch contract
`SwitchTotal`. -/
theorem schedule_impl_total {sw : UInt64 → UInt64 → UInt64 → S → Rust.Out (UInt64 × S)} {st : S}
    (hc : CtxOk c) (hsw : SwitchTotal c sw) (hi : SInv c st) (pre : Bool) :
    OkP (Schedule.schedule_impl c sw pre st) (fun _ => True) := by
  unfold Schedule.schedule_impl
  apply okP_ov
  · intro hov
    refine okP_bind (Q := fun (r : Bool × S) => r.1 = false ∧ r.2 = st)
      (okP_ok ⟨decide_eq_false (hi.irqs hov), rfl⟩) ?_
    intro t ht
    obtain ⟨b, s⟩ := t
    obtain ⟨hb, hs⟩ := ht
    have hb' : b = false := hb
    have hs' : s = st := hs
    subst hb'
    subst hs'
    apply okP_ite
    · intro _
      exact j_total hc hsw hi
    · intro e
      cases e
  · intro _
    exact j_total hc hsw hi

/-- `schedule()` (`schedule_impl(false)`) returns too. -/
theorem schedule_total {sw : UInt64 → UInt64 → UInt64 → S → Rust.Out (UInt64 × S)} {st : S}
    (hc : CtxOk c) (hsw : SwitchTotal c sw) (hi : SInv c st) :
    OkP (Schedule.schedule c sw st) (fun _ => True) := by
  unfold Schedule.schedule
  exact okP_bind (schedule_impl_total hc hsw hi false) (fun _ _ => okP_ok True.intro)

end total

end PtOs.SchedTotal
