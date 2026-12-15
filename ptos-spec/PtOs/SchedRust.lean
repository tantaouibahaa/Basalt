/-!
# pt-os's scheduler core, as `basalt-rust` translates it

`PtOs.Generated.Schedule` is `schedule_impl` (`sched/mod.rs:589-655`) and
what it calls, translated from six pinned files: `Arc<Tcb>` reference
counts (`St.Tcb_strong`), run queues as lists, the kernel heap
(`St.heap`), and `switch_context` as a parameter `sw`. This file proves
that its runs are steps the isolation theorem accepts:

* `Kept σ st₀ st`: from `st₀` to `st` the logged instructions are
  `InsOk` and the Rust memory changed only outside the protected frames
  (`Accepted`), the frame and ASID allocators are unchanged, and every
  thread's saved TTBR0 is 0 or a live address space's (`TcbOk`). One
  lemma per translated function says it keeps `Kept`; loops by
  invariants (`forN_ok`, `forNRev_ok`, `positionM_ok`, `loopThen_ok`).
* `SwitchOk σ sw`: the contract assumed of `switch_context` (as the
  calling thread sees it, until it is switched back in), `Kept` from a
  state with `TcbOk`. `pt_switch_accepted`: the 43 steps of `__pt_switch`
  keep TTBR0 and every protected byte, if the bytes they write are not
  protected (`ASSUMPTIONS.md`, the kernel heap).
* `schedule_impl_kept`: every run of `schedule_impl(b)` that returns is
  `Kept`. Hence `schedule_impl_ttbr0` (every TTBR0 written is the
  kernel's or a live address space's: a destroyed address space is never
  switched to) and `schedule_impl_tcb` (`TcbTtbrOk` is kept).
* `reap_frees`: `reap(t)` frees only `t`'s stack and `t`'s `Tcb`.
* `schedOf_true`, `schedOf_false`: on `PtOs.Generated.Sched`'s state,
  `schedule_impl(true)` and `schedule_impl(false)` are `SchedOk`;
  `irq_exit_steps_sched`: `El1Rust.irq_exit_steps` with that hypothesis
  discharged.
-/

import PtOs.Generated.Schedule
import PtOs.El1Rust
import PtOs.Switch

namespace PtOs.SchedRust

open Arm64
open PtOs.MmuBits
open PtOs.El1Rust

abbrev S := Schedule.St

def TcbOk (σ : Sys) (st : S) : Prop := ∀ t, TtbrArg σ (st.Tcb_ttbr0 t)

structure Kept (σ : Sys) (st0 st : S) : Prop where
  run : ∃ ins, st.asm = st0.asm ++ ins ∧ Accepted σ ins st0.mem st.mem
  pool : st.POOL = st0.POOL
  asids : st.ASIDS = st0.ASIDS
  ttbr : TcbOk σ st

theorem kept_refl {σ : Sys} {st : S} (h : TcbOk σ st) : Kept σ st st :=
  ⟨⟨[], (List.append_nil _).symm, accepted_nil σ st.mem⟩, rfl, rfl, h⟩

theorem kept_trans {σ : Sys} {st1 st2 st3 : S} (h1 : Kept σ st1 st2) (h2 : Kept σ st2 st3) : Kept σ st1 st3 := by
  obtain ⟨a, ha, aa⟩ := h1.run
  obtain ⟨b, hb, ab⟩ := h2.run
  refine ⟨⟨a ++ b, ?_, accepted_trans aa ab⟩, h2.pool.trans h1.pool, h2.asids.trans h1.asids, h2.ttbr⟩
  rw [hb, ha, List.append_assoc]

/-- A step that changes none of what `Kept` looks at. -/
theorem kept_upd {σ : Sys} {st0 st st' : S} (k : Kept σ st0 st) (ha : st'.asm = st.asm) (hm : st'.mem = st.mem)
    (hp : st'.POOL = st.POOL) (hs : st'.ASIDS = st.ASIDS) (ht : st'.Tcb_ttbr0 = st.Tcb_ttbr0) : Kept σ st0 st' := by
  obtain ⟨ins, hi, hacc⟩ := k.run
  refine ⟨⟨ins, ?_, ?_⟩, hp.trans k.pool, hs.trans k.asids, ?_⟩
  · rw [ha]
    exact hi
  · rw [hm]
    exact hacc
  · intro t
    rw [ht]
    exact k.ttbr t

/-- A step that logs accepted instructions and changes nothing else `Kept` looks at. -/
theorem kept_log {σ : Sys} {st0 st st' : S} (k : Kept σ st0 st) (ins : List Rust.Arm.Insn) (ha : st'.asm = st.asm ++ ins)
    (hi : AllOk σ ins) (hm : st'.mem = st.mem)
    (hp : st'.POOL = st.POOL) (hs : st'.ASIDS = st.ASIDS) (ht : st'.Tcb_ttbr0 = st.Tcb_ttbr0) : Kept σ st0 st' := by
  have k2 : Kept σ st st' := by
    refine ⟨⟨ins, ha, ⟨hi, ?_⟩⟩, hp, hs, ?_⟩
    · intro x _
      rw [hm]
    · intro t
      rw [ht]
      exact k.ttbr t
  exact kept_trans k k2

/-! ## Generic shapes -/

theorem ite_ok {β : Type} {c : Prop} [Decidable c] {a b : Rust.Out β} {r : β} (h : (if c then a else b) = .ok r) :
    a = .ok r ∨ b = .ok r := by
  by_cases hc : c
  · rw [if_pos hc] at h
    exact Or.inl h
  · rw [if_neg hc] at h
    exact Or.inr h

theorem opt_ok {α β : Type} {o : Option α} {a : α → Rust.Out β} {b : Rust.Out β} {r : β}
    (h : @Option.rec α (fun _ => Rust.Out β) b a o = .ok r) : (∃ x, o = .some x ∧ a x = .ok r) ∨ (o = .none ∧ b = .ok r) := by
  cases o with
  | some x => exact Or.inl ⟨x, rfl, h⟩
  | none => exact Or.inr ⟨rfl, h⟩

theorem ite_ok' {β : Type} {c : Prop} [Decidable c] {a b : Rust.Out β} {r : β} (h : (if c then a else b) = .ok r) :
    (c ∧ a = .ok r) ∨ (¬c ∧ b = .ok r) := by
  by_cases hc : c
  · rw [if_pos hc] at h
    exact Or.inl ⟨hc, h⟩
  · rw [if_neg hc] at h
    exact Or.inr ⟨hc, h⟩

theorem ov_ok {β : Type} {o : Rust.Overflow} {a b : Rust.Out β} {r : β}
    (h : @Rust.Overflow.rec (fun _ => Rust.Out β) a b o = .ok r) : a = .ok r ∨ b = .ok r := by
  cases o with
  | panic => exact Or.inl h
  | wrap => exact Or.inr h

/-! ## Loops -/

/-- What holds of a loop body's outcome: `I` of the state it goes on
with, `J` of the result it returns. -/
def CtlOk {α ρ : Type} (I : α → Prop) (J : ρ → Prop) : Rust.Ctl α ρ → Prop
  | .next s => I s
  | .brk s => I s
  | .ret r => J r

theorem forN_ok {α ρ : Type} {I : α → Prop} {J : ρ → Prop} {body : UInt64 → α → Rust.Out (Rust.Ctl α ρ)}
    (hb : ∀ i s r, I s → body i s = .ok r → CtlOk I J r) (n : Nat) :
    ∀ (i : UInt64) (s : α) (r : Rust.Ctl α ρ), I s → Rust.forN n i s body = .ok r → CtlOk I J r := by
  induction n with
  | zero =>
    intro i s r hs h
    cases h
    exact hs
  | succ n ih =>
    intro i s r hs h
    obtain ⟨c1, h1, h2⟩ := Rust.bind_eq_ok h
    have hc := hb i s c1 hs h1
    cases c1 with
    | next s' => exact ih (i + 1) s' r hc h2
    | brk s' =>
      cases h2
      exact hc
    | ret x =>
      cases h2
      exact hc

theorem forNRev_ok {α ρ : Type} {I : α → Prop} {J : ρ → Prop} {body : UInt64 → α → Rust.Out (Rust.Ctl α ρ)}
    (hb : ∀ i s r, I s → body i s = .ok r → CtlOk I J r) (n : Nat) :
    ∀ (i : UInt64) (s : α) (r : Rust.Ctl α ρ), I s → Rust.forNRev n i s body = .ok r → CtlOk I J r := by
  induction n with
  | zero =>
    intro i s r hs h
    cases h
    exact hs
  | succ n ih =>
    intro i s r hs h
    obtain ⟨c1, h1, h2⟩ := Rust.bind_eq_ok h
    have hc := hb (i - 1) s c1 hs h1
    cases c1 with
    | next s' => exact ih (i - 1) s' r hc h2
    | brk s' =>
      cases h2
      exact hc
    | ret x =>
      cases h2
      exact hc

theorem forRange_ok {α ρ : Type} {I : α → Prop} {J : ρ → Prop} {body : UInt64 → α → Rust.Out (Rust.Ctl α ρ)}
    {lo hi : UInt64} {s : α} {r : Rust.Ctl α ρ} (h : Rust.forRange lo hi s body = .ok r) (hs : I s)
    (hb : ∀ i s r, I s → body i s = .ok r → CtlOk I J r) : CtlOk I J r :=
  forN_ok hb _ lo s r hs h

theorem forRangeRev_ok {α ρ : Type} {I : α → Prop} {J : ρ → Prop} {body : UInt64 → α → Rust.Out (Rust.Ctl α ρ)}
    {lo hi : UInt64} {s : α} {r : Rust.Ctl α ρ} (h : Rust.forRangeRev lo hi s body = .ok r) (hs : I s)
    (hb : ∀ i s r, I s → body i s = .ok r → CtlOk I J r) : CtlOk I J r :=
  forNRev_ok hb _ hi s r hs h

theorem loopThen_ok {α ρ β : Type} {I : α → Prop} {J : ρ → Prop} {P : β → Prop} {c : Rust.Ctl α ρ}
    {k : α → Rust.Out β} {ret : ρ → Rust.Out β} {r : β} (h : Rust.loopThen c k ret = .ok r) (hc : CtlOk I J c)
    (hk : ∀ s r, I s → k s = .ok r → P r) (hr : ∀ x r, J x → ret x = .ok r → P r) : P r := by
  cases c with
  | next s => exact hk s r hc h
  | brk s => exact hk s r hc h
  | ret x => exact hr x r hc h

theorem positionM_ok {α β : Type} {I : β → Prop} {f : α → β → Rust.Out (Bool × β)}
    (hf : ∀ a s r, I s → f a s = .ok r → I r.2) (l : List α) :
    ∀ (s : β) (r : Option UInt64 × β), I s → Rust.positionM f l s = .ok r → I r.2 := by
  induction l with
  | nil =>
    intro s r hs h
    cases h
    exact hs
  | cons a l ih =>
    intro s r hs h
    obtain ⟨x, hx, h2⟩ := Rust.bind_eq_ok h
    have k1 := hf a s x hs hx
    rcases ite_ok h2 with h3 | h3
    · cases h3
      exact k1
    · obtain ⟨q, hq, h4⟩ := Rust.bind_eq_ok h3
      cases h4
      exact ih x.2 q k1 hq

/-! ## The functions -/

variable {σ : Sys} {c : Schedule.Ctx}

theorem set_state_kept {p : UInt64} {s : UInt8} {st0 st : S} {r : Unit × S}
    (h : Schedule.Tcb.set_state c p s st = .ok r) (k : Kept σ st0 st) : Kept σ st0 r.2 := by
  unfold Schedule.Tcb.set_state at h
  cases h
  exact kept_upd k rfl rfl rfl rfl rfl

theorem irq_save_kept {st0 st : S} {r : UInt64 × S}
    (h : Schedule.irq_save c st = .ok r) (k : Kept σ st0 st) : Kept σ st0 r.2 := by
  unfold Schedule.irq_save at h
  cases h
  exact kept_log k [.daifSet 2] rfl ⟨True.intro, True.intro⟩ rfl rfl rfl rfl

theorem irq_restore_kept {v : UInt64} {st0 st : S} {r : Unit × S}
    (h : Schedule.irq_restore c v st = .ok r) (k : Kept σ st0 st) : Kept σ st0 r.2 := by
  unfold Schedule.irq_restore at h
  cases h
  exact kept_log k [.msrDaif v] rfl ⟨True.intro, True.intro⟩ rfl rfl rfl rfl

theorem irqs_enabled_kept {st0 st : S} {r : Bool × S}
    (h : Schedule.irqs_enabled c st = .ok r) (k : Kept σ st0 st) : Kept σ st0 r.2 := by
  unfold Schedule.irqs_enabled at h
  cases h
  exact k

theorem counter_kept {st0 st : S} {r : UInt64 × S}
    (h : Schedule.counter c st = .ok r) (k : Kept σ st0 st) : Kept σ st0 r.2 := by
  unfold Schedule.counter at h
  cases h
  exact kept_log k [.isb] rfl ⟨True.intro, True.intro⟩ rfl rfl rfl rfl

theorem canary_ok_kept {sk : Schedule.Stack} {st0 st : S} {r : Bool × S}
    (h : Schedule.Stack.canary_ok c sk st = .ok r) (k : Kept σ st0 st) : Kept σ st0 r.2 := by
  unfold Schedule.Stack.canary_ok at h
  obtain ⟨t, _, h⟩ := Rust.bind_eq_ok h
  cases h
  exact k

theorem priority_kept {p : UInt64} {st0 st : S} {r : UInt8 × S}
    (h : Schedule.Tcb.priority c p st = .ok r) (k : Kept σ st0 st) : Kept σ st0 r.2 := by
  unfold Schedule.Tcb.priority at h
  cases h
  exact k

theorem allowed_on_kept {p cpu : UInt64} {st0 st : S} {r : Bool × S}
    (h : Schedule.Tcb.allowed_on c p cpu st = .ok r) (k : Kept σ st0 st) : Kept σ st0 r.2 := by
  unfold Schedule.Tcb.allowed_on at h
  obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
  cases h
  unfold Rust.isNoneOrM at ht
  cases ha : st.Tcb_affinity p with
  | none =>
    rw [ha] at ht
    cases ht
    exact k
  | some x =>
    rw [ha] at ht
    cases ht
    exact k

theorem release_kept {pool : UInt64} {sk : Schedule.Stack} {st0 st : S} {r : Unit × S}
    (h : Schedule.StackPool.release c pool sk st = .ok r) (k : Kept σ st0 st) : Kept σ st0 r.2 := by
  unfold Schedule.StackPool.release at h
  rcases ite_ok h with h | h
  · obtain ⟨hp, _, h⟩ := Rust.bind_eq_ok h
    cases h
    exact kept_upd k rfl rfl rfl rfl rfl
  · obtain ⟨l, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨hp, _, h⟩ := Rust.bind_eq_ok h
    cases h
    exact kept_upd k rfl rfl rfl rfl rfl

theorem push_kept {rq : Schedule.RunQueue} {p : UInt64} {st0 st : S} {r : Unit × Schedule.RunQueue × S}
    (h : Schedule.RunQueue.push c rq p st = .ok r) (k : Kept σ st0 st) : Kept σ st0 r.2.2 := by
  unfold Schedule.RunQueue.push at h
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have k1 := priority_kept h1 k
  obtain ⟨t2, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t3, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨hp, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨a, _, h⟩ := Rust.bind_eq_ok h
  cases h
  exact kept_upd k1 rfl rfl rfl rfl rfl

theorem pop_where_kept {rq : Schedule.RunQueue} {ok : UInt64 → S → Rust.Out (Bool × S)} {st0 st : S}
    {r : Option UInt64 × Schedule.RunQueue × S}
    (hok : ∀ t s r, Kept σ st0 s → ok t s = .ok r → Kept σ st0 r.2)
    (h : Schedule.RunQueue.pop_where c rq ok st = .ok r) (k : Kept σ st0 st) : Kept σ st0 r.2.2 := by
  unfold Schedule.RunQueue.pop_where at h
  obtain ⟨t3, h1, h⟩ := Rust.bind_eq_ok h
  have c3 : CtlOk (Kept σ st0) (fun x : Option UInt64 × Schedule.RunQueue × S => Kept σ st0 x.2.2) t3 := by
    refine forRangeRev_ok h1 k ?_
    intro i s r hs hb
    obtain ⟨t, _, hb⟩ := Rust.bind_eq_ok hb
    obtain ⟨t1, h1, hb⟩ := Rust.bind_eq_ok hb
    have k1 := positionM_ok hok t s t1 hs h1
    rcases opt_ok hb with ⟨x, _, hb⟩ | ⟨_, hb⟩
    · obtain ⟨t2, _, hb⟩ := Rust.bind_eq_ok hb
      obtain ⟨a, _, hb⟩ := Rust.bind_eq_ok hb
      cases hb
      exact k1
    · cases hb
      exact k1
  refine loopThen_ok h c3 ?_ ?_
  · intro s r hs hk
    cases hk
    exact hs
  · intro x r hx hr
    cases hr
    exact hx

theorem should_preempt_kept {cpu : UInt64} {prio : UInt8} {st0 st : S} {r : Bool × S}
    (h : Schedule.should_preempt c cpu prio st = .ok r) (k : Kept σ st0 st) : Kept σ st0 r.2 := by
  unfold Schedule.should_preempt at h
  obtain ⟨t, _, h⟩ := Rust.bind_eq_ok h
  cases h
  exact k

theorem kick_kept {cpu : UInt64} {st0 st : S} {r : Unit × S}
    (h : Schedule.kick c cpu st = .ok r) (k : Kept σ st0 st) : Kept σ st0 r.2 := by
  unfold Schedule.kick at h
  obtain ⟨t, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have k1 := irq_save_kept h1 (kept_upd k rfl rfl rfl rfl rfl)
  obtain ⟨t2, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
  have k3 := irq_restore_kept h3 k1
  rcases ite_ok h with h | h
  · obtain ⟨t4, _, h⟩ := Rust.bind_eq_ok h
    cases h
    exact k3
  · cases h
    exact k3

theorem maybe_preempt_kept {cpu : UInt64} {prio : UInt8} {st0 st : S} {r : Unit × S}
    (h : Schedule.maybe_preempt c cpu prio st = .ok r) (k : Kept σ st0 st) : Kept σ st0 r.2 := by
  unfold Schedule.maybe_preempt at h
  obtain ⟨t, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have k1 := should_preempt_kept h1 k
  rcases ite_ok h with h | h
  · obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
    have k2 := kick_kept h2 k1
    cases h
    exact k2
  · cases h
    exact k1

theorem publish_current_kept {cpu p : UInt64} {st0 st : S} {r : Unit × S}
    (h : Schedule.publish_current c cpu p st = .ok r) (k : Kept σ st0 st) : Kept σ st0 r.2 := by
  unfold Schedule.publish_current at h
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have k1 := priority_kept h1 (kept_upd k rfl rfl rfl rfl rfl)
  cases h
  exact kept_upd k1 rfl rfl rfl rfl rfl

theorem try_steal_work_kept {cpu : UInt64} {st0 st : S} {r : Option UInt64 × S}
    (h : Schedule.try_steal_work c cpu st = .ok r) (k : Kept σ st0 st) : Kept σ st0 r.2 := by
  unfold Schedule.try_steal_work at h
  obtain ⟨t7, h1, h⟩ := Rust.bind_eq_ok h
  have c7 : CtlOk (Kept σ st0) (fun x : Option UInt64 × S => Kept σ st0 x.2) t7 := by
    refine forRange_ok h1 k ?_
    intro i s r hs hb
    obtain ⟨t, _, hb⟩ := Rust.bind_eq_ok hb
    obtain ⟨t1, _, hb⟩ := Rust.bind_eq_ok hb
    obtain ⟨t2, _, hb⟩ := Rust.bind_eq_ok hb
    rcases ite_ok hb with hb | hb
    · cases hb
      exact hs
    · obtain ⟨t5, h5, hb⟩ := Rust.bind_eq_ok hb
      have hok : ∀ t s r, Kept σ st0 s →
          (fun (t_3 : UInt64) (st_2 : S) => Rust.bind (Schedule.Tcb.allowed_on c t_3 (st_2.PerCpu_id cpu) st_2) (fun t_4 =>
            .ok (t_4.1 && (!(t_4.2.Tcb_on_cpu t_3)), t_4.2))) t s = .ok r → Kept σ st0 r.2 := by
        intro t s r ks hr
        obtain ⟨t4, h4, hr⟩ := Rust.bind_eq_ok hr
        have k4 := allowed_on_kept h4 ks
        cases hr
        exact k4
      have k5 := pop_where_kept hok h5 hs
      rcases opt_ok hb with ⟨x, _, hb⟩ | ⟨_, hb⟩
      · cases hb
        exact kept_upd k5 rfl rfl rfl rfl rfl
      · cases hb
        exact kept_upd k5 rfl rfl rfl rfl rfl
  refine loopThen_ok h c7 ?_ ?_
  · intro s r hs hk
    cases hk
    exact hs
  · intro x r hx hr
    cases hr
    exact hx

theorem pick_next_kept {cpu prev : UInt64} {st0 st : S} {r : Option UInt64 × S}
    (h : Schedule.pick_next c cpu prev st = .ok r) (k : Kept σ st0 st) : Kept σ st0 r.2 := by
  unfold Schedule.pick_next at h
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have hok : ∀ t s r, Kept σ st0 s →
      (fun (t : UInt64) (st_1 : S) => (.ok ((!(st_1.Tcb_on_cpu t)) || (decide (t = prev)), st_1) : Rust.Out (Bool × S))) t s = .ok r →
      Kept σ st0 r.2 := by
    intro t s r ks hr
    cases hr
    exact ks
  have k1 := pop_where_kept hok h1 k
  rcases opt_ok h with ⟨x, _, h⟩ | ⟨_, h⟩
  · obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
    have k3 := publish_current_kept h3 (kept_upd k1 rfl rfl rfl rfl rfl)
    cases h
    exact k3
  · obtain ⟨t4, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t5, h5, h⟩ := Rust.bind_eq_ok h
    have k5 := publish_current_kept h5 (kept_upd k1 rfl rfl rfl rfl rfl)
    obtain ⟨t6, h6, h⟩ := Rust.bind_eq_ok h
    have k6 := try_steal_work_kept h6 k5
    rcases opt_ok h with ⟨x, _, h⟩ | ⟨_, h⟩
    · obtain ⟨t8, h8, h⟩ := Rust.bind_eq_ok h
      have k8 := publish_current_kept h8 k6
      cases h
      exact k8
    · cases h
      exact k6


theorem reap_j_kept {t : UInt64} {st0 st : S} {r : Unit × S}
    (h : Schedule.reap.j c t st = .ok r) (k : Kept σ st0 st) : Kept σ st0 r.2 := by
  unfold Schedule.reap.j at h
  obtain ⟨d, _, h⟩ := Rust.bind_eq_ok h
  cases h
  exact kept_upd k rfl rfl rfl rfl rfl

theorem reap_kept {t : UInt64} {st0 st : S} {r : Unit × S}
    (h : Schedule.reap c t st = .ok r) (k : Kept σ st0 st) : Kept σ st0 r.2 := by
  unfold Schedule.reap at h
  rcases opt_ok h with ⟨x, _, h⟩ | ⟨_, h⟩
  · obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
    have k1 := release_kept h1 (kept_upd k rfl rfl rfl rfl rfl)
    exact reap_j_kept h k1
  · exact reap_j_kept h (kept_upd k rfl rfl rfl rfl rfl)

theorem finish_switch_j_kept {p : UInt64} {st0 st : S} {r : Unit × S}
    (h : Schedule.finish_switch.j c p st = .ok r) (k : Kept σ st0 st) : Kept σ st0 r.2 := by
  unfold Schedule.finish_switch.j at h
  obtain ⟨d, _, h⟩ := Rust.bind_eq_ok h
  cases h
  exact kept_upd k rfl rfl rfl rfl rfl

theorem finish_switch_kept {p : UInt64} {st0 st : S} {r : Unit × S}
    (h : Schedule.finish_switch c p st = .ok r) (k : Kept σ st0 st) : Kept σ st0 r.2 := by
  unfold Schedule.finish_switch at h
  obtain ⟨q, _, h⟩ := Rust.bind_eq_ok h
  rcases ite_ok h with h | h
  · obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
    have k1 := reap_kept h1 (kept_upd k rfl rfl rfl rfl rfl)
    cases h
    exact k1
  · rcases ite_ok h with h | h
    · obtain ⟨t2, _, h⟩ := Rust.bind_eq_ok h
      rcases ite_ok h with h | h
      · obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
        have k3 := priority_kept h3 (kept_upd k rfl rfl rfl rfl rfl)
        obtain ⟨t4, h4, h⟩ := Rust.bind_eq_ok h
        have k4 := maybe_preempt_kept h4 k3
        exact finish_switch_j_kept h k4
      · exact finish_switch_j_kept h (kept_upd k rfl rfl rfl rfl rfl)
    · obtain ⟨d, _, h⟩ := Rust.bind_eq_ok h
      cases h
      exact kept_upd k rfl rfl rfl rfl rfl

theorem load_ttbr0_j_kept {cpu v x : UInt64} {st0 st : S} {r : Unit × S} (hx : TtbrOk σ (Rust.Arm.bv x))
    (h : Schedule.load_ttbr0.j c cpu v x st = .ok r) (k : Kept σ st0 st) : Kept σ st0 r.2 := by
  unfold Schedule.load_ttbr0.j at h
  obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
  unfold PtOs.Mmu.set_ttbr0 at ht
  cases ht
  cases h
  exact kept_log k [.dsbIshst, .msrTtbr0 x, .isb] rfl ⟨True.intro, hx, True.intro, True.intro⟩ rfl rfl rfl rfl

/-- `load_ttbr0(cpu, v)` with `v` 0 or a live address space's TTBR0. -/
theorem load_ttbr0_kept {cpu v : UInt64} {st0 st : S} {r : Unit × S} (hb : c.mmu.BOOT_L1.toNat = σ.K.l1f * 4096)
    (hv : TtbrArg σ v) (h : Schedule.load_ttbr0 c cpu v st = .ok r) (k : Kept σ st0 st) : Kept σ st0 r.2 := by
  unfold Schedule.load_ttbr0 at h
  rcases ite_ok h with h | h
  · rcases ite_ok' h with ⟨_, h⟩ | ⟨h0, h⟩
    · obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
      unfold PtOs.Mmu.kernel_ttbr0 at h1
      cases h1
      exact load_ttbr0_j_kept (kernel_ttbr0_ok hb) h k
    · have hk : TtbrOk σ (Rust.Arm.bv v) := by
        cases hv with
        | inl e => exact absurd (decide_eq_true e) h0
        | inr e => exact e
      exact load_ttbr0_j_kept hk h k
  · cases h
    exact k

/-! ## The switch -/

/-- The contract `schedule_impl` relies on of `switch_context(prev_sp, next_sp, handoff)`,
as the calling thread sees it: from the switch out to the switch back in, what
the core ran (other threads, `PtOs.Switch.SwitchPost` for the switch itself) is
accepted, keeps the frame and ASID allocators, and keeps every thread's saved
TTBR0 0 or a live address space's. -/
def SwitchOk (σ : Sys) (sw : UInt64 → UInt64 → UInt64 → S → Rust.Out (UInt64 × S)) : Prop :=
  ∀ p n h st r, TcbOk σ st → sw p n h st = .ok r → Kept σ st r.2

theorem switch_kept {sw : UInt64 → UInt64 → UInt64 → S → Rust.Out (UInt64 × S)} {p n hd : UInt64} {st0 st : S}
    {r : UInt64 × S} (hsw : SwitchOk σ sw) (h : sw p n hd st = .ok r) (k : Kept σ st0 st) : Kept σ st0 r.2 :=
  kept_trans k (hsw p n hd st r k.ttbr h)

/-! ## `schedule_impl` -/

section
variable {sw : UInt64 → UInt64 → UInt64 → S → Rust.Out (UInt64 × S)}

theorem j3_kept {cpu prev next : UInt64} {st0 st : S} {r : Unit × S}
    (hb : c.mmu.BOOT_L1.toNat = σ.K.l1f * 4096) (hsw : SwitchOk σ sw) (h : Schedule.schedule_impl.j_3 c sw cpu prev next st = .ok r) (k : Kept σ st0 st) : Kept σ st0 r.2 := by
  unfold Schedule.schedule_impl.j_3 at h
  obtain ⟨t7, h7, h⟩ := Rust.bind_eq_ok h
  have k7 := load_ttbr0_kept hb (k.ttbr next) h7 k
  obtain ⟨d, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨t8, h8, h⟩ := Rust.bind_eq_ok h
  have k8 := switch_kept hsw h8 (kept_upd k7 rfl rfl rfl rfl rfl)
  obtain ⟨t9, h9, h⟩ := Rust.bind_eq_ok h
  have k9 := finish_switch_kept h9 k8
  cases h
  exact k9

theorem j2_kept {pre : Bool} {cpu prev : UInt64} {ps : UInt8} {x : UInt64} {st0 st : S} {r : Unit × S}
    (hb : c.mmu.BOOT_L1.toNat = σ.K.l1f * 4096) (hsw : SwitchOk σ sw) (h : Schedule.schedule_impl.j_2 c sw pre cpu prev ps x st = .ok r) (k : Kept σ st0 st) : Kept σ st0 r.2 := by
  unfold Schedule.schedule_impl.j_2 at h
  rcases ite_ok h with h | h
  · obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
    have k3 := set_state_kept h3 k
    obtain ⟨d, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨d1, _, h⟩ := Rust.bind_eq_ok h
    cases h
    exact kept_upd k3 rfl rfl rfl rfl rfl
  · obtain ⟨t4, h4, h⟩ := Rust.bind_eq_ok h
    have k4 := counter_kept h4 k
    obtain ⟨t5, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t6, h6, h⟩ := Rust.bind_eq_ok h
    have k6 := set_state_kept h6 (kept_upd k4 rfl rfl rfl rfl rfl)
    rcases ite_ok h with h | h
    · exact j3_kept hb hsw h (kept_upd k6 rfl rfl rfl rfl rfl)
    · exact j3_kept hb hsw h (kept_upd k6 rfl rfl rfl rfl rfl)

theorem j1_kept {pre : Bool} {cpu prev : UInt64} {ps : UInt8} {st0 st : S} {r : Unit × S}
    (hb : c.mmu.BOOT_L1.toNat = σ.K.l1f * 4096) (hsw : SwitchOk σ sw) (h : Schedule.schedule_impl.j_1 c sw pre cpu prev ps st = .ok r) (k : Kept σ st0 st) : Kept σ st0 r.2 := by
  unfold Schedule.schedule_impl.j_1 at h
  obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
  have k2 := pick_next_kept h2 k
  rcases opt_ok h with ⟨x, _, h⟩ | ⟨_, h⟩
  · exact j2_kept hb hsw h k2
  · obtain ⟨n, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t11, _, h⟩ := Rust.bind_eq_ok h
    exact j2_kept hb hsw h (kept_upd k2 rfl rfl rfl rfl rfl)

theorem j4_kept {pre : Bool} {cpu prev : UInt64} {ps : UInt8} {st0 st : S} {r : Unit × S}
    (hb : c.mmu.BOOT_L1.toNat = σ.K.l1f * 4096) (hsw : SwitchOk σ sw) (h : Schedule.schedule_impl.j_4 c sw pre cpu prev ps st = .ok r) (k : Kept σ st0 st) : Kept σ st0 r.2 := by
  unfold Schedule.schedule_impl.j_4 at h
  rcases ite_ok h with h | h
  · obtain ⟨t12, h12, h⟩ := Rust.bind_eq_ok h
    have k12 := set_state_kept h12 k
    obtain ⟨n, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨t13, h13, h⟩ := Rust.bind_eq_ok h
    have k13 := push_kept h13 (kept_upd k12 rfl rfl rfl rfl rfl)
    exact j1_kept hb hsw h (kept_upd k13 rfl rfl rfl rfl rfl)
  · exact j1_kept hb hsw h k

theorem j_kept {pre : Bool} {st0 st : S} {r : Unit × S}
    (hb : c.mmu.BOOT_L1.toNat = σ.K.l1f * 4096) (hsw : SwitchOk σ sw) (h : Schedule.schedule_impl.j c sw pre st = .ok r) (k : Kept σ st0 st) : Kept σ st0 r.2 := by
  unfold Schedule.schedule_impl.j at h
  obtain ⟨cpu, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨prev, _, h⟩ := Rust.bind_eq_ok h
  rcases ite_ok h with h | h
  · rcases opt_ok h with ⟨x, _, h⟩ | ⟨_, h⟩
    · obtain ⟨t14, h14, h⟩ := Rust.bind_eq_ok h
      have k14 := canary_ok_kept h14 (kept_upd k rfl rfl rfl rfl rfl)
      rcases ite_ok h with h | h
      · cases h
      · exact j4_kept hb hsw h k14
    · exact j4_kept hb hsw h (kept_upd k rfl rfl rfl rfl rfl)
  · exact j1_kept hb hsw h (kept_upd k rfl rfl rfl rfl rfl)

/-- **`schedule_impl(preempting)` is accepted**, and keeps every thread's
saved TTBR0 0 or a live address space's. -/
theorem schedule_impl_kept {pre : Bool} {st : S} {r : Unit × S}
    (hb : c.mmu.BOOT_L1.toNat = σ.K.l1f * 4096) (hsw : SwitchOk σ sw) (ht : TcbOk σ st)
    (h : Schedule.schedule_impl c sw pre st = .ok r) : Kept σ st r.2 := by
  unfold Schedule.schedule_impl at h
  rcases ov_ok h with h | h
  · obtain ⟨t15, h15, h⟩ := Rust.bind_eq_ok h
    have k15 := irqs_enabled_kept h15 (kept_refl ht)
    rcases ite_ok h with h | h
    · exact j_kept hb hsw h k15
    · cases h
  · exact j_kept hb hsw h (kept_refl ht)

end


/-! ## No TTBR0 write of a destroyed address space -/

/-- Every `msr ttbr0_el1` of an accepted list writes the kernel's TTBR0 or
that of an address space live in `σ`. -/
theorem allOk_msr {σ : Sys} {v : UInt64} (ins : List Rust.Arm.Insn) :
    AllOk σ ins → List.Mem (Rust.Arm.Insn.msrTtbr0 v) ins → TtbrOk σ (Rust.Arm.bv v) := by
  induction ins with
  | nil =>
    intro _ hm
    cases hm
  | cons i is ih =>
    intro ha hm
    cases hm with
    | head => exact ha.1
    | tail _ hm' => exact ih ha.2 hm'

/-- **`schedule_impl` never switches to a destroyed address space**: every
TTBR0 written from the call to its return is the kernel's or a live
address space's (`TtbrOk`: one of `σ.procs`). -/
theorem schedule_impl_ttbr0 {sw : UInt64 → UInt64 → UInt64 → S → Rust.Out (UInt64 × S)} {pre : Bool} {st : S}
    {r : Unit × S} (hb : c.mmu.BOOT_L1.toNat = σ.K.l1f * 4096) (hsw : SwitchOk σ sw) (ht : TcbOk σ st)
    (h : Schedule.schedule_impl c sw pre st = .ok r) :
    ∃ ins, r.2.asm = st.asm ++ ins ∧ ∀ v, List.Mem (Rust.Arm.Insn.msrTtbr0 v) ins → TtbrOk σ (Rust.Arm.bv v) := by
  obtain ⟨ins, hi, ha⟩ := (schedule_impl_kept hb hsw ht h).run
  exact ⟨ins, hi, fun v hm => allOk_msr ins ha.ins hm⟩

/-- **The scheduler keeps `TcbTtbrOk`**: every thread's saved TTBR0 stays 0
or a live address space's. -/
theorem schedule_impl_tcb {sw : UInt64 → UInt64 → UInt64 → S → Rust.Out (UInt64 × S)} {pre : Bool} {st : S}
    {r : Unit × S} (hb : c.mmu.BOOT_L1.toNat = σ.K.l1f * 4096) (hsw : SwitchOk σ sw) (ht : TcbOk σ st)
    (h : Schedule.schedule_impl c sw pre st = .ok r) : TcbOk σ r.2 :=
  (schedule_impl_kept hb hsw ht h).ttbr

/-! ## Reaping -/

theorem grow_frees {hp hp' : Rust.Heap} (h : Rust.Heap.grow hp = .ok hp') : hp'.frees = hp.frees := by
  unfold Rust.Heap.grow at h
  rcases ite_ok h with h | h
  · cases h
  · cases h
    rfl

/-- `StackPool::release(stack)` frees nothing or the stack's block. -/
theorem release_frees {pool : UInt64} {sk : Schedule.Stack} {st : S} {r : Unit × S}
    (h : Schedule.StackPool.release c pool sk st = .ok r) :
    r.2.Tcb_stack = st.Tcb_stack ∧ r.2.Tcb_strong = st.Tcb_strong ∧
    ∃ a, r.2.heap.frees = st.heap.frees ++ a ∧ (a = [] ∨ a = [sk.base]) := by
  unfold Schedule.StackPool.release at h
  rcases ite_ok h with h | h
  · obtain ⟨hp, hg, h⟩ := Rust.bind_eq_ok h
    cases h
    exact ⟨rfl, rfl, [], (grow_frees hg).trans (List.append_nil _).symm, Or.inl rfl⟩
  · obtain ⟨l, _, h⟩ := Rust.bind_eq_ok h
    obtain ⟨hp, hd, h⟩ := Rust.bind_eq_ok h
    unfold Rust.Heap.dealloc at hd
    cases hd
    cases h
    exact ⟨rfl, rfl, [sk.base], rfl, Or.inr rfl⟩

/-- Dropping an `Arc` frees nothing or its object, and changes no other
object's count. -/
theorem drop_frees {n : Rust.Field Nat} {hp : Rust.Heap} {p : UInt64} {d : Rust.Field Nat × Rust.Heap}
    (h : Rust.Arc.drop n hp p = .ok d) :
    (∀ u, u ≠ p → d.1 u = n u) ∧ ∃ b, d.2.frees = hp.frees ++ b ∧ (b = [] ∨ b = [p]) := by
  unfold Rust.Arc.drop at h
  rcases ite_ok h with h | h
  · cases h
  · rcases ite_ok h with h | h
    · cases h
      exact ⟨fun u hu => if_neg hu, [p], rfl, Or.inr rfl⟩
    · cases h
      exact ⟨fun u hu => if_neg hu, [], (List.append_nil _).symm, Or.inl rfl⟩

theorem frees_comb {D X F a b : List UInt64} (hb : D = X ++ b) (ha : X = F ++ a) : D = F ++ a ++ b := by
  rw [hb, ha]

/-- **Reaping frees only the dead thread's own stack and object**: `reap(t)`
empties `t`'s stack slot and changes no other thread's; the blocks it
frees are `t`'s stack (if it had one) and `t`'s `Tcb` (if this was the
last reference); no other object's count changes. -/
theorem reap_frees {t : UInt64} {st : S} {r : Unit × S} (h : Schedule.reap c t st = .ok r) :
    (∀ u, u ≠ t → r.2.Tcb_stack u = st.Tcb_stack u) ∧ r.2.Tcb_stack t = .none ∧
    (∀ u, u ≠ t → r.2.Tcb_strong u = st.Tcb_strong u) ∧
    ∃ a b, r.2.heap.frees = st.heap.frees ++ a ++ b ∧
      (a = [] ∨ ∃ sk, st.Tcb_stack t = .some sk ∧ a = [sk.base]) ∧ (b = [] ∨ b = [t]) := by
  unfold Schedule.reap at h
  rcases opt_ok h with ⟨x, hx, h⟩ | ⟨_, h⟩
  · obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
    obtain ⟨e1, e2, a, ha, ha'⟩ := release_frees h1
    unfold Schedule.reap.j at h
    obtain ⟨d, hd, h⟩ := Rust.bind_eq_ok h
    obtain ⟨hs, b, hb, hb'⟩ := drop_frees hd
    cases h
    refine ⟨?_, ?_, ?_, a, b, frees_comb hb ha, ?_, hb'⟩
    · intro u hu
      show t1.2.Tcb_stack u = st.Tcb_stack u
      rw [e1]
      exact if_neg hu
    · show t1.2.Tcb_stack t = .none
      rw [e1]
      exact if_pos rfl
    · intro u hu
      show d.1 u = st.Tcb_strong u
      rw [hs u hu]
      show t1.2.Tcb_strong u = st.Tcb_strong u
      rw [e2]
    · rcases ha' with e | e
      · exact Or.inl e
      · exact Or.inr ⟨x, hx, e⟩
  · unfold Schedule.reap.j at h
    obtain ⟨d, hd, h⟩ := Rust.bind_eq_ok h
    obtain ⟨hs, b, hb, hb'⟩ := drop_frees hd
    cases h
    refine ⟨?_, ?_, ?_, [], b, ?_, Or.inl rfl, hb'⟩
    · intro u hu
      exact if_neg hu
    · exact if_pos rfl
    · intro u hu
      exact hs u hu
    · rw [List.append_nil]
      exact hb

/-! ## The switch, on the bytes -/

/-- **`__pt_switch` as `SwitchOk` sees it**: if the bytes it writes (the
outgoing frame and `*prev_sp`, on kernel stacks and in a `Tcb`: the kernel
heap, `ASSUMPTIONS.md`) are outside the protected frames, the 43 steps
change no protected byte and keep TTBR0. -/
theorem pt_switch_accepted (σ : Sys) (x0 : XState) (fr : SwitchFrame) (h : SwitchPre x0)
    (hN : FrameAt x0.core.mem (swN x0) fr) (hw : ∀ y, swW x0 y → ¬ Protected σ (y / 4096)) :
    ∃ x, xrun ptSwitchLen x0 = .normal x ∧ SwitchPost x0 fr x ∧ x.core.sys.TTBR0_EL1 = x0.core.sys.TTBR0_EL1 ∧
      ∀ a : BitVec 64, Protected σ (a.toNat / 4096) → x.core.mem a = x0.core.mem a := by
  obtain ⟨x, hr, hp⟩ := pt_switch x0 fr h hN
  exact ⟨x, hr, hp, hp.ttbr0, fun a ha => hp.frame a (fun hW => hw a.toNat hW ha)⟩

/-! ## `irq_exit` -/

/-- The fields of `schedule_impl`'s state that `PtOs.Generated.Sched`'s
holds, from `st`; the rest from `x`. -/
def ofSched (st : Sched.St) (x : S) : S :=
  { x with Tcb_ttbr0 := st.Tcb_ttbr0, PerCpu_id := st.PerCpu_id, PerCpu_current := st.PerCpu_current,
    PerCpu_need_resched := st.PerCpu_need_resched, PerCpu_ttbr0 := st.PerCpu_ttbr0, ASIDS := st.ASIDS,
    POOL := st.POOL, mem := st.mem, asm := st.asm, daif := st.daif }

/-- `st` with the fields `schedule_impl` may change taken from `r`. -/
def toSched (st : Sched.St) (r : S) : Sched.St :=
  { st with Tcb_ttbr0 := r.Tcb_ttbr0, PerCpu_id := r.PerCpu_id, PerCpu_current := r.PerCpu_current,
    PerCpu_need_resched := r.PerCpu_need_resched, PerCpu_ttbr0 := r.PerCpu_ttbr0, ASIDS := r.ASIDS,
    POOL := r.POOL, mem := r.mem, asm := r.asm, daif := r.daif }

/-- The translated `schedule_impl`, on `PtOs.Generated.Sched`'s state
(`x`: the rest of the scheduler's state), as `irq_exit` calls it. -/
def schedOf (c : Schedule.Ctx) (sw : UInt64 → UInt64 → UInt64 → S → Rust.Out (UInt64 × S)) (x : S) (b : Bool)
    (st : Sched.St) : Rust.Out (Unit × Sched.St) :=
  Rust.bind (Schedule.schedule_impl c sw b (ofSched st x)) (fun r => .ok ((), toSched st r.2))

/-- **`schedule_impl(b)` is `SchedOk`**, for `b` true and false. -/
theorem schedOf_ok {sw : UInt64 → UInt64 → UInt64 → S → Rust.Out (UInt64 × S)} {x : S} {b : Bool}
    {st r : Sched.St} (hb : c.mmu.BOOT_L1.toNat = σ.K.l1f * 4096) (hsw : SwitchOk σ sw) (ht : TcbTtbrOk σ st)
    (h : schedOf c sw x b st = .ok ((), r)) : SchedOk σ st r ∧ TcbTtbrOk σ r := by
  unfold schedOf at h
  obtain ⟨q, hq, h⟩ := Rust.bind_eq_ok h
  have k := schedule_impl_kept hb hsw (st := ofSched st x) ht hq
  cases h
  exact ⟨⟨k.run, k.pool, k.asids⟩, k.ttbr⟩

/-- `schedule_impl(true)`, the call `irq_exit` makes. -/
theorem schedOf_true {sw : UInt64 → UInt64 → UInt64 → S → Rust.Out (UInt64 × S)} {x : S} {st : Sched.St}
    (hb : c.mmu.BOOT_L1.toNat = σ.K.l1f * 4096) (hsw : SwitchOk σ sw) (ht : TcbTtbrOk σ st) :
    ∀ r, schedOf c sw x true st = .ok ((), r) → SchedOk σ st r :=
  fun _ h => (schedOf_ok hb hsw ht h).1

/-- `schedule_impl(false)` (`schedule()`). -/
theorem schedOf_false {sw : UInt64 → UInt64 → UInt64 → S → Rust.Out (UInt64 × S)} {x : S} {st : Sched.St}
    (hb : c.mmu.BOOT_L1.toNat = σ.K.l1f * 4096) (hsw : SwitchOk σ sw) (ht : TcbTtbrOk σ st) :
    ∀ r, schedOf c sw x false st = .ok ((), r) → SchedOk σ st r :=
  fun _ h => (schedOf_ok hb hsw ht h).1

/-- **`irq_exit()` on the machine, with `schedule_impl` translated**: the
hypothesis of `irq_exit_steps` discharged under the switch contract and
`TcbTtbrOk`. -/
theorem irq_exit_steps_sched {cs : Sched.Ctx} {sw : UInt64 → UInt64 → UInt64 → S → Rust.Out (UInt64 × S)} {x : S}
    {st st' : Sched.St} {s : State} {u : Unit} (hr : Mmu.Rel cs.mmu σ (mmuSt st) s) (hm : c.mmu = cs.mmu)
    (hsw : SwitchOk σ sw) (ht : TcbTtbrOk σ st) (h : Sched.irq_exit cs (schedOf c sw x) st = .ok (u, st')) :
    ∃ ins, st'.asm = st.asm ++ ins ∧ Steps σ s σ (land ins s st'.mem) ∧
      Mmu.Rel cs.mmu σ (mmuSt st') (land ins s st'.mem) := by
  have hb : c.mmu.BOOT_L1.toNat = σ.K.l1f * 4096 := by
    rw [hm]
    exact hr.boot
  exact irq_exit_steps hr (schedOf_true hb hsw ht) h

end PtOs.SchedRust
