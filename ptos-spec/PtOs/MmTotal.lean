/-!
# `map_region` and `sbrk` are total in every reachable state

`MmRust.lean` proves that every run of `Mm::map_region` and `Mm::sbrk`
that returns is a run of `map`/`unmap` steps of the caller's address
space (`map_region_reach`, `sbrk_reach`). This file proves that they
return, and keep `Mmu.RelF` (the free list intact):

* `ReachF`: `MmRust.Reach` (a run of accepted `Steps` changing only
  `p`'s address space, ending in `Mmu.Rel` with `a` the handle of `p`),
  with the frame allocator's free list intact and the ASID counters
  right at the end, so `Mmu.RelF` holds there (`reachF_relF`).
* `map_stepF`, `unmap_stepF`: each `map`/`unmap` call of the caller's
  address space returns and extends such a run (`Mmu.map_total`,
  `Mmu.unmap_total`, `Mmu.map_keeps`, `Mmu.unmap_keeps`).
* **`map_region_total`**: `Mm::map_region` returns, `Ok` or `Err` (after
  its rollback), in both build profiles, from every `ReachF` state, if
  the kernel heap can grow the VMA list once (`Vec::push`, which aborts
  on a failed allocation: the only environmental condition).
* **`sbrk_total`**: `Mm::sbrk` returns, in both build profiles, from every
  `ReachF` state whose break is below `HEAP_LIMIT` (debug builds compute
  `old + PAGE_SIZE`), given that the two untranslated policy functions
  return and change no page-table state. `sbrk_brk`: the break it leaves
  is again below `HEAP_LIMIT`.
* `map_region_relF`, `sbrk_relF`: from `Mmu.RelF` and a handle, the call
  returns and `Mmu.RelF` holds after it, with the model's state reached by
  accepted `Steps`.

Every loop of both functions terminates: the translation's `loopDec`
gives `ub` if a measure does not decrease, so these theorems also prove
termination.
-/

import PtOs.MmRust
import PtOs.MmuTotal

namespace PtOs.MmRust

open Arm64
open PtOs.MmuBits

/-! ## Outcomes that are `ok` -/

/-- `x` returns, with a result satisfying `P`. -/
def OkQ {α : Type} (x : Rust.Out α) (P : α → Prop) : Prop := ∃ a, x = .ok a ∧ P a

theorem okq_ok {α : Type} {a : α} {P : α → Prop} (h : P a) : OkQ (.ok a) P := ⟨a, rfl, h⟩

theorem okq_bind {α β : Type} {x : Rust.Out α} {f : α → Rust.Out β} {Q : α → Prop} {P : β → Prop}
    (hx : OkQ x Q) (hf : ∀ a, Q a → OkQ (f a) P) : OkQ (Rust.bind x f) P := by
  obtain ⟨a, ha, hq⟩ := hx
  rw [ha, Rust.bind_ok]
  exact hf a hq

theorem okq_ite {β : Type} {c : Prop} [Decidable c] {a b : Rust.Out β} {P : β → Prop} (h1 : c → OkQ a P)
    (h2 : ¬c → OkQ b P) : OkQ (if c then a else b) P := by
  by_cases hc : c
  · rw [if_pos hc]
    exact h1 hc
  · rw [if_neg hc]
    exact h2 hc

theorem okq_res {α ε β : Type} {o : Rust.Result α ε} {a : α → Rust.Out β} {b : ε → Rust.Out β} {P : β → Prop}
    (ha : ∀ x, o = .ok x → OkQ (a x) P) (hb : ∀ e, o = .err e → OkQ (b e) P) :
    OkQ (@Rust.Result.rec α ε (fun _ => Rust.Out β) a b o) P := by
  cases o with
  | ok x => exact ha x rfl
  | err e => exact hb e rfl

theorem okq_mono {α : Type} {x : Rust.Out α} {P Q : α → Prop} (h : OkQ x P) (hpq : ∀ a, P a → Q a) : OkQ x Q := by
  obtain ⟨a, ha, hp⟩ := h
  exact ⟨a, ha, hpq a hp⟩

/-- A `loop` whose body returns, keeps `I` and decreases the measure when
it goes on, returns (`loopN` has fuel `n` above the measure). -/
theorem loopN_okq {σ ρ : Type} {m : σ → Nat} {I B : σ → Prop} {J : ρ → Prop} {body : σ → Rust.Out (Rust.Ctl σ ρ)}
    (hb : ∀ s, I s → OkQ (body s) (BodyOk (fun s' => I s' ∧ m s' < m s) B J)) (n : Nat) :
    ∀ s, I s → m s < n → OkQ (Rust.loopN m n s body) (LoopOk B J) := by
  induction n with
  | zero =>
    intro s _ hm
    omega
  | succ n ih =>
    intro s hs hm
    obtain ⟨c1, h1, hc⟩ := hb s hs
    show OkQ (Rust.bind (body s) _) _
    rw [h1, Rust.bind_ok]
    cases c1 with
    | next s' =>
      obtain ⟨hi, hlt⟩ := hc
      show OkQ (if m s' < m s then Rust.loopN m n s' body else .ub) _
      rw [if_pos hlt]
      exact ih s' hi (by omega)
    | brk s' => exact okq_ok hc
    | ret x => exact okq_ok hc

theorem loopDec_okq {σ ρ : Type} {m : σ → Nat} {I B : σ → Prop} {J : ρ → Prop} {body : σ → Rust.Out (Rust.Ctl σ ρ)}
    {s : σ} (hs : I s) (hb : ∀ s, I s → OkQ (body s) (BodyOk (fun s' => I s' ∧ m s' < m s) B J)) :
    OkQ (Rust.loopDec m s body) (LoopOk B J) :=
  loopN_okq hb _ s hs (Nat.lt_succ_self _)

theorem loopThen_okq {α ρ β : Type} {B : α → Prop} {J : ρ → Prop} {P : β → Prop} {c : Rust.Ctl α ρ}
    {k : α → Rust.Out β} {ret : ρ → Rust.Out β} (hc : LoopOk B J c) (hk : ∀ s, B s → OkQ (k s) P)
    (hr : ∀ x, J x → OkQ (ret x) P) : OkQ (Rust.loopThen c k ret) P := by
  cases c with
  | next s => exact absurd hc id
  | brk s => exact hk s hc
  | ret x => exact hr x hc

/-! ## Runs that keep the free list -/

/-- `Reach`, with the free list intact and the ASID counters right. -/
def ReachF (c : Mm.Ctx) (σ0 : Sys) (s0 : State) (st0 : Mm.St) (p : Nat) (a : Mmu.AddressSpace) (st : Mm.St) : Prop :=
  Reach c σ0 s0 st0 p a st ∧ Frame.FreeList c.mmu.frame st.POOL st.mem ∧ Mmu.AsidCtr c.mmu st.ASIDS

theorem reachF_refl {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 : Mm.St} {p : Nat} {P : Proc} {a : Mmu.AddressSpace}
    (hr : Mmu.RelF c.mmu σ0 (mmuSt st0) s0) (hh : Mmu.Handle σ0 p P a) : ReachF c σ0 s0 st0 p a st0 :=
  ⟨reach_refl hr.rel hh, hr.flist, hr.asid⟩

/-- At the end of such a run `Mmu.RelF` holds. -/
theorem reachF_relF {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st : Mm.St} {p : Nat} {a : Mmu.AddressSpace}
    (h : ReachF c σ0 s0 st0 p a st) :
    ∃ (σ : Sys) (P : Proc) (l : List Rust.Arm.Insn), st.asm = st0.asm ++ l ∧ NoTtbr l ∧
      Steps σ0 s0 σ (Mmu.after l s0 (mmuSt st)) ∧ Mmu.RelF c.mmu σ (mmuSt st) (Mmu.after l s0 (mmuSt st)) ∧
      Mmu.Handle σ p P a ∧ Others σ0 σ p := by
  obtain ⟨⟨σ, P, l, hasm, hl, hs, hr, hh, ho, _⟩, hf, ha⟩ := h
  exact ⟨σ, P, l, hasm, hl, hs, ⟨hr, hf, ha⟩, hh, ho⟩

theorem reachF_heap {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st : Mm.St} {p : Nat} {a : Mmu.AddressSpace}
    (h : ReachF c σ0 s0 st0 p a st) (hp : Rust.Heap) : ReachF c σ0 s0 st0 p a { st with heap := hp } :=
  ⟨reach_heap h.1 hp, h.2.1, h.2.2⟩

theorem reachF_congr {c : Mm.Ctx} {σ0 : Sys} {s0 : State} {st0 st st' : Mm.St} {p : Nat} {a : Mmu.AddressSpace}
    (h : ReachF c σ0 s0 st0 p a st) (e : mmuSt st' = mmuSt st) : ReachF c σ0 s0 st0 p a st' := by
  refine ⟨reach_congr h.1 e, ?_, ?_⟩
  · show Frame.FreeList c.mmu.frame (mmuSt st').POOL (mmuSt st').mem
    rw [e]
    exact h.2.1
  · show Mmu.AsidCtr c.mmu (mmuSt st').ASIDS
    rw [e]
    exact h.2.2

/-- One `map` call of the caller's address space returns and extends the
run. -/
theorem map_stepF {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ0 : Sys} {s0 : State} {st0 st : Mm.St} {p : Nat}
    {a : Mmu.AddressSpace} {va : UInt64} {perms : Mmu.PagePerms} (h : ReachF c σ0 s0 st0 p a st) :
    OkQ (Mmu.AddressSpace.map c.mmu a va perms (mmuSt st)) (fun x => ReachF c σ0 s0 st0 p x.2.1 (wb st x.2.2)) := by
  obtain ⟨σ, P, l, _, _, _, hr, hh, _⟩ := reachF_relF h
  obtain ⟨x, hx⟩ := Mmu.map_total hc hr hh
  refine ⟨x, hx, ?_⟩
  obtain ⟨r, a', m⟩ := x
  obtain ⟨hf, ha⟩ := Mmu.map_keeps hc hr.rel hh hr.flist hx
  refine ⟨reach_map hc h.1 hx, hf, ?_⟩
  show Mmu.AsidCtr c.mmu m.ASIDS
  rw [ha]
  exact h.2.2

/-- One `unmap` call of the caller's address space returns and extends
the run. -/
theorem unmap_stepF {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ0 : Sys} {s0 : State} {st0 st : Mm.St} {p : Nat}
    {a : Mmu.AddressSpace} {va : UInt64} (h : ReachF c σ0 s0 st0 p a st) :
    OkQ (Mmu.AddressSpace.unmap c.mmu a va (mmuSt st)) (fun x => ReachF c σ0 s0 st0 p x.2.1 (wb st x.2.2)) := by
  obtain ⟨σ, P, l, _, _, _, hr, hh, _⟩ := reachF_relF h
  obtain ⟨x, hx⟩ := Mmu.unmap_total hc hr hh
  refine ⟨x, hx, ?_⟩
  obtain ⟨r, a', m⟩ := x
  obtain ⟨hf, ha⟩ := Mmu.unmap_keeps hc hr.rel hh hr.flist hx
  refine ⟨reach_unmap hc h.1 hx, hf, ?_⟩
  show Mmu.AsidCtr c.mmu m.ASIDS
  rw [ha]
  exact h.2.2

/-! ## Arithmetic -/

theorem isMultipleOf_page {x : UInt64} (h : Rust.isMultipleOf x (4096 : UInt64) = true) : x.toNat % 4096 = 0 := by
  unfold Rust.isMultipleOf at h
  rw [if_neg (show ¬(4096 : UInt64).toNat = 0 by decide)] at h
  exact of_decide_eq_true h

theorem bor3_false {a b d : Bool} (h : ¬((!a || !b || d) = true)) : a = true ∧ b = true ∧ d = false := by
  cases a with
  | false => exact absurd rfl h
  | true =>
    cases b with
    | false => exact absurd rfl h
    | true =>
      cases d with
      | false => exact ⟨rfl, rfl, rfl⟩
      | true => exact absurd rfl h

/-- The measure `end - min(va, end)` of an upward loop, when `va ≤ end`. -/
theorem meas_up {ov : Rust.Overflow} {va e : UInt64} (h : va.toNat ≤ e.toNat) :
    Rust.measureOf (Rust.bind (Rust.sub ov e (Rust.min va e)) (fun t => .ok t)) = e.toNat - va.toNat := by
  have hm : Rust.min va e = va := by
    unfold Rust.min
    rw [if_pos h]
  rw [hm, Rust.sub_ok ov h, Rust.bind_ok]
  show (e - va).toNat = _
  exact Frame.u64_sub h

theorem meas_down {va lo : UInt64} (h : lo.toNat ≤ va.toNat) :
    Rust.measureOf (.ok (Rust.satSub va lo)) = va.toNat - lo.toNat := by
  show (Rust.satSub va lo).toNat = _
  unfold Rust.satSub
  rw [if_pos (show lo ≤ va from h)]
  exact Frame.u64_sub h

theorem page_toNat (c : Mmu.Ctx) : (Mmu.PAGE_SIZE c).toNat = 4096 := rfl

theorem add_page {ov : Rust.Overflow} {c : Mmu.Ctx} {va e : UInt64} (hlt : va.toNat < e.toNat) (hva : va.toNat % 4096 = 0)
    (he : e.toNat % 4096 = 0) :
    OkQ (Rust.add ov va (Mmu.PAGE_SIZE c)) (fun v => v.toNat = va.toNat + 4096) := by
  have hs : va.toNat + (Mmu.PAGE_SIZE c).toNat < UInt64.size := by
    rw [page_toNat]
    have := Frame.u64_lt e
    show _ < 2 ^ 64
    omega
  refine ⟨_, Rust.add_ok ov hs, ?_⟩
  show (va + Mmu.PAGE_SIZE c).toNat = va.toNat + 4096
  rw [Frame.u64_add hs, page_toNat]

theorem sub_page {ov : Rust.Overflow} {c : Mmu.Ctx} {va lo : UInt64} (hlt : lo.toNat < va.toNat) (hva : va.toNat % 4096 = 0)
    (hlo : lo.toNat % 4096 = 0) :
    OkQ (Rust.sub ov va (Mmu.PAGE_SIZE c)) (fun v => v.toNat = va.toNat - 4096) := by
  have hs : (Mmu.PAGE_SIZE c).toNat ≤ va.toNat := by
    rw [page_toNat]
    omega
  refine ⟨_, Rust.sub_ok ov hs, ?_⟩
  show (va - Mmu.PAGE_SIZE c).toNat = va.toNat - 4096
  rw [Frame.u64_sub hs, page_toNat]

theorem from_total (c : Mm.Ctx) (e : Mmu.VmError) : OkQ (Mm.Errno.«from» c e) (fun _ => True) := by
  cases e <;> exact okq_ok True.intro

/-! ## `map_region` -/

/-- **`Mm::map_region` returns** (`mm.rs:138-155`; `Ok`, or `Err` after
rolling back the pages it mapped), in both build profiles, from every
state reached with the free list intact, if the heap can grow the VMA
list once; and the run is extended (so `Mmu.RelF` holds after it). -/
theorem map_region_total {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ : Sys} {s : State} {st0 st : Mm.St}
    {p : Nat} {m : Mm.Mm} {start end_ : UInt64} {perms : Mmu.PagePerms} {kind : Mm.VmaKind}
    (h0 : ReachF c σ s st0 p m.space st) (hheap : st.heap.fails st.heap.tries = false) :
    OkQ (Mm.Mm.map_region c m start end_ perms kind st) (fun r => ReachF c σ s st0 p r.2.1.space r.2.2) := by
  unfold Mm.Mm.map_region
  refine okq_bind (Q := fun t => t = false → start.toNat % 4096 = 0 ∧ end_.toNat % 4096 = 0 ∧ start.toNat < end_.toNat)
    ?_ (fun t2 ht2 => ?_)
  · refine okq_ite (fun _ => okq_ok (fun e => by cases e)) (fun hcond => ⟨_, rfl, fun _ => ?_⟩)
    obtain ⟨h1, h2, h3⟩ := bor3_false hcond
    refine ⟨isMultipleOf_page h1, isMultipleOf_page h2, ?_⟩
    have h3' : ¬(end_ ≤ start) := fun e => by rw [decide_eq_true e] at h3; cases h3
    exact Nat.lt_of_not_le h3'
  refine okq_ite (fun _ => okq_ok h0) (fun ht => ?_)
  obtain ⟨hsa, hea, hlt⟩ := ht2 (by cases t2 with | false => rfl | true => exact absurd rfl ht)
  -- the outer loop: mapping `start .. end`
  let I1 : Mm.Mm × UInt64 × Mm.St → Prop := fun x => ReachF c σ s st0 p x.1.space x.2.2 ∧ x.2.2.heap = st.heap ∧
    x.2.1.toNat % 4096 = 0 ∧ start.toNat ≤ x.2.1.toNat ∧ x.2.1.toNat ≤ end_.toNat
  let B1 : Mm.Mm × UInt64 × Mm.St → Prop := fun x => ReachF c σ s st0 p x.1.space x.2.2 ∧ x.2.2.heap = st.heap
  let J1 : Rust.Result Unit Mm.Errno × Mm.Mm × Mm.St → Prop := fun r => ReachF c σ s st0 p r.2.1.space r.2.2
  have hI0 : I1 (m, start, st) := ⟨h0, rfl, hsa, Nat.le_refl _, Nat.le_of_lt hlt⟩
  refine okq_bind (loopDec_okq (I := I1) (B := B1) (J := J1) hI0 (fun x hx => ?_)) (fun c10 hc10 => ?_)
  · obtain ⟨self2, va2, st2⟩ := x
    obtain ⟨hR, hH, hva, hsv, hve⟩ := hx
    have hva : va2.toNat % 4096 = 0 := hva
    have hsv : start.toNat ≤ va2.toNat := hsv
    have hve : va2.toNat ≤ end_.toNat := hve
    have hm2 := meas_up (ov := c.ov) hve
    refine okq_ite (fun hv => ?_) (fun _ => okq_ok ⟨hR, hH⟩)
    have hv' : va2.toNat < end_.toNat := of_decide_eq_true hv
    refine okq_bind (map_stepF hc (va := va2) (perms := perms) hR) (fun t4 ht4 => ?_)
    refine okq_res (fun y _ => ?_) (fun e _ => ?_)
    · refine okq_bind (add_page (ov := c.ov) (c := c.mmu) hv' hva hea) (fun t9 ht9 => okq_ok ?_)
      have ht9 : t9.toNat = va2.toNat + 4096 := ht9
      have g1 : t9.toNat % 4096 = 0 := by rw [ht9]; omega
      have g2 : start.toNat ≤ t9.toNat := by rw [ht9]; omega
      have g3 : t9.toNat ≤ end_.toNat := by rw [ht9]; omega
      refine ⟨⟨ht4, hH, g1, g2, g3⟩, ?_⟩
      show Rust.measureOf (Rust.bind (Rust.sub c.ov end_ (Rust.min t9 end_)) (fun t => .ok t)) < _
      rw [meas_up (by rw [ht9]; omega), hm2, ht9]
      omega
    · -- rolling back: unmapping `va2 .. start` downwards
      let I2 : Mm.Mm × UInt64 × Mm.St → Prop := fun x => ReachF c σ s st0 p x.1.space x.2.2 ∧ x.2.2.heap = st.heap ∧
        x.2.1.toNat % 4096 = 0 ∧ start.toNat ≤ x.2.1.toNat
      have hI2 : I2 ({ self2 with space := t4.2.1 }, va2, wb st2 t4.2.2) := ⟨ht4, hH, hva, hsv⟩
      refine okq_bind (loopDec_okq (I := I2) (B := B1) (J := J1) hI2 (fun z hz => ?_)) (fun c8 hc8 => ?_)
      · obtain ⟨self5, va4, st5⟩ := z
        obtain ⟨hR5, hH5, hva5, hsv5⟩ := hz
        have hva5 : va4.toNat % 4096 = 0 := hva5
        have hsv5 : start.toNat ≤ va4.toNat := hsv5
        refine okq_ite (fun hv4 => ?_) (fun _ => okq_ok ⟨hR5, hH5⟩)
        have hv4' : start.toNat < va4.toNat := of_decide_eq_true hv4
        refine okq_bind (sub_page (ov := c.ov) (c := c.mmu) hv4' hva5 hsa) (fun va5 hva5' => ?_)
        have hva5' : va5.toNat = va4.toNat - 4096 := hva5'
        refine okq_bind (unmap_stepF hc (va := va5) hR5) (fun t6 ht6 => okq_ok ?_)
        have g1 : va5.toNat % 4096 = 0 := by rw [hva5']; omega
        have g2 : start.toNat ≤ va5.toNat := by rw [hva5']; omega
        refine ⟨⟨ht6, hH5, g1, g2⟩, ?_⟩
        show Rust.measureOf (.ok (Rust.satSub va5 start)) < Rust.measureOf (.ok (Rust.satSub va4 start))
        rw [meas_down (by rw [hva5']; omega), meas_down (Nat.le_of_lt hv4'), hva5']
        omega
      · refine loopThen_okq hc8 (fun s4 hs4 => ?_) (fun r hr => okq_ok hr)
        exact okq_bind (from_total c e) (fun t7 _ => okq_ok hs4.1)
  · refine loopThen_okq hc10 (fun s5 hs5 => ?_) (fun r hr => okq_ok hr)
    obtain ⟨hR5, hH5⟩ := hs5
    have hg : s5.2.2.heap.fails s5.2.2.heap.tries = false := by rw [hH5]; exact hheap
    refine okq_bind (⟨_, (by unfold Rust.Heap.grow; rw [if_neg (fun e => by rw [hg] at e; cases e)]), True.intro⟩ :
      OkQ (Rust.Heap.grow s5.2.2.heap) (fun _ => True)) (fun h _ => okq_ok ?_)
    exact reachF_heap hR5 h

/-! ## `sbrk` -/

theorem heapLimit_toNat (c : Mm.Ctx) : (Mm.HEAP_LIMIT c).toNat = 275951579136 := by
  show ((Mmu.USER_END c.mmu - (64 : UInt64) * (1024 : UInt64)) - Mmu.PAGE_SIZE c.mmu).toNat = _
  have h1 := Mmu.userEnd_toNat c.mmu
  have h2 : ((64 : UInt64) * (1024 : UInt64)).toNat = 65536 := by decide
  have h3 : (Mmu.USER_END c.mmu - (64 : UInt64) * (1024 : UInt64)).toNat = 275951583232 := by
    rw [Frame.u64_sub (by rw [h1, h2]; decide), h1, h2]
  rw [Frame.u64_sub (by rw [h3, page_toNat]; decide), h3, page_toNat]

/-- `page_up(a)` (`mm.rs:56-58`) returns a page-aligned value, if `a +
PAGE_SIZE` does not overflow in a debug build. -/
theorem page_up_total {c : Mm.Ctx} {a : UInt64} (h : c.ov = .wrap ∨ a.toNat + 4096 < 2 ^ 64) :
    OkQ (Mm.page_up c a) (fun v => v.toNat % 4096 = 0) := by
  unfold Mm.page_up
  have hadd : OkQ (Rust.add c.ov a (Mmu.PAGE_SIZE c.mmu)) (fun t => c.ov = .wrap ∨ 1 ≤ t.toNat) := by
    rcases h with e | e
    · refine ⟨a + Mmu.PAGE_SIZE c.mmu, ?_, Or.inl e⟩
      rw [e]
      exact Rust.add_wrap _ _
    · have hs : a.toNat + (Mmu.PAGE_SIZE c.mmu).toNat < UInt64.size := by rw [page_toNat]; exact e
      refine ⟨_, Rust.add_ok c.ov hs, Or.inr ?_⟩
      show 1 ≤ (a + Mmu.PAGE_SIZE c.mmu).toNat
      rw [Frame.u64_add hs, page_toNat]
      omega
  refine okq_bind hadd (fun t ht => ?_)
  have hsub : OkQ (Rust.sub c.ov t (1 : UInt64)) (fun _ => True) := by
    rcases ht with e | e
    · refine ⟨t - 1, ?_, True.intro⟩
      rw [e]
      exact Rust.sub_wrap _ _
    · exact ⟨_, Rust.sub_ok c.ov e, True.intro⟩
  refine okq_bind hsub (fun t1 _ => ?_)
  have h4 : OkQ (Rust.sub c.ov (Mmu.PAGE_SIZE c.mmu) (1 : UInt64)) (fun v => v = 4095) :=
    ⟨_, Rust.sub_ok c.ov (show (1 : UInt64).toNat ≤ (Mmu.PAGE_SIZE c.mmu).toNat by rw [page_toNat]; decide),
      (by decide : (4096 : UInt64) - 1 = 4095)⟩
  refine okq_bind h4 (fun t2 ht2 => okq_ok ?_)
  have ht2 : t2 = 4095 := ht2
  rw [ht2]
  exact (FrameBits.and_mask t1 _ FrameBits.not_4095_low).1

/-- The loops of `sbrk` (`mm.rs:263-283`) return, in both build profiles:
mapping `old_top .. new_top` (with the rollback), then unmapping
`new_top .. old_top`. The break becomes `new`, or stays on an error. -/
theorem sbrk_j_total {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ : Sys} {s : State} {st0 st : Mm.St}
    {p : Nat} {m : Mm.Mm} {old new old_top new_top : UInt64}
    (h0 : ReachF c σ s st0 p m.space st) (hot : old_top.toNat % 4096 = 0) (hnt : new_top.toNat % 4096 = 0) :
    OkQ (Mm.Mm.sbrk.j c m old new old_top new_top st)
      (fun r => ReachF c σ s st0 p r.2.1.space r.2.2 ∧ (r.2.1.brk = m.brk ∨ r.2.1.brk = new)) := by
  unfold Mm.Mm.sbrk.j
  let L1 : Mm.Mm × UInt64 × Mm.St → Prop := fun x => ReachF c σ s st0 p x.1.space x.2.2 ∧ x.1.brk = m.brk ∧
    x.2.1.toNat % 4096 = 0 ∧ old_top.toNat ≤ x.2.1.toNat ∧ (x.2.1.toNat ≤ new_top.toNat ∨ x.2.1 = old_top)
  let B : Mm.Mm × UInt64 × Mm.St → Prop := fun x => ReachF c σ s st0 p x.1.space x.2.2 ∧ x.1.brk = m.brk
  let J : Rust.Result UInt64 Mm.Errno × Mm.Mm × Mm.St → Prop :=
    fun r => ReachF c σ s st0 p r.2.1.space r.2.2 ∧ (r.2.1.brk = m.brk ∨ r.2.1.brk = new)
  have hL0 : L1 (m, old_top, st) := ⟨h0, rfl, hot, Nat.le_refl _, Or.inr rfl⟩
  refine okq_bind (loopDec_okq (I := L1) (B := B) (J := J) hL0 (fun x hx => ?_)) (fun c14 hc14 => ?_)
  · obtain ⟨self2, va2, st3⟩ := x
    obtain ⟨hR, hbk, hva, hov, hvn⟩ := hx
    have hva : va2.toNat % 4096 = 0 := hva
    have hov : old_top.toNat ≤ va2.toNat := hov
    refine okq_ite (fun hv => ?_) (fun _ => okq_ok ⟨hR, hbk⟩)
    have hv' : va2.toNat < new_top.toNat := of_decide_eq_true hv
    refine okq_bind (map_stepF hc (va := va2) (perms := Mmu.PagePerms.RW c.mmu) hR) (fun t4 ht4 => ?_)
    refine okq_res (fun y _ => ?_) (fun e _ => ?_)
    · refine okq_bind (add_page (ov := c.ov) (c := c.mmu) hv' hva hnt) (fun t9 ht9 => okq_ok ?_)
      have ht9 : t9.toNat = va2.toNat + 4096 := ht9
      have g1 : t9.toNat % 4096 = 0 := by rw [ht9]; omega
      have g2 : old_top.toNat ≤ t9.toNat := by rw [ht9]; omega
      have g3 : t9.toNat ≤ new_top.toNat := by rw [ht9]; omega
      refine ⟨⟨ht4, hbk, g1, g2, Or.inl g3⟩, ?_⟩
      show Rust.measureOf (Rust.bind (Rust.sub c.ov new_top (Rust.min t9 new_top)) (fun t => .ok t)) <
        Rust.measureOf (Rust.bind (Rust.sub c.ov new_top (Rust.min va2 new_top)) (fun t => .ok t))
      rw [meas_up g3, meas_up (Nat.le_of_lt hv'), ht9]
      omega
    · let L2 : Mm.Mm × UInt64 × Mm.St → Prop := fun x => ReachF c σ s st0 p x.1.space x.2.2 ∧ x.1.brk = m.brk ∧
        x.2.1.toNat % 4096 = 0 ∧ old_top.toNat ≤ x.2.1.toNat
      have hL2 : L2 ({ self2 with space := t4.2.1 }, va2, wb st3 t4.2.2) := ⟨ht4, hbk, hva, hov⟩
      refine okq_bind (loopDec_okq (I := L2) (B := B) (J := J) hL2 (fun z hz => ?_)) (fun c8 hc8 => ?_)
      · obtain ⟨self5, va4, st6⟩ := z
        obtain ⟨hR5, hb5, hva5, hov5⟩ := hz
        have hva5 : va4.toNat % 4096 = 0 := hva5
        have hov5 : old_top.toNat ≤ va4.toNat := hov5
        refine okq_ite (fun hv4 => ?_) (fun _ => okq_ok ⟨hR5, hb5⟩)
        have hv4' : old_top.toNat < va4.toNat := of_decide_eq_true hv4
        refine okq_bind (sub_page (ov := c.ov) (c := c.mmu) hv4' hva5 hot) (fun va5 hva5' => ?_)
        have hva5' : va5.toNat = va4.toNat - 4096 := hva5'
        refine okq_bind (unmap_stepF hc (va := va5) hR5) (fun t6 ht6 => okq_ok ?_)
        have g1 : va5.toNat % 4096 = 0 := by rw [hva5']; omega
        have g2 : old_top.toNat ≤ va5.toNat := by rw [hva5']; omega
        refine ⟨⟨ht6, hb5, g1, g2⟩, ?_⟩
        show Rust.measureOf (.ok (Rust.satSub va5 old_top)) < Rust.measureOf (.ok (Rust.satSub va4 old_top))
        rw [meas_down g2, meas_down hov5, hva5']
        omega
      · refine loopThen_okq hc8 (fun s4 hs4 => ?_) (fun r hr => okq_ok hr)
        exact okq_bind (from_total c e) (fun t7 _ => okq_ok ⟨hs4.1, Or.inl hs4.2⟩)
  · refine loopThen_okq hc14 (fun s5 hs5 => ?_) (fun r hr => okq_ok hr)
    obtain ⟨hR8, hb8⟩ := hs5
    let L3 : Mm.Mm × UInt64 × Mm.St → Prop := fun x => ReachF c σ s st0 p x.1.space x.2.2 ∧ x.1.brk = m.brk ∧
      x.2.1.toNat % 4096 = 0 ∧ (x.2.1.toNat ≤ old_top.toNat ∨ x.2.1 = new_top)
    have hL3 : L3 (s5.1, new_top, s5.2.2) := ⟨hR8, hb8, hnt, Or.inr rfl⟩
    refine okq_bind (loopDec_okq (I := L3) (B := B) (J := J) hL3 (fun x hx => ?_)) (fun c13 hc13 => ?_)
    · obtain ⟨self10, va11, st11⟩ := x
      obtain ⟨hR, hbk, hva, _⟩ := hx
      have hva : va11.toNat % 4096 = 0 := hva
      refine okq_ite (fun hv => ?_) (fun _ => okq_ok ⟨hR, hbk⟩)
      have hv' : va11.toNat < old_top.toNat := of_decide_eq_true hv
      refine okq_bind (unmap_stepF hc (va := va11) hR) (fun t11 ht11 => ?_)
      refine okq_bind (add_page (ov := c.ov) (c := c.mmu) hv' hva hot) (fun t12 ht12 => okq_ok ?_)
      have ht12 : t12.toNat = va11.toNat + 4096 := ht12
      have g1 : t12.toNat % 4096 = 0 := by rw [ht12]; omega
      have g3 : t12.toNat ≤ old_top.toNat := by rw [ht12]; omega
      refine ⟨⟨ht11, hbk, g1, Or.inl g3⟩, ?_⟩
      show Rust.measureOf (Rust.bind (Rust.sub c.ov old_top (Rust.min t12 old_top)) (fun t => .ok t)) <
        Rust.measureOf (Rust.bind (Rust.sub c.ov old_top (Rust.min va11 old_top)) (fun t => .ok t))
      rw [meas_up g3, meas_up (Nat.le_of_lt hv'), ht12]
      omega
    · refine loopThen_okq hc13 (fun s8 hs8 => okq_ok ⟨hs8.1, Or.inr rfl⟩) (fun r hr => okq_ok hr)

theorem bor_true (b : Bool) : (b || true) = true := by
  cases b <;> rfl

/-- `max_process_pages` and `user_frames_available` (`mm.rs:44-51`, reads
of the frame allocator's statistics in the core crate, not translated)
return and change no page-table state. -/
def PolicyTotal (mpp : Mm.St → Rust.Out (UInt64 × Mm.St)) (ufa : UInt64 → Mm.St → Rust.Out (Bool × Mm.St)) : Prop :=
  (∀ x, OkQ (mpp x) (fun q => mmuSt q.2 = mmuSt x)) ∧ (∀ n x, OkQ (ufa n x) (fun q => mmuSt q.2 = mmuSt x))

/-- **`Mm::sbrk` returns** (`mm.rs:249-284`), in both build profiles, from
every state reached with the free list intact, if (in debug builds) the
break is below `HEAP_LIMIT` and the policy functions return; the run is
extended, and the break stays below `HEAP_LIMIT`. -/
theorem sbrk_total {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ : Sys} {s : State} {st0 st : Mm.St}
    {p : Nat} {m : Mm.Mm} {incr : UInt64} {mpp : Mm.St → Rust.Out (UInt64 × Mm.St)}
    {ufa : UInt64 → Mm.St → Rust.Out (Bool × Mm.St)} (hpol : PolicyTotal mpp ufa)
    (hbrk : c.ov = .wrap ∨ m.brk.toNat ≤ (Mm.HEAP_LIMIT c).toNat) (h0 : ReachF c σ s st0 p m.space st) :
    OkQ (Mm.Mm.sbrk c mpp ufa m incr st) (fun r => ReachF c σ s st0 p r.2.1.space r.2.2 ∧
      (r.2.1.brk = m.brk ∨ r.2.1.brk.toNat ≤ (Mm.HEAP_LIMIT c).toNat)) := by
  have hhl := heapLimit_toNat c
  unfold Mm.Mm.sbrk
  refine okq_res (fun nw _ => ?_) (fun e _ => okq_ok ⟨h0, Or.inl rfl⟩)
  refine okq_ite (fun _ => okq_ok ⟨h0, Or.inl rfl⟩) (fun hb => ?_)
  have hnew : nw.toNat ≤ (Mm.HEAP_LIMIT c).toNat := by
    have h2 : ¬(decide (Mm.HEAP_LIMIT c < nw) = true) := fun e => by
      rw [e] at hb
      exact hb (bor_true _)
    have h3 : ¬(Mm.HEAP_LIMIT c < nw) := fun e => h2 (decide_eq_true e)
    have h4 : ¬((Mm.HEAP_LIMIT c).toNat < nw.toNat) := h3
    omega
  have hold : c.ov = .wrap ∨ m.brk.toNat + 4096 < 2 ^ 64 := by
    rcases hbrk with e | e
    · exact Or.inl e
    · exact Or.inr (by omega)
  refine okq_bind (page_up_total hold) (fun ot hot => okq_bind (page_up_total (Or.inr (by omega))) (fun nt hnt => ?_))
  have post : ∀ r : Rust.Result UInt64 Mm.Errno × Mm.Mm × Mm.St, (ReachF c σ s st0 p r.2.1.space r.2.2 ∧ (r.2.1.brk = m.brk ∨ r.2.1.brk = nw)) →
      ReachF c σ s st0 p r.2.1.space r.2.2 ∧ (r.2.1.brk = m.brk ∨ r.2.1.brk.toNat ≤ (Mm.HEAP_LIMIT c).toNat) := by
    intro r hr
    refine ⟨hr.1, ?_⟩
    rcases hr.2 with e | e
    · exact Or.inl e
    · exact Or.inr (by rw [e]; exact hnew)
  refine okq_ite (fun hlt => ?_) (fun _ => okq_mono (sbrk_j_total hc h0 hot hnt) post)
  have hlt' : ot.toNat < nt.toNat := of_decide_eq_true hlt
  obtain ⟨σ1, P1, l1, _, _, _, hr1, hh1, _⟩ := reachF_relF h0
  have hpg := hh1.pages
  have hpl := pageCount_le P1.pages
  refine okq_bind (⟨_, Rust.sub_ok c.ov (Nat.le_of_lt hlt'), True.intro⟩ : OkQ (Rust.sub c.ov nt ot) (fun _ => True))
    (fun t15 _ => ?_)
  refine okq_bind (⟨t15 / Mmu.PAGE_SIZE c.mmu, (by unfold Rust.div; rw [if_neg (show ¬(Mmu.PAGE_SIZE c.mmu).toNat = 0 by decide)]),
    rfl⟩ : OkQ (Rust.div t15 (Mmu.PAGE_SIZE c.mmu)) (fun v => v = t15 / Mmu.PAGE_SIZE c.mmu)) (fun pages hpages => ?_)
  refine okq_bind (okq_ok (P := fun v => v = m.space.pages) rfl) (fun t17 ht17 => ?_)
  have hsum : t17.toNat + pages.toNat < UInt64.size := by
    have ht17 : t17 = m.space.pages := ht17
    have hpages : pages = t15 / Mmu.PAGE_SIZE c.mmu := hpages
    rw [ht17, hpages, UInt64.toNat_div, page_toNat, hpg]
    have := Frame.u64_lt t15
    show _ < 2 ^ 64
    omega
  refine okq_bind (⟨_, Rust.add_ok c.ov hsum, True.intro⟩ : OkQ (Rust.add c.ov t17 pages) (fun _ => True)) (fun t18 _ => ?_)
  refine okq_bind (hpol.1 st) (fun t19 ht19 => ?_)
  refine okq_bind (Q := fun t21 : Bool × Mm.St => mmuSt t21.2 = mmuSt st) (okq_ite (fun _ => okq_ok ht19)
    (fun _ => okq_bind (hpol.2 pages t19.2) (fun t20 ht20 => okq_ok (ht20.trans ht19)))) (fun t21 ht21 => ?_)
  refine okq_ite (fun _ => okq_ok ⟨reachF_congr h0 ht21, Or.inl rfl⟩) (fun _ => ?_)
  exact okq_mono (sbrk_j_total hc (reachF_congr h0 ht21) hot hnt) post

/-! ## From `Mmu.RelF` -/

/-- **`map_region` from a `RelF` state**: it returns, and its run is a
run of accepted `Steps` changing only `p`'s address space, ending in
`Mmu.RelF`. -/
theorem map_region_relF {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ : Sys} {s : State} {st : Mm.St}
    {p : Nat} {P : Proc} {m : Mm.Mm} {start end_ : UInt64} {perms : Mmu.PagePerms} {kind : Mm.VmaKind}
    (hr : Mmu.RelF c.mmu σ (mmuSt st) s) (hh : Mmu.Handle σ p P m.space) (hheap : st.heap.fails st.heap.tries = false) :
    OkQ (Mm.Mm.map_region c m start end_ perms kind st) (fun r =>
      ∃ (σ' : Sys) (P' : Proc) (l : List Rust.Arm.Insn), r.2.2.asm = st.asm ++ l ∧ NoTtbr l ∧
        Steps σ s σ' (Mmu.after l s (mmuSt r.2.2)) ∧ Mmu.RelF c.mmu σ' (mmuSt r.2.2) (Mmu.after l s (mmuSt r.2.2)) ∧
        Mmu.Handle σ' p P' r.2.1.space ∧ Others σ σ' p) :=
  okq_mono (map_region_total hc (reachF_refl hr hh) hheap) (fun _ h => reachF_relF h)

/-- **`sbrk` from a `RelF` state**: it returns, its run is a run of
accepted `Steps` changing only `p`'s address space, ending in
`Mmu.RelF`, and the break stays below `HEAP_LIMIT`. -/
theorem sbrk_relF {c : Mm.Ctx} (hc : Frame.CtxOk c.mmu.frame) {σ : Sys} {s : State} {st : Mm.St}
    {p : Nat} {P : Proc} {m : Mm.Mm} {incr : UInt64} {mpp : Mm.St → Rust.Out (UInt64 × Mm.St)}
    {ufa : UInt64 → Mm.St → Rust.Out (Bool × Mm.St)} (hpol : PolicyTotal mpp ufa)
    (hbrk : c.ov = .wrap ∨ m.brk.toNat ≤ (Mm.HEAP_LIMIT c).toNat)
    (hr : Mmu.RelF c.mmu σ (mmuSt st) s) (hh : Mmu.Handle σ p P m.space) :
    OkQ (Mm.Mm.sbrk c mpp ufa m incr st) (fun r =>
      (∃ (σ' : Sys) (P' : Proc) (l : List Rust.Arm.Insn), r.2.2.asm = st.asm ++ l ∧ NoTtbr l ∧
        Steps σ s σ' (Mmu.after l s (mmuSt r.2.2)) ∧ Mmu.RelF c.mmu σ' (mmuSt r.2.2) (Mmu.after l s (mmuSt r.2.2)) ∧
        Mmu.Handle σ' p P' r.2.1.space ∧ Others σ σ' p) ∧
      (r.2.1.brk = m.brk ∨ r.2.1.brk.toNat ≤ (Mm.HEAP_LIMIT c).toNat)) :=
  okq_mono (sbrk_total hc hpol hbrk (reachF_refl hr hh)) (fun _ h => ⟨reachF_relF h.1, h.2⟩)

end PtOs.MmRust
