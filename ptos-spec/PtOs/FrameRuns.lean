/-!
# The frame allocator over whole runs, and the abstract model's preconditions

`Runs c es st`: the state `st` after `init` and then any sequence of
calls of the allocator's public functions (`alloc_frame`,
`try_free_frame`, `free_frame`, `frame_stats`), with arbitrary changes to
memory by the rest of the kernel between calls (a stray write may
overwrite a free-list link). `es` records, newest first, which frame each
call handed out or took back.

* `runs_inv`: every frame handed out and not freed since
  (`Outstanding es a`) is `Live`.
* `alloc_fresh`: `alloc_frame` never returns such a frame: no two live
  allocations are the same frame.
* `Coupled c p σ`: every frame the allocator considers `Free` is free in
  the abstract model's ownership map. `alloc_coupled`, `free_coupled`,
  `coupled_model` say how it is kept, and `createPre_of_allocs`,
  `allocL3Pre_of_alloc`, `mapLeafPre_of_alloc` discharge the frame
  preconditions of `Sys.create`, `Sys.allocL3` and `Sys.mapLeaf` from
  `alloc_frame`'s results.
-/

import PtOs.FrameAlloc
import PtOs.AddressSpace

namespace PtOs.Frame

open Rust

/-! ## Runs -/

/-- What a call did with frames. -/
inductive Ev where
  | alloc (a : Nat)
  | freed (a : Nat)
  | other

/-- The states reachable from `init` (with what boot guarantees of the
kernel image's end) by calls of the public functions and memory writes
by the rest of the kernel. A call that panics aborts the kernel
(`panic = "abort"`), so only calls that return are steps. -/
inductive Runs (c : Ctx) : List Ev → St → Prop where
  | init {kr kt : UInt64 × UInt64} {re : UInt64} {st st' : St} :
      0 < kr.2.toNat → kr.2.toNat < 2 ^ 48 → kt.2.toNat < 2 ^ 48 →
      init c kr kt re st = .ok ((), st') → Runs c [] st'
  | alloc {es : List Ev} {st st' : St} {a : UInt64} :
      Runs c es st → alloc_frame c st = .ok (Option.some a, st') → Runs c (.alloc a.toNat :: es) st'
  | allocNone {es : List Ev} {st st' : St} :
      Runs c es st → alloc_frame c st = .ok (Option.none, st') → Runs c (.other :: es) st'
  | tryFreeOk {es : List Ev} {st st' : St} {pa : UInt64} :
      Runs c es st → try_free_frame c pa st = .ok (Rust.Result.ok (), st') → Runs c (.freed pa.toNat :: es) st'
  | tryFreeErr {es : List Ev} {st st' : St} {pa : UInt64} {e : FreeError} :
      Runs c es st → try_free_frame c pa st = .ok (Rust.Result.err e, st') → Runs c (.other :: es) st'
  | free {es : List Ev} {st st' : St} {pa : UInt64} :
      Runs c es st → free_frame c pa st = .ok ((), st') → Runs c (.freed pa.toNat :: es) st'
  | stats {es : List Ev} {st st' : St} {s : FrameStats} :
      Runs c es st → frame_stats c st = .ok (s, st') → Runs c (.other :: es) st'
  | mem {es : List Ev} {st : St} (m : Rust.Mem) :
      Runs c es st → Runs c (.other :: es) { st with mem := m }

/-- `a` was returned by `alloc_frame` and not freed since. -/
inductive Outstanding : List Ev → Nat → Prop where
  | here {es : List Ev} {a : Nat} : Outstanding (.alloc a :: es) a
  | later {es : List Ev} {a : Nat} {e : Ev} : Outstanding es a → e ≠ .freed a → Outstanding (e :: es) a

theorem frame_stats_state {c : Ctx} {st st' : St} {s : FrameStats} (h : frame_stats c st = .ok (s, st')) : st' = st := by
  unfold frame_stats at h
  obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
  obtain ⟨_, _, h⟩ := Rust.bind_eq_ok h
  have hst : _ = st' := congrArg Prod.snd (Rust.ok_inj h)
  subst hst
  rfl

/-- The frame `alloc_frame` returns is `Live` afterwards. -/
theorem AllocPost.live {c : Ctx} {p p' : Pool} {a : Nat} (hp : PoolInv c p) (hf : Free c p a)
    (h : AllocPost c p p' a) : Live c p' a := by
  have e1 : p'.start.toNat = p.start.toNat := by rw [h.start_eq]
  have hb : a < p'.bump.toNat := by
    rcases h.bump_eq with ⟨hb, hab⟩ | ⟨hab, hb⟩
    · have e3 : p'.bump.toNat = p.bump.toNat := by rw [hb]
      omega
    · omega
  refine ⟨⟨hf.1.1, by rw [e1]; exact hf.1.2.1, hb⟩, ?_⟩
  rw [h.bits a (PoolInv.inPool_inRam hp hf.1), if_pos rfl]

/-- `alloc_frame` keeps every other `Live` frame `Live`. -/
theorem AllocPost.live_other {c : Ctx} {p p' : Pool} {a b : Nat} (hp : PoolInv c p)
    (h : AllocPost c p p' a) (hl : Live c p b) : Live c p' b := by
  have e1 : p'.start.toNat = p.start.toNat := by rw [h.start_eq]
  have hb : b < p'.bump.toNat := by
    have := hl.1.2.2
    rcases h.bump_eq with ⟨hb, hab⟩ | ⟨hab, hb⟩
    · have e3 : p'.bump.toNat = p.bump.toNat := by rw [hb]
      omega
    · omega
  refine ⟨⟨hl.1.1, by rw [e1]; exact hl.1.2.1, hb⟩, ?_⟩
  rw [h.bits b (PoolInv.handed_inRam hp hl.1)]
  by_cases e : b = a
  · rw [if_pos e]
  · rw [if_neg e]
    exact hl.2

/-- A successful free keeps every other `Live` frame `Live`. -/
theorem FreePost.live_other {c : Ctx} {p p' : Pool} {a b : Nat} (hp : PoolInv c p)
    (h : FreePost c p p' a) (hl : Live c p b) (hne : b ≠ a) : Live c p' b := by
  have e1 : p'.start.toNat = p.start.toNat := by rw [h.start_eq]
  have e3 : p'.bump.toNat = p.bump.toNat := by rw [h.bump_eq]
  refine ⟨⟨hl.1.1, by rw [e1]; exact hl.1.2.1, by rw [e3]; exact hl.1.2.2⟩, ?_⟩
  rw [h.bits b (PoolInv.handed_inRam hp hl.1), if_neg hne]
  exact hl.2

theorem outstanding_freed {es : List Ev} {a b : Nat} (h : Outstanding (.freed a :: es) b) : Outstanding es b ∧ b ≠ a := by
  cases h with
  | later h hne => exact ⟨h, fun e => hne (by rw [e])⟩

theorem outstanding_other {es : List Ev} {b : Nat} (h : Outstanding (.other :: es) b) : Outstanding es b := by
  cases h with
  | later h _ => exact h

/-- Over any run, the invariant holds and every frame handed out and not
freed since is `Live`. -/
theorem runs_inv {c : Ctx} (hc : CtxOk c) {es : List Ev} {st : St} (h : Runs c es st) :
    PoolInv c st.POOL ∧ ∀ a, Outstanding es a → Live c st.POOL a := by
  induction h with
  | init hk0 hk ht hi =>
    exact ⟨(init_inv hc hk0 hk ht hi).1, fun a ho => by cases ho⟩
  | alloc _ ha ih =>
    obtain ⟨hp, hout⟩ := ih
    obtain ⟨hf, hpost⟩ := alloc_frame_some hc hp ha
    refine ⟨AllocPost.inv hp hf hpost, fun b ho => ?_⟩
    cases ho with
    | here => exact AllocPost.live hp hf hpost
    | later ho _ => exact AllocPost.live_other hp hpost (hout _ ho)
  | allocNone _ ha ih =>
    obtain ⟨hst, _, _⟩ := alloc_frame_none ha
    subst hst
    exact ⟨ih.1, fun b ho => ih.2 b (outstanding_other ho)⟩
  | tryFreeOk _ hf ih =>
    obtain ⟨hp, hout⟩ := ih
    rcases try_free_frame_cases hc hp hf with ⟨_, _, hpost⟩ | ⟨hr, _, _⟩
    · refine ⟨FreePost.inv hp hpost, fun b ho => ?_⟩
      obtain ⟨ho, hne⟩ := outstanding_freed ho
      exact FreePost.live_other hp hpost (hout b ho) hne
    · cases hr
  | tryFreeErr _ hf ih =>
    obtain ⟨hp, hout⟩ := ih
    rcases try_free_frame_cases hc hp hf with ⟨hr, _, _⟩ | ⟨_, _, hst⟩
    · cases hr
    · subst hst
      exact ⟨hp, fun b ho => hout b (outstanding_other ho)⟩
  | free _ hf ih =>
    obtain ⟨hp, hout⟩ := ih
    obtain ⟨_, hpost⟩ := free_frame_ok hc hp hf
    refine ⟨FreePost.inv hp hpost, fun b ho => ?_⟩
    obtain ⟨ho, hne⟩ := outstanding_freed ho
    exact FreePost.live_other hp hpost (hout b ho) hne
  | stats _ hs ih =>
    have hst := frame_stats_state hs
    subst hst
    exact ⟨ih.1, fun b ho => ih.2 b (outstanding_other ho)⟩
  | mem m _ ih =>
    exact ⟨ih.1, fun b ho => ih.2 b (outstanding_other ho)⟩

/-- **No double allocation.** Over any run, `alloc_frame` never returns a
frame that an earlier call returned and no call has freed since. -/
theorem alloc_fresh {c : Ctx} (hc : CtxOk c) {es : List Ev} {st st' : St} {a : UInt64} (h : Runs c es st)
    (ha : alloc_frame c st = .ok (Option.some a, st')) : ¬Outstanding es a.toNat := by
  intro ho
  obtain ⟨hp, hout⟩ := runs_inv hc h
  exact Live.not_free (hout _ ho) (alloc_frame_some hc hp ha).1

/-- The same, for the frames outstanding after the call. -/
theorem alloc_fresh' {c : Ctx} (hc : CtxOk c) {es : List Ev} {st : St} {a : Nat}
    (h : Runs c (.alloc a :: es) st) : ¬Outstanding es a := by
  cases h with
  | alloc h ha => exact alloc_fresh hc h ha

/-! ## The abstract model's preconditions -/

/-- Every frame the allocator considers free is free in the model's
ownership map (`Sys.owner` is indexed by frame number, `pa / 4096`). -/
def Coupled (c : Ctx) (p : Pool) (σ : Sys) : Prop := ∀ a, Free c p a → σ.owner (a / 4096) = .free

/-- `alloc_frame` returns a frame free in the model, below 2^48 and
aligned, and the coupling still holds (the frame is no longer `Free`). -/
theorem alloc_coupled {c : Ctx} (hc : CtxOk c) {st st' : St} {a : UInt64} {σ : Sys} (hp : PoolInv c st.POOL)
    (hcp : Coupled c st.POOL σ) (h : alloc_frame c st = .ok (Option.some a, st')) :
    σ.owner (a.toNat / 4096) = .free ∧ a.toNat / 4096 < 2 ^ 36 ∧ a.toNat % 4096 = 0 ∧ Coupled c st'.POOL σ := by
  obtain ⟨hf, hpost⟩ := alloc_frame_some hc hp h
  have hram := PoolInv.inPool_inRam hp hf.1
  have hlt := hc.lt
  have hp' := AllocPost.inv hp hf hpost
  refine ⟨hcp _ hf, by have := hram.2.2; omega, hf.1.1, fun b hb => ?_⟩
  have hbr := PoolInv.inPool_inRam hp' hb.1
  have hu := hb.2
  rw [hpost.bits b hbr] at hu
  by_cases e : b = a.toNat
  · rw [if_pos e] at hu
    cases hu
  · rw [if_neg e] at hu
    have e1 : st'.POOL.start.toNat = st.POOL.start.toNat := by rw [hpost.start_eq]
    have e2 : st'.POOL.«end».toNat = st.POOL.«end».toNat := by rw [hpost.end_eq]
    exact hcp b ⟨⟨hb.1.1, by rw [← e1]; exact hb.1.2.1, by rw [← e2]; exact hb.1.2.2⟩, hu⟩

/-- Freeing a frame that the model has already released (its owner is
`free` again, as after `Sys.unmap` or `Sys.destroy`) keeps the coupling. -/
theorem free_coupled {c : Ctx} (hc : CtxOk c) {st st' : St} {pa : UInt64} {r : Rust.Result Unit FreeError} {σ : Sys}
    (hp : PoolInv c st.POOL) (hcp : Coupled c st.POOL σ) (h : try_free_frame c pa st = .ok (r, st'))
    (hσ : σ.owner (pa.toNat / 4096) = .free) : Coupled c st'.POOL σ := by
  rcases try_free_frame_cases hc hp h with ⟨_, _, hpost⟩ | ⟨_, _, hst⟩
  · intro b hb
    have hp' := FreePost.inv hp hpost
    have hbr := PoolInv.inPool_inRam hp' hb.1
    have hu := hb.2
    rw [hpost.bits b hbr] at hu
    by_cases e : b = pa.toNat
    · rw [e]
      exact hσ
    · rw [if_neg e] at hu
      have e1 : st'.POOL.start.toNat = st.POOL.start.toNat := by rw [hpost.start_eq]
      have e2 : st'.POOL.«end».toNat = st.POOL.«end».toNat := by rw [hpost.end_eq]
      exact hcp b ⟨⟨hb.1.1, by rw [← e1]; exact hb.1.2.1, by rw [← e2]; exact hb.1.2.2⟩, hu⟩
  · subst hst
    exact hcp

/-- A model step keeps the coupling if every frame it takes from `free`
is not `Free` in the allocator (it was just allocated). Steps that only
release frames (`unmap`, `destroy`) or change no owner keep it trivially. -/
theorem coupled_model {c : Ctx} {p : Pool} {σ σ' : Sys} (hcp : Coupled c p σ)
    (hσ : ∀ x, σ.owner x = .free → σ'.owner x ≠ .free → ∀ b, Free c p b → b / 4096 ≠ x) : Coupled c p σ' := by
  intro b hb
  have h0 := hcp b hb
  cases e : σ'.owner (b / 4096) with
  | free => rfl
  | kernel => exact absurd rfl (hσ _ h0 (by rw [e]; exact fun h => by cases h) b hb)
  | l1 q => exact absurd rfl (hσ _ h0 (by rw [e]; exact fun h => by cases h) b hb)
  | l2 q => exact absurd rfl (hσ _ h0 (by rw [e]; exact fun h => by cases h) b hb)
  | l3 q j => exact absurd rfl (hσ _ h0 (by rw [e]; exact fun h => by cases h) b hb)
  | user q => exact absurd rfl (hσ _ h0 (by rw [e]; exact fun h => by cases h) b hb)

/-- Two frames from `alloc_frame` (`AddressSpace::new` allocates the L1
and then the L2 table) meet `CreatePre`'s frame preconditions. -/
theorem createPre_of_allocs {c : Ctx} (hc : CtxOk c) {st0 st1 st2 : St} {a1 a2 : UInt64} {σ : Sys} {p a : Nat}
    (hp : PoolInv c st0.POOL) (hcp : Coupled c st0.POOL σ)
    (h1 : alloc_frame c st0 = .ok (Option.some a1, st1)) (h2 : alloc_frame c st1 = .ok (Option.some a2, st2))
    (fresh : σ.procs p = .none) (asid_pos : 0 < a) (asid_lt : a < 256) (asid_free : σ.asidUsed a = false) :
    CreatePre σ p a (a1.toNat / 4096) (a2.toNat / 4096) ∧ Coupled c st2.POOL σ := by
  obtain ⟨hf1, hpost1⟩ := alloc_frame_some hc hp h1
  have hp1 := AllocPost.inv hp hf1 hpost1
  obtain ⟨o1, lt1, al1, hcp1⟩ := alloc_coupled hc hp hcp h1
  obtain ⟨o2, lt2, al2, hcp2⟩ := alloc_coupled hc hp1 hcp1 h2
  have hl1 := AllocPost.live hp hf1 hpost1
  have hf2 := (alloc_frame_some hc hp1 h2).1
  have hne : a1.toNat ≠ a2.toNat := fun e => Live.not_free hl1 (by rw [e]; exact hf2)
  exact ⟨⟨fresh, asid_pos, asid_lt, asid_free, o1, o2, by omega, lt1, lt2⟩, hcp2⟩

/-- A frame from `alloc_frame` meets `AllocL3Pre`'s frame preconditions. -/
theorem allocL3Pre_of_alloc {c : Ctx} (hc : CtxOk c) {st st' : St} {t : UInt64} {σ : Sys} {p j : Nat} {P : Proc}
    (hp : PoolInv c st.POOL) (hcp : Coupled c st.POOL σ) (h : alloc_frame c st = .ok (Option.some t, st'))
    (live : σ.procs p = .some P) (none : P.l3 j = .none) (idx : j < 512) :
    AllocL3Pre σ p P j (t.toNat / 4096) ∧ Coupled c st'.POOL σ := by
  obtain ⟨o, lt, _, hcp'⟩ := alloc_coupled hc hp hcp h
  exact ⟨⟨live, none, idx, o, lt⟩, hcp'⟩

/-- A frame from `alloc_frame` meets `MapLeafPre`'s frame preconditions. -/
theorem mapLeafPre_of_alloc {c : Ctx} (hc : CtxOk c) {st st' : St} {f : UInt64} {σ : Sys} {p j k : Nat} {P : Proc}
    {r : Perms} (hp : PoolInv c st.POOL) (hcp : Coupled c st.POOL σ) (h : alloc_frame c st = .ok (Option.some f, st'))
    (live : σ.procs p = .some P) (tbl : ∃ t, P.l3 j = .some t) (none : P.pages j k = .none) (jidx : j < 512)
    (kidx : k < 512) (wx : (r.write && r.exec) = false) :
    MapLeafPre σ p P j k (f.toNat / 4096) r ∧ Coupled c st'.POOL σ := by
  obtain ⟨o, lt, _, hcp'⟩ := alloc_coupled hc hp hcp h
  exact ⟨⟨live, tbl, none, jidx, kidx, o, lt, wx⟩, hcp'⟩

end PtOs.Frame
