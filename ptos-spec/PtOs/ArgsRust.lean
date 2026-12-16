/-!
# Reading system call arguments from user memory, translated from Rust

`PtOs.Mm.Mm.read_u64` and `read_cstr` are `os/src/mm.rs:211-237` as
`basalt-rust` translates them: a `u64` and a NUL-terminated string read
from the calling process's memory through `copy_from_user`, into byte
arrays on the kernel stack (`Rust.stackBuf`: the run gives their
addresses) and a `Vec<u8>` on the kernel heap.

* `read_u64_spec`, `read_cstr_spec`: every run that returns, from a state
  in `Mmu.Rel` with the process's handle live and the stack buffers in
  kernel memory (`StackOk`: in no page table and no user frame, which
  `reach_kernelBuf` gives for buffers inside the kernel image), changes no
  page table, no user frame, no allocator or ASID state and no `asm!` log:
  it is an accepted step (`KStep.other`) keeping `Mmu.Rel`, and it reads
  user memory only through `copy_from_user` on the process's own `Mm`
  (`copy_from_user_spec`: from frames the process owns). They return
  `Ok`, `EFAULT` or (`read_cstr`) `ENAMETOOLONG`.
-/

import PtOs.ElfRust

namespace PtOs.MmRust

open Arm64
open PtOs.MmuBits

/-- Bytes of the memory the isolation argument depends on, that belong to
a user process, or that the model has free (where the frame allocator keeps
its free list): page tables, user frames and free frames. -/
def Guarded (σ : Sys) (x : Nat) : Prop :=
  Protected σ (x / 4096) ∨ (∃ q, σ.owner (x / 4096) = .user q) ∨ σ.owner (x / 4096) = .free

/-- The stack buffers the run gives (256 bytes each, the largest
`read_cstr` and `read_u64` make) are kernel memory. -/
def StackOk (σ : Sys) (k : Rust.Stack) : Prop := ∀ i, KernelBuf σ ⟨k.addr i, 256⟩

/-- What a run of these functions keeps: the page-table code's state but
memory, the stack's addresses, and every guarded byte. -/
def Keeps (σ : Sys) (st cur : Mm.St) : Prop :=
  cur.ASIDS = st.ASIDS ∧ cur.POOL = st.POOL ∧ cur.asm = st.asm ∧ cur.stack.addr = st.stack.addr ∧
    cur.bufs = st.bufs ∧ cur.Process_mm = st.Process_mm ∧ cur.TABLE = st.TABLE ∧
    cur.Process_strong = st.Process_strong ∧ cur.Process_pid = st.Process_pid ∧ ∀ x, Guarded σ x → cur.mem x = st.mem x

theorem keeps_refl (σ : Sys) (st : Mm.St) : Keeps σ st st := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem keeps_rel {c : Mm.Ctx} {σ : Sys} {s : State} {st cur : Mm.St} (hr : Mmu.Rel c.mmu σ (mmuSt st) s)
    (h : Keeps σ st cur) :
    Steps σ s σ { s with mem := armMem cur.mem } ∧ Mmu.Rel c.mmu σ (mmuSt cur) { s with mem := armMem cur.mem } := by
  obtain ⟨ha, hp, _, _, _, _, _, _, _, hm⟩ := h
  exact rel_mem (m' := mmuSt cur) hr hp ha (fun x hx => hm x (Or.inl hx))

/-- A kernel buffer is in no guarded byte. -/
theorem kernelBuf_not_guarded {σ : Sys} {b : Rust.Slice} (hb : KernelBuf σ b) {x : Nat} (h1 : b.ptr.toNat ≤ x)
    (h2 : x < b.ptr.toNat + b.len.toNat) : ¬Guarded σ x := by
  obtain ⟨np, nu, nf⟩ := hb x h1 h2
  intro g
  rcases g with g | ⟨q, g⟩ | g
  · exact np g
  · exact nu q g
  · exact nf g

theorem keeps_write {σ : Sys} {st cur cur' : Mm.St} (h : Keeps σ st cur) (ha : cur'.ASIDS = cur.ASIDS)
    (hp : cur'.POOL = cur.POOL) (hs : cur'.asm = cur.asm) (hk : cur'.stack.addr = cur.stack.addr)
    (hb : cur'.bufs = cur.bufs) (hmm : cur'.Process_mm = cur.Process_mm) (ht : cur'.TABLE = cur.TABLE)
    (hst : cur'.Process_strong = cur.Process_strong) (hpid : cur'.Process_pid = cur.Process_pid)
    (hm : ∀ x, Guarded σ x → cur'.mem x = cur.mem x) : Keeps σ st cur' := by
  obtain ⟨a1, p1, s1, k1, b1, mm1, t1, st1, pd1, m1⟩ := h
  exact ⟨ha.trans a1, hp.trans p1, hs.trans s1, hk.trans k1, hb.trans b1, hmm.trans mm1, ht.trans t1, hst.trans st1,
    hpid.trans pd1, fun x hx => (hm x hx).trans (m1 x hx)⟩

/-- A stack buffer: its slice, and only its bytes change (to zero). -/
theorem stackBuf_spec {m m' : Rust.Mem} {k k' : Rust.Stack} {len : UInt64} {b : Rust.Slice}
    (h : Rust.stackBuf m k len = .ok (b, m', k')) :
    b = ⟨k.addr k.n, len⟩ ∧ k'.addr = k.addr ∧ (k.addr k.n).toNat + len.toNat ≤ 2 ^ 64 ∧
      ∀ x, m' x ≠ m x → (k.addr k.n).toNat ≤ x ∧ x < (k.addr k.n).toNat + len.toNat := by
  unfold Rust.stackBuf at h
  by_cases hc : (k.addr k.n).toNat = 0 ∨ UInt64.size < (k.addr k.n).toNat + len.toNat
  · rw [if_pos hc] at h
    cases h
  · rw [if_neg hc] at h
    cases h
    refine ⟨rfl, rfl, ?_, fun x hx => ?_⟩
    · have : ¬UInt64.size < (k.addr k.n).toNat + len.toNat := fun e => hc (Or.inr e)
      show _ ≤ UInt64.size
      omega
    · by_cases e : (k.addr k.n).toNat ≤ x ∧ x < (k.addr k.n).toNat + len.toNat
      · exact e
      · exact absurd (if_neg e) hx

/-- A subslice of a kernel buffer that does not wrap is a kernel buffer. -/
theorem subslice_kernelBuf {σ : Sys} {s t : Rust.Slice} {lo hi : UInt64} (hb : KernelBuf σ s)
    (hw : s.ptr.toNat + s.len.toNat ≤ 2 ^ 64) (h : Rust.subslice s lo hi = .ok t) : KernelBuf σ t := by
  unfold Rust.subslice at h
  by_cases hc : lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ s.len.toNat
  · rw [if_pos hc] at h
    cases h
    intro x h1 h2
    have hl : (hi - lo).toNat = hi.toNat - lo.toNat := Frame.u64_sub hc.1
    rw [hl] at h2
    have hlt : s.ptr.toNat + lo.toNat < UInt64.size := by
      show _ < 2 ^ 64
      omega
    have hp : (s.ptr + lo).toNat = s.ptr.toNat + lo.toNat := Frame.u64_add hlt
    rw [hp] at h1 h2
    exact hb x (by omega) (by omega)
  · rw [if_neg hc] at h
    cases h

theorem kernelBuf_mono {σ : Sys} {a : UInt64} {n : UInt64} (hb : KernelBuf σ ⟨a, 256⟩) (hn : n.toNat ≤ 256) :
    KernelBuf σ ⟨a, n⟩ := by
  intro x h1 h2
  have h2' : x < a.toNat + n.toNat := h2
  exact hb x h1 (by show x < a.toNat + 256; omega)

/-- One stack buffer keeps what the run keeps. -/
theorem keeps_stackBuf {σ : Sys} {st cur : Mm.St} {len : UInt64} {t : Rust.Slice × Rust.Mem × Rust.Stack}
    (h : Keeps σ st cur) (hk : StackOk σ st.stack) (hl : len.toNat ≤ 256)
    (hs : Rust.stackBuf cur.mem cur.stack len = .ok t) :
    Keeps σ st { cur with mem := t.2.1, stack := t.2.2 } ∧ KernelBuf σ t.1 ∧
      t.1.ptr.toNat + t.1.len.toNat ≤ 2 ^ 64 := by
  obtain ⟨b, m', k'⟩ := t
  obtain ⟨eb, ek, hw, hm⟩ := stackBuf_spec hs
  have kb : KernelBuf σ ⟨cur.stack.addr cur.stack.n, len⟩ := by
    have h0 := hk cur.stack.n
    rw [← h.2.2.2.1] at h0
    exact kernelBuf_mono h0 hl
  refine ⟨keeps_write h rfl rfl rfl ek rfl rfl rfl rfl rfl (fun x hx => ?_), ?_, ?_⟩
  · show m' x = cur.mem x
    by_cases e : m' x = cur.mem x
    · exact e
    · obtain ⟨h1, h2⟩ := hm x e
      exact absurd hx (kernelBuf_not_guarded kb h1 h2)
  · show KernelBuf σ b
    rw [eb]
    exact kb
  · show b.ptr.toNat + b.len.toNat ≤ 2 ^ 64
    rw [eb]
    exact hw

/-- A `copy_from_user` into a kernel buffer keeps what the run keeps. -/
theorem keeps_copy {c : Mm.Ctx} {σ : Sys} {s : State} {p : Nat} {P : Proc} {m : Mm.Mm} {st cur cur' : Mm.St}
    {va : UInt64} {buf : Rust.Slice} {r : Rust.Result Unit Mm.Errno} (hr : Mmu.Rel c.mmu σ (mmuSt st) s)
    (hh : Mmu.Handle σ p P m.space) (h : Keeps σ st cur) (hb : KernelBuf σ buf)
    (hc : Mm.Mm.copy_from_user c m va buf cur = .ok (r, cur')) :
    Keeps σ st cur' ∧ (r = .ok () ∨ r = .err (Mm.Errno.EFAULT c)) := by
  obtain ⟨_, hr'⟩ := keeps_rel hr h
  obtain ⟨est, _, _, hfp, _, hres⟩ := copy_from_user_spec hr' hh hb hc
  refine ⟨keeps_write h (by rw [est]) (by rw [est]) (by rw [est]) (by rw [est]) (by rw [est]) (by rw [est]) (by rw [est])
    (by rw [est]) (by rw [est]) (fun x hx => ?_), hres⟩
  by_cases e : cur'.mem x = cur.mem x
  · exact e
  · obtain ⟨h1, h2⟩ := hfp x e
    exact absurd hx (kernelBuf_not_guarded hb h1 h2)

/-- **`Mm::read_u64`** (`mm.rs:211-215`) reads the user word only through
`copy_from_user` into an 8-byte stack array, and changes no page table, no
user frame and nothing the page-table code keeps: an accepted step keeping
`Mmu.Rel`; it returns `Ok` or `EFAULT`. -/
theorem read_u64_spec {c : Mm.Ctx} {σ : Sys} {s : State} {p : Nat} {P : Proc} {m : Mm.Mm} {va : UInt64}
    {st st' : Mm.St} {r : Rust.Result UInt64 Mm.Errno} (hr : Mmu.Rel c.mmu σ (mmuSt st) s)
    (hh : Mmu.Handle σ p P m.space) (hk : StackOk σ st.stack) (h : Mm.Mm.read_u64 c m va st = .ok (r, st')) :
    Keeps σ st st' ∧ Steps σ s σ { s with mem := armMem st'.mem } ∧
      Mmu.Rel c.mmu σ (mmuSt st') { s with mem := armMem st'.mem } ∧ ((∃ v, r = .ok v) ∨ r = .err (Mm.Errno.EFAULT c)) := by
  unfold Mm.Mm.read_u64 at h
  obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
  obtain ⟨k1, kb, _⟩ := keeps_stackBuf (keeps_refl σ st) hk (by decide) ht
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  obtain ⟨k2, hres⟩ := keeps_copy hr hh k1 kb h1
  have fin : Keeps σ st st' ∧ ((∃ v, r = .ok v) ∨ r = .err (Mm.Errno.EFAULT c)) := by
    rcases res_ok h with ⟨x, _, h⟩ | ⟨e, he, h⟩
    · obtain ⟨t2, _, h⟩ := Rust.bind_eq_ok h
      cases h
      exact ⟨k2, Or.inl ⟨_, rfl⟩⟩
    · cases h
      refine ⟨k2, Or.inr ?_⟩
      rcases hres with e1 | e1
      · have e2 := he.symm.trans e1
        cases e2
      · have e2 := he.symm.trans e1
        injection e2 with e3
        rw [e3]
  obtain ⟨hs, hr'⟩ := keeps_rel hr fin.1
  exact ⟨fin.1, hs, hr', fin.2⟩

theorem opt_cases {α β : Type} {o : Option α} {a : α → Rust.Out β} {b : Rust.Out β} {r : β} {P : Prop}
    (h : @Option.rec α (fun _ => Rust.Out β) b a o = .ok r) (hs : ∀ z, a z = .ok r → P) (hn : b = .ok r → P) : P := by
  cases o with
  | some z => exact hs z h
  | none => exact hn h

theorem keeps_heap {σ : Sys} {st cur : Mm.St} (h : Keeps σ st cur) (hp : Rust.Heap) : Keeps σ st { cur with heap := hp } := h

/-- **`Mm::read_cstr`** (`mm.rs:219-237`) reads the string only through
`copy_from_user` on the process's own `Mm`, a page (at most 256 bytes) at
a time, into 256-byte stack arrays, appending to a `Vec` on the heap; it
changes no page table, no user frame and nothing the page-table code
keeps: an accepted step keeping `Mmu.Rel`. -/
theorem read_cstr_spec {c : Mm.Ctx} {σ : Sys} {s : State} {p : Nat} {P : Proc} {m : Mm.Mm} {va max : UInt64}
    {st st' : Mm.St} {r : Rust.Result (List UInt8) Mm.Errno} (hr : Mmu.Rel c.mmu σ (mmuSt st) s)
    (hh : Mmu.Handle σ p P m.space) (hk : StackOk σ st.stack) (h : Mm.Mm.read_cstr c m va max st = .ok (r, st')) :
    Keeps σ st st' ∧ Steps σ s σ { s with mem := armMem st'.mem } ∧
      Mmu.Rel c.mmu σ (mmuSt st') { s with mem := armMem st'.mem } := by
  unfold Mm.Mm.read_cstr at h
  obtain ⟨t9, h9, h⟩ := Rust.bind_eq_ok h
  have c9 : CtlOk (fun x : List UInt8 × UInt64 × Mm.St => Keeps σ st x.2.2)
      (fun x : Rust.Result (List UInt8) Mm.Errno × Mm.St => Keeps σ st x.2) t9 := by
    refine loopDec_ok h9 (keeps_refl σ st) ?_
    intro x q hx hq
    obtain ⟨t1, _, hq⟩ := Rust.bind_eq_ok hq
    obtain ⟨t2, _, hq⟩ := Rust.bind_eq_ok hq
    obtain ⟨t3, h3, hq⟩ := Rust.bind_eq_ok hq
    obtain ⟨k3, kb3, hw3⟩ := keeps_stackBuf hx hk (by decide) h3
    obtain ⟨t4, h4, hq⟩ := Rust.bind_eq_ok hq
    have kb4 := subslice_kernelBuf kb3 hw3 h4
    obtain ⟨t5, h5, hq⟩ := Rust.bind_eq_ok hq
    obtain ⟨k5, _⟩ := keeps_copy hr hh k3 kb4 h5
    refine res_cases hq (fun e hq => by cases hq; exact k5) (fun x hq => ?_)
    obtain ⟨t6, _, hq⟩ := Rust.bind_eq_ok hq
    refine opt_cases hq (fun z hq => ?_) (fun hq => ?_)
    · obtain ⟨t7, _, hq⟩ := Rust.bind_eq_ok hq
      obtain ⟨hp, _, hq⟩ := Rust.bind_eq_ok hq
      cases hq
      exact keeps_heap k5 hp
    · obtain ⟨t8, _, hq⟩ := Rust.bind_eq_ok hq
      obtain ⟨hp, _, hq⟩ := Rust.bind_eq_ok hq
      rcases ite_ok hq with ⟨_, hq⟩ | ⟨_, hq⟩
      · cases hq
        exact keeps_heap k5 hp
      · refine res_cases hq (fun e hq => by cases hq; exact keeps_heap k5 hp) (fun x2 hq => ?_)
        cases hq
        exact keeps_heap k5 hp
  have fin : Keeps σ st st' := by
    refine loopThen_ok (P := fun x : Rust.Result (List UInt8) Mm.Errno × Mm.St => Keeps σ st x.2) h c9 ?_ ?_
    · intro z w _ hw
      cases hw
    · intro z w hz hw
      cases hw
      exact hz
  obtain ⟨hs, hr'⟩ := keeps_rel hr fin
  exact ⟨fin, hs, hr'⟩

end PtOs.MmRust
