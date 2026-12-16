/-!
# The system call layer, translated from Rust: the framework

`PtOs.Generated.Mm` now holds pt-os's `os/src/syscall.rs` too, as
`basalt-rust` translates it: `dispatch` and the `sys_*` functions, with the
calling process an object whose memory map is the field `St.Process_mm`,
the VFS, pipes, the process table and the console opaque functions
(parameters), and byte buffers in the memory (`St.stack`, `St.bufs`).

This file is the framework the proofs of the `sys_*` functions use
(`PtOs/SyscallFs.lean`, `SyscallInfo.lean`, `SyscallProc.lean`) and
`dispatch`'s (`SyscallDispatch.lean`):

* `UK σ q st cur`: from `st` to `cur` (σ fixed), the page-table code's state
  (allocator, ASIDs, `asm!` log), the stack and buffer addresses and every
  process's memory map are unchanged, and every guarded byte (page tables,
  user frames: `Guarded`) that changed is in a frame of process `q`.
  `uk_steps`: from a state in `Mmu.Rel`, such a run is a `KStep.other`
  keeping `Mmu.Rel`.
* `KOnly σ f`: what the opaque functions are assumed to do (the VFS, pipes,
  the process table, the console, the scheduler's blocking calls, as the
  calling thread sees them): they change no guarded byte, nothing of the
  page-table code, no buffer address and no memory map (`OK`).
* `Pre`: what a system call starts from: `Mmu.Rel`, the calling process's
  memory map (if any) the handle of its live address space `q`, and the
  stack arrays and buffers in kernel memory.
* `copy_in_uk`, `copy_out_uk`, `check_uk`, `read_cstr_uk`: the wrappers
  of `syscall.rs:205-219` keep `UK`: they reach user memory only through
  `Mm::copy_from_user`/`copy_to_user` of the calling process's own memory
  map (`MmRust.copy_from_user_spec`, `copy_to_user_spec`: its own frames).
-/

import PtOs.ArgsRust
import PtOs.MmuLife

namespace PtOs.MmRust

open Arm64
open PtOs.MmuBits

/-! ## Runs that touch only kernel memory and the caller's frames -/

/-- From `st` to `cur`: the page-table code's state, the buffer addresses,
the memory maps, the process table and the strong counts are unchanged, and
a guarded byte that changed is in a frame of `q`. -/
structure UK (σ : Sys) (q : Nat) (st cur : Mm.St) : Prop where
  asids : cur.ASIDS = st.ASIDS
  pool : cur.POOL = st.POOL
  asm : cur.asm = st.asm
  stack : cur.stack.addr = st.stack.addr
  bufs : cur.bufs.addr = st.bufs.addr
  mm : cur.Process_mm = st.Process_mm
  table : cur.TABLE = st.TABLE
  strong : cur.Process_strong = st.Process_strong
  mem : ∀ x, Guarded σ x → cur.mem x ≠ st.mem x → σ.owner (x / 4096) = .user q

/-- `UK` but for the process table and the strong counts: a run that takes
or drops references to process objects (`find`, `list`, `Process.dropArc`,
`wait_child`'s reaping). -/
structure UKW (σ : Sys) (q : Nat) (st cur : Mm.St) : Prop where
  asids : cur.ASIDS = st.ASIDS
  pool : cur.POOL = st.POOL
  asm : cur.asm = st.asm
  stack : cur.stack.addr = st.stack.addr
  bufs : cur.bufs.addr = st.bufs.addr
  mm : cur.Process_mm = st.Process_mm
  mem : ∀ x, Guarded σ x → cur.mem x ≠ st.mem x → σ.owner (x / 4096) = .user q

theorem UK.w {σ : Sys} {q : Nat} {st cur : Mm.St} (k : UK σ q st cur) : UKW σ q st cur :=
  ⟨k.asids, k.pool, k.asm, k.stack, k.bufs, k.mm, k.mem⟩

theorem uk_refl (σ : Sys) (q : Nat) (st : Mm.St) : UK σ q st st :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => absurd rfl h⟩

theorem ukw_refl (σ : Sys) (q : Nat) (st : Mm.St) : UKW σ q st st :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => absurd rfl h⟩

theorem uk_trans {σ : Sys} {q : Nat} {st st1 st2 : Mm.St} (h1 : UK σ q st st1) (h2 : UK σ q st1 st2) : UK σ q st st2 := by
  refine ⟨h2.asids.trans h1.asids, h2.pool.trans h1.pool, h2.asm.trans h1.asm, h2.stack.trans h1.stack,
    h2.bufs.trans h1.bufs, h2.mm.trans h1.mm, h2.table.trans h1.table, h2.strong.trans h1.strong, fun x hx hne => ?_⟩
  by_cases e : st1.mem x = st.mem x
  · exact h2.mem x hx (by rw [e]; exact hne)
  · exact h1.mem x hx e

theorem ukw_trans {σ : Sys} {q : Nat} {st st1 st2 : Mm.St} (h1 : UKW σ q st st1) (h2 : UKW σ q st1 st2) :
    UKW σ q st st2 := by
  refine ⟨h2.asids.trans h1.asids, h2.pool.trans h1.pool, h2.asm.trans h1.asm, h2.stack.trans h1.stack,
    h2.bufs.trans h1.bufs, h2.mm.trans h1.mm, fun x hx hne => ?_⟩
  by_cases e : st1.mem x = st.mem x
  · exact h2.mem x hx (by rw [e]; exact hne)
  · exact h1.mem x hx e

/-- A step that changes only what `UK` does not constrain (the heap, the
counts of buffers, the fd tables and working directories, kernel bytes). -/
theorem uk_step {σ : Sys} {q : Nat} {st cur cur' : Mm.St} (h : UK σ q st cur) (ha : cur'.ASIDS = cur.ASIDS)
    (hp : cur'.POOL = cur.POOL) (hs : cur'.asm = cur.asm) (hk : cur'.stack.addr = cur.stack.addr)
    (hb : cur'.bufs.addr = cur.bufs.addr) (hm : cur'.Process_mm = cur.Process_mm) (ht : cur'.TABLE = cur.TABLE)
    (hst : cur'.Process_strong = cur.Process_strong)
    (hx : ∀ x, Guarded σ x → cur'.mem x ≠ cur.mem x → σ.owner (x / 4096) = .user q) : UK σ q st cur' :=
  uk_trans h ⟨ha, hp, hs, hk, hb, hm, ht, hst, hx⟩

theorem ukw_step {σ : Sys} {q : Nat} {st cur cur' : Mm.St} (h : UKW σ q st cur) (ha : cur'.ASIDS = cur.ASIDS)
    (hp : cur'.POOL = cur.POOL) (hs : cur'.asm = cur.asm) (hk : cur'.stack.addr = cur.stack.addr)
    (hb : cur'.bufs.addr = cur.bufs.addr) (hm : cur'.Process_mm = cur.Process_mm)
    (hx : ∀ x, Guarded σ x → cur'.mem x ≠ cur.mem x → σ.owner (x / 4096) = .user q) : UKW σ q st cur' :=
  ukw_trans h ⟨ha, hp, hs, hk, hb, hm, hx⟩

/-- The same memory and fields `UK` constrains. -/
theorem uk_same {σ : Sys} {q : Nat} {st cur cur' : Mm.St} (h : UK σ q st cur) (ha : cur'.ASIDS = cur.ASIDS)
    (hp : cur'.POOL = cur.POOL) (hs : cur'.asm = cur.asm) (hk : cur'.stack.addr = cur.stack.addr)
    (hb : cur'.bufs.addr = cur.bufs.addr) (hm : cur'.Process_mm = cur.Process_mm) (ht : cur'.TABLE = cur.TABLE)
    (hst : cur'.Process_strong = cur.Process_strong) (hme : cur'.mem = cur.mem) : UK σ q st cur' :=
  uk_step h ha hp hs hk hb hm ht hst (fun x _ hne => absurd (by rw [hme]) hne)

theorem ukw_same {σ : Sys} {q : Nat} {st cur cur' : Mm.St} (h : UKW σ q st cur) (ha : cur'.ASIDS = cur.ASIDS)
    (hp : cur'.POOL = cur.POOL) (hs : cur'.asm = cur.asm) (hk : cur'.stack.addr = cur.stack.addr)
    (hb : cur'.bufs.addr = cur.bufs.addr) (hm : cur'.Process_mm = cur.Process_mm) (hme : cur'.mem = cur.mem) :
    UKW σ q st cur' :=
  ukw_step h ha hp hs hk hb hm (fun x _ hne => absurd (by rw [hme]) hne)

/-- `UKW` and `Mmu.Rel` at the start: `Mmu.Rel` now, and the run is a
`KStep.other` (no protected byte changed). -/
theorem uk_steps {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {st cur : Mm.St} (hr : Mmu.Rel c.mmu σ (mmuSt st) s)
    (h : UKW σ q st cur) :
    Steps σ s σ { s with mem := armMem cur.mem } ∧ Mmu.Rel c.mmu σ (mmuSt cur) { s with mem := armMem cur.mem } := by
  refine rel_mem (m' := mmuSt cur) hr h.pool h.asids (fun x hx => ?_)
  show cur.mem x = st.mem x
  by_cases e : cur.mem x = st.mem x
  · exact e
  · exact absurd hx (user_not_protected hr.good.inv (h.mem x (Or.inl hx) e))

/-! ## The opaque functions -/

/-- A run of an opaque function: nothing `UK` constrains changes but kernel
memory (no guarded byte), and no strong count of a process object and not
the process table changes (as the calling thread sees it: references other
threads take and drop are theirs; the functions that return new references,
`find` and `list`, have their own contracts, `FindOk` and `ListOk`). -/
structure OK (σ : Sys) (st st' : Mm.St) : Prop where
  asids : st'.ASIDS = st.ASIDS
  pool : st'.POOL = st.POOL
  asm : st'.asm = st.asm
  stack : st'.stack.addr = st.stack.addr
  bufs : st'.bufs.addr = st.bufs.addr
  mm : st'.Process_mm = st.Process_mm
  mem : ∀ x, Guarded σ x → st'.mem x = st.mem x
  strong : st'.Process_strong = st.Process_strong
  table : st'.TABLE = st.TABLE

/-- What the opaque functions of the system call layer are assumed to do:
every run that returns is `OK`. -/
def KOnly {α : Type} (σ : Sys) (f : Mm.St → Rust.Out (α × Mm.St)) : Prop :=
  ∀ st r, f st = .ok r → OK σ st r.2

theorem uk_kOnly {α : Type} {σ : Sys} {q : Nat} {st cur : Mm.St} {f : Mm.St → Rust.Out (α × Mm.St)} {r : α × Mm.St}
    (k : UK σ q st cur) (hf : KOnly σ f) (h : f cur = .ok r) : UK σ q st r.2 := by
  have o := hf cur r h
  exact uk_step k o.asids o.pool o.asm o.stack o.bufs o.mm o.table o.strong (fun x hx hne => absurd (o.mem x hx) hne)

theorem ukw_kOnly {α : Type} {σ : Sys} {q : Nat} {st cur : Mm.St} {f : Mm.St → Rust.Out (α × Mm.St)} {r : α × Mm.St}
    (k : UKW σ q st cur) (hf : KOnly σ f) (h : f cur = .ok r) : UKW σ q st r.2 := by
  have o := hf cur r h
  exact ukw_step k o.asids o.pool o.asm o.stack o.bufs o.mm (fun x hx hne => absurd (o.mem x hx) hne)

/-! ## The start of a system call -/

/-- The buffers the run gives are kernel memory. -/
def BufsOk (σ : Sys) (b : Rust.Bufs) : Prop := ∀ i n, KernelBuf σ ⟨b.addr i n, n⟩

/-- The buffers the translation can use are kernel memory: `BufsOk`
restricted to the buffers `heapBuf` and `placeBytes` accept (a nonzero
address, no wrap around the address space). `PtOs/BufLayout.lean` derives
it from where the heap lies. -/
def BufsOkW (σ : Sys) (b : Rust.Bufs) : Prop :=
  ∀ (i : Nat) (n : UInt64), (b.addr i n).toNat ≠ 0 → (b.addr i n).toNat + n.toNat ≤ UInt64.size → KernelBuf σ ⟨b.addr i n, n⟩

/-- The buffers the translation can use are in frames the kernel owns, none
of them one of its three tables: kernel memory in every state reached
(`ElfRust.steps_kernel_owner`), whatever address spaces are made meanwhile
(`spawn`'s `setup_stack` places bytes while it builds one). `PtOs/BufLayout.lean`
derives it from where the heap lies. -/
def BufsK (σ : Sys) (b : Rust.Bufs) : Prop :=
  ∀ (i : Nat) (n : UInt64), (b.addr i n).toNat ≠ 0 → (b.addr i n).toNat + n.toNat ≤ UInt64.size →
    ∀ x, (b.addr i n).toNat ≤ x → x < (b.addr i n).toNat + n.toNat → σ.owner (x / 4096) = .kernel ∧
      x / 4096 ≠ σ.K.l1f ∧ x / 4096 ≠ σ.K.l2f ∧ x / 4096 ≠ σ.K.l3f

theorem bufsOkW_of_bufsK {σ : Sys} {b : Rust.Bufs} (h : BufsK σ b) : BufsOkW σ b :=
  fun i n h0 hw => kernelBuf_of_kernel (h i n h0 hw)

/-- `BufsOk` is the stronger. -/
theorem bufsOkW_of_bufsOk {σ : Sys} {b : Rust.Bufs} (h : BufsOk σ b) : BufsOkW σ b := fun i n _ _ => h i n

/-- An empty range is a kernel buffer. -/
theorem kernelBuf_empty (σ : Sys) {b : Rust.Slice} (h : b.len.toNat = 0) : KernelBuf σ b := by
  intro x h1 h2
  rw [h] at h2
  exact absurd h2 (by omega)

/-- `TTBR0_EL1` holds the kernel's tables or process `q`'s (a system call of
`q` runs on its own tables, `process_main`'s `set_address_space`). -/
def TtbrQ (σ : Sys) (q : Nat) (s : State) : Prop :=
  s.sys.TTBR0_EL1 = kernelTtbr σ.K ∨ ∃ P, σ.procs q = .some P ∧ s.sys.TTBR0_EL1 = ttbrOf P.l1 P.asid

/-- The process objects' memory maps, as process `q` (object `p`) sees them:
every other object's is the handle of a live address space other than `q`'s,
and two objects never share one (`Process::mm` is private to its object and
only `spawn` puts a new one there, `Mm::new`'s). -/
structure Objs (σ : Sys) (q : Nat) (p : UInt64) (st : Mm.St) : Prop where
  other : ∀ a m, a ≠ p → st.Process_mm a = .some m → ∃ r P, r ≠ q ∧ Mmu.Handle σ r P m.space
  inj : ∀ a b ma mb r P R, a ≠ b → st.Process_mm a = .some ma → st.Process_mm b = .some mb →
    Mmu.Handle σ r P ma.space → Mmu.Handle σ r R mb.space → False

/-- The calling process's memory map, if any, is the handle of `q`'s live
address space. -/
def MmOk (σ : Sys) (q : Nat) (p : UInt64) (st : Mm.St) : Prop :=
  ∀ m, st.Process_mm p = .some m → ∃ P, Mmu.Handle σ q P m.space

/-- The frame allocator's free list intact and the ASID allocator's
counters right: what `Mmu.RelF` adds to `Mmu.Rel`. -/
def FL (c : Mm.Ctx) (st : Mm.St) : Prop := Frame.FreeList c.mmu.frame st.POOL st.mem ∧ Mmu.AsidCtr c.mmu st.ASIDS

/-- What a system call of process object `p` (process `q` of `σ`) starts
from. -/
structure Pre (c : Mm.Ctx) (σ : Sys) (s : State) (q : Nat) (p : UInt64) (st : Mm.St) : Prop where
  rel : Mmu.Rel c.mmu σ (mmuSt st) s
  mm : MmOk σ q p st
  stack : StackOk σ st.stack
  bufs : BufsK σ st.bufs
  objs : Objs σ q p st
  ttbr : TtbrQ σ q s
  fl : FL c st

theorem Pre.relF {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St} (E : Pre c σ s q p st) :
    Mmu.RelF c.mmu σ (mmuSt st) s :=
  ⟨E.rel, E.fl.1, E.fl.2⟩

/-- A run that leaves both allocators alone and no frame the model has free
keeps the free list (`Mmu.relF_mem`). -/
theorem fl_mem {c : Mm.Ctx} {σ : Sys} {s : State} {st cur : Mm.St} (hr : Mmu.Rel c.mmu σ (mmuSt st) s) (hf : FL c st)
    (hp : cur.POOL = st.POOL) (ha : cur.ASIDS = st.ASIDS) (hm : ∀ x, σ.owner (x / 4096) = .free → cur.mem x = st.mem x) :
    FL c cur := by
  refine ⟨?_, by rw [ha]; exact hf.2⟩
  rw [hp]
  exact Frame.freeList_owner hr.pool hr.coupled hf.1 hm

/-- A `UKW` run keeps the free list: it writes no frame the model has free. -/
theorem fl_ukw {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {st cur : Mm.St} (hr : Mmu.Rel c.mmu σ (mmuSt st) s)
    (hf : FL c st) (k : UKW σ q st cur) : FL c cur := by
  refine fl_mem hr hf k.pool k.asids (fun x hx => ?_)
  by_cases e : cur.mem x = st.mem x
  · exact e
  · have hu := k.mem x (Or.inr (Or.inr hx)) e
    rw [hx] at hu
    cases hu

theorem pre_stack {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur : Mm.St} (E : Pre c σ s q p st)
    (k : UKW σ q st cur) : StackOk σ cur.stack := by
  intro i
  rw [k.stack]
  exact E.stack i

theorem pre_bufs {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur : Mm.St} (E : Pre c σ s q p st)
    (k : UKW σ q st cur) : BufsOkW σ cur.bufs := by
  intro i n
  rw [k.bufs]
  exact bufsOkW_of_bufsK E.bufs i n

theorem pre_mm {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur : Mm.St} (E : Pre c σ s q p st)
    (k : UKW σ q st cur) : MmOk σ q p cur := by
  intro m hm
  rw [k.mm] at hm
  exact E.mm m hm

theorem pre_rel {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur : Mm.St} (E : Pre c σ s q p st)
    (k : UKW σ q st cur) : Mmu.Rel c.mmu σ (mmuSt cur) { s with mem := armMem cur.mem } :=
  (uk_steps E.rel k).2

/-! ## Kernel buffers -/

/-- A write of kernel memory only. -/
theorem uk_kernel_write {σ : Sys} {q : Nat} {st cur : Mm.St} {m' : Rust.Mem} {b : Rust.Slice} (k : UK σ q st cur)
    (hb : KernelBuf σ b) (hm : ∀ x, m' x ≠ cur.mem x → b.ptr.toNat ≤ x ∧ x < b.ptr.toNat + b.len.toNat) :
    UK σ q st { cur with mem := m' } :=
  uk_step k rfl rfl rfl rfl rfl rfl rfl rfl (fun x hx hne => by
    obtain ⟨h1, h2⟩ := hm x hne
    exact absurd hx (kernelBuf_not_guarded hb h1 h2))

/-- `[0u8; N]` on the stack (`N ≤ 256`). -/
theorem uk_stackBuf {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur : Mm.St} {len : UInt64}
    {t : Rust.Slice × Rust.Mem × Rust.Stack} (E : Pre c σ s q p st) (k : UK σ q st cur) (hl : len.toNat ≤ 256)
    (h : Rust.stackBuf cur.mem cur.stack len = .ok t) :
    UK σ q st { cur with mem := t.2.1, stack := t.2.2 } ∧ KernelBuf σ t.1 ∧ t.1.ptr.toNat + t.1.len.toNat ≤ 2 ^ 64 := by
  obtain ⟨b, m', k'⟩ := t
  obtain ⟨eb, ek, hw, hm⟩ := stackBuf_spec h
  have kb : KernelBuf σ ⟨cur.stack.addr cur.stack.n, len⟩ := kernelBuf_mono (pre_stack E k.w cur.stack.n) hl
  refine ⟨uk_step k rfl rfl rfl ek rfl rfl rfl rfl (fun x hx hne => ?_), ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hm x hne
    exact absurd hx (kernelBuf_not_guarded kb h1 h2)
  · show KernelBuf σ b
    rw [eb]
    exact kb
  · show b.ptr.toNat + b.len.toNat ≤ 2 ^ 64
    rw [eb]
    exact hw

/-- `vec![0u8; n]` on the heap, with `BufsOkW` of the current buffers. -/
theorem uk_heapBuf_w {σ : Sys} {q : Nat} {st cur : Mm.St} {len : UInt64} {t : Rust.Slice × Rust.Mem × Rust.Bufs}
    (k : UK σ q st cur) (hB : BufsOkW σ cur.bufs) (h : Rust.heapBuf cur.mem cur.bufs len = .ok t) :
    UK σ q st { cur with mem := t.2.1, bufs := t.2.2 } ∧ KernelBuf σ t.1 ∧ t.1.ptr.toNat + t.1.len.toNat ≤ 2 ^ 64 := by
  obtain ⟨b, m', k'⟩ := t
  unfold Rust.heapBuf at h
  by_cases hc : (cur.bufs.addr cur.bufs.n len).toNat = 0 ∨ UInt64.size < (cur.bufs.addr cur.bufs.n len).toNat + len.toNat
  · rw [if_pos hc] at h
    cases h
  · rw [if_neg hc] at h
    cases h
    have h0 : (cur.bufs.addr cur.bufs.n len).toNat ≠ 0 := fun e => hc (Or.inl e)
    have hw : (cur.bufs.addr cur.bufs.n len).toNat + len.toNat ≤ UInt64.size := by
      have : ¬UInt64.size < (cur.bufs.addr cur.bufs.n len).toNat + len.toNat := fun e => hc (Or.inr e)
      omega
    have kb : KernelBuf σ ⟨cur.bufs.addr cur.bufs.n len, len⟩ := hB cur.bufs.n len h0 hw
    refine ⟨uk_step k rfl rfl rfl rfl rfl rfl rfl rfl (fun x hx hne => ?_), kb, hw⟩
    by_cases e : (cur.bufs.addr cur.bufs.n len).toNat ≤ x ∧ x < (cur.bufs.addr cur.bufs.n len).toNat + len.toNat
    · exact absurd hx (kernelBuf_not_guarded kb e.1 e.2)
    · exact absurd (if_neg e) hne

/-- `vec![0u8; n]` on the heap. -/
theorem uk_heapBuf {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur : Mm.St} {len : UInt64}
    {t : Rust.Slice × Rust.Mem × Rust.Bufs} (E : Pre c σ s q p st) (k : UK σ q st cur)
    (h : Rust.heapBuf cur.mem cur.bufs len = .ok t) :
    UK σ q st { cur with mem := t.2.1, bufs := t.2.2 } ∧ KernelBuf σ t.1 ∧ t.1.ptr.toNat + t.1.len.toNat ≤ 2 ^ 64 :=
  uk_heapBuf_w k (pre_bufs E k.w) h

/-- A byte list borrowed as a slice, with `BufsOkW` of the current buffers. -/
theorem uk_placeBytes_w {σ : Sys} {q : Nat} {st cur : Mm.St} {l : List UInt8} {t : Rust.Slice × Rust.Mem × Rust.Bufs}
    (k : UK σ q st cur) (hB : BufsOkW σ cur.bufs) (h : Rust.placeBytes cur.mem cur.bufs l = .ok t) :
    UK σ q st { cur with mem := t.2.1, bufs := t.2.2 } ∧ KernelBuf σ t.1 ∧ t.1.ptr.toNat + t.1.len.toNat ≤ 2 ^ 64 := by
  obtain ⟨b, m', k'⟩ := t
  unfold Rust.placeBytes at h
  by_cases hc : (cur.bufs.addr cur.bufs.n (UInt64.ofNat l.length)).toNat = 0 ∨ UInt64.size ≤ l.length ∨
      UInt64.size < (cur.bufs.addr cur.bufs.n (UInt64.ofNat l.length)).toNat + l.length
  · rw [if_pos hc] at h
    cases h
  · rw [if_neg hc] at h
    cases h
    have hlen : (UInt64.ofNat l.length).toNat = l.length := by
      have : l.length < UInt64.size := by
        have : ¬UInt64.size ≤ l.length := fun e => hc (Or.inr (Or.inl e))
        omega
      show l.length % UInt64.size = l.length
      exact Nat.mod_eq_of_lt this
    have h0 : (cur.bufs.addr cur.bufs.n (UInt64.ofNat l.length)).toNat ≠ 0 := fun e => hc (Or.inl e)
    have hw : (cur.bufs.addr cur.bufs.n (UInt64.ofNat l.length)).toNat + (UInt64.ofNat l.length).toNat ≤ UInt64.size := by
      have : ¬UInt64.size < (cur.bufs.addr cur.bufs.n (UInt64.ofNat l.length)).toNat + l.length :=
        fun e => hc (Or.inr (Or.inr e))
      rw [hlen]
      omega
    have kb : KernelBuf σ ⟨cur.bufs.addr cur.bufs.n (UInt64.ofNat l.length), UInt64.ofNat l.length⟩ :=
      hB cur.bufs.n _ h0 hw
    refine ⟨uk_step k rfl rfl rfl rfl rfl rfl rfl rfl (fun x hx hne => ?_), kb, hw⟩
    by_cases e : (cur.bufs.addr cur.bufs.n (UInt64.ofNat l.length)).toNat ≤ x ∧
        x < (cur.bufs.addr cur.bufs.n (UInt64.ofNat l.length)).toNat + l.length
    · exact absurd hx (kernelBuf_not_guarded kb e.1 (by rw [hlen]; exact e.2))
    · exact absurd (if_neg e) hne

/-- A byte list borrowed as a slice: placed in a kernel buffer. -/
theorem uk_placeBytes {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur : Mm.St} {l : List UInt8}
    {t : Rust.Slice × Rust.Mem × Rust.Bufs} (E : Pre c σ s q p st) (k : UK σ q st cur)
    (h : Rust.placeBytes cur.mem cur.bufs l = .ok t) :
    UK σ q st { cur with mem := t.2.1, bufs := t.2.2 } ∧ KernelBuf σ t.1 ∧ t.1.ptr.toNat + t.1.len.toNat ≤ 2 ^ 64 :=
  uk_placeBytes_w k (pre_bufs E k.w) h

/-- `d.copy_from_slice(b)` into a kernel buffer. -/
theorem uk_copyFromList {σ : Sys} {q : Nat} {st cur : Mm.St} {d : Rust.Slice} {l : List UInt8} {m' : Rust.Mem}
    (k : UK σ q st cur) (hb : KernelBuf σ d) (h : Rust.copyFromList cur.mem d l = .ok m') : UK σ q st { cur with mem := m' } := by
  unfold Rust.copyFromList at h
  by_cases h1 : d.len.toNat ≠ l.length
  · rw [if_pos h1] at h
    cases h
  · rw [if_neg h1] at h
    have hl : d.len.toNat = l.length := by omega
    by_cases h2 : UInt64.size < d.ptr.toNat + l.length
    · rw [if_pos h2] at h
      cases h
    · rw [if_neg h2] at h
      cases h
      refine uk_kernel_write k hb (fun x hne => ?_)
      by_cases e : d.ptr.toNat ≤ x ∧ x < d.ptr.toNat + l.length
      · rw [hl]
        exact e
      · exact absurd (if_neg e) hne

/-! ## The user copies of `syscall.rs` -/

theorem okOr_cases {α ε : Type} (o : Option α) (e : ε) :
    (∃ x, o = .some x ∧ Rust.okOr o e = .ok x) ∨ (o = .none ∧ Rust.okOr o e = .err e) := by
  cases o with
  | some x => exact Or.inl ⟨x, rfl, rfl⟩
  | none => exact Or.inr ⟨rfl, rfl⟩

/-- `copy_in` (`syscall.rs:205-207`) into a kernel buffer: it changes only
the buffer, reading the calling process's own frames
(`copy_from_user_spec`). -/
theorem copy_in_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur : Mm.St} {va : UInt64}
    {buf : Rust.Slice} {r : Rust.Result Unit Mm.Errno × Mm.St} (E : Pre c σ s q p st) (k : UK σ q st cur)
    (hb : KernelBuf σ buf) (h : Mm.copy_in c p va buf cur = .ok r) : UK σ q st r.2 := by
  unfold Mm.copy_in at h
  rcases okOr_cases (cur.Process_mm p) (Mm.Errno.EFAULT c) with ⟨m, hm, e⟩ | ⟨hm, e⟩
  · rw [e] at h
    obtain ⟨P, hh⟩ := pre_mm E k.w m hm
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    cases h
    obtain ⟨est, _, _, hfp, _, _⟩ := copy_from_user_spec (pre_rel E k.w) hh hb ht
    have hu := uk_kernel_write (m' := t.2.mem) k hb hfp
    rw [← est] at hu
    exact hu
  · rw [e] at h
    cases h
    exact k

/-- `copy_out` (`syscall.rs:209-211`): it writes only frames of the calling
process (`copy_to_user_spec`). -/
theorem copy_out_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur : Mm.St} {va : UInt64}
    {data : Rust.Slice} {r : Rust.Result Unit Mm.Errno × Mm.St} (E : Pre c σ s q p st) (k : UK σ q st cur)
    (h : Mm.copy_out c p va data cur = .ok r) : UK σ q st r.2 := by
  unfold Mm.copy_out at h
  rcases okOr_cases (cur.Process_mm p) (Mm.Errno.EFAULT c) with ⟨m, hm, e⟩ | ⟨hm, e⟩
  · rw [e] at h
    obtain ⟨P, hh⟩ := pre_mm E k.w m hm
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    cases h
    obtain ⟨est, _, _, hown, _⟩ := copy_to_user_spec (pre_rel E k.w) hh ht
    have hu : UK σ q st { cur with mem := t.2.mem } := uk_step k rfl rfl rfl rfl rfl rfl rfl rfl (fun x _ hne => hown x hne)
    rw [← est] at hu
    exact hu
  · rw [e] at h
    cases h
    exact k

/-- `check` (`syscall.rs:213-215`) changes nothing. -/
theorem check_uk {c : Mm.Ctx} {p va len : UInt64} {write : Bool} {cur : Mm.St} {r : Rust.Result Unit Mm.Errno × Mm.St}
    (h : Mm.check c p va len write cur = .ok r) : r.2 = cur := by
  unfold Mm.check at h
  rcases okOr_cases (cur.Process_mm p) (Mm.Errno.EFAULT c) with ⟨m, _, e⟩ | ⟨_, e⟩
  · rw [e] at h
    obtain ⟨t, _, h⟩ := Rust.bind_eq_ok h
    cases h
    rfl
  · rw [e] at h
    cases h
    rfl

/-- `read_cstr` (`syscall.rs:217-219`): `Mm::read_cstr` of the calling
process's memory map (`read_cstr_spec`). -/
theorem read_cstr_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur : Mm.St} {va max : UInt64}
    {r : Rust.Result (List UInt8) Mm.Errno × Mm.St} (E : Pre c σ s q p st) (k : UK σ q st cur)
    (h : Mm.read_cstr c p va max cur = .ok r) : UK σ q st r.2 := by
  unfold Mm.read_cstr at h
  rcases okOr_cases (cur.Process_mm p) (Mm.Errno.EFAULT c) with ⟨m, hm, e⟩ | ⟨hm, e⟩
  · rw [e] at h
    obtain ⟨P, hh⟩ := pre_mm E k.w m hm
    obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
    cases h
    obtain ⟨kp, _, _⟩ := read_cstr_spec (pre_rel E k.w) hh (pre_stack E k.w) ht
    obtain ⟨ha, hp, hs, hk, hb, hmm, ht, hst, hm'⟩ := kp
    exact uk_step k ha hp hs hk (by rw [hb]) hmm ht hst (fun x hx hne => absurd (hm' x hx) hne)
  · rw [e] at h
    cases h
    exact k


/-! ## Combinators, loops and drops

Each keeps a property `P` of the state if its closure (or the drop) does. -/

theorem mapResM_inv {α β ε : Type} {P : Mm.St → Prop} {f : α → Mm.St → Rust.Out (β × Mm.St)} {x : Rust.Result α ε}
    {s : Mm.St} {r : Rust.Result β ε × Mm.St} (hf : ∀ a s r, P s → f a s = .ok r → P r.2) (hs : P s)
    (h : Rust.mapResM f x s = .ok r) : P r.2 := by
  unfold Rust.mapResM at h
  cases x with
  | ok a =>
    obtain ⟨q, hq, h⟩ := Rust.bind_eq_ok h
    cases h
    exact hf a s q hs hq
  | err e =>
    cases h
    exact hs

theorem andThenM_inv {α β ε : Type} {P : Mm.St → Prop} {f : α → Mm.St → Rust.Out (Rust.Result β ε × Mm.St)}
    {x : Rust.Result α ε} {s : Mm.St} {r : Rust.Result β ε × Mm.St} (hf : ∀ a s r, P s → f a s = .ok r → P r.2) (hs : P s)
    (h : Rust.andThenM f x s = .ok r) : P r.2 := by
  unfold Rust.andThenM at h
  cases x with
  | ok a => exact hf a s r hs h
  | err e =>
    cases h
    exact hs

theorem isSomeAndM_inv {α : Type} {P : Mm.St → Prop} {f : α → Mm.St → Rust.Out (Bool × Mm.St)} {o : Option α}
    {s : Mm.St} {r : Bool × Mm.St} (hf : ∀ a s r, P s → f a s = .ok r → P r.2) (hs : P s)
    (h : Rust.isSomeAndM f o s = .ok r) : P r.2 := by
  unfold Rust.isSomeAndM at h
  cases o with
  | some a => exact hf a s r hs h
  | none =>
    cases h
    exact hs

theorem isOkAndM_inv {α ε : Type} {P : Mm.St → Prop} {f : α → Mm.St → Rust.Out (Bool × Mm.St)} {x : Rust.Result α ε}
    {s : Mm.St} {r : Bool × Mm.St} (hf : ∀ a s r, P s → f a s = .ok r → P r.2) (hs : P s)
    (h : Rust.isOkAndM f x s = .ok r) : P r.2 := by
  unfold Rust.isOkAndM at h
  cases x with
  | ok a => exact hf a s r hs h
  | err e =>
    cases h
    exact hs

theorem dropOptM_inv {α : Type} {P : Mm.St → Prop} {d : α → Mm.St → Rust.Out (Unit × Mm.St)} {o : Option α}
    {s : Mm.St} {r : Unit × Mm.St} (hd : ∀ a s r, P s → d a s = .ok r → P r.2) (hs : P s)
    (h : Rust.dropOptM d o s = .ok r) : P r.2 := by
  unfold Rust.dropOptM at h
  cases o with
  | some a => exact hd a s r hs h
  | none =>
    cases h
    exact hs

theorem dropResM_inv {α ε : Type} {P : Mm.St → Prop} {d : α → Mm.St → Rust.Out (Unit × Mm.St)} {x : Rust.Result α ε}
    {s : Mm.St} {r : Unit × Mm.St} (hd : ∀ a s r, P s → d a s = .ok r → P r.2) (hs : P s)
    (h : Rust.dropResM d x s = .ok r) : P r.2 := by
  unfold Rust.dropResM at h
  cases x with
  | ok a => exact hd a s r hs h
  | err e =>
    cases h
    exact hs

theorem dropListM_inv {α : Type} {P : Mm.St → Prop} {d : α → Mm.St → Rust.Out (Unit × Mm.St)}
    (hd : ∀ a s r, P s → d a s = .ok r → P r.2) : ∀ (l : List α) (s : Mm.St) (r : Unit × Mm.St), P s →
      Rust.dropListM d l s = .ok r → P r.2
  | [], s, r, hs, h => by
    cases h
    exact hs
  | a :: l, s, r, hs, h => by
    obtain ⟨q, hq, h⟩ := Rust.bind_eq_ok h
    exact dropListM_inv hd l q.2 r (hd a s q hs hq) h

/-- The opaque functions keep `UK`. -/
theorem kOnly_uk {α : Type} {σ : Sys} {q : Nat} {st : Mm.St} {f : Mm.St → Rust.Out (α × Mm.St)} (hf : KOnly σ f) :
    ∀ cur r, UK σ q st cur → f cur = .ok r → UK σ q st r.2 :=
  fun _ _ k h => uk_kOnly k hf h

theorem forN_inv {α ρ : Type} {I : α → Prop} {J : ρ → Prop} {body : UInt64 → α → Rust.Out (Rust.Ctl α ρ)}
    (hb : ∀ i s r, I s → body i s = .ok r → CtlOk I J r) :
    ∀ (n : Nat) (i : UInt64) (s : α) (r : Rust.Ctl α ρ), I s → Rust.forN n i s body = .ok r → CtlOk I J r
  | 0, _, s, r, hs, h => by
    cases h
    exact hs
  | n + 1, i, s, r, hs, h => by
    obtain ⟨c1, h1, h2⟩ := Rust.bind_eq_ok h
    have hc := hb i s c1 hs h1
    cases c1 with
    | next s' => exact forN_inv hb n (i + 1) s' r hc h2
    | brk s' =>
      cases h2
      exact hc
    | ret x =>
      cases h2
      exact hc

theorem forRangeIncl_inv {α ρ : Type} {I : α → Prop} {J : ρ → Prop} {body : UInt64 → α → Rust.Out (Rust.Ctl α ρ)}
    {lo hi : UInt64} {s : α} {r : Rust.Ctl α ρ} (hb : ∀ i s r, I s → body i s = .ok r → CtlOk I J r) (hs : I s)
    (h : Rust.forRangeIncl lo hi s body = .ok r) : CtlOk I J r :=
  forN_inv hb _ lo s r hs h

theorem forRange_inv {α ρ : Type} {I : α → Prop} {J : ρ → Prop} {body : UInt64 → α → Rust.Out (Rust.Ctl α ρ)}
    {lo hi : UInt64} {s : α} {r : Rust.Ctl α ρ} (hb : ∀ i s r, I s → body i s = .ok r → CtlOk I J r) (hs : I s)
    (h : Rust.forRange lo hi s body = .ok r) : CtlOk I J r :=
  forN_inv hb _ lo s r hs h

theorem forList_inv {α ρ β : Type} {I : α → Prop} {J : ρ → Prop} {body : β → α → Rust.Out (Rust.Ctl α ρ)}
    (hb : ∀ a s r, I s → body a s = .ok r → CtlOk I J r) (l : List β) :
    ∀ (s : α) (r : Rust.Ctl α ρ), I s → Rust.forList l s body = .ok r → CtlOk I J r := by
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

/-- Every slice of a list is kernel memory. -/
def AllKB (σ : Sys) : List Rust.Slice → Prop
  | [] => True
  | b :: l => KernelBuf σ b ∧ AllKB σ l

/-- Byte lists borrowed as slices, one after the other (`placeAll`): each
in a kernel buffer. -/
theorem uk_placeAll {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St} (E : Pre c σ s q p st)
    (ls : List (List UInt8)) :
    ∀ (cur : Mm.St) (t : List Rust.Slice × Rust.Mem × Rust.Bufs), UK σ q st cur →
      Rust.placeAll cur.mem cur.bufs ls = .ok t →
      UK σ q st { cur with mem := t.2.1, bufs := t.2.2 } ∧ AllKB σ t.1 := by
  induction ls with
  | nil =>
    intro cur t k h
    cases h
    exact ⟨uk_same k rfl rfl rfl rfl rfl rfl rfl rfl rfl, True.intro⟩
  | cons l ls ih =>
    intro cur t k h
    obtain ⟨r1, h1, h⟩ := Rust.bind_eq_ok h
    obtain ⟨k1, kb1, _⟩ := uk_placeBytes E k h1
    obtain ⟨r2, h2, h⟩ := Rust.bind_eq_ok h
    cases h
    obtain ⟨k2, kb2⟩ := ih { cur with mem := r1.2.1, bufs := r1.2.2 } r2 k1 h2
    exact ⟨uk_same k2 rfl rfl rfl rfl rfl rfl rfl rfl rfl, kb1, kb2⟩


/-- An opaque `&mut self` method (`FdTable::insert`): its result is the
method's, the receiver's new value, and the state. -/
def KOnlyM {α β : Type} (σ : Sys) (f : Mm.St → Rust.Out (α × β × Mm.St)) : Prop :=
  ∀ st r, f st = .ok r → OK σ st r.2.2

theorem uk_kOnlyM {α β : Type} {σ : Sys} {q : Nat} {st cur : Mm.St} {f : Mm.St → Rust.Out (α × β × Mm.St)}
    {r : α × β × Mm.St} (k : UK σ q st cur) (hf : KOnlyM σ f) (h : f cur = .ok r) : UK σ q st r.2.2 := by
  have o := hf cur r h
  exact uk_step k o.asids o.pool o.asm o.stack o.bufs o.mm o.table o.strong (fun x hx hne => absurd (o.mem x hx) hne)

/-- `UK` after an opaque `&mut self` method on the fd table field, written
back (`p.files.lock().remove(fd)`). -/
theorem uk_files {α : Type} {σ : Sys} {q : Nat} {st cur : Mm.St} {f : Mm.St → Rust.Out (α × Mm.FdTable × Mm.St)}
    {r : α × Mm.FdTable × Mm.St} {p : UInt64} (k : UK σ q st cur) (hf : KOnlyM σ f) (h : f cur = .ok r) :
    UK σ q st { r.2.2 with Process_files := Rust.Field.set r.2.2.Process_files p r.2.1 } :=
  uk_same (uk_kOnlyM k hf h) rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-! ## The argument helpers of `syscall.rs` -/

/-- `path_arg_dir` (`syscall.rs:224-238`): a `read_cstr` of the calling
process's memory, then the VFS (opaque). -/
theorem path_arg_dir_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur : Mm.St}
    {normalize : List UInt8 → List UInt8 → Mm.St → Rust.Out (Rust.Result (List UInt8) Mm.Errno × Mm.St)}
    {lookup : List UInt8 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St)}
    {Inode_kind : UInt64 → Mm.St → Rust.Out (Mm.Kind × Mm.St)} {drop_Inode : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)}
    (E : Pre c σ s q p st) (k : UK σ q st cur) (hn : ∀ a b, KOnly σ (normalize a b)) (hl : ∀ a, KOnly σ (lookup a))
    (hk : ∀ a, KOnly σ (Inode_kind a)) (hd : ∀ a, KOnly σ (drop_Inode a)) {va : UInt64}
    {r : Rust.Result (List UInt8 × Bool) Mm.Errno × Mm.St}
    (h : Mm.path_arg_dir c normalize lookup Inode_kind drop_Inode p va cur = .ok r) : UK σ q st r.2 := by
  unfold Mm.path_arg_dir at h
  obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
  have k1 := read_cstr_uk E k ht
  refine res_cases h (fun e h => by cases h; exact k1) (fun x h => ?_)
  refine res_cases h (fun e h => by cases h; exact k1) (fun x2 h => ?_)
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have k2 := uk_kOnly k1 (hn _ _) h1
  refine res_cases h (fun e h => by cases h; exact k2) (fun x3 h => ?_)
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
    have k3 := uk_kOnly k2 (hl _) h2
    refine res_cases h (fun e h => by cases h; exact k3) (fun n h => ?_)
    obtain ⟨t3, h3, h⟩ := Rust.bind_eq_ok h
    have k4 := uk_kOnly k3 (hk _) h3
    rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨t5, h5, h⟩ := Rust.bind_eq_ok h
      cases h
      exact uk_kOnly (f := drop_Inode n) k4 (hd n) h5
    · obtain ⟨t5, h5, h⟩ := Rust.bind_eq_ok h
      cases h
      exact uk_kOnly (f := drop_Inode n) k4 (hd n) h5
  · cases h
    exact k2

theorem path_arg_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur : Mm.St}
    {normalize : List UInt8 → List UInt8 → Mm.St → Rust.Out (Rust.Result (List UInt8) Mm.Errno × Mm.St)}
    {lookup : List UInt8 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St)}
    {Inode_kind : UInt64 → Mm.St → Rust.Out (Mm.Kind × Mm.St)} {drop_Inode : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)}
    (E : Pre c σ s q p st) (k : UK σ q st cur) (hn : ∀ a b, KOnly σ (normalize a b)) (hl : ∀ a, KOnly σ (lookup a))
    (hk : ∀ a, KOnly σ (Inode_kind a)) (hd : ∀ a, KOnly σ (drop_Inode a)) {va : UInt64}
    {r : Rust.Result (List UInt8) Mm.Errno × Mm.St}
    (h : Mm.path_arg c normalize lookup Inode_kind drop_Inode p va cur = .ok r) : UK σ q st r.2 := by
  unfold Mm.path_arg at h
  obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
  cases h
  exact path_arg_dir_uk E k hn hl hk hd ht

theorem writable_path_arg_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st cur : Mm.St}
    {normalize : List UInt8 → List UInt8 → Mm.St → Rust.Out (Rust.Result (List UInt8) Mm.Errno × Mm.St)}
    {lookup : List UInt8 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.St)}
    {Inode_kind : UInt64 → Mm.St → Rust.Out (Mm.Kind × Mm.St)} {drop_Inode : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)}
    {is_read_only : List UInt8 → Mm.St → Rust.Out (Bool × Mm.St)}
    (E : Pre c σ s q p st) (k : UK σ q st cur) (hn : ∀ a b, KOnly σ (normalize a b)) (hl : ∀ a, KOnly σ (lookup a))
    (hk : ∀ a, KOnly σ (Inode_kind a)) (hd : ∀ a, KOnly σ (drop_Inode a)) (hro : ∀ a, KOnly σ (is_read_only a))
    {va : UInt64} {r : Rust.Result (List UInt8) Mm.Errno × Mm.St}
    (h : Mm.writable_path_arg c normalize lookup Inode_kind drop_Inode is_read_only p va cur = .ok r) : UK σ q st r.2 := by
  unfold Mm.writable_path_arg at h
  obtain ⟨t, ht, h⟩ := Rust.bind_eq_ok h
  have k1 := path_arg_uk E k hn hl hk hd ht
  refine res_cases h (fun e h => by cases h; exact k1) (fun x h => ?_)
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have k2 := uk_kOnly k1 (hro _) h1
  rcases ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
    exact k2
  · cases h
    exact k2

/-! ## An example: `sys_close` -/

/-- **`sys_close`** (`syscall.rs:305-309`): the fd table and the file's drop
(kernel objects) only. -/
theorem sys_close_uk {c : Mm.Ctx} {σ : Sys} {s : State} {q : Nat} {p : UInt64} {st : Mm.St}
    {FdTable_remove : Mm.FdTable → UInt64 → Mm.St → Rust.Out (Rust.Result UInt64 Mm.Errno × Mm.FdTable × Mm.St)}
    {drop_File : UInt64 → Mm.St → Rust.Out (Unit × Mm.St)} (E : Pre c σ s q p st)
    (hFdTable_remove : ∀ a b, KOnlyM σ (FdTable_remove a b)) (hdrop_File : ∀ a, KOnly σ (drop_File a)) {fd : UInt64}
    {r : Rust.Result UInt64 Mm.Errno × Mm.St} (h : Mm.sys_close c FdTable_remove drop_File p fd st = .ok r) : UK σ q st r.2 := by
  have _ := E
  unfold Mm.sys_close at h
  obtain ⟨t, _, h⟩ := Rust.bind_eq_ok h
  refine res_cases h (fun e h => by cases h; exact uk_refl σ q st) (fun x h => ?_)
  obtain ⟨t1, h1, h⟩ := Rust.bind_eq_ok h
  have k1 := uk_files (p := p) (uk_refl σ q st) (hFdTable_remove _ _) h1
  refine res_cases h (fun e h => by cases h; exact k1) (fun f h => ?_)
  obtain ⟨t2, h2, h⟩ := Rust.bind_eq_ok h
  cases h
  exact uk_kOnly (f := drop_File f) k1 (hdrop_File f) h2

end PtOs.MmRust
