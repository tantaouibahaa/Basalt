/-!
# Where the kernel's buffers lie: the heap and the boot stacks

The proofs of the memory system calls and the system call layer take as
hypotheses that the byte buffers the translated code uses are kernel
memory (`KernelBuf`: in no protected frame and no user frame), for the
heap buffers and byte lists borrowed as slices (`BufsOk`) and the stack
arrays (`StackOk`). This file derives those from where the buffers lie,
using the pinned ELF's link-time symbols (`qemu_virt.ld`; checked against
the ELF by `arm64/tests/extract.rs` and the boot proofs):

* `__kernel_start = 0x40080000`, `__kernel_end = 0x44171000`: `σBoot`
  gives the kernel every frame of the image (`BootMain.σBoot`);
* `BOOT_L1/L2/L3 = 0x40118000`, `0x40119000`, `0x4011a000`: the kernel's
  three tables, the only protected frames of `σBoot`;
* `__boot_stacks_top = 0x40171000` (`BootSpec.STACK`), the boot stacks
  the four 64 KiB stacks below it (`boot.rs:316-317`:
  `__boot_stacks_top - cpu * BOOT_STACK_SIZE`, `BOOT_STACK_SIZE =
  0x10000`), so `[0x40131000, 0x40171000)`;
* `__heap_start = 0x40171000`, `__heap_end = 0x44171000`
  (`InitRust.InHeap`).

What is proved:

* `kdata_kernelBuf`: in every state reached by `Steps` from `σBoot` (with
  `Good` at the start, as `BootMain.boot_good` gives after boot), a byte
  range inside the kernel's memory after its three tables,
  `[0x4011b000, __kernel_end)`, is a `KernelBuf`: no step takes a frame
  from the kernel (`ElfRust.reach_kernelBuf`), and the range misses the
  tables' frames. `heap_kernelBuf`, `bootStacks_kernelBuf`: the heap and
  the boot stacks are such ranges.
* `stackOk_of_layout`: if every stack array of the run (256 bytes) lies in
  the heap (thread stacks are heap blocks, `src/mem/stack.rs:106`) or in
  the boot stacks (`StackLayout`), then `StackOk`.
* `bufsOkW_of_layout`: if every nonempty heap buffer of the run lies in the
  heap (`BufsLayout`), then every buffer the translation can use (one that
  `heapBuf` and `placeBytes` do not reject: a nonzero address and no wrap
  around the address space, `BufsOkW`) is a `KernelBuf`. `BufsOk` itself
  asks this of every size, also of sizes no allocation can return, which
  no layout gives; `BufsOkW` is what `uk_heapBuf` and `uk_placeBytes`
  use. An empty buffer's address (a dangling pointer in Rust) is
  unconstrained; it covers no byte. `uk_heapBuf_w`, `uk_placeBytes_w`:
  the two uses of `BufsOk` in `SyscallRust.lean` (`uk_heapBuf`,
  `uk_placeBytes`) hold with `BufsOkW` instead.
-/

import PtOs.SyscallRust
import PtOs.InitMain

namespace PtOs.MmRust

open Arm64
open PtOs.MmuBits
open PtOs.Boot

/-! ## Regions -/

/-- The kernel's memory after its three tables: `.data` from `0x4011b000`
on, `.bss`, the boot stacks and the heap, up to `__kernel_end`. -/
def InKData (b : Rust.Slice) : Prop := 0x4011b000 ≤ b.ptr.toNat ∧ b.ptr.toNat + b.len.toNat ≤ 0x44171000

/-- The heap, `[__heap_start, __heap_end)`. -/
def InHeapRange (b : Rust.Slice) : Prop := 0x40171000 ≤ b.ptr.toNat ∧ b.ptr.toNat + b.len.toNat ≤ 0x44171000

/-- The boot stacks, `[__boot_stacks_top - 4 * BOOT_STACK_SIZE, __boot_stacks_top)`. -/
def InBootStacks (b : Rust.Slice) : Prop :=
  STACK - 4 * 0x10000 ≤ b.ptr.toNat ∧ b.ptr.toNat + b.len.toNat ≤ STACK

theorem heap_kdata {b : Rust.Slice} (h : InHeapRange b) : InKData b := ⟨Nat.le_trans (by decide) h.1, h.2⟩

theorem bootStacks_kdata {b : Rust.Slice} (h : InBootStacks b) : InKData b := by
  have e : STACK = 0x40171000 := rfl
  have h1 := h.1
  have h2 := h.2
  rw [e] at h1 h2
  exact ⟨by omega, by omega⟩

/-- Each byte of the range is the heap's (`InitRust.InHeap`). -/
theorem heapRange_inHeap {b : Rust.Slice} (h : InHeapRange b) {x : Nat} (h1 : b.ptr.toNat ≤ x)
    (h2 : x < b.ptr.toNat + b.len.toNat) : InitRust.InHeap x := by
  have := h.1
  have := h.2
  unfold InitRust.InHeap
  omega

/-! ## Kernel buffers in every reachable state -/

/-- **A range in the kernel's memory after its tables is a kernel buffer**
in every state reached from `σBoot`. -/
theorem kdata_kernelBuf {s0 s : State} {σ : Sys} (hg : Good σBoot s0) (h : Steps σBoot s0 σ s) {b : Rust.Slice}
    (hb : InKData b) : KernelBuf σ b := by
  refine reach_kernelBuf hg h (fun x h1 h2 => ?_)
  have hb1 := hb.1
  have hb2 := hb.2
  have l1 : σBoot.K.l1f = 0x40118 := rfl
  have l2 : σBoot.K.l2f = 0x40119 := rfl
  have l3 : σBoot.K.l3f = 0x4011a := rfl
  have c : 0x40080 ≤ x / 4096 ∧ x / 4096 < 0x44171 := by omega
  have hk : σBoot.owner (x / 4096) = .kernel := if_pos c
  rw [l1, l2, l3]
  exact ⟨hk, by omega, by omega, by omega⟩

/-- The heap is kernel memory in every state reached from `σBoot`. -/
theorem heap_kernelBuf {s0 s : State} {σ : Sys} (hg : Good σBoot s0) (h : Steps σBoot s0 σ s) {b : Rust.Slice}
    (hb : InHeapRange b) : KernelBuf σ b :=
  kdata_kernelBuf hg h (heap_kdata hb)

/-- The boot stacks are kernel memory in every state reached from `σBoot`. -/
theorem bootStacks_kernelBuf {s0 s : State} {σ : Sys} (hg : Good σBoot s0) (h : Steps σBoot s0 σ s)
    {b : Rust.Slice} (hb : InBootStacks b) : KernelBuf σ b :=
  kdata_kernelBuf hg h (bootStacks_kdata hb)

/-! ## The stack arrays and the heap buffers of a run -/

/-- Every stack array of the run (256 bytes at `k.addr i`) is on a thread
stack: a heap block, or a boot stack. -/
def StackLayout (k : Rust.Stack) : Prop :=
  ∀ i, InHeapRange ⟨k.addr i, 256⟩ ∨ InBootStacks ⟨k.addr i, 256⟩

/-- **`StackOk` from the layout.** -/
theorem stackOk_of_layout {s0 s : State} {σ : Sys} (hg : Good σBoot s0) (h : Steps σBoot s0 σ s) {k : Rust.Stack}
    (hl : StackLayout k) : StackOk σ k := by
  intro i
  rcases hl i with e | e
  · exact heap_kernelBuf hg h e
  · exact bootStacks_kernelBuf hg h e

/-- Every nonempty heap buffer of the run that the translation can use (a
nonzero address, no wrap around the address space) is in the heap. -/
def BufsLayout (b : Rust.Bufs) : Prop :=
  ∀ (i : Nat) (n : UInt64), n.toNat ≠ 0 → (b.addr i n).toNat ≠ 0 → (b.addr i n).toNat + n.toNat ≤ UInt64.size →
    InHeapRange ⟨b.addr i n, n⟩

/-- The buffers the translation can use are kernel memory: `BufsOk`
restricted to the buffers `heapBuf` and `placeBytes` accept. -/
def BufsOkW (σ : Sys) (b : Rust.Bufs) : Prop :=
  ∀ (i : Nat) (n : UInt64), (b.addr i n).toNat ≠ 0 → (b.addr i n).toNat + n.toNat ≤ UInt64.size → KernelBuf σ ⟨b.addr i n, n⟩

/-- `BufsOk` is the stronger. -/
theorem bufsOkW_of_bufsOk {σ : Sys} {b : Rust.Bufs} (h : BufsOk σ b) : BufsOkW σ b := fun i n _ _ => h i n

/-- An empty range is a kernel buffer. -/
theorem kernelBuf_empty (σ : Sys) {b : Rust.Slice} (h : b.len.toNat = 0) : KernelBuf σ b := by
  intro x h1 h2
  rw [h] at h2
  exact absurd h2 (by omega)

/-- **`BufsOkW` from the layout.** -/
theorem bufsOkW_of_layout {s0 s : State} {σ : Sys} (hg : Good σBoot s0) (h : Steps σBoot s0 σ s) {b : Rust.Bufs}
    (hl : BufsLayout b) : BufsOkW σ b := by
  intro i n h0 hw
  by_cases e : n.toNat = 0
  · exact kernelBuf_empty σ e
  · exact heap_kernelBuf hg h (hl i n e h0 hw)

/-! ## `BufsOkW` is enough for the buffers

The two places the system call proofs use `BufsOk` (`uk_heapBuf`,
`uk_placeBytes`) hold with `BufsOkW` of the current buffers instead: the
buffer they place is one `heapBuf`/`placeBytes` accepted. -/

/-- `vec![0u8; n]` on the heap, with `BufsOkW`. -/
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
    refine ⟨uk_step k rfl rfl rfl rfl rfl rfl (fun x hx hne => ?_), kb, hw⟩
    by_cases e : (cur.bufs.addr cur.bufs.n len).toNat ≤ x ∧ x < (cur.bufs.addr cur.bufs.n len).toNat + len.toNat
    · exact absurd hx (kernelBuf_not_guarded kb e.1 e.2)
    · exact absurd (if_neg e) hne

/-- A byte list borrowed as a slice, with `BufsOkW`. -/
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
    refine ⟨uk_step k rfl rfl rfl rfl rfl rfl (fun x hx hne => ?_), kb, hw⟩
    by_cases e : (cur.bufs.addr cur.bufs.n (UInt64.ofNat l.length)).toNat ≤ x ∧
        x < (cur.bufs.addr cur.bufs.n (UInt64.ofNat l.length)).toNat + l.length
    · exact absurd hx (kernelBuf_not_guarded kb e.1 (by rw [hlen]; exact e.2))
    · exact absurd (if_neg e) hne

end PtOs.MmRust
