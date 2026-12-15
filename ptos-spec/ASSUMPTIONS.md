# pt-os address-space isolation: assumptions and gaps

The theorems in `PtOs/*.lean` are about the ARM64 model
(`arm64/model/Arm64`) and an abstract model of pt-os's memory management.
This file lists everything that connects them to pt-os's Rust source
(`src/arch/mmu.rs`, `src/mem/frame.rs`, `os/src/mm.rs`,
`src/platform/{rpi,virt}.rs`, `src/arch/boot.rs`, the linker scripts
`qemu_virt.ld`/`rpi0w2.ld`) and to real hardware that is assumed, not
proved. Line numbers refer to pt-os commit d8c8d3b (on `main` since pt-os
PR #2), which the model follows.

## What is proved

* `PtOs.el0_isolation` (`PtOs/Isolation.lean`): in a state satisfying `Good σ s`, with
  address space `p` loaded in `TTBR0_EL1` and the CPU at EL0, every access
  (load, store, fetch) that any `AllowedTranslator` translates (any mix of
  fresh walks and matching TLB entries, however stale) reaches a frame
  whose owner is `user p`. Corollaries: never a kernel frame
  (`el0_not_kernel`), never a page table (`el0_not_table`), never a page of
  another address space (`el0_not_other`); with the kernel's tables loaded
  EL0 reaches nothing (`el0_kernel_tables`); at EL1 every fetch from the
  user window faults (`el1_no_user_exec`).
* `PtOs.el1_fetch_text` (`PtOs/Isolation.lean`): in a state satisfying
  `Good σ s` at EL1, with the kernel's tables or any live address space
  loaded, every instruction fetch that any `AllowedTranslator` translates
  (fresh walk or matching TLB entry, at any VA: the identity map, the
  user window or anything else) reaches one of the kernel's code frames
  `__kernel_start / 4096 .. __text_end / 4096`. Hence
  `el1_no_user_frame_exec`: EL1 never executes a frame owned by a user
  process (`σ.owner (pa / 4096) ≠ .user p`), in every reachable state
  (`reachable_el1_no_user_frame_exec`) and every state a run with user
  code reaches (`run_el1_no_user_frame_exec`, `PtOs/El0Step.lean`). It
  rests on PXN alone; `SCTLR_EL1.WXN = 1` (`Concrete.sctlr_wxn`) is
  defence in depth the proof does not use.
* `PtOs.kstep_good`/`steps_good` (`PtOs/System.lean`): `Good` is kept by every step of
  `KStep`, and `init_good` gives a good initial state, so
  `reachable_isolation` holds in every reachable state.
* `PtOs.el0_step_confined` (`PtOs/El0Step.lean`): with `p` loaded at
  EL0, one step of the ARM64 model (`stepWith`, any `AllowedTranslator`,
  either exclusive-monitor outcome) either completes at EL0 having changed
  memory only in frames `p` owns, no system register EL0 cannot write
  (`TTBR0_EL1`, `TCR_EL1`, `SCTLR_EL1`, `VBAR_EL1`, `ELR/SPSR/ESR/FAR_EL1`,
  …: only `TPIDR_EL0`, `FPCR`, `FPSR`, the EL0 timer registers and
  `PMCR_EL0` may change), not `SP_EL1` and not the TLB; or it enters EL1
  by the model's exception entry (`takeException`: PC, PSTATE,
  `ELR/SPSR/ESR/FAR_EL1`) from the state before the instruction. Both are
  `KStep.other` steps. `el0_step_kstep` covers EL0 with the kernel's
  tables loaded too, `irq_kstep` interrupt entry. `Run` interleaves
  `KStep`s, EL0 instructions and interrupts; `run_isolation` and
  `run_step_confined` hold in every state a run reaches. The instruction
  case analysis is `Arm64.Proofs.stepWith_el0`
  (`arm64/model/Arm64/StepLemmas.lean`), with `decode_sizes` (the decoder
  only produces accesses of 1, 2, 4 and 8 bytes; pairs are two such
  accesses).
* `create_inv`, `allocL3_inv`, `mapLeaf_inv`, `unmap_inv`, `destroy_inv`,
  `freeAsid_inv` (`PtOs/AddressSpace.lean`): the ownership invariants (`Inv`) are kept by
  each operation.
* `PtOs.Concrete`: pt-os's boot tables for both boards, `TCR`,
  `SCTLR_MMU_ON` and the descriptor expressions satisfy the hypotheses
  (by evaluation).
* `PtOs.Examples`: concrete walks, and the negative example: without the
  `TLBI VAE1` in `unmap`, an allowed translator lets the old owner write a
  frame now mapped by another process.

## Rust code vs. the model

1. **Operations are atomic steps.** Each of `AddressSpace::new`, the
   allocating branch of `pte`, the store in `map`, `unmap`, `Drop` and
   `asid_free` is one `KStep`. In Rust each is a sequence of stores and
   instructions. This is sound for the TLB argument because a TLB fill in
   the middle of an operation walks either the old or the new tables, both
   of which the proof handles: `new`/`allocL3` write frames no walk reaches
   until the final store; `unmap` clears the PTE before its `TLBI`, and a
   fill between the two caches nothing for that page (the walk faults), a
   fill before is removed by the `TLBI`. The interleaving is argued here,
   not proved.
2. **The frame allocator** (`src/mem/frame.rs`) is not modelled. The
   operations take the frame as an argument and require it to be free in
   the ghost ownership map and below 2^36 (a 48-bit physical address).
   That `alloc_frame` never returns a frame that is in use is an
   assumption, but its double-free half is now enforced by a runtime
   check: a bitmap records which frames are allocated (`frame.rs:34-70`,
   set in `alloc_frame`, `frame.rs:133`), and `free_frame` panics on a
   frame that is already free or that the allocator never handed out
   (`try_free_frame`, `frame.rs:145-160`; `free_frame`, `frame.rs:164-170`),
   so no frame can enter the free list twice and be handed to two owners.
   `alloc_frame` also refuses a free-list head that is out of range or
   marked allocated (`frame.rs:122`). What remains assumed is that a frame
   is freed only by its owner and after its last use (no use after free),
   which the check cannot see.
   The pool starts at `max(__kernel_end, next 2 MiB boundary after
   __text_end)` (`frame.rs:103`), so it never contains a code frame: the
   initial state's code frames are owned by the kernel (`init_good`'s
   `htext`), and `Inv.text_own` keeps them so, since the operations only
   take free frames.
3. **The ASID allocator** (`mmu.rs:276-311`) is not modelled; `create`
   requires an ASID in 1..255 whose bit is clear, which is what
   `asid_alloc` returns. `asid_free` is `Sys.freeAsid` with its `TLBI
   ASIDE1`; it requires that no live address space has the ASID.
4. **`Drop` order.** `Drop` frees the frames, then calls `asid_free`. The
   model separates `destroy` (frames freed, ASID still allocated) from
   `freeAsid`. The extra `tlb_flush_asid` at the start of `Drop` is a
   `tlbiAny` step (not needed for the proof). `destroy` requires the kernel's
   tables to be loaded (`exit_process` calls `set_address_space(0)` before
   dropping, `os/src/process.rs:474-478`); the proof needs only that no
   core has the address space loaded.
5. **`sbrk` and `map_region`** (`os/src/mm.rs:138-155`, `249-284`) are
   sequences of `map`/`unmap` (with rollback); they are covered as such
   sequences of `KStep`s, not modelled as functions. `map` is `allocL3`
   (when the L2 entry is invalid) followed by `mapLeaf`.
6. **Descriptor values.** The model writes descriptors as
   `mkDesc lo addr hi` (bit lists plus the address field). The Rust code
   writes `pa | FLAGS`. `PtOs.Concrete.rust_desc_*` checks they are equal
   for sample frames; that `|` of disjoint bit ranges is `+` for every
   frame is the (standard) bitwise fact assumed in general. The same holds
   for the TLBI operand `asid << 48 | (va >> 12) & (2^44 - 1)`, modelled
   as `tlbiVal asid n = n + 2^48 * asid` with `n = pageNum j k`.
7. **Stores.** `write_volatile` of a `u64` is an aligned 8-byte store
   (`writeSlot`); zeroing a new frame (`frame.rs:138`) and copying
   `BOOT_L1` (`mmu.rs:390-399`) are one `writeTable`. Only the page-table
   writes of the operations, and arbitrary writes to frames that are not
   page tables (`KStep.other`), are allowed: the kernel is assumed never to
   write a page-table frame except through these operations (Rust memory
   safety of the rest of the kernel, plus `free_frame` writing its
   free-list link only into frames already freed, which its bitmap check
   now enforces). `BOOT_L3` is one of the kernel's table frames
   (`Protected`).
8. **Kernel tables.** `BOOT_L1`/`BOOT_L2`/`BOOT_L3` are fixed after boot
   (`KernelOk`, `KernelMem`; `unmap_boot_blocks` only invalidates L2
   blocks on the Pi before any address space exists, `mmu.rs:151-162`).
   The boot code (`boot.rs:63-103`, run once by the boot core with the
   MMU off) writes `BOOT_L1[__kernel_start >> 30]` and
   `BOOT_L2[(__kernel_start >> 21) % 512]` as table descriptors (modelled
   as `l3TableDesc`, the same bits as `t | 3`, `rust_desc_boot_table`) and
   fills `BOOT_L3`; `PtOs.Concrete.rpi_kernelOk`/`virt_kernelOk` check the
   result for the link addresses of `rpi0w2.ld`/`qemu_virt.ld` and every
   `__text_end`, and `rust_desc_kl3` checks the assembly's `pa |
   KERNEL_TEXT_PAGE`/`pa | KERNEL_DATA_PAGE` against the model on samples.
   That the code lies in the 2 MiB block holding `__kernel_start` is the
   linker scripts' `ASSERT` (`qemu_virt.ld:29`, `rpi0w2.ld:29`); if it
   did not, code outside that block would be PXN (a crash, not a gap).
   The assembly loop itself is transcribed, not verified. The tables'
   frames and the code frames are owned by the kernel.
9. **Control registers.** `TCR_EL1`, `SCTLR_EL1` stay as `cpu_setup`
   (`boot.rs:205-238`) sets them (`CtrlOk`); only `TTBR0_EL1` changes, by
   `set_ttbr0` with the kernel's tables or a live address space's
   (`TtbrOk`). The ASID is the 8-bit `TTBR0_EL1[55:48]` (`TCR.AS = 0`).
10. **EL0 steps.** An EL0 instruction is one `stepWith` of the model,
    proved to be a `KStep.other` (`el0_step_kstep`). That EL0 cannot write
    the EL1 registers or issue TLBI is the model's semantics (`el0Access`,
    `ERET`/`TLBI`/`MSR SPSel` UNDEFINED at EL0), checked against the
    hardware only as far as the test vectors go. Instructions outside the
    model's subset (SIMD and FP, atomics, `LDTR/STTR`, exclusive pairs,
    `DC ZVA`, …) decode to UNDEFINED, so the theorem says nothing about
    what they do on hardware; in particular a store by an unmodelled
    instruction (`STP` of Q registers, `DC ZVA`, `CAS`) is assumed to go
    through the MMU like a modelled store. A faulting instruction leaves
    memory unchanged in the model (the Arm ARM makes the partially written
    memory UNKNOWN).
11. **Kernel instructions.** Code running at EL1 is not stepped through
    the model: its effect is one of the `KStep`s (items 1 and 7).

## Hardware assumptions

1. **The ARM64 model is faithful** for the parts used: the stage-1 walk
   (4 KiB granule, T0SZ = 25, start level 1, TTBR0 only, EPD1 set), AP,
   UXN/PXN, PXNTable, nG and ASID matching, and the TLB specification
   (`LookupChoice`: a lookup may use any matching cached entry; entries
   are removed only by TLBI). The model has no walk caches (intermediate
   table entries cached by the hardware); pt-os's `TLBI`s also invalidate
   them on real hardware (`VAE1IS`/`ASIDE1IS` invalidate walk-cache
   entries for the address/ASID), but this is not modelled.
2. **Single core for the TLB argument.** pt-os uses inner-shareable
   `TLBI ...IS` with `DSB ISH`/`ISB`, which remove the entries on every
   core before the next instruction. The model has one TLB; treating the
   broadcast invalidation as completing on all cores is assumed.
3. **No caches.** Memory is a flat function: data/instruction caches,
   coherency and the need for `DSB`/`ISB` between a table store and a walk
   are not modelled (pt-os issues them; their sufficiency is assumed).
4. **Sequential consistency or locks held.** The abstract operations are
   atomic; concurrent page-table updates on other cores are assumed
   serialized (pt-os keeps each process's `Mm` in a `Mutex`,
   `os/src/process.rs:110`; the frame and ASID allocators take spin locks).
5. **No DMA**, and physical memory is accessed only through the MMU (and
   the kernel's identity map at EL1).
6. **Physical address size.** Frames are below 2^36 (48-bit PA);
   pt-os's `IPS = 0` (32-bit) is stricter. Output-address-size faults are
   not modelled.
7. **Interrupt and exception entry** do not change the translation
   registers or the TLB (proved of the model's `takeException` and
   `takeInterrupt`: `exception_kstep`, `irq_kstep`; assumed of the
   hardware as part of assumption 1).

## Findings about pt-os

* No isolation bug was found: map, unmap (with `TLBI VAE1IS` before the
  frame is freed), `Drop` and `asid_free` (with `TLBI ASIDE1IS` before the
  ASID is reused) follow the discipline the proof needs. The negative
  example shows the `TLBI` in `unmap` is necessary.
* Fixed in pt-os PR #2 (commit d8c8d3b, merged into `main`): before it
  (commit 868e531) the kernel's RAM blocks (`normal_block`) had no PXN and
  `SCTLR_EL1.WXN = 0`, so all RAM, including user frames through the
  identity alias, was writable and executable at EL1 (a "ret2dir"-style
  surface; `el1_no_user_exec` covered user-window VAs only). Now every
  kernel mapping but the code pages is PXN, and `el1_fetch_text` /
  `el1_no_user_frame_exec` prove the stronger statement.
* Fixed on the same branch: `free_frame` could not detect a double free;
  it now panics on one (item 2), so the "no double free" half of the
  allocator assumption is checked at run time instead of assumed.

## Not yet proved

* The kernel's own instructions (EL1) as model steps: they are abstracted
  by the `KStep` operations (items 1, 7 and 11).
* Multi-core runs (each core's EL0 steps against a shared TLB invalidated
  by broadcast `TLBI`s; hardware assumption 2).

## Context switch (`PtOs/Switch*.lean`)

`__pt_switch` is proved on its 43 instruction words as extracted from the
kernel ELF (`PtOs/Generated/PtSwitch.lean`, `arm64-oracle extract`,
re-checked by `arm64/tests/extract.rs`). The proof assumes:

* **SIMD&FP pairs.** The core model decodes `stp/ldp d8..d15` as
  UNDEFINED (`Arm64.FpExt.fpPair_words_undefined`, and
  `PtOs.Check.core_undefined`: the plain model faults at step 8). The proof
  runs on `Arm64.FpExt.xstep`, a conservative extension (the core state plus
  `V0`–`V31`) that executes exactly the 64-bit signed-offset `STP/LDP Dt`
  form. `Arm64.xstep_conservative` proves it is `step` (vector registers
  unchanged) on every word the core model does not decode as UNDEFINED and
  on every fetch fault (`decodeFpPair_undefined`: each word it executes is
  UNDEFINED in the core model). The added form is not validated against
  QEMU.
* **`SwitchPre`** (`PtOs/SwitchSpec.lean`): entered at the first word with
  the words in memory, EL1 on `SP_EL1` (`SPSel = 1`; `msr SP_EL0` is
  UNDEFINED otherwise), `PSTATE.IL = 0`, SP 16-aligned with room for the
  192-byte frame, `prev_sp` 8-aligned and outside the new frame, `next_sp`
  16-aligned, the incoming frame and the code not overlapping the written
  bytes, and every fetch/store/load the code makes translating to itself
  (`IdAt`; discharged by `idAt_mmu_off` when the MMU is off, assumed for
  the kernel's identity map otherwise).
* **No interrupts** during the 43 steps (the model's `step` takes none;
  pt-os's contract is that IRQs are masked by the caller).
