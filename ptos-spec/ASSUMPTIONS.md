# pt-os address-space isolation: assumptions and gaps

The theorems in `PtOs/*.lean` are about the ARM64 model
(`arm64/model/Arm64`) and an abstract model of pt-os's memory management.
This file lists everything that connects them to pt-os's Rust source
(`src/arch/mmu.rs`, `src/mem/frame.rs`, `os/src/mm.rs`,
`src/platform/{rpi,virt}.rs`, `src/arch/boot.rs`) and to real hardware
that is assumed, not proved.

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
* `PtOs.kstep_good`/`steps_good` (`PtOs/System.lean`): `Good` is kept by every step of
  `KStep`, and `init_good` gives a good initial state, so
  `reachable_isolation` holds in every reachable state.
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
   That `alloc_frame` never returns a frame that is in use (in particular
   that `free_frame` is never called twice on a frame: it has no double-free
   check, `frame.rs:80-88`) is an assumption.
3. **The ASID allocator** (`mmu.rs:203-238`) is not modelled; `create`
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
   (`writeSlot`); zeroing a new frame (`frame.rs:75`) and copying
   `BOOT_L1` (`mmu.rs:317-326`) are one `writeTable`. Only the page-table
   writes of the operations, and arbitrary writes to frames that are not
   page tables (`KStep.other`), are allowed: the kernel is assumed never to
   write a page-table frame except through these operations (Rust memory
   safety of the rest of the kernel, plus `free_frame` writing its
   free-list link only into frames already freed).
8. **Kernel tables.** `BOOT_L1`/`BOOT_L2` are fixed after boot
   (`KernelOk`, `KernelMem`), and `BOOT_L1[0]` is the table descriptor of
   `BOOT_L2` written by `boot.rs:61-67` (modelled as `l3TableDesc l2f`,
   the same bits as `l2 | 3`). Their frames are owned by the kernel.
9. **Control registers.** `TCR_EL1`, `SCTLR_EL1` stay as `cpu_setup`
   (`boot.rs:170-203`) sets them (`CtrlOk`); only `TTBR0_EL1` changes, by
   `set_ttbr0` with the kernel's tables or a live address space's
   (`TtbrOk`). The ASID is the 8-bit `TTBR0_EL1[55:48]` (`TCR.AS = 0`).
10. **EL0 steps.** An EL0 instruction is a `KStep.other` step if it does
    not change `TTBR0_EL1`, `TCR_EL1`, `SCTLR_EL1` or the TLB and writes
    no page-table frame. The isolation theorem shows that every store it
    can make reaches one of its own pages (not a table); that EL0 cannot
    write those registers or issue TLBI (UNDEFINED at EL0 in the model) is
    part of the model's semantics. `memWrite_confined` proves the store
    half; the case analysis over all of `exec` is not yet done (see "Not
    yet proved").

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
   registers or the TLB (true in the model's `takeException`,
   `takeInterrupt`).

## Findings about pt-os

* No isolation bug was found: map, unmap (with `TLBI VAE1IS` before the
  frame is freed), `Drop` and `asid_free` (with `TLBI ASIDE1IS` before the
  ASID is reused) follow the discipline the proof needs. The negative
  example shows the `TLBI` in `unmap` is necessary.
* The kernel's RAM blocks (`normal_block`, `mmu.rs:76-78`) have no PXN and
  `SCTLR_EL1.WXN = 0`, so all RAM, including user frames through the
  identity alias, is writable and executable at EL1. This is not an EL0
  isolation break, but a hardening gap (a "ret2dir"-style attack surface):
  `el1_no_user_exec` holds for user-window VAs only, not for the physical
  frames.
* `free_frame` cannot detect a double free (`frame.rs:80-88`); the proof
  assumes it never happens.

## Not yet proved

* `PtOs.memWrite_confined` (`PtOs/Step.lean`) proves the memory half of
  the single-step corollary for the model's store primitive: at EL0 with
  `p` loaded and any allowed translator, a `memWrite` of a size dividing
  4 KiB changes only bytes in frames `p` owns (aligned stores stay in the
  page of the translated address, unaligned ones are split and translated
  byte by byte) and no register. What remains is the case analysis of
  `exec` over every instruction (each store goes through `memWrite` or,
  for `STXR`, an aligned `writeLE`; no EL0 instruction writes
  `TTBR0_EL1`/`TCR_EL1`/`SCTLR_EL1` or the TLB), and the fact that the
  decoder only produces access sizes of 1, 2, 4 and 8 bytes. With it,
  every EL0 step would be an instance of `KStep.other`.
