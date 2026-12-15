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
* `PtOs.Frame.alloc_frame_some`, `alloc_fresh`, `createPre_of_allocs`, …
  (`PtOs/FrameAlloc.lean`, `PtOs/FrameRuns.lean`): the frame allocator,
  translated from `src/mem/frame.rs`, hands out only free frames, never
  the same frame twice while it is live, and refuses double and bad
  frees; its results meet the operations' frame preconditions (item 2
  below, which also lists what remains assumed).
* `PtOs.Mmu.map_refines`, `unmap_refines` (`PtOs/MmuRefine.lean`): pt-os's
  `AddressSpace::map` and `AddressSpace::unmap`, translated from
  `src/arch/mmu.rs` by `basalt-rust` (`PtOs/Generated/Mmu.lean`), refine
  the model. For a call that returns, from a state related to `σ` by
  `Rel` (the model's `Good σ s` with the machine's memory being the Rust
  byte memory, the allocator's invariant, and every frame free in the
  allocator free in `σ`) and a handle of a live address space, the call
  is a run of `KStep`s ending in a state related to the new `σ'`:
  `allocL3` (when `pte` creates the L3 table) then `mapLeaf` for `map`,
  `unmap` (descriptor cleared, `TLBI VAE1` of the page and ASID issued
  through `asm!`, frame back in the allocator) for `unmap`. The model's
  preconditions (`AllocL3Pre`, `MapLeafPre`, `UnmapPre`) are derived
  from the concrete state; the descriptor `map` stores is `pageDesc` and
  the TLBI operand `unmap` computes is `tlbiVal`, for every frame and
  address. Failures map nothing: `AlreadyMapped` only if the model has the
  page, `WriteExec` only for W+X, `BadAddress` only outside the window or
  unaligned, and `unmap` returns `false` only for an unmapped page. Since
  `Good` holds before and after (`steps_good`), the tables in memory,
  read through the ARM64 walk, agree with the model's mappings before and
  after each call. What this rests on is item 2 below.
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
   not proved. For `map` and `unmap` the decomposition itself is proved on
   the translation (`map_refines`: `allocL3`, the zeroing of the leaf
   frame as `KStep.other`, `mapLeaf`; `unmap_refines`: `unmap`, then the
   free as `KStep.other`); that nothing runs in between (interrupts,
   other cores) is the lock assumption.
2. **The frame allocator** (`src/mem/frame.rs`) is translated from its
   Rust source and proved to give the operations what they require.
   `basalt-rust` translates `frame.rs` (SHA-256-pinned, with the board
   constants of `virt.rs` and `rpi.rs`) into `PtOs/Generated/Frame.lean`.
   The following is proved about that translation (`PtOs/FrameAlloc.lean`,
   `PtOs/FrameRuns.lean`), for both boards and both overflow modes (debug
   builds that panic, release builds that wrap):
   * `alloc_frame_some`: a frame `alloc_frame` returns was free in the
     allocator's bitmap and is now marked allocated; nothing else changes.
     `alloc_frame_bad_head`: a corrupt free-list head (not a frame handed
     out and free) makes it panic instead.
   * `try_free_frame_live`/`_double`/`_bad`/`_cases`, `free_frame_ok`/
     `_not_live`:
     - freeing an allocated frame makes it free;
     - a frame already free gives `DoubleFree` and changes nothing;
     - anything else (unaligned, out of range, never handed out) gives
       `BadFrame` and changes nothing;
     - `free_frame` panics in both error cases.
   * `alloc_frame_mem`, `try_free_frame_mem`: `alloc_frame` writes only
     the frame it returns (zeroing it); `try_free_frame` writes only the
     first word of the frame it frees (the link), and only when it
     succeeds.
   * `alloc_frame_not_ub`, `try_free_frame_not_ub`: no call has undefined
     behaviour in the translation's sense: every raw access is to a
     non-null, aligned address that does not wrap, and the free-list link
     is read only after the head has been checked.
   * `init_inv`, `runs_inv`, `alloc_fresh`: over any sequence of calls
     after `init`, with arbitrary memory writes by the rest of the kernel
     in between, `alloc_frame` never returns a frame that an earlier call
     returned and no call has freed since. This holds even when stray
     writes corrupt the free list: the bitmap decides.
   * `Coupled`, `alloc_coupled`, `free_coupled`, `coupled_model`: suppose
     every frame free in the allocator is free in the ghost ownership map
     (`Coupled`). Then a frame from `alloc_frame` is free there and below
     2^36. `createPre_of_allocs` (two allocations, as in
     `AddressSpace::new`, `mmu.rs:383-388`), `allocL3Pre_of_alloc`
     (`mmu.rs:444`) and `mapLeafPre_of_alloc` (`mmu.rs:467`) discharge the
     frame preconditions of `create`, `allocL3` and `mapLeaf`:
     `l1_free`, `l2_free`, `l12`, `l1_lt`, `l2_lt`, `free`, `lt`.
   * `PtOs.Frame.Examples` evaluates the translation on concrete calls as
     a sanity check of the translation.

   What remains assumed:
   * **The translation.** `rust/README.md` lists its trusted base:
     - the translator and `rust/Rust/Core.lean`'s semantics of the Rust
       primitives;
     - raw pointers are valid when non-null and aligned (the identity
       map);
     - each call is atomic under `IrqSpinLock` (single core, or the
       lock's serialization, as hardware assumption 4), and each
       `AddressSpace` call under its process's `Mm` lock;
     - for `mmu.rs`, the meaning of its `asm!` instructions
       (`rust/Rust/Arm.lean`): the assembler's encoding of each template,
       `TLBI ...IS` as the model's local `tlbi` (hardware assumption 2),
       `DSB`/`ISB` as no-ops (hardware assumption 3);
     - `init` runs once at boot, and what boot passes it (the kernel image
       ends at a non-zero address below 2^48).
   * **The glue in `mmu.rs`: proved for `map` and `unmap`, read off the
     code for `new` and `Drop`.** `basalt-rust` translates all of
     `mmu.rs` except `is_mapped`, `el1_executable` and `sync_icache`
     (unit `ptos-mmu`, `PtOs/Generated/Mmu.lean`, SHA-256-pinned, calls to
     `frame.rs` going to its translation). On that translation:
     - `map_refines` proves that the frames `map` (`mmu.rs:444, 467`)
       gives `allocL3` and `mapLeaf` are the ones `alloc_frame` just
       returned, and derives `AllocL3Pre` and `MapLeafPre`
       (`allocL3Pre_of_alloc`, `mapLeafPre_of_alloc`), that the new L3
       table is zero (`alloc_frame_zero`) and that the allocator's
       coupling with the model is kept;
     - `unmap_refines` proves that `unmap` (`mmu.rs:501`) releases the
       frame in the model before `free_frame` (`free_coupled`'s
       hypothesis) and that the `TLBI` precedes the free.

     Still read off the code, not proved: `AddressSpace::new`
     (`mmu.rs:383-388`, `createPre_of_allocs` with the frames it
     allocates; translated, `AddressSpace.new`) and `Drop`
     (`mmu.rs:540-546`; translated, `AddressSpace.drop`), and the ASID
     functions (item 3). Also not proved: that boot establishes `Rel`
     (the theorems assume it holds at the call), and that `map`/`unmap`
     do not panic (`map`'s `self.pages += 1` panics on overflow in debug
     builds; the theorems are about calls that return).
   * **No use after free.** A frame is freed only by its owner and after
     its last use. The bitmap cannot see this.
   * **The free counter.** `free -= 1` and `free += 1` are not proved
     never to overflow. With overflow checks on, a successful free assumes
     the counter does not overflow (`try_free_frame_live`'s hypothesis).
     `alloc_frame` panics rather than misbehaving if it underflowed. In
     release builds the counter wraps and nothing depends on it.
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
   (when the L2 entry is invalid) followed by `mapLeaf` (proved on the
   translation, `map_refines`).
6. **Descriptor values.** The model writes descriptors as
   `mkDesc lo addr hi` (bit lists plus the address field). The Rust code
   writes `pa | FLAGS`. `PtOs.Concrete.rust_desc_*` checks they are equal
   for sample frames. For `map` and `unmap` it is proved for every frame
   below 2^36 and all permissions other than W+X on the translation
   (`PtOs.Mmu.pageEntry_val`: `pa | FLAGS` is `pageDesc`; `table_val`,
   `tableEntry_val`: the L3 table descriptor `l3 | VALID_TABLE` and the
   `& ADDR_MASK` that reads it back), and so is the TLBI operand
   `asid << 48 | (va >> 12) & (2^44 - 1)` = `tlbiVal asid (pageNum j k)`
   (`flushArg_val`). Elsewhere (`new`, boot) it is checked on samples.
7. **Stores.** `write_volatile` of a `u64` is an aligned 8-byte store
   (`writeSlot`; proved of the translation's byte memory,
   `PtOs.MmuBits.writeUsize_slot`, and `readUsize_desc` for loads);
   zeroing a new frame (`frame.rs:138`; proved, `alloc_frame_table`) and
   copying `BOOT_L1` (`mmu.rs:390-399`; not proved) are one `writeTable`. Only the page-table
   writes of the operations, and arbitrary writes to frames that are not
   page tables (`KStep.other`), are allowed: the kernel is assumed never to
   write a page-table frame except through these operations (Rust memory
   safety of the rest of the kernel). The allocator itself writes only the
   frame `alloc_frame` returns and the link word of a frame
   `try_free_frame` accepts, which was allocated and is now freed
   (`alloc_frame_mem`, `try_free_frame_mem`, proved on the translation,
   item 2). `BOOT_L3` is one of the kernel's table frames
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
  by the `KStep` operations (items 1, 7 and 11), except `__pt_switch` and
  the EL0 exception paths, proved on their bytes (sections below).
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
  form (and, since 2.5, the 128-bit `STP/LDP Qt` form). `Arm64.xstep_conservative` proves it is `step` (vector registers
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

## EL0 exception entry and exit (`PtOs/Trap*.lean`)

The vector table and the EL0 entry/exit code are proved on their words as
extracted from the same pinned ELF (SHA-256 `412a2189…`):
`PtOs/Generated/{PtVectors,PtRunUser,PtEretToUser,PtLeaveUser,PtEl0Sync,PtEl0Irq}.lean`
(`arm64-oracle extract`, re-checked against the ELF and `llvm-objdump` by
`arm64/tests/extract.rs`). `PtOs/TrapSteps.lean` (generated by
`tools/gen_trap_steps.py`) proves every instruction of every straight-line
segment; `PtOs/Trap.lean` composes them:

* `el0_exception_entry`, `el0_irq_entry`: an exception (IRQ) taken at EL0
  enters `__pt_vectors + 0x400` (`+ 0x480`) at EL1h with `DAIF` masked,
  `ELR_EL1` the return address (after the `svc`), `SPSR_EL1` the
  interrupted `PSTATE`, `ESR_EL1` the syndrome, the registers, both stack
  pointers, memory, the TLB and the translation registers unchanged.
* `run_user_enter` (53 steps): `__pt_run_user` pushes the kernel context
  and `__pt_eret_to_user` returns to EL0 with `x0`–`x30`, `q0`–`q31`,
  `SP_EL0`, `FPCR`, `FPSR`, `ELR_EL1`, `SPSR_EL1` from the frame,
  `PC = frame.elr` and `PSTATE` from `frame.spsr`.
* `el0_sync_exit` (60 steps): the frame receives the complete user state
  at the trap (`savedFrame`: all of the above), and `__pt_run_user`
  returns to its caller with `x0 = 0`, the caller's `x19`–`x30`,
  `d8`–`d15`, `FPCR` and `SP`; `ESR_EL1`/`FAR_EL1` are untouched (what
  `run_user` reads next).
* `el0_irq_enter` (47 steps, up to the call of `irq_stack_top`),
  `el0_irq_resume` (43 steps back to EL0 from the frame) and
  `el0_irq_leave` (18 steps out of `run_user` with `x0 = 1`).
* `syscall_round_trip`: after `svc`, given the Rust assumptions below, the
  user resumes after the `svc` with every register as before except `x0`.
* `trap_path_kstep`, `el0_paths_good`, `run_user_good`,
  `irq_resume_good`, `irq_leave_good`: each path is a `KStep.other`, so
  `Good` (and isolation) is preserved.
* `vectors_layout`: the table is 2 KiB aligned and only entries 8 and 9
  take the user path.

The proofs assume:

* **Q-register pairs.** `__pt_eret_to_user` and `PT_SAVE_USER` use
  `ldp/stp q`, UNDEFINED in the core model (`Arm64.qPair_words_undefined`).
  `Arm64.FpExt` now also executes the 128-bit signed-offset `STP/LDP Qt`
  form; `xstep_conservative` (same statement) still proves the extension
  is `step` on every word the core model does not decode as UNDEFINED.
  Not validated against QEMU.
* **`VBAR_EL1 = __pt_vectors`.** Set once at boot (`src/arch/boot.rs:234-236`,
  `adrp`/`add`/`msr vbar_el1`); not modelled. The entry theorems take it
  as a hypothesis. EL0 cannot change it (`el0_step_confined`).
* **Identity map and code** (`CodeOk`, `IdAt`, as for `__pt_switch`):
  the code words are in memory as extracted and not written by the paths;
  every fetch and every access to the trap frame, the `KCTX` block and
  the scratch slot translates to itself.
* **Layout** (`UserRun`, `RunArg`, `PushPre`): the 176-byte `KCTX`
  block at `C` (16-aligned) with 16 free bytes below it (the scratch slot
  the vector entry pushes `x0`, `x1` into), the 800-byte frame 16-aligned
  (`repr(C, align(16))`) and disjoint from both; for `Good`, none of them
  is a page-table frame (they are on the thread's kernel stack).
* **Between the paths** (not chained formally): `Trapped` assumes that at
  the vector entry `SP_EL1` is still at the `KCTX` block holding `k`.
  `run_user_enter` leaves it there, and EL0 steps change neither
  `SP_EL1` nor kernel memory (`el0_step_confined`), but the composition
  through the EL0 steps (on `State`, not `XState`) is not done.
* **No interrupts** inside a path: the model's step takes none. Entry
  masks `DAIF` (proved; no path instruction changes `PSTATE`), and
  `run_user` calls `__pt_run_user` with IRQs masked (`irq_save`,
  `src/arch/user.rs:47`).
* **`ERET` to EL0t.** `run_user_enter`/`el0_irq_resume` take
  `frame.spsr = spsrOf (userPState p)`: an EL0t `SPSR` with only `NZCV`
  possibly set. `run_user` makes it so with `frame.spsr &= 0xf000_0000`
  (`user.rs:52`); that the mask gives exactly this value is not proved in
  Lean. On the IRQ path the frame's `SPSR` is the one the hardware saved
  from an EL0t `PSTATE` with `DAIF` clear, which is of this form.
* **The Rust code between the halves.**
  * System calls (`os/src/process.rs:441-458`, `process_main`): after
    `LEAVE_SYNC`, `syscall::dispatch(&p, &frame)` gets the frame by shared
    reference and `process_main` writes only `frame.x[0]` (the result, or
    `-ENOSYS` for `svc #imm` with `imm ≠ 0`), then calls `run_user` on the
    same frame (`Action::Exit` ends the thread instead). The frame is a
    local of `process_main`; nothing else writes it. `syscall_round_trip`
    takes this as its hypothesis `RunArg … (syscallFrame (savedFrame x') v)`.
    (The `wfi` trap does `frame.elr += 4`; faults end the process.)
  * IRQs: `irq_stack_top`, `irq_dispatch`, `irq_exit` (which may switch
    threads through `__pt_switch`, proved in 2.4) and `el0_irq_leave`
    follow AAPCS64: they return to `x30` with `x19` (the `KCTX` block) and
    `x20` (the frame) preserved, and leave the frame, the `KCTX` block,
    EL1h and the translation context as they were. So the state after
    `bl el0_irq_leave` satisfies `ResPre` and `ResumeArg`/`LeaveArg`; the
    four Rust calls and the `mov sp, x0` / `mov sp, x19` between them (words
    44–48) are not proved.
  * `__pt_run_user` is called per AAPCS64 by `run_user` (`x0` the frame,
    `x30` the return address, `SP` 16-aligned, EL1h).
* **Only the EL0 entries.** The EL1 vector entries (`__pt_sync_el1h`,
  `__pt_irq_el1h`, `__pt_trap_return`) and the `__pt_fatal_*` handlers are
  not proved.

Findings: no bug in the vector code. One oddity: `__pt_el0_irq` tests the
`bool` returned by `el0_irq_leave` with `cbnz w0`, i.e. all 32 bits, while
AAPCS64 only defines the low 8 bits of a `bool` result. In the pinned
build `el0_irq_leave` ends with `cset w0, ne`, so the upper bits are zero
and the branch is right; `tbnz w0, #0` would not depend on the compiler.
The frame holds neither `TPIDR_EL0` nor `TPIDRRO_EL0`; that is fine:
`TPIDR_EL0` is per thread and switched by `__pt_switch`, and no
instruction of these paths writes either.
