# pt-os address-space isolation: assumptions and gaps

The theorems in `PtOs/*.lean` are about the ARM64 model
(`arm64/model/Arm64`) and an abstract model of pt-os's memory management.
This file lists everything that connects them to pt-os's Rust source
(`src/arch/mmu.rs`, `src/mem/frame.rs`, `os/src/mm.rs`,
`src/platform/{rpi,virt}.rs`, `src/arch/boot.rs`, the linker scripts
`qemu_virt.ld`/`rpi0w2.ld`) and to real hardware that is assumed, not
proved. Line numbers in `src/` and `os/src/` refer to pt-os commit 95dd5b8
(on `main` since pt-os PR #3), whose sources `basalt-rust` translates are
copied in `rust/tests/ptos-src` and SHA-256-pinned in `rust/src/units.rs`;
the byte-level proofs use one ELF built from it (SHA-256 `d1c66bf7…`,
re-checked by `arm64/tests/extract.rs`). The section "What version 1
assumes for pt-os" at the end lists every assumption in one place.

## What is proved

* **`PtOs.Life.ptos_v1_isolation`** (`PtOs/Lifecycle.lean`, section "The
  process lifecycle and the v1 theorem" below), pt-os's v1 headline: from
  reset (`Boot.BootPre`), through the assembly boot path and the Rust boot
  path to `kernel_main` (`KernelFree.reset_to_relF`), every state reachable
  by any sequence of system calls (`dispatch`, inside `process_main`'s run
  loop), process starts and exits (`process_main`, `exit_process`), the
  kernel's own `spawn` and `wait`, interrupts and other kernel code, and
  switches (`Reach`), under the contracts of the untranslated functions as
  `Reach` states them, is related by `Mmu.RelF` to a state of the
  isolation model reached by accepted `Steps`, so satisfies `Good`, so
  `el0_isolation` and `el1_fetch_text` hold there. The section "What
  version 1 assumes for pt-os" at the end of this file lists what it rests
  on.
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
* `PtOs.Mmu.new_refines` (`PtOs/MmuNew.lean`), `drop_refines`
  (`PtOs/MmuDrop.lean`): `AddressSpace::new` and `Drop for AddressSpace`
  refine the model too. `new` returning `Ok(self)` is `KStep.create` for
  any fresh process id, with the ASID `asid_alloc` returned and the frames
  `alloc_frame` returned (`CreatePre` derived), the copy of `BOOT_L1`
  with entry 256 pointing at the zeroed L2 table proved byte for byte;
  `self` is then the new address space's handle. `Err(NoAsid)` and
  `Err(OutOfMemory)` change nothing the model sees (the frame and the
  ASID taken are given back, the latter with its `TLBI ASIDE1IS`). A
  `drop` of a handle whose address space is not loaded is `TLBI
  ASIDE1IS`, `KStep.destroy`, the allocator's writes (only to frames the
  address space owned), and `KStep.freeAsid` with its `TLBI ASIDE1IS`;
  afterwards the L1, L2 and L3 tables and every mapped page are `Free`
  in the allocator.
* `PtOs.Mmu.asid_alloc_some`, `asid_alloc_none`, `asid_free_spec`
  (`PtOs/MmuAsid.lean`): the ASID bitmap functions. `asid_alloc` returns
  an ASID in 1..255 whose bit was clear and sets it, or `None` and changes
  nothing; `asid_free` clears the bit and issues `TLBI ASIDE1IS` with the
  ASID (and in debug builds panics if the bit was clear). `Rel` includes
  `AsidsOk`: the bitmap is the model's `asidUsed` for 1..255.
  `handle_asid_inj` (`PtOs/MmuBoot.lean`): two live handles with the same
  ASID belong to the same process.
* `PtOs.Mmu.map_ok`, `unmap_ok` (`PtOs/MmuSafe.lean`): under `Rel` and
  `Handle`, `map` and `unmap` return in both build profiles (no panic, no
  undefined behaviour), given only conditions on the frame allocator
  (item 2, "Panics"), which now hold in every reachable state
  (`map_total`, `unmap_total`, section "Total correctness").
  `pages += 1`/`pages -= 1` never overflow: `Handle`
  ties `pages` to the number of mapped pages (`pageCount`), at most
  `2^18` (`pageCount_le`), and `unmap` decrements only after finding a
  mapped page.
* `PtOs.Frame.safeRuns_inv`, `PtOs.Mmu.RelF`, `map_total`, `unmap_total`,
  `new_total`, `drop_total`, `PtOs.MmRust.map_region_total`,
  `sbrk_total`, `PtOs.SchedTotal.schedule_impl_total`,
  `PtOs.KernelFree.reset_to_relF` (section "Total correctness" below):
  the frame allocator's free list is intact in every reachable state, from
  `frame::init` and boot through every allocator call and every memory
  write that leaves free frames alone; in every such state `alloc_frame`,
  `map`, `unmap`, `AddressSpace::new`, `Drop`, `map_region` and `sbrk`
  return (no panic, no undefined behaviour, every loop terminates), in
  both build profiles, and `schedule_impl` returns under stated
  conditions.
* `PtOs.Mmu.sync_icache_ok` (`PtOs/MmuIcache.lean`): `sync_icache`
  returns and appends to the instruction log only cache maintenance and
  barriers, which do nothing in the model, for every `start` and `len`
  (since pt-os 95dd5b8 its end saturates and the loop stops before
  `a + line` would wrap).
* `PtOs.Mmu.rel_boot` (`PtOs/MmuBoot.lean`): the facts about the state
  after boot from which `Rel` holds (item 2, "Boot").
* `PtOs.Boot.boot_correct` (`PtOs/BootMain.lean`, section "Boot path"
  below): from the entry state (`BootPre`: the boot core at `_start`,
  EL1h, MMU off, the image loaded) the ARM64 model runs the boot path's
  machine code, as extracted from the pinned `virt` ELF, to the call of
  `boot_primary`, and the state it reaches satisfies `BootPost`: the
  kernel tables `bootK` in memory (`KernelMem`, proved by loop invariants
  over all 512 `BOOT_L3` entries), `KernelOk bootK`, `CtrlOk`,
  `TTBR0_EL1 = kernelTtbr bootK`, an empty TLB, `VBAR_EL1 = __pt_vectors`,
  `TPIDR_EL1 = 0` (since pt-os 95dd5b8), `SP_EL1 = __boot_stacks_top`,
  `.bss` zero. `boot_isolation`: that state
  is `Good σBoot`. `boot_rel` instantiates `rel_boot` for `σBoot`.
* `PtOs.InitRust.boot_primary_spec`, `PtOs.InitRust.init_rel`,
  `reset_to_rel`, `reset_to_rel_elf` (`PtOs/InitRust.lean`,
  `PtOs/InitMain.lean`, section "The Rust boot path" below): the Rust
  code from `boot_primary` to its call of `kernel_main`, translated,
  returns for every device input and establishes exactly what `boot_rel`
  needs: `frame::init` called once with `kernel_region()` (so the pool
  starts at `__kernel_end` and `PoolInv` holds), the ASID allocator
  untouched, memory written only in the heap region, which holds no
  protected frame and no pool frame, no TTBR0 write, `TTBR0_EL1`,
  `TCR_EL1`, `SCTLR_EL1` and `VBAR_EL1` unchanged. Composed with
  `boot_correct`: from `BootPre`, the machine reaches `boot_primary`,
  and the state at `kernel_main` is in `Mmu.Rel` for `σBoot`, reached by
  `Steps` of the isolation model.
* `PtOs.Concrete`: pt-os's boot tables for both boards, `TCR`,
  `SCTLR_MMU_ON` and the descriptor expressions satisfy the hypotheses
  (by evaluation). For `virt` the tables are also what the boot code
  writes into the ELF's `BOOT_L1`/`BOOT_L2` (`PtOs.Boot.l1_data`,
  `l2_data`, all 512 entries each) and `BOOT_L3` (`l3v_all`).
* `PtOs.IrqRust.irq_dispatch_kept`, `irq_dispatch_accepted`,
  `irq_dispatch_rel`, `irq_dispatch_exit_steps`, `irq_dispatch_total`
  (`PtOs/IrqRust.lean`, section "The interrupt dispatch" below): pt-os's
  `irq_dispatch`, translated with what it calls on the timer and GIC
  paths of `virt`, writes no TTBR0 and no byte of memory, its device
  accesses lie in no protected frame and no process's frame, it keeps
  `Mmu.Rel` and composes with `irq_exit`; and under stated conditions it
  returns.
* `PtOs.MmRust.map_region_reach`, `sbrk_reach`, `copy_to_user_spec`,
  `copy_from_user_spec`, `write_unchecked_spec`, `new_spec`,
  `exit_mm_steps`, `exit_tcb` (`PtOs/MmRust.lean`, section "The memory
  system calls" below): the memory part of pt-os's system call layer,
  `os/src/mm.rs`, translated: `map_region` and `sbrk` change page tables
  only through `map`/`unmap` steps of the process's own address space and
  never write `TTBR0`; the user copies read and write only frames the
  process owns, translated through its own tables, or fail with `EFAULT`;
  `Mm::new` is `new_refines`; the exit sequence frees exactly the address
  space's frames and ASID and leaves no thread pointing at it.
* `PtOs.FatalRust.fatal_exception_stops`, `fatal_exception_no_return`,
  `fatal_vector_stops` (`PtOs/FatalRust.lean`, section "The
  fatal-exception handler" below): pt-os's `fatal_exception`, translated
  with `fatal_stop` and `panic_blink`, prints its report and ends in
  `arch::halt` with no panic and no undefined behaviour before it, writing
  no memory and no TTBR0 (for every formatter, given a console that writes
  only its device registers); its outcome is the end of the run, never a
  return. Composed with the fatal vector stubs on their bytes: from a
  fatal vector entry, the run to the stopping point is `Steps` with the
  same abstract state, keeping `Mmu.RelF` and `Good`.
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
   free as `KStep.other`), and so it is for `new` (`new_refines`: one
   `create`, the allocator's and the copy's writes all landing in it) and
   `Drop` (`drop_refines`); that nothing runs in between (interrupts,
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
     `AddressSpace::new`, `mmu.rs:389-394`), `allocL3Pre_of_alloc`
     (`mmu.rs:450`) and `mapLeafPre_of_alloc` (`mmu.rs:473`) discharge the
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
       `DSB`/`ISB` and the cache maintenance `DC CVAU`/`IC IALLUIS` as
       no-ops (hardware assumption 3), and `mrs {}, ctr_el0` as the
       constant `Ctx.CTR_EL0` (a read-only identification register);
     - that `init` runs once at boot, with the kernel image ending at
       `__kernel_end`, is now proved for the boot path (`boot_primary`
       calls it once, before any other allocator call; section "The Rust
       boot path"); what `kernel_region()` returns is a link-time fact
       checked against the ELF.
   * **The glue in `mmu.rs`: proved.** `basalt-rust` translates all of
     `mmu.rs` except `is_mapped` (an `AT S1E1R` probe, which the model
     does not have, read back from `PAR_EL1`, between
     `irq_save`/`irq_restore`) and `el1_executable` (its `let mut shift
     = 30;` is an `i32` by rustc's default, and the subset has no signed
     integers). Neither is used by the operations the model has. (Unit
     `ptos-mmu`, `PtOs/Generated/Mmu.lean`, SHA-256-pinned, calls to
     `frame.rs` going to its translation.) On that translation:
     - `map_refines` proves that the frames `map` (`mmu.rs:450, 473`)
       gives `allocL3` and `mapLeaf` are the ones `alloc_frame` just
       returned, and derives `AllocL3Pre` and `MapLeafPre`
       (`allocL3Pre_of_alloc`, `mapLeafPre_of_alloc`), that the new L3
       table is zero (`alloc_frame_zero`) and that the allocator's
       coupling with the model is kept;
     - `unmap_refines` proves that `unmap` (`mmu.rs:507`) releases the
       frame in the model before `free_frame` (`free_coupled`'s
       hypothesis) and that the `TLBI` precedes the free;
     - `new_refines` derives `CreatePre` from `asid_alloc` and the two
       `alloc_frame` calls (`createPre_of_allocs`, `AsidsOk`) and proves
       the copy of `BOOT_L1` (`mmu.rs:403-406`) is `l1Init`;
     - `drop_refines` proves that every frame `drop` frees (`mmu.rs:525-552`)
       belonged to the address space, so is free in the model after
       `destroy` (`free_coupled`'s hypothesis) and so cannot be a page
       table or kernel frame the model still uses, for a `drop` that
       returns.

     `Rel` (`PtOs/MmuRefine.lean`) now also carries `OwnedLive` (every
     frame an address space owns is allocated in the allocator), `AsidsOk`
     and `BOOT_L1` being the model's kernel L1 frame; `Handle` carries
     `pages` = the number of mapped pages.
   * **Boot.** `rel_boot` derives `Rel` from: `Good σ s`; the
     machine's memory being the translation's; the ASID allocator in its
     initial state (`ASIDS.init`, as `St.init`) and no ASID used in the
     model; `PoolInv` of the frame allocator (`init_inv` proves it of
     what `frame::init` leaves); every frame of the pool `free` in the
     model; no frame owned by an address space; and `BOOT_L1`'s address
     being the model's kernel L1 frame. The assembly boot path is now
     proved on its machine code (section "Boot path"): at the call of
     `boot_primary` the state is `Good σBoot` (`boot_good`), and for
     `σBoot` no ASID is used and no frame is owned by an address space
     (`boot_used`, `boot_own`), `BOOT_L1 = 0x40118000` is its kernel L1
     frame (`boot_l1`), and every frame of the pool `frame::init` sets
     up is `free` if `boot_primary` passes it `__kernel_end` as the end
     of the kernel image (`init_start`, `boot_pool`); `boot_rel` is
     `rel_boot` with these. The Rust code from `boot_primary` to its call
     of `kernel_main` is now translated and proved (section "The Rust
     boot path"): it keeps `Good σBoot` (a run of `Steps`: no table frame
     written, `TTBR0_EL1`/`TCR_EL1`/`SCTLR_EL1`/`VBAR_EL1` untouched), it
     calls `frame::init` once with `kernel_region()`, it does not touch
     the ASID allocator, and `init_rel` gives `Rel` at `kernel_main`.
     Still assumed there: what its untranslated calls do (`Calls`), that
     a `static`'s value when the Rust code starts is its initializer
     (`ASIDS`, in `.data`), and the link-time constants (`Ctx.BOOT_L1 =
     0x40118000`, `__kernel_end`, `__heap_start`/`__heap_end`, checked
     against the ELF by `arm64/tests/extract.rs` when it is present).
     From `kernel_main` to the first process (the `os` crate's
     start-up) is not translated: `ptos_v1_isolation` starts from the
     state the Rust boot path leaves at `kernel_main`, with no process, and
     takes the start-up as kernel steps under their contract (items 8 and
     12 of the last section).
   * **Panics: proved.** `map_ok` needs, for each `alloc_frame` call
     `map` makes (at most two), `AllocSafe` of the allocator state: the
     free list's head, if any, is a frame handed out and free, and in
     debug builds the free counter is not 0 when a frame is handed out
     (otherwise `alloc_frame` panics: `alloc_frame_bad_head`, `free -=
     1`); `unmap_ok` needs in debug builds the free counter below `2^64 -
     1`. Both now follow from `Frame.FreeList` (`PtOs/FrameList.lean`):
     the free list, followed through the links in the free frames' first
     words, is a chain of distinct frames, each handed out and free in
     the bitmap, ending at 0, and `free` is its length plus the frames
     not yet handed out. `frame::init` establishes it, every call keeps
     it (`freeList_alloc`, `freeList_tryFree`, `freeList_free`), and so
     does every change of memory that leaves the allocator's `Free`
     frames alone (`freeList_mem`), in particular one that leaves the
     frames the model has `free` alone (`freeList_owner`, by `Coupled`).
     So `alloc_frame` never panics (`alloc_frame_total`), the counter
     stays below `2^48` (`free_lt`, by a pigeonhole argument:
     `frames_len_le`) and freeing a `Live` frame never panics
     (`free_frame_total`). `SafeRuns`/`safeRuns_inv` state it over any
     sequence of calls from `init` with memory writes in between that
     leave free frames alone. `new` and `drop` are proved total too
     (`PtOs/MmuLife.lean`).
   * **No use after free**, where it matters for the list: the frames on
     the free list must not be written by anyone but the allocator. For
     the translated code this is proved: its stores go to page tables
     and pages the address space owns (allocated), to frames
     `alloc_frame` just returned, to kernel buffers, or to nothing
     (section "Total correctness"). For the code that is not translated
     it is a stated condition: the switch contract is stated for
     `guardFree σ` (the threads that run while the caller is switched
     out write no frame the model has free), `copy_from_user`'s buffer
     lies in no frame the model has free (`kernelOwned_relF` derives it
     for a buffer in frames the kernel owns), and the rest of the kernel
     is memory-safe Rust (item 7). That a frame is freed only by its owner
     after its last use is otherwise not visible to the bitmap or the
     list: a page `unmap` frees is the address space's, and `drop_refines`
     proves `Drop` frees only frames the address space owned.
   * **The free counter: proved.** `free -= 1` cannot underflow when a
     frame is handed out (the list is nonempty, or a frame is left to the
     bump pointer, and `free` counts both) and `free += 1` cannot
     overflow (`free_lt`), in both build profiles.
   The pool starts at `max(__kernel_end, next 2 MiB boundary after
   __text_end)` (`frame.rs:103`), so it never contains a code frame: the
   initial state's code frames are owned by the kernel (`init_good`'s
   `htext`), and `Inv.text_own` keeps them so, since the operations only
   take free frames.
3. **The ASID allocator** (`mmu.rs:282-317`) is translated and proved
   (`asid_alloc_some`, `asid_alloc_none`, `asid_free_spec`): its bitmap
   is the model's `asidUsed` (`AsidsOk`, part of `Rel`), so `asid_alloc`
   returns an ASID in 1..255 that no live address space has, which is
   `create`'s requirement. `asid_free` is `Sys.freeAsid` with its `TLBI
   ASIDE1`; `drop_refines` derives its requirement (no live address
   space has the ASID) from `Inv.asid_inj`. The `free` counter and `next`
   hint of `Asids` are not used by the proofs.
4. **`Drop` order.** `Drop` frees the frames, then calls `asid_free`. The
   model separates `destroy` (frames freed, ASID still allocated) from
   `freeAsid`; `drop_refines` proves the translation is exactly this
   sequence, with the extra `tlb_flush_asid` at the start of `Drop` as a
   `tlbiAny` step (not needed for the proof). `destroy` requires that
   `TTBR0_EL1` does not hold the destroyed address space's tables: it
   may hold the kernel's or another live address space's
   (`KStep.destroy`, `drop_refines`'s hypothesis). Its TLB entries may
   outlive the step: they are tagged with its ASID, which stays allocated
   (so no live address space and no loaded `TTBR0` has it, `Inv.asid_inj`)
   until `freeAsid` invalidates it, and `TlbOk` allows them meanwhile;
   so no condition on the TLB is needed. `destroy` used to require
   the kernel's tables to be loaded; the new precondition accepts every
   run the old one did (`destroy_of_kernel`: the kernel's tables have
   ASID 0, no address space's) and more, and the isolation theorems are
   unchanged (their statements quantify over all `Steps`, and
   `destroy_good` proves `Good` is kept: `TtbrOk` holds afterwards,
   `destroy_ttbrOk`). `exit_process` calls `set_address_space(0)` before
   dropping (`os/src/process.rs:474-478`, proved on the translation:
   `MmRust.exit_mm_steps`). The two other drops of a `Mm` happen with
   the calling thread's `TTBR0` loaded, the kernel's or the spawning
   process's: `process::spawn` returning an error after `Mm::new()`
   (`process.rs:326-335`, the `?`s of `elf::load` and `setup_stack`) and
   the last `Arc<Process>` of a child that never ran dropped on its
   error paths (`process.rs:386-391`, `416-421`). The address space
   dropped there was never loaded, and nothing between `Mm::new` and the
   drop writes `TTBR0_EL1`, so it is not the loaded one:
   `MmRust.spawn_rollback` proves that `Mm::new`, any run on the new
   address space alone (`Local`: `map_region`, `write_unchecked`, ...)
   and the drop are accepted `Steps` back to `σ.destroy p` (which is `σ`
   if no frame was `p`'s, `destroy_unused`), with `TTBR0_EL1` unchanged.
   On several cores (not modelled, "Not proved") the condition is
   that no core has the address space loaded; a never-loaded address
   space satisfies it on every core.
5. **`sbrk` and `map_region`** (`os/src/mm.rs:138-155`, `249-284`) are
   sequences of `map`/`unmap` (with rollback); they are not modelled as
   functions. That every run of them is such a sequence of `KStep`s, on
   their translation, is now proved (`MmRust.map_region_reach`,
   `sbrk_reach`). `map` is `allocL3` (when the L2 entry is invalid)
   followed by `mapLeaf` (proved on the translation, `map_refines`).
6. **Descriptor values.** The model writes descriptors as
   `mkDesc lo addr hi` (bit lists plus the address field). The Rust code
   writes `pa | FLAGS`. `PtOs.Concrete.rust_desc_*` checks they are equal
   for sample frames. For `map` and `unmap` it is proved for every frame
   below 2^36 and all permissions other than W+X on the translation
   (`PtOs.Mmu.pageEntry_val`: `pa | FLAGS` is `pageDesc`; `table_val`,
   `tableEntry_val`: the L3 table descriptor `l3 | VALID_TABLE` and the
   `& ADDR_MASK` that reads it back), and so is the TLBI operand
   `asid << 48 | (va >> 12) & (2^44 - 1)` = `tlbiVal asid (pageNum j k)`
   (`flushArg_val`), and for `new`'s L1 entry `l2 | VALID_TABLE |
   PXN_TABLE` = `userL1Desc` (`userEntry_val`). For boot on `virt` the
   descriptors are the words the boot code computes and stores, proved
   for every entry (section "Boot path"); for the Pi they are checked on
   samples.
7. **Stores.** `write_volatile` of a `u64` is an aligned 8-byte store
   (`writeSlot`; proved of the translation's byte memory,
   `PtOs.MmuBits.writeUsize_slot`, and `readUsize_desc` for loads);
   zeroing a new frame (`frame.rs:138`; proved, `alloc_frame_table`) and
   copying `BOOT_L1` (`mmu.rs:398-406`; proved, `new_copy_step`,
   `copyMem_full`) are one `writeTable`. Only the page-table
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
   `BOOT_L2[(__kernel_start >> 21) % 512]` as table descriptors and
   fills `BOOT_L3`. For `virt` this is proved on the machine code of the
   pinned ELF (section "Boot path"): the state at `boot_primary`
   satisfies `KernelMem` for `bootK` (the ELF's `BOOT_L1`/`BOOT_L2` as
   loaded plus the two stores, and the 512 `BOOT_L3` entries the loop
   writes, by induction on the loop), and `KernelOk bootK`. For the Pi
   (`rpi0w2.ld`, `kernel8.img`) it is still checked by evaluation only
   (`PtOs.Concrete.rpi_kernelOk`, `rust_desc_kl3` on samples). That the
   code lies in the 2 MiB block holding `__kernel_start` is the linker
   scripts' `ASSERT` (`qemu_virt.ld:29`, `rpi0w2.ld:29`); for the pinned
   ELF the proof checks it (`__text_end = 0x400ab000`), for other builds
   it is the `ASSERT`. The tables' frames and the code frames are owned by
   the kernel (`σBoot`).
9. **Control registers.** `cpu_setup` (`boot.rs:205-241`) sets `TCR_EL1`
   and `SCTLR_EL1` so that `CtrlOk` holds (proved on its machine code for
   `virt`, `BootPost.tcr`/`sctlr`, `ctrl_post`). That they stay so after
   boot is proved up to `kernel_main` (`init_rel`: the Rust boot path
   leaves them, and `VBAR_EL1`, unchanged) and assumed after it (the Rust
   code does not write them); only `TTBR0_EL1` changes, by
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
    the model: its effect is one of the `KStep`s (items 1 and 7). For the
    Rust functions the exception paths call this is now a theorem, as far
    as they are translated (`PtOs/El1Rust.lean`, section "The Rust code of
    the exception paths" below): `el0_irq_leave`, `take_user_interrupt`,
    `set_address_space`, `irq_dispatch` (`PtOs/IrqRust.lean`, section
    "The interrupt dispatch", with the UART's handler as a hypothesis),
    and `irq_exit` with the `schedule_impl(true)`
    it may call (`PtOs/SchedRust.lean`, section "The scheduler core"),
    are runs of accepted `Steps` (`KStep.other` for their instructions
    and the memory they write, `KStep.switchUser`/`switchKernel` for
    `msr ttbr0_el1` with a live address space's or the kernel's tables)
    that keep `Mmu.Rel`. So are the memory functions of the system call
    layer (`os/src/mm.rs`: `map_region`, `sbrk`, the user copies,
    `Mm::new`, and the exit sequence; `PtOs/MmRust.lean`, section "The
    memory system calls"), and `fatal_exception` up to its call of
    `arch::halt` (`PtOs/FatalRust.lean`, section "The fatal-exception
    handler", with the console's `write_str` as a hypothesis). What
    remains assumed is listed there; for `schedule_impl` it includes this
    item for the threads that run while the caller is switched out
    (`SwitchOk`).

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
   At boot this covers the stores made with the MMU (and so the data
   cache) off, to the tables and `__pt_boot_dtb`, being what cacheable
   walks and loads see once the MMU is on (see "Findings").
   So `sync_icache`'s `DC CVAU`/`IC IALLUIS` do nothing in the model:
   that they make code written through the identity map visible to
   instruction fetch is assumed.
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
8. **Device registers are not memory.** A load or store to a device
   register (the GIC's CPU interface at `0x0801_0000` on `virt`, the
   PL011, the interrupt controllers' IPI registers) reads what the device
   answers and changes no RAM: the translation's device accesses touch
   no byte of `St.mem`, and the model's memory at those addresses is not
   what they read or write. What is proved is that every such address
   pt-os's GIC path uses lies in `virt`'s first GiB, below RAM, hence in
   no protected frame and no process's frame (`dev_not_protected`, from
   `Mmu.Rel` and the kernel tables' frames); that the devices do not write
   RAM (no DMA, assumption 5) is assumed.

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
* `AddressSpace::new`, `Drop` and the ASID functions match the model
  (no bug found); `pages += 1` cannot overflow (at most `2^18` pages).
* Fixed in pt-os 95dd5b8 (PR #3): `sync_icache(start, len)` with
  `start + len` within a cache line of `2^64` overflowed in `start + len`
  or `a += line` (a panic in debug builds; in release builds `a` wrapped
  and the loop might not end; callers pass identity-mapped RAM addresses,
  below `2^48`, so it was unreachable). It now computes
  `end = start.saturating_add(len)` and stops when `a.checked_add(line)`
  is `None`; `sync_icache_ok` holds for every `start` and `len`, without
  the bound `start + len + 2^17 < 2^64` it needed.
* Total correctness (section "Total correctness"): no reachable panic or
  undefined behaviour in the frame allocator, `map`, `unmap`, `new`,
  `Drop`, `map_region`, `sbrk` or `schedule_impl`. Notes, not bugs: a
  failed kernel-heap allocation aborts the kernel where `map_region`
  pushes its VMA (`mm.rs:153`, reached from `spawn`'s loader and
  `setup_stack`) and where `schedule_impl` requeues the current thread
  (`RunQueue::push`) or `reap` keeps a stack (`StackPool::release`), so an
  exhausted kernel heap stops the kernel rather than failing the system
  call with `ENOMEM`; `sbrk`'s `page_up(old)` would overflow in a debug
  build for a break within a page of `2^64`, which no reachable `Mm` has
  (the break is 0 or at most `HEAP_LIMIT`).
* Fixed on the same branch: `free_frame` could not detect a double free;
  it now panics on one (item 2), so the "no double free" half of the
  allocator assumption is checked at run time instead of assumed.
* Fixed in pt-os 95dd5b8 (PR #3): `fatal_exception` ended in
  `fatal_stop(3)` without `stop_other_cpus()`, which the panic handler
  (`src/lib.rs:75`) calls first, so after a fatal exception on one core
  the other cores kept scheduling threads, user code included. It now
  calls `stop_other_cpus()` first (`src/arch/vectors.rs:468-542`), which
  is translated with it (unit `ptos-fatal`): `stop_other_cpus_eq` proves
  that it sets `PANICKED` and sends the reschedule IPI to the other online
  cores and changes nothing else, and `fatal_exception_panicked` that
  `PANICKED` is set when the core halts (`irq_dispatch` halts every other
  core at its next interrupt once it is). On one core, version 1's scope,
  the faulting core stops either way (`fatal_vector_stops`).
* Fixed in pt-os 95dd5b8 (PR #3): `fatal_exception` reads `TPIDR_EL1`
  and, if it is not 0, dereferences it as this core's `PerCpu`, but
  `TPIDR_EL1` is architecturally UNKNOWN at reset and nothing zeroed it
  before `init_this_cpu`, while the vectors were already installed: a
  fatal exception in between dereferenced a garbage value (undefined
  behaviour, in practice a nested abort instead of the report; not an
  isolation break). `__pt_cpu_setup` now does `msr tpidr_el1, xzr` before
  installing `VBAR_EL1` (`boot.rs:215`), and the boot proof on the new
  bytes shows it: `BootPost.tpidr` (`TPIDR_EL1 = 0` at `boot_primary`),
  in `boot_correct` and so in the reset-to-isolation theorem's boot
  state. The fatal handler's proofs still take `TPIDR_EL1` 8-aligned as a
  hypothesis: it is 0 at boot (proved) and this core's `PerCpu` after
  `init_this_cpu` (`InitRust`, and `PERCPU` is 8-aligned), but no
  invariant of the whole run says what `TPIDR_EL1` holds when a fatal
  exception is taken later (the IRQ paths' proofs take it as a hypothesis
  too), so the hypothesis stays.
* Boot path (`virt` ELF): no bug found. The run reaches `boot_primary`
  with the tables, control registers, vector base, stack and `.bss` as
  intended (also observed under QEMU, with all 1,536 table entries equal
  to the proof's). One hardware note outside the model: the tables and
  `__pt_boot_dtb` are written with the MMU and data cache off (Device
  accesses), then read by cacheable walks (`TCR_EL1.IRGN0/ORGN0 = WB`)
  and loads once the MMU is on, with no `DC IVAC` of those lines in
  between. If the loader left stale lines for those addresses in a cache,
  the walk could see them. QEMU has no caches; on hardware this is the
  "no caches" assumption (3).

## Not proved

What version 1 does not cover, beyond the assumptions listed in the last
section ("What version 1 assumes for pt-os"):

* Several cores: each core's EL0 steps against a shared TLB invalidated by
  broadcast `TLBI`s, under the Armv8 memory model (hardware assumption 2).
* Boot other than the primary core of the `virt` image entered at EL1:
  entry at EL2 or EL3 (`__pt_el_to_el1`'s `eret` paths; the model has EL0
  and EL1 only), the secondary cores' path (`_start` with
  `MPIDR_EL1.Aff0 ≠ 0`), and the Raspberry Pi image (its tables are
  checked by evaluation only, item 8 of "Rust code vs. the model").
* A functional simulation of the compiled Rust against its translation.
  On the bytes, `irq_dispatch`, `schedule_impl` and the functions they
  call are proved to keep the calling-convention discipline only;
  `boot_primary`, the system call layer and the process lifecycle are
  proved on their translation only.
* The contracts of the untranslated code themselves (the UART handler,
  the VFS, pipes, fd tables, the process table's accessors, the console,
  the scheduler's blocking calls, `Builder::spawn`, the boot path's
  breadcrumbs, heap `init` and idle thread, the `os` crate's start-up).
* An invariant of the whole run saying what `TPIDR_EL1` holds (this core's
  `PerCpu`, 8-aligned): it is proved 0 at boot (`BootPost.tpidr`) and set
  by `init_this_cpu`, and the interrupt paths, the scheduler and the
  fatal-exception handler take it as a hypothesis.
* Total correctness beyond the section "Total correctness": the conditions
  `SInv` of `schedule_impl_total` that are pt-os invariants and the switch
  contract are stated, not proved; `irq_exit`, `irq_dispatch` in debug
  builds, the user copies, `translate`, the ELF loader, the system call
  layer and the boot path's untranslated calls are proved only for the
  runs that return.
* The rest of pt-os's `os` crate (the file system, pipes and the other
  kernel-object code beyond the contracts above).

## Context switch (`PtOs/Switch*.lean`)

`__pt_switch` is proved on its 43 instruction words as extracted from the
kernel ELF (`PtOs/Generated/PtSwitch.lean`, `arm64-oracle extract`,
re-checked by `arm64/tests/extract.rs`). The proof assumes:

* **SIMD&FP pairs.** The core model decodes `stp/ldp d8..d15` as
  UNDEFINED (`Arm64.FpExt.fpPair_words_undefined`, and
  `PtOs.Check.core_undefined`: the plain model faults at step 8). The proof
  runs on `Arm64.FpExt.xstep`, a conservative extension (the core state plus
  `V0`–`V31`) that executes exactly the 64-bit signed-offset `STP/LDP Dt`
  form (and, since 2.5, the 128-bit `STP/LDP Qt` form, and the second
  extension's `LDR`/`STR Q`, `DUP Dd, Vn.D[i]` and pre-/post-index
  `STP/LDP Dt` of `irq_dispatch`'s vectorized copy: section "The
  calling-convention discipline"). `Arm64.xstep_conservative` proves it is `step` (vector registers
  unchanged) on every word the core model does not decode as UNDEFINED and
  on every fetch fault (`decodeFpPair_undefined`, `decodeSimd_undefined`:
  each word it executes is UNDEFINED in the core model). Both forms are validated against QEMU by
  the `fppair` vectors (see "Q-register pairs" below).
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
extracted from the same pinned ELF (SHA-256 `d1c66bf7…`):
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
* `vectors_layout` (now in `PtOs/El1.lean`, see the next section): every
  one of the 16 entries is accounted for; only entries 8 and 9 take the
  user path.
* `syscall_resume`: the second half of `syscall_round_trip` on its own
  (from `run_user`'s call with the result in the frame back to EL0).

The proofs assume:

* **Q-register pairs.** `__pt_eret_to_user` and `PT_SAVE_USER` use
  `ldp/stp q`, UNDEFINED in the core model (`Arm64.qPair_words_undefined`).
  `Arm64.FpExt` also executes the 128-bit signed-offset `STP/LDP Qt`
  form; `xstep_conservative` (same statement) still proves the extension
  is `step` on every word the core model does not decode as UNDEFINED.
  Validated against QEMU like the core model: `arm64/vectors/fppair.vec`
  holds 1,000 `STP`/`LDP` of `D` and `Q` pairs recorded under
  `qemu-system-aarch64 -cpu cortex-a53` (`arm64-oracle gen --class fppair
  --qemu`; format `arm64/VECTORS.md` 1.1, which adds `Q<n>` items), and
  `Arm64.runFpVector` (`arm64/model/Arm64/FpVector.lean`, the words run
  as `xstep` runs them after the fetch, `xstep_of_fetch_ok`) agrees with
  every one of them (`ARM64_VECTORS=all cargo test --release -p
  basalt-tactic --test arm64_model`; CI checks a 50-vector sample). What
  the vectors do not cover: SP as the base register (SP is the harness's
  anchor, as for every class), faulting pair accesses, and
  `CPACR_EL1.FPEN` traps (not modelled; pt-os enables FP at boot).
* **`VBAR_EL1 = __pt_vectors`.** Set once at boot (`src/arch/boot.rs:237-239`,
  `adr`/`msr vbar_el1`), proved on the boot path's machine code
  (`PtOs.Boot.BootPost.vbar`). The entry theorems take it as a
  hypothesis: EL0 cannot change it (`el0_step_confined`); that the
  kernel's Rust code does not is assumed.
* **Identity map and code** (`CodeOk`, `IdAt`, as for `__pt_switch`):
  the code words are in memory as extracted and not written by the paths;
  every fetch and every access to the trap frame, the `KCTX` block and
  the scratch slot translates to itself.
* **Layout** (`UserRun`, `RunArg`, `PushPre`): the 176-byte `KCTX`
  block at `C` (16-aligned) with 16 free bytes below it (the scratch slot
  the vector entry pushes `x0`, `x1` into), the 800-byte frame 16-aligned
  (`repr(C, align(16))`) and disjoint from both; for `Good`, none of them
  is a page-table frame (they are on the thread's kernel stack).
* **Between the paths** is now proved (`PtOs/TrapChain.lean`, next
  sections); what it adds as hypotheses is listed there.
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
    `bl el0_irq_leave` satisfies `ResPre` and `ResumeArg`/`LeaveArg`. The
    glue words 44–48 (`mov sp, x0`, `bl irq_dispatch`, `mov sp, x19`, `bl
    irq_exit`, `bl el0_irq_leave`) and three of the four calls
    (`irq_stack_top`, `kernel::irq_exit`, `el0_irq_leave`) are now proved on
    the bytes (`PtOs/El0IrqBin.lean`, section "The compiled Rust calls on
    their bytes"), and `Returns0` for `irq_dispatch` and `schedule_impl`
    is derived from their bytes for the runs that return, under A1, A2 and
    the contracts of their remaining callees (section "The
    calling-convention discipline"). What their Rust
    source does to the page tables, `TTBR0` and memory is proved on its
    translation, see below.
  * `__pt_run_user` is called per AAPCS64 by `run_user` (`x0` the frame,
    `x30` the return address, `SP` 16-aligned, EL1h).

Findings: no bug in the vector code. One oddity: `__pt_el0_irq` tests the
`bool` returned by `el0_irq_leave` with `cbnz w0`, i.e. all 32 bits, while
AAPCS64 only defines the low 8 bits of a `bool` result. In the pinned
build `el0_irq_leave` ends with `cset w0, ne`, so the upper bits are zero
and the branch is right; `tbnz w0, #0` would not depend on the compiler.
The frame holds neither `TPIDR_EL0` nor `TPIDRRO_EL0`; that is fine:
`TPIDR_EL0` is per thread and switched by `__pt_switch`, and no
instruction of these paths writes either.

## From `run_user` through user code to the trap (`PtOs/TrapChain.lean`)

The EL0 paths above are chained through the user's own instructions, on
the extended state (`XState`, so the user may use `STP`/`LDP` of `D` and
`Q` pairs too):

* `xstep_el0`: one `xstep` at EL0 with a live address space loaded either
  completes at EL0 having changed only the process's own frames
  (`Frame0 (InP σ p)`: no system register EL0 cannot write, not
  `SP_EL1`, not the TLB), or takes an exception from the state before it.
  For core words it is `el0_step_confined`; for the SIMD&FP pairs it is
  proved from `execFpPair` and `writesTo_el0` (two translated accesses).
* `el0_run`: any number of user instructions (`xrun n`) keeps `Good`,
  EL0 and `Frame0` from the state after `run_user`'s `eret`; a run that
  ends in an exception ends with the exception entry
  (`takeException`) of the last state reached.
* `user_run_trapped`, `user_irq_trapped`: hence when the exception (or an
  IRQ, `takeInterrupt`) arrives, `Trapped` holds: `SP_EL1` still points
  at the `KCTX` block `__pt_run_user` pushed, that block and the trap
  frame are unchanged, and the identity-map context of the trap paths
  still holds. `Trapped` is no longer an assumption.
* **`user_trap_exit`** (end to end): `__pt_run_user` called per AAPCS64
  enters user mode in 53 steps (`run_user_enter`); then for every `n`, if
  the user's `xrun n` ends in an exception, the trap path returns to
  `run_user`'s caller in 60 more steps (`el0_sync_exit`) with the frame
  holding the user's state at the exception (`x0`–`x30`, `ELR` = the
  exception's return address, `SPSR` = the user's `PSTATE`, `FPCR`,
  `FPSR`, `SP_EL0`, `q0`–`q31`), `x0 = 0`, the caller's `x19`–`x30`,
  `d8`–`d15`, `SP` and `FPCR`.
* `user_syscall_round_trip`: the same for an `svc`, followed by
  `syscall_resume`: the user resumes after the `svc` with every register
  as before except `x0`.
* `user_irq_enter`: the same for an IRQ taken in user mode, up to the call
  of `irq_stack_top` (47 steps).

The hypotheses are those of the paths (`PushPre`, `RunArg`, `UserRun`:
code in memory, identity map, the frame and `KCTX` layout; the `ERET`
`SPSR` shape; `VBAR_EL1 = __pt_vectors`), `Good σ` with the process's
tables in `TTBR0_EL1`, and one new layout assumption, `UserLayout`:

* every byte of a frame the process owns is in `W`, the set of bytes the
  trap paths' identity-map facts (`IdAt r W`) do not depend on: the
  kernel's translation of its stack, code and the vector table does not
  depend on what user code writes into its own frames. This holds
  because the kernel's tables and code are kernel frames (`Good`), but it
  is stated, not derived from `Good`;
* the `KCTX` block and the trap frame are not in frames the process owns
  (they are on the thread's kernel stack), and the `KCTX` block is not a
  page-table frame.

`user_syscall_round_trip` also assumes that the user's `PSTATE` at the
`svc` is an EL0t `PSTATE` with `DAIF` and `IL` clear and only `NZCV`
free (`userPState`). The state `run_user`'s `eret` enters is of this form;
that EL0 code keeps it so (EL0 writes to `DAIF` trap while
`SCTLR_EL1.UMA = 0`) is not proved and is carried as a hypothesis. The
Rust code between the halves is covered as described above.

## EL1 vector entries and handlers (`PtOs/El1*.lean`)

`__pt_sync_el1h`, `__pt_irq_el1h`, `__pt_trap_return` and the twelve
`__pt_fatal_*` handlers are proved on their words as extracted from the
same pinned ELF (`PtOs/Generated/{PtSyncEl1h,PtIrqEl1h,PtTrapReturn,PtFatal*}.lean`,
re-checked by `arm64/tests/extract.rs`). `PtOs/El1Steps.lean` (generated
by `tools/gen_el1_steps.py`, which reuses `gen_trap_steps.py`) proves
every instruction; `PtOs/El1.lean` composes them:

* `vectors_layout`: every one of the 16 entries is accounted for. Entries
  8 and 9 take the EL0 paths; every other entry is `PT_ENTRY` (`sub sp,
  sp, #0x320; stp x0, x1, [sp]; b handler`), proved to reach its handler
  (`Entered`); entry 5 (IRQ, EL1h) is `__pt_irq_el1h`; the other 13
  (`FatalEntry`: 0–4, 6, 7, 10–15) are `PT_SAVE_REST` followed by
  `PT_FATAL e` (`mov x0, sp; mov x1, #e; bl fatal_exception; b .`).
  `__pt_sync_el1h` is `PT_FATAL 4`: any synchronous exception taken at
  EL1 is fatal, by design.
* `fatal_path` (43 steps): from any fatal entry, `fatal_exception(frame,
  e)` is called with the frame (800 bytes below `SP`) holding the
  registers at the exception (`x0`–`x30`, `ELR`, `SPSR`, `FPCR`, `FPSR`,
  `q0`–`q31`), nothing else written, `PSTATE`, every system register,
  `SP_EL0`, the TLB and the SIMD&FP registers unchanged.
* `el1_sync_fatal`: a faulting instruction at EL1 (`xstep x =
  .exception`) enters entry 4 (EL1h) or 0 (EL1t), never entry 8, and
  reaches `fatal_exception` at EL1 with `I`, `F` masked and `ELR`/`SPSR`
  describing the fault.
* `fatal_spin`: if `fatal_exception` returned, the handler's `b .` would
  keep the core there for ever at EL1 (`xrun n z = .normal z` for every
  `n`); with `I`, `F` masked no interrupt is taken
  (`takeInterrupt_masked`). So **no fatal path returns to EL0**.
* `fatal_keeps`: **no fatal path touches a user's frame**: any trap frame
  or `KCTX` block outside the 800 bytes below `SP` is unchanged.
* `el1_irq_enter` (43 steps to the call of `irq_stack_top`),
  `el1_irq_dispatch`, `el1_irq_exit` (2 steps each, `mov sp, x0; bl
  irq_dispatch` and `mov sp, x19; bl irq_exit`), `el1_irq_return` (41
  steps of `__pt_trap_return`) and **`el1_irq_round_trip`**: an IRQ
  taken at EL1h (`takeInterrupt`) is handled and returns to the
  interrupted instruction with `x0`–`x30`, `q0`–`q31`, `FPCR`, `FPSR`,
  `PC`, `PSTATE` and `SP` as they were.
* `el1_paths_good`, `el1_irq_tail_good`: every piece is a
  `KStep.other`, so `Good` (and isolation) is preserved.

The proofs assume:

* **The stack** (`El1Stack`): `SP_EL1` is 16-aligned with 800 free bytes
  below it, mapped by the identity, and not a page-table frame (for
  `Good`). `PT_ENTRY` has no dedicated exception stack: a fault caused
  by a kernel stack overflow re-enters entry 4 another 800 bytes lower
  (a robustness note, not a bug under this assumption).
* **`VBAR_EL1 = __pt_vectors`** and the code in memory (as for EL0).
* **The Rust calls** (`Returns`): `irq_stack_top`, `irq_dispatch` and
  `irq_exit` return to `x30` at EL1h with `x19` and `SP` preserved,
  without writing the frame, and with the identity map still mapping the
  handler, `__pt_trap_return` and the frame. `irq_exit` may switch threads
  (through `__pt_switch`, proved in 2.4) as long as this thread comes back
  so. `el1_irq_round_trip` is stated in continuation style: for every
  number of steps a call takes, if it returns this way, the path goes on.
  These are facts about the compiled calls (registers, stack, return
  address); the translation of the Rust source (below) says what the
  calls do to the state the isolation proof is about, not how the
  compiled code returns, so it does not discharge them. For
  `irq_stack_top` and `irq_exit` the compiled code is proved directly
  (`el1_irq_round_trip_bin`, next section), and `irq_dispatch`'s and
  `schedule_impl`'s `Returns` are derived from their bytes for the runs
  that return, under A1, A2 and the contracts of their remaining callees
  (`el1_irq_round_trip_comp`, section "The calling-convention
  discipline"). That the calls return at all is not proved on the bytes;
  `irq_dispatch_total` proves it of `irq_dispatch`'s translation.
* **`fatal_exception` does not return**: now proved of its translation
  (`FatalRust.fatal_exception_no_return`, composed with `fatal_path` in
  `fatal_vector_stops`, section "The fatal-exception handler"); `fatal_spin`
  shows what would happen if it did.
* **Unreachable entries.** The model has no SError and no AArch32 state,
  so entries 3, 7, 11, 15 (SError) and 12–15 (lower EL, AArch32) are
  never taken in the model; they are proved from their first word all the
  same. The EL1 paths do not save or restore the frame's `SP_EL0`
  slot (unused at EL1).
* As before: no interrupt inside a path (entry masks `DAIF`), single core.

Findings: no bug. Entries 10 and 11 (FIQ and SError from EL0) run
`PT_ENTRY` on the `SP_EL1` that `__pt_run_user` left at the `KCTX` block,
so they write the 800 bytes below it (the scratch slot and beyond) before
calling `fatal_exception`; this is harmless since the path is fatal, but
it means the fatal frame overlaps the thread's kernel stack below `KCTX`.

## The compiled Rust calls on their bytes (`PtOs/RustCalls.lean`)

`irq_stack_top` (13 words at `0x4008bc70`) and `kernel::irq_exit` (6
words at `0x400901a0`) are extracted from the same pinned ELF
(`PtOs/Generated/{IrqStackTop,KernelIrqExit}.lean`, re-checked byte for
byte and against `llvm-objdump` by `arm64/tests/extract.rs`, which also
checks the symbol addresses of `IRQ_STACKS`, `0x40120030`, and
`schedule_impl`, `0x40089220`) and proved instruction by instruction:

* `ist_run`: with the `PerCpu` at `x0` readable and 8-aligned and its
  first 8 bytes (the id) below 4, the 8 instructions of `irq_stack_top`
  return to `x30` with `x0 = IRQ_STACKS + 16 KiB · (id + 1)`, writing
  only `x0`, `x8` and `NZCV` (`CallOut`: every other register, `SP`,
  memory, system registers, TLB, `PSTATE` but the flags, and SIMD&FP
  unchanged). `ist_panic`: otherwise `b.hi` goes to the
  `panic_bounds_check` call.
* `kx_quiet`: with the byte at `TPIDR_EL1 + 0xf1` zero, `irq_exit`
  returns to `x30` after 4 instructions, writing only `x8`.
  `kx_tail`: otherwise it tail-calls `schedule_impl` (`b`, so `x30` is
  still the caller's) with `w0 = 1`.
* `irq_stack_top_bin`, `kernel_irq_exit_bin`: the binary agrees with the
  translation (`Percpu.irq_stack_top`, `Kernel.irq_exit`): the same
  value is returned (`x0 = bv v`), the same branch is taken (panic, or
  the call of `schedule_impl(true)`), and the binary writes nothing but
  scratch registers and flags, as the translation writes no state.
* **`el1_irq_round_trip_bin`**: `el1_irq_round_trip` with the call of
  `irq_stack_top` run on its bytes (its `Returns` is proved, by
  `returns_of_call`), and the IRQ stack it selects stated; the call of
  `irq_exit` run on its bytes too, leaving as hypotheses only
  `irq_dispatch`'s `Returns` and, when `need_resched` is set,
  `schedule_impl`'s (entered with `x30` still `__pt_irq_el1h`'s return
  address, so its return is `irq_exit`'s).

Assumed, in addition:

* **Layout of `PerCpu`.** `PerCpu` is not `repr(C)`; the offsets are read
  off the compiled code and stated as hypotheses of the ties: `id` (a
  `usize`) at offset 0, `need_resched` (an `AtomicBool`, byte 0 or 1) at
  offset `0xf1`. The round trip itself only needs the id in memory below
  4 (`hid`; `PERCPU[i].id = i` at boot).
* **The code of `irq_exit` is mapped** when it is called (`KxCode`: the
  6 words and the `need_resched` byte readable through the identity map
  in the state at the call). It is a hypothesis of the continuation
  rather than of the theorem because `irq_dispatch` (assumed) runs in
  between; the `irq_stack_top` words and the `PerCpu` id are hypotheses
  of the theorem (`hist`, `hp`, `hpW`).
* The ties relate the translation's `St` to memory through those layout
  hypotheses only; the translation keeps `PerCpu` fields as state outside
  `St.mem` (as above).

### The EL0 IRQ path on the bytes (`PtOs/El0IrqBin.lean`)

`arch::user::el0_irq_leave` (22 words at `0x4008e250`,
`sched::take_user_interrupt` inlined) is extracted from the same pinned
ELF (`PtOs/Generated/El0IrqLeave.lean`, re-checked by
`arm64/tests/extract.rs`, which also checks the address of
`irq_dispatch`, `0x4008f330`) and proved instruction by instruction:

* `gm_run`, `gx_run`, `gl_run`: the glue words 44–45 (`mov sp, x0; bl
  irq_dispatch`), 46–47 (`mov sp, x19; bl irq_exit`) and 48 (`bl
  el0_irq_leave`) of `__pt_el0_irq`.
* `lv_run`: with `PerCpu::current` non-null, the 16 instructions of
  `el0_irq_leave`'s return path (`str x30, [sp, #-16]!`, `mrs x8, DAIF`,
  `msr DAIFSet, #2`, the load of `PerCpu::current`, `ldaxrb`/`stlxrb` on
  the `user_interrupt` byte with the exclusive monitor, `msr DAIF, x8`,
  `cmp`/`cset`, the pop and `ret`) return to `x30` with `w0 = 1` exactly
  when the byte was set, the byte cleared, `DAIF` restored, and only
  `x8`–`x11`, `NZCV` and the 16 bytes below `SP` written (`LvOut`);
  `lv_panic`: with `PerCpu::current` null the `cbz` goes to the
  `expect_failed` path.
* `el0_irq_leave_bin`: the binary agrees with the translation
  (`User.el0_irq_leave`): same result, the byte left encoding the
  translation's cleared `user_interrupt`.
* `el0_irq_tail`: from word 48 to user mode (`El0Back`: every register of
  the trap frame, `PC` and `PSTATE` from it, 60 steps) when the byte was
  clear, or out of `run_user` with `LEAVE_IRQ` and the `KCTX` block's
  kernel context (`El0Left`, 35 steps) when it was set.
* **`el0_irq_round_trip_bin`**: an IRQ taken at EL0 (`Trapped`, `UserRun`)
  runs `el0_irq_enter`, `irq_stack_top` on its bytes and words 44–45 to
  the call of `irq_dispatch` on this core's IRQ stack; if `irq_dispatch`
  returns (`Returns0`), words 46–47 and `irq_exit` on its bytes follow, and
  if `need_resched` is set `schedule_impl(true)` is tail-called; if it
  returns (`Returns0`), or directly otherwise, the path ends in `El0Back`
  or `El0Left`. The only hypotheses on Rust code are the two `Returns0`.

`Returns0 z z'` (what is assumed of `irq_dispatch` and `schedule_impl`
here) is `Returns` for the EL0 path: the call comes back to `x30` at EL1h
with `x19` (the `KCTX` block), `x20` (the trap frame) and `SP` as they
were, `TPIDR_EL1` still this core's `PerCpu` and `PerCpu::current` still
this thread's `Tcb` (`schedule_impl` returns only when this thread runs
again), the trap frame and the `KCTX` block unchanged, and the identity
map still mapping the code and data the path uses next (`El0Code`).

Assumed, in addition:

* **Layout** (`El0Lay`, `El0Code`): rustc's offsets read off the code,
  `PerCpu::current` (an `Option<Arc<Tcb>>`, null for `None`) at offset 8
  of `PerCpu` and `Tcb::user_interrupt` (an `AtomicBool`) at offset
  `0xc2` of the `Arc`'s allocation; the current `Tcb` non-null (the core
  has a current thread; otherwise `el0_irq_leave` panics, `lv_panic`); its
  `user_interrupt` byte in none of the trap frame, the `KCTX` block and
  the scratch slot below it, and `PerCpu::current` not in the scratch slot
  (the `Tcb` is on the heap, `PerCpu` a static, the others on the thread's
  kernel stack); and the identity map of the code, the frame, the `KCTX`
  block, the scratch slot, `PerCpu::current`, `need_resched` and the
  `user_interrupt` byte.
* **The exclusive monitor**: the model's single-core local monitor
  (`step` takes `fail = false`), so `stlxrb` succeeds on its first try
  after `ldaxrb` of the same byte. On hardware a spurious failure only
  repeats the loop.

Findings: no bug. The binary swaps the `user_interrupt` byte with an
exclusive pair (`AtomicBool::swap`), where the translation reads and
writes the field under `irq_save`; with IRQs masked on one core they
agree (`el0_irq_leave_bin`).

### The calling-convention discipline of `irq_dispatch`, `schedule_impl` and the functions they call (`PtOs/Disc.lean`, `PtOs/DiscEntry.lean`, `PtOs/DiscCalls.lean`, `PtOs/DiscEl0.lean`, `PtOs/DiscCompose.lean`, `PtOs/DiscClosure.lean`)

The compiled `irq_dispatch` (564 words at `0x4008f330`) and `schedule_impl`
(634 words at `0x40089220`) are extracted with their call closure
(`arm64-oracle closure`: 16 functions, 3,521 words, the basic blocks of
each in `PtOs/Generated/Bin/closure.cfg`; re-checked by
`arm64/tests/extract.rs`). What is proved of them, and now of every
function of the closure, is the discipline `Returns` and `Returns0` need,
not a functional simulation of their translation:

* `PtOs/Disc.lean` is an abstract interpreter for AArch64 code, proved
  sound against the model. Its abstract state at an instruction records the
  stack depth (`SP = SP₀ - d`), which registers hold which entry register's
  value, or `TPIDR_EL1`, or the entry value of `PerCpu::current`, **or a
  pointer into the function's own frame** (`SP₀ - q`, the pseudo-register
  `kFp q`; `Prot.fpx` ties it to the entry `SP`), which 8-byte stack slots
  hold which of these values (the saved callee-saved registers, spilled
  frame pointers), whether `PerCpu::current` (8 bytes at `TPIDR_EL1 + 8`)
  still holds its entry value, and (provenance, below) which registers and
  frame blocks may hold another value derived from `SP`. `tf_sound`: every
  normal `xstep` from a state the abstract state describes (`Gam`) reaches
  one its transfer describes, for every instruction the model decodes:
  data processing (`MOV Xd, Xm` copies what `x_m` holds, `ADD`/`SUB Xd,
  SP|Xn, #imm` of `SP` or a frame pointer yields a frame pointer:
  `fact_sound`), `MRS`, `MSR` of `NZCV`, `DAIF` and the timers, `MSR
  TTBR0_EL1` (A2), the `TPIDR_EL1 + imm` loads and stores of PR #52
  (`sound_cellLoad`, `sound_tp`), **loads and stores in the frame**
  (`sound_frame`, new: `LDR`/`STR` of any size, `LDP`/`STP` of X
  registers, through `SP` or a frame pointer, at a non-negative offset
  inside the live frame, aligned; the **pre-index pushes** `STR Xt, [SP,
  #-n]!` and `STP Xt, Xt2, [SP, #-n]!` and the **post-index pops** `LDR Xt,
  [SP], #n` and `LDP Xt, Xt2, [SP], #n`, proved by `sound_frameSt`,
  `sound_frameLoad`, `sound_framePrSt`, `sound_framePrLd` in the style of
  `sound_O`: a 64-bit store records the slot, a smaller one kills the
  slots it overlaps, a load of a slot restores its fact, any other load
  only forgets its target), other stores through a register at the
  instructions A1 covers, `SP ± imm`, branches, `BL`, `BLR`, `RET`;
  anything else makes the check fail. `disc_returns`: with a certificate
  that `checkList` accepts, every run from the entry that reaches the
  return address (the first time) ends with `SP`, `x19`–`x29`,
  `TPIDR_EL1` and `PerCpu::current` as at the entry, at the entry's `x30`,
  at EL1h, in the translation context, and with the kept bytes unchanged
  (`RootPost`).
* **Out-parameters** (`Fn.outs`, `killWins`, `winOk`, `InWin`): a call
  may pass a frame pointer for the callee to write `n` bytes at
  (`finish_grow`'s 24-byte `Result` from both `grow_one`s, `memcpy`'s
  7-byte destination in `make_ready`'s candidate records). The check
  requires each out-parameter to hold a frame pointer into the live frame
  with room for the window, and drops the slots the window overlaps; the
  callee's contract (`PostC.stk`) promises the caller's frame unchanged
  outside the windows. `gam_after` (the refinement's soundness): every slot
  the check keeps lies outside every window, so the callee's contract
  preserves it. A frame pointer passed otherwise (an in-parameter:
  `memcpy`'s source, the panic sinks' arguments) is covered by the same
  contract: the callee may write no byte of the caller's frame.
* **Provenance**, checked, not used by the soundness proof (the model has
  no provenance): the frame pointers the abstract state knows are part of
  the proved domain above; `AS.sp` over-approximates the other values
  derived from `SP` (data processing that reads `SP`, a frame pointer or
  such a value, other than `MOV` and `ADD`/`SUB #imm`; a load from frame
  bytes that may hold one), registers and 8-byte frame blocks. The check
  requires that no store goes through such a value (stores through frame
  pointers are frame stores, proved exactly), that no such value and no
  frame pointer is stored outside the frame, that no argument register
  `x0`–`x8` holds such a value at a call that returns, and that no result
  register `x0`–`x7` holds such a value or a frame pointer at `RET` or a
  tail call. The refinement over PR #52 is what the callees need and
  AAPCS64 allows: frame pointers may be passed to callees (as above),
  loads may go through an unknown `SP`-derived value (`make_ready` loads
  through a `csel` of two frame pointers; a load changes no memory),
  scratch registers `x9`–`x15` and the caller's view of `x8` may hold such
  values at calls and `x8`–`x18` at `RET` (no callee or caller reads them
  as arguments or results), and the propagation through data processing
  follows each instruction's source registers (`srcRegs`, a table over the
  decoded instruction; PR #52 tainted every result while any register was
  tainted, which rejects any function holding a frame pointer in a
  callee-saved register). The check is evidence for A1 (a store through a
  pointer the function did not derive from its own `SP` misses its frame),
  not part of the proof.
* `PtOs/Generated/Disc/*.lean` are the certificates of all 16 functions,
  generated by `tools/gen_disc.py` (a fixpoint of the same transfer over the
  code, callees first) and checked by evaluation, one theorem per chunk of
  40 instructions: 3,504 instructions reachable of 3,521 (the others
  alignment padding). Each function's stack bound covers the frames of
  the calls it makes (`Fn.dc`, checked at each call: `a.d + dc ≤ D`):
  `irq_dispatch` 672 bytes (its own 192), `schedule_impl` 368 (96),
  `make_ready` 480, `finish_switch` 304, `grow` 272, the `grow_one`s 240,
  `finish_grow` 176, `drop_slow` 144, `deallocate`, `remove` and
  `pop_where` 96, `allocate_first_fit` 16, the `memmove`s and `memcpy` 0.
  They list the stores A1 is assumed of (210 in all: `irq_dispatch` 35,
  `schedule_impl` 43, `compiler_builtins`' `memmove` 24, `finish_switch` 23, `finish_grow` 17,
  `deallocate` 15, `drop_slow` 13, `make_ready` 12, `memcpy` 12,
  `allocate_first_fit` 11, `remove` 2, `grow` and both `grow_one`s 1 each,
  `pop_where` and the `memmove` stub, a tail call, none).
* **Composition** (`PtOs/DiscCompose.lean`, `PtOs/Generated/Disc/Closure.lean`):
  a call of a checked function discharges its contract (`CalleeI`) in the
  caller, for every caller and every activation (`kidCall_of_obl`,
  `kidTail_of_obl`), under the **obligations of the call** (`Obl`): the
  callee's own A1 and A2, on its own steps until it returns (`AlongTo`),
  against its own protected set: its stack (inside the caller's, by the
  stack bounds), **the caller's kept bytes and the caller's frame outside
  the out-parameters of the call** (`keepIn`), `PerCpu::current` and `X`;
  and the obligations of the calls it makes, recursively, or the contracts
  of those that are not checked (`Kids`). Nothing of the callee's own
  discipline is lost: its A1 is narrowed to its own stores, against the
  larger protected set, and is part of the composed obligation. Each
  activation avoids the return addresses of the calls it runs in (`avIn`;
  `CalleeI.away` now takes that set), which the descendant ranges of each
  function (`Desc`) separate from its code; the code of the closure is
  mapped in every context (`CodeAll`). The facts of each of the 27 call
  edges (the callee returns, is not the switch, its stack bound, the
  ranges) are checked by evaluation.
* `post_of_disc` instantiates the discipline for a call entered in `z`
  (`CallEntry`: the layout `Lay`, the context `GC`, the contracts;
  `CallSafe`: A1 and A2 along the run). `returns_of_disc`,
  `irq_dispatch_returns`, `schedule_impl_returns` (`PtOs/DiscCalls.lean`):
  every run of the call that reaches its return address comes back as
  `Returns` says. `returns0_of_disc` (`PtOs/DiscEl0.lean`): the same for
  `Returns0`. **`callEntry_of_root`** (`PtOs/DiscClosure.lean`): `CallEntry`
  from `RootEntry`, which replaces the contracts of the calls by their
  composed obligations, given the return address outside the closure's
  code and the closure's code mapped (`H1c`, `H0c`).
* **`el1_irq_round_trip_comp`**, **`el0_irq_round_trip_comp`**: both IRQ
  round trips with `irq_dispatch`, `schedule_impl` and every function they
  call on their bytes (`DispatchRoot`, `ScheduleRoot`). The PR #52 forms
  (`el1_irq_round_trip_disc`, `el0_irq_round_trip_disc`, under contracts
  for every callee) remain.

Assumed:

* **A1** (`BodySafe`, on each function's own steps, at the stores its
  certificate lists, exactly the stores through a register that is neither
  `SP` nor a frame pointer and are not `TPIDR_EL1 + imm` stores into the
  `PerCpu`): such a store changes no protected byte: the function's stack,
  the kept bytes (the trap frame, on the EL0 path also the `KCTX` block,
  and for a callee **its callers' frames outside the out-parameters**),
  `PerCpu::current`, and `X` (the code, the page tables). This is Rust's
  memory safety for references that are not to the function's own locals
  or to this core's `PerCpu` fields; for a callee, that a pointer it was
  passed reaches into its caller's frame only within an out-parameter. 210
  listed stores (`irq_dispatch` 35, `schedule_impl` 43, the callees 132),
  each its function's narrowed obligation.
* **A2** (`BodySafe`): `schedule_impl`'s two `msr ttbr0_el1` keep the
  translation context the rest of the call needs (`GC`). No callee writes
  `TTBR0_EL1`.
* **The remaining contracts** (`Kids`' `none` branch): every callee of the
  closure is checked and composed except
  - **`__pt_switch`** (from `schedule_impl`): the switch contract, the call
    returning when another thread switches back to this one, with this
    thread's registers and stack as it left them and `PerCpu::current` set
    to this thread's `Arc<Tcb>`. Its bytes are proved (`pt_switch`,
    `pt_switch_accepted`): it saves this thread's context and loads the
    next one's, so its "return" is another thread's switch; composing it
    needs the threads that run meanwhile (item 11), not a run of one
    function;
  - **the UART handler** behind `irq_dispatch`'s `blr x19` (an indirect
    call into the console's registered handler);
  - **the drop glue of the thread's entry closure** behind
    `Arc<Tcb>::drop_slow`'s `blr x8` (`Tcb::start`, an `Option<Box<dyn
    FnOnce() + Send>>`, dropped through its vtable when a `Tcb` whose
    closure never ran is freed): an indirect call to code the closure's
    type decides, outside the closure;
  - **the sinks** (`core::panicking::{panic, panic_fmt,
    panic_bounds_check}`, `option::expect_failed`, `result::unwrap_failed`,
    `raw_vec::handle_error`): they must never return.
  Each returns (if it does) per AAPCS64 without writing the caller's frame
  (no out-parameter is passed to any of them), the kept bytes,
  `TPIDR_EL1` or `PerCpu::current` (except the switch, as above), and
  stays away from the return addresses of the calls it runs in.
* **The out-parameter windows** (`OUTS` in `tools/gen_disc.py`, read off
  the code): a wrong entry cannot make a wrong theorem, only a callee's
  narrowed A1 false.
* **The entry context** (`GC`) and **layout** (`Lay`): as in PR #52, with
  the stack bound now covering the callees' frames (672 bytes below the
  IRQ stack top for `irq_dispatch`, 368 below the kernel stack's `SP` for
  `schedule_impl`) and the closure's code mapped; the return address
  outside the closure's code.

Not proved by this: that the calls return at all (partial correctness:
runs that fault or loop, the GIC answering forever, are not covered), the
functional agreement of the bytes with the translation
(`Generated/Irq.lean`, `Generated/Schedule.lean`), and what the remaining
contracts assume.

Findings: no discipline violation in any of the 16 functions: each
restores `SP` and every callee-saved register on every path to `ret` and
every tail call, stores to its frame only inside it, never writes
`TPIDR_EL1`, returns with `PerCpu::current` as it found it (`make_ready` and
`finish_switch` read the `PerCpu` through `TPIDR_EL1` too; `schedule_impl`'s
writes are those PR #52 found), and passes
pointers into its frame only as the out- and in-parameters above, never
returning one or storing one outside the frame. The callees' frame
idioms are now modelled: the pre-index push of `x30` (and of `x29`/`x30`
in `VecDeque::remove`) and the post-index pops, sub-word stores and loads
in the frame (`make_ready`'s candidate records), frame pointers kept in
callee-saved registers across calls (`make_ready`'s `x26`) and spilled to
the frame (`[sp, #0x8]`, `[sp, #0x10]`), and `allocate_first_fit`'s `mov
x10, sp; str x8, [x10]`. No pt-os bug was found.

## The Rust code of the exception paths (`PtOs/El1Rust.lean`)

The Rust functions the vectors call, and those they call in turn, are
translated by `basalt-rust` from their SHA-256-pinned sources (units
`ptos-arch`, `ptos-percpu`, `ptos-sched`, `ptos-user`, `ptos-kernel`;
`PtOs/Generated/{Arch,Percpu,Sched,User,Kernel}.lean`) and proved to be
steps the isolation theorem accepts. The call graph from the vectors:

| Called from | Function | Calls | Status |
|---|---|---|---|
| `__pt_el0_irq`, `__pt_irq_el1h` | `irq_stack_top` (`sched/percpu.rs`) | `this_cpu` | translated; pure |
| both | `irq_dispatch` (`kernel.rs`) | `PANICKED`, `platform::dispatch_irqs` (GIC driver), `on_tick` (timer, `wake_expired`, `wake`, `make_ready`, `select_cpu`, `kick`), `heartbeat`, `console::uart_irq` | translated (unit `ptos-irq`, `PtOs/IrqRust.lean`) but `console::uart_irq`, a parameter |
| both | `irq_exit` (`kernel.rs`) | `sched::irq_exit`: `this_cpu`, `schedule_impl(true)` | translated; `schedule_impl` translated separately (next section) |
| `__pt_el0_irq` | `el0_irq_leave` (`arch/user.rs`) | `take_user_interrupt`: `with_current`, `irq_save`, `irq_restore` | translated |
| `__pt_fatal_*` | `fatal_exception` (`arch/vectors.rs`) | `exception_class`, `cpu_id`, `core::fmt` (a parameter), `PanicWriter::write_str` (a parameter), `fatal_stop`: `panic_blink`, `arch::halt` (a parameter) | translated (unit `ptos-fatal`, `PtOs/FatalRust.lean`) |
| `process_main` (after `LEAVE_SYNC`) | `syscall::dispatch` (`os/src/syscall.rs`) | the whole `os` crate (`Arc<Process>`, `Vec`, `String`, VFS, pipes) | translated (unit `ptos-mm`: `os/src/syscall.rs` and `os/src/mm.rs`; `PtOs/Syscall*.lean`, `PtOs/MmRust.lean`); `process::spawn`, `setup_stack`, `wait_child` and the drop of an `Arc<Process>` are translated too (`PtOs/ProcDrop.lean`, `WaitRust.lean`, `SpawnRust.lean`); the VFS, pipes, console and the rest of the process table are parameters (`KOnly` and the process table's contracts) |
| `process_main` | `set_address_space` (`sched/mod.rs`) | `load_ttbr0`, `mmu::kernel_ttbr0`, `mmu::set_ttbr0` | translated |

What the proofs say (`σ` the abstract state, `s` the ARM64 state):

* `irq_stack_top_ok`: with `PerCpu.id < MAX_CPUS` and the stack array
  below `2^64`, `irq_stack_top(pcpu)` returns `IRQ_STACKS + 16 KiB ·
  (id + 1)` and changes nothing; `irq_stack_top_panic`: it panics
  otherwise.
* `el0_irq_leave_ok`: `el0_irq_leave()` returns the current thread's
  `user_interrupt` flag, clears it, and logs `msr daifset, #2; msr daif,
  x` (the `DAIF` it found); nothing else. `el0_irq_leave_steps`: on the
  machine that is a run of accepted `Steps` from `s`.
* `load_ttbr0_ok`, `set_address_space_ok`: every `msr ttbr0_el1` they
  issue is the kernel's `TTBR0` (`kernel_ttbr0_ok`, from `BOOT_L1` being
  `σ.K.l1f`) or the argument, if the argument is `0` or a `TTBR0` the
  isolation theorem accepts (`TtbrArg`); `ttbr0_ok` proves that
  `AddressSpace::ttbr0` of a live address space (`Mmu.Handle`) is one.
  `set_address_space_tcb`: the thread's saved `ttbr0` stays such a value.
  `set_address_space_steps`: the call is a run of accepted `Steps` that
  keeps `Mmu.Rel`, so the refinement theorems of `mmu.rs` apply after it.
* `irq_exit_cases`, `irq_exit_quiet`: `irq_exit()` changes nothing if the
  core's `need_resched` is clear, and is one call of `schedule_impl(true)`
  otherwise. `irq_exit_sched`/`irq_exit_steps`: if that call is accepted
  (`SchedOk`), so is `irq_exit()`, on the machine with `Mmu.Rel` kept.
* `schedOk_rel`, `accepted_steps`: an accepted call (`SchedOk`: its
  instructions are `InsOk`, it writes no byte of a `Protected` frame, it
  leaves the frame and ASID allocators alone) is `Steps σ s σ s'` with
  `s'` the machine after its instructions and memory writes.

Assumed, beyond the translator's trusted base (`rust/README.md`, which
now includes objects and atomics, items 11 and 12):

* **Objects are not page tables.** The fields of `PerCpu` and `Tcb` the
  translation models (`id`, `current`, `need_resched`, `ttbr0`;
  `user_interrupt`, `ttbr0`) are state outside `St.mem`. `PERCPU` is a
  `static` of the kernel image and `Tcb`s are on the kernel heap, neither
  of which is a frame of the allocator's pool, so writing them is
  `KStep.other`; this is assumed, not proved (no memory layout of
  objects is modelled).
* **Single core, or the accesses the `SAFETY` comments promise.** The
  `PerCpu` of `TPIDR_EL1` is this core's (set at boot), `current` is
  read only on its own core with IRQs masked, and atomic accesses are
  indivisible; `Ordering` is ignored.
* **`TPIDR_EL1`** holds a non-null, 8-aligned address (`this_cpu_ok`
  needs it) for the whole run; `irq_stack_top_ok` needs the core's `id`
  below `MAX_CPUS` (`PERCPU[i].id = i`).
* **`DAIF`.** `St.daif` is what `mrs daif` reads, kept up to date by the
  `msr daif*` the translated code issues; that it agrees with the
  machine's `PSTATE.{D,A,I,F}` (which the vectors and `eret` also change)
  is not proved. `Rust.Arm` proves the writes' effect on the model.
* **`schedule_impl`** is a parameter here: `irq_exit_sched` assumes its
  call is `SchedOk`. That hypothesis is discharged for the translated
  `schedule_impl` in `PtOs/SchedRust.lean` (`irq_exit_steps_sched`,
  next section), under the switch contract `SwitchOk` stated there.
* **Callers of `set_address_space`** pass a live address space's `TTBR0`
  and switch back to 0 before dropping it (its `# Safety`;
  `process_main` and `exit_process` in `os/src/process.rs` do). The
  proofs take `TtbrArg σ v` as a hypothesis, and `TcbTtbrOk` must be
  re-established when `σ` destroys an address space, by that caller
  contract.
* **`irq_dispatch`** is no longer assumed `KStep.other`: it is
  translated and proved accepted (section "The interrupt dispatch").
  What remains of the assumption is its UART path, `console::uart_irq`
  (not translated: the PL011's MMIO and the receive handler the `os`
  crate registers, a function pointer), a parameter whose calls are
  assumed `Kept` (`UartOk`: no TTBR0 write, no memory written, device
  accesses below RAM, `need_resched` not cleared, the cores' ids and
  current threads unchanged).
* **`fatal_exception`** is no longer assumed: it is translated and proved
  to stop without writing memory or `TTBR0` (section "The fatal-exception
  handler"). What remains is its console, `PanicWriter::write_str`
  (`ConsoleOk`), and that `core::fmt` hands it the formatted text (any
  formatter: a parameter).
* **`syscall::dispatch`**: it is translated and proved a run of accepted
  steps keeping `Mmu.Rel` (`dispatch_done`, section "The system call
  layer"), and its memory functions too (section "The memory system calls"): `Mm::map_region`/`sbrk`
  change page tables only through `map`/`unmap` of the calling process's
  address space and never write `TTBR0`, the user copies touch only the
  calling process's frames, `Mm::new` is `new_refines`, and the exit
  sequence (`set_address_space(0)`, the `Mm`'s drop) is `drop_refines`
  and keeps `TcbTtbrOk`. What is still assumed of `dispatch` is listed
  there: that the `os` crate reaches page tables and user memory only
  through `Mm`'s methods (Rust's privacy and memory safety of its safe
  code; its only `unsafe` blocks are `mm.rs`'s two copies and
  `process.rs`'s two `set_address_space` calls), that the composition
  in `process_main`/`exit_process` around them is as described (`spawn`,
  `setup_stack`, `wait_child`, `elf::load`, `read_u64` and `read_cstr`
  are translated and proved, "The memory system calls" and "Process
  creation and reaping"), and that it writes the frame only as
  `process_main` does (`RunArg`).

Findings:

* `fatal_exception` did not call `stop_other_cpus()` and trusted an unset
  `TPIDR_EL1` at boot: both fixed in pt-os 95dd5b8, recorded under
  "Findings about pt-os".
* No other bug in the translated code. `load_ttbr0` skips the write when
  the core's cached `ttbr0` is the value asked for; that is right because
  `mmu::set_ttbr0` is called only from `load_ttbr0`, which updates the
  cache with it, and boot loads the kernel tables, which the initial
  cache value 0 stands for: the cache always names what the register
  holds.

## The fatal-exception handler (`PtOs/FatalRust.lean`)

`fatal_exception` (`src/arch/vectors.rs:468-542`), the Rust function
the twelve `__pt_fatal_*` handlers call, is translated by `basalt-rust`
from its SHA-256-pinned source with what it calls on `virt` (unit
`ptos-fatal`, `PtOs/Generated/Fatal.lean`, from `arch/vectors.rs`,
`arch/mod.rs`, `kernel.rs`, `platform/mod.rs`, `platform/virt.rs`,
`sched/percpu.rs` and `console.rs`): `kernel::stop_other_cpus` (`PANICKED`,
a field of the state; the `PERCPU` array's addresses, a field of the
context; `platform::send_resched_ipi`, the primitive `Rust.sendReschedIpi`,
a GIC write that changes nothing the model holds), `exception_class` and `KINDS`,
`arch::cpu_id` (`mrs mpidr_el1`), `kernel::fatal_stop` (without the
`semihosting` feature) and `platform::panic_blink`, which calls
`arch::halt`. Its nine `writeln!`s into `console::PanicWriter` are
`Rust.writeFmt` (`rust/README.md`, "Formatted output"): `core::fmt` is a
parameter, the formatter `core_fmt` (any function from the format string
and the arguments to the strings handed to `write_str`), and so is
`PanicWriter::write_str` (`UART.puts`: the PL011's polled transmit,
without the console's lock). `arch::halt` (`msr daifset, #0xf`, then `wfe`
for ever) is a parameter too, which the theorems instantiate with
`Rust.halt` (`haltSt`). The trap frame and `PerCpu` are objects, read only.

`Quiet` (memory of the translation unchanged, no `msr ttbr0_el1`) is as
before pt-os 95dd5b8: it constrains `mem` and the instruction log only, so
it admits the `PANICKED` store as it admits changes of the objects' fields
(kernel objects, not memory: `rust/README.md`, trusted base item 11). The
lemmas about the handler's paths are stated for any relation the console
keeps (`Keeps`), and instantiated with `Quiet` and with `QuietP` (`Quiet`
and `PANICKED` stays set).

Proved (`σ` the abstract state):

* `writeFmt_quiet`: a `writeln!` into a console whose `write_str` is
  quiet (`ConsoleOk`: every call returns, writes no memory of the
  translation and executes no `msr ttbr0_el1`) is quiet, whatever the
  formatter.
* `stop_other_cpus_eq`: `stop_other_cpus()` returns the state with
  `PANICKED` set and nothing else changed (its IPIs are device writes).
* **`fatal_exception_stops`** (statement unchanged by pt-os 95dd5b8): for
  every formatter, every quiet console
  and every `halt`, `fatal_exception(frame, kind)` is `halt` run on a state
  `Quiet` from the one it started in (`Tail`): `stop_other_cpus()`, then every path through it
  (every exception class and kind, the SError syndrome's branches, with
  and without `TPIDR_EL1`, the 16 lines of the register dump) returns to
  the call of `halt` in `panic_blink`, with no panic and no undefined
  behaviour, writing no memory of the translation and no `TTBR0`; its own
  code changes no object either (it only reads the frame, `ESR_EL1`, `FAR_EL1`,
  `MPIDR_EL1`, `TPIDR_EL1` and this core's `PerCpu`). Its hypotheses:
  `TPIDR_EL1` 8-aligned (0, or the core's `PerCpu`) and the frame's 800
  bytes not wrapping (only the debug build's overflow check of
  `frame + TRAP_FRAME_SIZE` needs it).
* `fatal_exception_panicked`: with a console that also leaves `PANICKED`
  alone (`ConsoleKeepsPanicked`, an extra hypothesis of this theorem only),
  `PANICKED` is set in the state `halt` runs on.
* **`fatal_exception_no_return`**: with `arch::halt` as it is, the outcome
  of `fatal_exception` is `.panic`, the end of the run: it never returns to
  the stub's `bl` (and `fatal_exception_returns`: for any `halt`, it
  returns only if `halt` does).
* `fatal_stub_relF`: the stub's only memory writes are the trap frame's
  800 bytes; on a kernel stack (no protected frame, no frame the model has
  free) the stub is one `KStep.other` and keeps `Mmu.RelF`, with the
  page-table code's memory updated by the frame's bytes (`frameSt`).
  `quiet_relF`: a `Quiet` run from a machine state whose memory is the
  translation's is `Steps` with the same abstract state keeping
  `Mmu.RelF`.
* **`fatal_vector_stops`**: from the first instruction of any fatal
  vector entry (`FatalEntry e`, the entries but 5, 8 and 9), at EL1 with
  the frame on a kernel stack and `Mmu.RelF` holding: the stub (on its
  bytes, `fatal_path`) reaches the call of `fatal_exception(SP - 800, e)`
  by `Steps` with the same abstract state, keeping `Mmu.RelF` (so `Good`);
  `fatal_exception`, with the context the machine gives (`Link`: the
  `ESR_EL1`, `FAR_EL1`, `TPIDR_EL1` and `MPIDR_EL1` the stub left), runs
  from there to `halt` by `Steps` with the same abstract state, keeping
  `Mmu.RelF`; with `arch::halt` its outcome is `.panic`. A fault inside the
  kernel (`el1_sync_fatal`: any synchronous exception at EL1 enters such
  an entry) stops it rather than returning to user code, through the Rust
  code too.

Assumed, beyond the translator's trusted base (`rust/README.md`, items 11,
17 and 31):

* **The console** (`ConsoleOk`): `PanicWriter::write_str` returns, writes
  no memory of the model and no `TTBR0` (its accesses are the PL011's MMIO
  registers, hardware assumption 8). A console that never drains (`putc`
  waits for room in the transmit FIFO) does not return either, which is
  still a stop; the theorem covers the console that does.
* **The formatter** is a parameter: the theorems hold for every function
  from the format string and the arguments to the strings `write_str` is
  given, `core::fmt` included (which formats integers and strings without
  failing or panicking).
* **`TPIDR_EL1` is 8-aligned** when the handler runs: 0 or this core's
  `PerCpu` (0 at boot is proved since pt-os 95dd5b8, `BootPost.tpidr`; see
  "Findings about pt-os" for why it stays a hypothesis), and `ESR_EL1`,
  `FAR_EL1`, `MPIDR_EL1` fixed for the run (item 31 of the trusted base).
* **`arch::halt` stops the core** (`Rust.halt`), and the stack frames of
  the compiled `fatal_exception` (below the trap frame, on the same kernel
  stack) are what item 11 says of every translated call: outside the
  protected frames.

Findings: `fatal_exception` did not call `stop_other_cpus()`, and it
trusted `TPIDR_EL1` to be 0 before `init_this_cpu`, which nothing
guaranteed; both are fixed in pt-os 95dd5b8 (PR #3, "Findings about
pt-os"). No other bug.

## The scheduler core (`PtOs/SchedRust.lean`)

`schedule_impl` and everything it calls but the context switch are
translated by `basalt-rust` (unit `ptos-schedule`,
`PtOs/Generated/Schedule.lean`) from six SHA-256-pinned files:
`sched/mod.rs` (`schedule_impl`, `schedule`, `pick_next`,
`try_steal_work`, `publish_current`, `should_preempt`, `maybe_preempt`,
`kick`, `finish_switch`, `reap`, `load_ttbr0`, `Tcb::{priority,
set_state, allowed_on}`), `sched/runqueue.rs` (`RunQueue::{push,
pop_where}`, `band`), `sched/percpu.rs` (`this_cpu`, `PERCPU`),
`mem/stack.rs` (`Stack::{layout, canary_ok}`, `StackPool::release`),
`arch/timer.rs` (`counter`) and `arch/mod.rs` (`irq_save`,
`irq_restore`, `irqs_enabled`), with `arch/mmu.rs`'s `set_ttbr0` and
`kernel_ttbr0` from the `ptos-mmu` unit. The model (`rust/README.md`,
`rust/Rust/Std.lean`):

* `Arc<Tcb>` is the `Tcb`'s address with its strong count in
  `St.Tcb_strong`: `clone` adds one, a drop takes one and frees the `Tcb`
  at zero (logged in `St.heap.frees`), `into_raw`/`from_raw` keep it;
  any of them on a freed `Tcb` is `.ub`.
* A run queue is an array of four lists (`BANDS`), one per priority
  band; `push_back` may fail to allocate (`St.heap.fails`), which aborts
  (`.panic`).
* `switch_context(prev_sp, next_sp, handoff)` is a parameter
  (`sw`), the `__pt_switch` of `PtOs/Switch.lean`.
* `CNTPCT_EL0` (`counter`, after an `isb`) is a context value, as
  `TPIDR_EL1`.
* `send_resched_ipi` (`kick`) is the primitive `Rust.sendReschedIpi`,
  which changes nothing modelled.

What is proved (`Kept σ st₀ st`: from `st₀` to `st` the instructions
logged are `InsOk` and the Rust memory changed outside the protected
frames only (`Accepted`), the frame and ASID allocators are unchanged,
and every thread's saved `ttbr0` is 0 or a live address space's
(`TcbOk`, the `TcbTtbrOk` of `El1Rust`)):

* `schedule_impl_kept`: with `BOOT_L1` the kernel's L1 frame, `TcbOk`
  on entry and a `switch_context` satisfying `SwitchOk`, every run of
  `schedule_impl(preempting)` that returns (`.ok`), for both values of
  `preempting`, is `Kept`. One lemma per function (`pop_where_kept`,
  `pick_next_kept`, `finish_switch_kept`, `load_ttbr0_kept`, ...), with
  loop invariants for `pop_where`'s band loop and `position` scan and
  `try_steal_work`'s loop over the cores.
* `schedOf_true`, `schedOf_false`: on `PtOs.Generated.Sched`'s state
  (`schedOf c sw x`: the translation run on that state extended with the
  scheduler fields `x`), `schedule_impl(true)` and `schedule_impl(false)`
  are `SchedOk`, and keep `TcbTtbrOk` (`schedOf_ok`).
* `schedule_impl_tcb`: the scheduler keeps `TcbTtbrOk`.
* `schedule_impl_ttbr0`: **a destroyed address space is never switched
  to**: every `msr ttbr0_el1` from the call to its return writes the
  kernel's `TTBR0` or that of an address space live in `σ` (`TtbrOk`).
  The one `schedule_impl` itself issues is `load_ttbr0(next.ttbr0)`,
  accepted because of `TcbOk`.
* `reap_frees`: **reaping frees only the dead thread's own blocks**:
  `reap(t)` empties `t`'s stack slot and no other thread's, changes no
  other object's count, and the blocks it frees are `t`'s stack (when
  `StackPool::release` does not keep it for reuse) and `t`'s `Tcb` (when
  that was the last reference). `finish_switch` reaps only the thread
  that switched out, and only if it is `Dead`.
* `pt_switch_accepted`: the 43 steps of `__pt_switch` keep `TTBR0` and
  change no protected byte, if the bytes they write (the outgoing frame
  and `*prev_sp`, `swW`) are outside the protected frames.
* `irq_exit_steps_sched`: **`irq_exit_steps` with its `SchedOk`
  hypothesis discharged**: `irq_exit()` calling the translated
  `schedule_impl(true)` is a run of accepted `Steps` that keeps
  `Mmu.Rel`, given `SwitchOk`, `TcbTtbrOk` and the two translations
  sharing the `mmu` context.

Assumed:

* **The switch contract, `SwitchOk σ sw`.** A call of
  `switch_context`, as the calling thread sees it (from its switch out to
  its switch back in), is `Kept` from a state with `TcbOk`: the switch
  itself (`pt_switch_accepted`, given the next assumption) and whatever
  the core runs until it switches back (other threads' kernel code, item
  11; their `set_address_space` calls keep `TcbOk` by
  `set_address_space_tcb`) are accepted and leave the frame and ASID
  allocators alone. That last part is the same assumption
  `irq_exit_sched` made of all of `schedule_impl`, narrowed to what
  happens while this thread is switched out. What `switch_context`
  returns (the `handoff` of whichever thread switched back to this one)
  is unconstrained.
* **The kernel heap** (`rust/README.md` item 13). The `Tcb`s, the thread
  stacks and the run queues' buffers are blocks the allocator returned,
  in the kernel heap, disjoint from page-table frames and user frames;
  `PERCPU` and `STACKS` are `static`s of the kernel image. Their
  contents are modelled as object fields and lists, not as bytes of
  `St.mem`, so writing them is `KStep.other`. In particular the bytes
  `__pt_switch` writes (a kernel stack and a `Tcb`'s `saved_sp`) are not
  protected: the hypothesis `hw` of `pt_switch_accepted`. None of this is
  proved (there is no model of the allocator's addresses).
* **Locks.** `PerCpu::rq`'s `IrqSpinLock` gives exclusive access, and
  `Tcb` fields under the `on_cpu`/`state` protocol are touched by one
  core at a time (the `SAFETY` comments); its IRQ masking is not
  modelled. Atomic `Ordering`s are ignored (item 11 of the translator's
  base).
* **`send_resched_ipi`** writes only the interrupt controller (GIC
  `GICD_SGIR` on `virt`, the BCM2836 mailboxes on `rpi`), MMIO outside
  the model's memory.
* **The `Tcb` drop.** When the last `Arc<Tcb>` is dropped the model logs
  the `Tcb`'s block as freed; what the `Tcb` owns (its `name` string, its
  `start` closure) is freed with it by `Tcb`'s drop glue and is not
  logged.
* **Total correctness: proved under stated conditions**
  (`PtOs/SchedTotal.lean`, section "Total correctness"):
  `schedule_impl_total` proves that `schedule_impl` does not panic
  (`expect("no current thread")`, the canary check, a failed allocation,
  an index, a shift, the `debug_assert!`) or hit undefined behaviour (an
  `Arc` operation on a freed `Tcb`), given `SInv` and `SwitchTotal`; the
  conditions that are pt-os invariants are stated, not proved (listed
  there).

Not proved:

* **A functional simulation of `schedule_impl`'s bytes against its
  translation.** Its `Returns` on the bytes, for the runs that return, is
  now derived (section "The calling-convention discipline"), but not that
  the bytes compute what the translation computes. `schedule_impl` is 2,536
  bytes (634 instructions) at `0x40089220`, with `pick_next`, `kick`,
  `reap` and the lock code inlined; it calls `finish_switch` (992 bytes
  at `0x40088d70`), the `pop_where` instance for `try_steal_work` (884
  bytes at `0x4008d0d0`), `__pt_switch`, the allocator (`VecDeque` growth,
  `dealloc`), `Arc::drop_slow` and the panic paths. Proving it would need
  the compiled layouts of `Tcb`, `PerCpu`, `RunQueue` and `StackPool`
  (to tie bytes to the translation's fields, as `RustCalls.lean` does
  for two `PerCpu` fields), the allocator on its bytes, and an argument
  across the switch: the call returns only after other threads ran.
* That the other threads' code is accepted (`SwitchOk`'s second half,
  item 11).

Findings:

* No bug found in the translated code. `reap` takes the stack out of the
  `Tcb` before the last `Arc` is dropped, which matters: `Stack` has no
  `Drop`, so a `Tcb` freed with its `stack` still `Some` would leak the
  stack's block (no path through the scheduler does that).

## The interrupt dispatch (`PtOs/IrqRust.lean`)

`irq_dispatch` (`kernel.rs:220-244`) and what it calls on the timer and
GIC paths of the QEMU `virt` board (the pinned ELF's: GICv2, the EL1
physical timer) are translated by `basalt-rust` (unit `ptos-irq`,
`PtOs/Generated/Irq.lean`) from ten SHA-256-pinned files: `kernel.rs`
(`irq_dispatch`, its closure, `PANICKED`, `STRAY_IRQS`),
`platform/mod.rs` (`Irq`), `platform/virt.rs` (`dispatch_irqs`,
`heartbeat`), `platform/gic.rs` (`rd`, `wr`, `ack`, `eoi`),
`sched/mod.rs` (`on_tick`, `wake`, `make_ready`, `select_cpu`,
`should_preempt`, `kick`, `Tcb::priority`), `sched/sleep.rs`
(`wake_expired`, `SLEEPERS`, `EARLIEST`), `sched/percpu.rs`,
`sched/runqueue.rs`, `arch/timer.rs` (`counter`, `set_deadline`) and
`arch/mod.rs` (`irq_save`, `irq_restore`). The model (`rust/README.md`):

* the GIC's registers are MMIO (`Rust.mmioRead32`/`mmioWrite32` on
  `St.dev`): a read returns the run's next value for that register, a
  write is logged, neither touches memory; the physical counter is a
  device read too (each read the next value);
* `dispatch_irqs`'s `while let Some(iar) = gic::ack()` runs under the
  measure "MMIO reads left before the run's bound" (`Rust.Dev.left`);
* the timer's `msr cntp_cval_el0`/`msr cntp_ctl_el0` are instructions of
  the log with the ARM64 model's meaning (`Rust.Arm.msrCntpCval_exec`);
* `arch::halt()` ends the run (`Rust.halt`); `send_resched_ipi` changes
  nothing modelled (as in "The scheduler core");
* `console::uart_irq` is a parameter.

What is proved:

* `irq_dispatch_kept` (one lemma per function, `select_cpu_kept`,
  `make_ready_kept`, `wake_kept`, `wake_expired_kept`, `on_tick_kept`,
  `dispatch_irqs_kept`, ...): every run of `irq_dispatch()` that returns
  is `Kept`: its instructions are `DAIF` writes, the timer writes and
  barriers, **no TTBR0 write**; it **changes no byte of memory**; its
  device accesses are below RAM (the GIC path's: reads of `GICC_IAR` at
  `0x0801_000c` and writes of `GICC_EOIR` at `0x0801_0010` only,
  `ack_spec`, `eoi_spec`); the cores' ids and current threads are
  unchanged and **`need_resched` is never cleared** (`kick`, the
  reschedule IPI and the tick only set it). Given that of `uart_irq`
  (`UartOk`).
* `irq_dispatch_accepted`, `irq_dispatch_steps`: the call is `Accepted`
  in every abstract state, and on the machine a run of `Steps` keeping
  the abstract state. `irq_dispatch_rel`: from a state in `Mmu.Rel` with
  the scheduler's state it keeps `Mmu.Rel`. This discharges
  `irq_dispatch`'s `KStep.other` assumption (item 11) for its timer and
  GIC paths.
* `dev_not_protected`: every address `Kept` lets a device access touch
  (below `0x4000_0000`) is in no protected frame and in no frame any
  process owns, under `Mmu.Rel` with `virt`'s `RAM_START` and the
  kernel's tables in RAM (`bootK`'s frames `0x40118`-`0x4011a`).
* `irq_dispatch_sched`, `irq_dispatch_exit`, `irq_dispatch_exit_steps`:
  **`irq_dispatch(); irq_exit()` compose**: on `PtOs.Generated.Sched`'s
  state (`toSched`, `Agree`), `irq_dispatch` is `SchedOk`, keeps
  `TcbTtbrOk`, leaves the cores' ids and current threads, and never
  clears `need_resched`; followed by `irq_exit` with the translated
  `schedule_impl` (`SchedRust.schedOf`, under `SwitchOk`), the two calls
  are a run of `Steps` that keeps `Mmu.Rel`.
* `on_tick_total`: what the tick does to the scheduler's state: it adds
  one to this core's tick count (`Ticked`) unless the tick is early (then
  it only re-arms the timer).
* **Total correctness**, `irq_dispatch_total`: `irq_dispatch()` returns
  (no panic, no undefined behaviour, the GIC loop ends) and keeps
  `TInv`, in pt-os's release build (`CtxOk`: overflow wraps; `TPIDR_EL1`
  a valid `PerCpu`; a core), from a state with `TInv` (no core has
  panicked; this core has a current thread; the cores' ids are cores;
  no allocation fails; the sleep queue is in deadline order, its
  threads' affinities and last cores are cores, and each entry is one of
  its thread's strong references) in which **the GIC quiets**
  (`GicQuiets`: some `GICC_IAR` read to come is spurious, within the
  run's bound), given that the UART's handler returns (`UartTotal`). The
  pieces: `select_cpu_total`, `make_ready_total`, `wake_total` (a thread
  not blocked has its reference dropped, never to zero while the queue
  holds it), `wake_expired_total` (`partition_point` on a sorted queue,
  the `drain`, the loop over the expired sleepers by its invariant),
  `on_tick_total`, `dispatch_irqs_total` (the loop by `GicQuiets` and its
  measure).

Assumed, beyond the translator's trusted base (`rust/README.md`, items
11-17):

* **The UART path** (`UartOk`, `UartTotal`): `console::uart_irq` is not
  translated (see "The Rust code of the exception paths").
* **The GIC quiets.** `dispatch_irqs` loops while the GIC acknowledges an
  interrupt; total correctness assumes it eventually answers spurious
  (no interrupt storm). Partial correctness (`Kept`) needs nothing.
* **The objects and the heap**, as for the scheduler core: `PerCpu`,
  `Tcb`, the run queues and `SLEEPERS`' buffer are outside the page-table
  and user frames; `IrqSpinLock`s give exclusive access (pt-os takes
  `SLEEPERS` and the run queues' locks with IRQs masked), atomic
  `Ordering`s are ignored.
* **Device registers are not memory** (hardware assumption 8).
* **`TInv`'s conditions** for total correctness (above) are invariants of
  pt-os that are not proved here: `PERCPU[i].id = i` at boot,
  `Builder::spawn`'s check of the affinity, `sleep_until` inserting at
  the `partition_point`, and the sleep queue's references counted in the
  strong count.

Not proved:

* **A functional simulation of `irq_dispatch`'s bytes against its
  translation** (its `Returns`, for the runs that return, is derived in
  "The calling-convention discipline"). The compiled
  `irq_dispatch` is 2,256 bytes (564 instructions) at `0x4008f330`: it
  inlines `dispatch_irqs`, the closure, `on_tick`, `wake_expired` (with
  `SLEEPERS`' spin lock, the allocator, `memmove` and `Arc::drop_slow`)
  and calls `make_ready` (2,576 bytes at `0x4008a4b0`, with `select_cpu`,
  the run queue's growth and `kick` inlined) and the UART handler through
  a function pointer (`blr`). Proving it would need the compiled
  layouts of `PerCpu`, `Tcb`, `RunQueue` and the sleep queue, the
  allocator on its bytes, and the spin lock's loop.
* The UART path, and the `rpi` board's `dispatch_irqs` (BCM2836).

Findings:

* No bug on the timer and GIC paths.
* `kernel::stray_irqs` (`kernel.rs:38-39`) says each stray interrupt "is
  disabled by the board code when it first fires"; `rpi`'s
  `dispatch_irqs` does so, but `virt`'s (`virt.rs:105-118`) only counts
  it (`STRAY_IRQS`) and completes it (`eoi`), without disabling it. On
  `virt` the only enabled sources besides the timer and the UART are the
  SGIs 0-15 (`init_cpu`), which are not level-triggered, so this cannot
  storm today; but a stray level-triggered source would keep
  `dispatch_irqs` looping (the case `GicQuiets` excludes). Reported, not
  fixed.

## The memory system calls (`PtOs/MmRust.lean`)

pt-os's system call layer (`os/src/syscall.rs`, `dispatch` at line 161)
is split by what it does to the state the isolation theorem is about
(scope in `PHASE2.md`, "The system call layer"):

* **Page tables and address spaces**: `exit` (`exit_process`:
  `set_address_space(0)`, the `Mm`'s drop), `spawn` (`process::spawn`:
  `Mm::new`, `elf::load` with `map_region`, `write_unchecked`,
  `sync_icache`, `init_heap`, and `setup_stack`), `sbrk` (`Mm::sbrk`),
  `wait` (reaping a zombie whose `Mm` exit already dropped). Mapping and
  unmapping happen only in `map_region` and `sbrk`.
* **User memory**: `write`, `read`, `open`, `readdir`, `spawn`, `wait`,
  `pipe`, `procinfo`, `sysinfo`, `unlink`, `mkdir`, `chdir`, `getcwd`,
  `stat`, `hwinfo`, all through `syscall.rs`'s `copy_in`, `copy_out`,
  `check` and `read_cstr` (lines 205-219), which lock the calling
  process's `mm` and call `Mm::copy_from_user`, `copy_to_user`, `check`
  and `read_cstr` (`mm.rs:158-237`).
* **Kernel objects only**: `close`, `kill`, `getpid`, `sleep`, `yield`,
  `dup2`, `uptime`, `cpu`, `setfg`, `ioctl` (the fd table, the process
  table, the console, the scheduler), and the VFS, pipe and console parts
  of the calls above.

`os/src/mm.rs` (the memory map `Mm`: `new`, `ttbr0`, `mapped_pages`,
`translate`, `vma_at`, `overlaps`, `map_region`, `check`, `copy_raw`,
`copy_from_user`, `write_unchecked`, `copy_to_user`, `init_heap`, `sbrk`,
and the layout constants) with the error numbers of `os/src/errno.rs`
(`Errno`, `From<VmError>`) is translated by `basalt-rust` (unit `ptos-mm`,
`PtOs/Generated/Mm.lean`, SHA-256-pinned), calling the translation of
`mmu.rs` (`AddressSpace::new`, `map`, `unmap`, `translate`, `ttbr0`). Its
two policy functions `max_process_pages` and `user_frames_available`
(reads of the frame allocator's statistics, in the core crate) are
parameters. On that translation (`Reach`: a run of accepted `Steps` from a
state in `Mmu.Rel`, with no `msr ttbr0_el1`, keeping `Mmu.Rel` and the
process's handle, and changing no other address space and no frame of
another, `Others`):

* `reach_map`, `reach_unmap`: each `AddressSpace::map`/`unmap` call
  extends such a run (`map_refines`, `unmap_refines`).
* **`map_region_reach`, `sbrk_reach`**: every run of `Mm::map_region` and
  `Mm::sbrk` that returns, `Ok` or `Err` (after its rollback of the pages
  it mapped), from a state in `Mmu.Rel` with `m.space` the handle of the
  live address space `p`, is such a run: page tables change only through
  `map_refines`/`unmap_refines` steps of `p`'s address space,
  `TTBR0_EL1` not at all (`reach_ttbr0`), and `Mmu.Rel` holds after it.
  `reach_owner`: a frame `p` owns at the end belonged to no other address
  space at the start.
* `translate_spec`: `Mm::translate(va)` reads `p`'s own tables: an address
  it returns is in the frame the model maps at `va`'s page, at `va`'s
  offset (so `p` owns it, `ProcOk.page_own`).
* `check_spec`, `check_vmas`: `Mm::check` fails only with `EFAULT`; when
  it succeeds every byte of the range lies in one of the process's VMAs
  (writable for a write), and a nonempty range does not wrap.
* `copy_raw_spec`: `copy_raw` hands its closure only chunks within one
  frame mapped in `p`'s address space at the chunk's user address, and is
  an accepted step keeping `Mmu.Rel` if the closure writes no protected
  byte.
* **`write_unchecked_spec`, `copy_to_user_spec`**: every byte the copies
  to user memory change is in a frame `p` owns; each call is an accepted
  step (`KStep.other`) keeping `Mmu.Rel` and changing only memory; they
  return `Ok` or `EFAULT`.
* **`copy_from_user_spec`**: into a kernel buffer (`KernelBuf`), the copy
  writes only the buffer, is an accepted step keeping `Mmu.Rel`, returns
  `Ok` or `EFAULT`, and on `Ok` byte `i` of the buffer is the byte at
  offset `(va + i) % 4096` of the frame `p` maps at `va + i`'s page, a
  frame `p` owns: it reads only frames `p` owns.
* `new_spec`: `Mm::new` is `new_refines` (`KStep.create` for a fresh
  process id, the handle and no VMA on `Ok`, the model unchanged on
  `Err`). `fresh_user_frame`: after it, a run changing only the new
  process's address space maps there only frames that were free before
  (or already the process's), never the kernel's or another's: what
  `spawn`'s loader writes into the new `Mm` lands only in the new
  process's frames.
* **`exit_mm_steps`, `exit_tcb`**: `set_address_space(0)` then
  `AddressSpace::drop` (the `Mm`'s drop glue) is a run of accepted
  `Steps` to `(σ.destroy p).freeAsid P.asid`, after which the L1, L2, L3
  tables and every page of the address space are free in the allocator
  (exactly its frames and its ASID are freed, `drop_refines`), the core's
  cached `TTBR0` is 0, and `TcbTtbrOk` holds for the new state: no thread
  points at the destroyed address space.
* **`spawn_rollback`**: on `spawn`'s error paths, `Mm::new` (`new_spec`)
  for a fresh process id `p`, any `Local` run on the new address space
  (`map_region`, `write_unchecked`, ...: `local_map_region`,
  `local_write_unchecked`, composed with `local_trans`), and then
  `AddressSpace::drop` of it, from a state in `Mmu.Rel` with the kernel's
  or any live address space's tables loaded, are a run of accepted
  `Steps` from `σ` to `σ.destroy p` (`σ` itself when no frame was `p`'s,
  `destroy_unused`): the frames, tables and ASID are all given back, no
  other address space changes, `TTBR0_EL1` is unchanged and `Mmu.Rel`
  holds. The drop happens with the spawning thread's `TTBR0` loaded,
  which `KStep.destroy` now accepts (`fresh_not_loaded`: the loaded
  tables are the kernel's or another live address space's, whose ASID
  differs).

* **`load_reach`, `load_local`** (`PtOs/ElfRust.lean`): `elf::load`
  (`os/src/elf.rs:38-98`, translated as a file of the `ptos-mm` unit,
  `PtOs.Mm.load`), from a state in `Mmu.Rel` with the memory map's handle
  live, is a `Local` run whatever it returns (`Ok` with the entry point,
  or `Err` at any check after any number of segments mapped and copied)
  and whatever the image holds: its page-table changes are the
  `map_region` steps of its own address space, its copies write only the
  frames that address space maps (`write_unchecked_spec`), `translate`
  changes nothing and `sync_icache` only appends instructions without
  effect in the model (`sync_icache_any`), `init_heap` touches only the
  `Mm` and the kernel heap. Its reads of the image `u16_at`, `u32_at`,
  `u64_at` are parameters (their `rd::<N>` has a const generic parameter,
  outside the subset): what they return is arbitrary, and the theorems
  assume only that they change no page-table state (`Pure`); the header
  checks (`elf[0..4] != *b"\x7fELF"`, `elf[4]`, `elf.get(..)`) read the
  image's bytes in the memory.
* **`spawn_load`**: `Mm::new` for a fresh process id, `elf::load` into
  the new `Mm`, then any `Local` run (what `setup_stack` does: its
  `map_region` and copies), are accepted `Steps` keeping `Mmu.Rel`, with
  `TTBR0_EL1` unchanged and every other address space as it was, and
  every page the new process then has was free before `Mm::new` (or
  already its own): the image and the stack land only in the new
  process's frames, never the kernel's, a page table or another
  process's page.

* **`read_u64_spec`, `read_cstr_spec`** (`PtOs/ArgsRust.lean`):
  `Mm::read_u64` and `Mm::read_cstr` (`mm.rs:211-237`, translated with
  their stack byte arrays, `rust/README.md` trusted base item 22), from a
  state in `Mmu.Rel` with the process's handle live and the run's stack
  buffers in kernel memory (`StackOk`), change no page table, no user
  frame, no allocator or ASID state and no `asm!` log (`Keeps`): each run
  that returns is an accepted step keeping `Mmu.Rel`, and it reads user
  memory only through `copy_from_user` on the process's own `Mm`
  (`copy_from_user_spec`: from frames that process owns).

This discharges the `syscall::dispatch` assumption (item 11, "The Rust
code of the exception paths") for these functions. Assumed:

* **The `os` crate reaches page tables and user memory only through
  `Mm`'s methods.** `Mm::space` is private to `mm.rs`, and the crate's
  only `unsafe` blocks are `mm.rs`'s two copies (`copy_from_user`,
  `write_unchecked`) and `process.rs`'s two `set_address_space` calls
  (lines 436, 476); the rest is safe Rust, whose memory safety is assumed.
  `dispatch`'s own code and the `sys_*` functions are no longer read off
  the source: they are translated and proved (section "The system call
  layer" below); what remains assumed of them is the contract of the
  functions they call that are not translated (`KOnly` and the process
  table's contracts, section "Process creation and reaping").
* **The composition in `spawn`**: no longer read off the source.
  `process::spawn` and `Mm::setup_stack` are translated and proved
  (section "Process creation and reaping"): its `Mm::new`, `elf::load`,
  `setup_stack`, the drops of its local `Mm` on the early error paths and
  the drops of its `Arc<Process>` on the late ones are the translation's.
* **Drops outside `exit_process`.** The drops of a never-loaded `Mm` on
  `spawn`'s error paths are inside `KStep.destroy`'s precondition (item 4)
  and proved, now on the translated `spawn` (`SpawnRust.live_drop`,
  `si_dropArc`). That nothing else writes `TTBR0_EL1` in between is the
  crate's: only `process_main` and `exit_process` call
  `set_address_space`. The drops of an `Arc<Process>` are translated
  (`Process.dropArc`, with the process's drop glue) and proved
  (`ProcDrop.dropArc_ran`); what they rely on is in "Process creation and
  reaping".
* **Kernel buffers** (`KernelBuf`, `rust/README.md` trusted base item 18):
  the buffers the copies use (`vec!` buffers, stack arrays) are in no page
  table, no user frame and no free frame. **Proved from the layout** (`PtOs/BufLayout.lean`):
  in every state reached by `Steps` from `σBoot`, a byte range in the
  kernel's memory after its three tables, `[0x4011b000, __kernel_end)`, is
  a `KernelBuf` (`kdata_kernelBuf`, `heap_kernelBuf`,
  `bootStacks_kernelBuf`, from the pinned ELF's symbols and
  `reach_kernelBuf`); it holds the heap `[__heap_start, __heap_end) =
  [0x40171000, 0x44171000)` and the boot stacks `[__boot_stacks_top -
  4·BOOT_STACK_SIZE, __boot_stacks_top) = [0x40131000, 0x40171000)`. So a
  run whose 256-byte stack arrays lie in the heap or the boot stacks
  (`StackLayout`) has `StackOk` (`stackOk_of_layout`), and a run whose
  nonempty heap buffers lie in the heap (`BufsLayout`) has `BufsK`, its
  buffers in frames the kernel owns, none a table's (`bufsK_of_layout`),
  hence `BufsOkW` (every buffer `heapBuf`/`placeBytes` accepts is a
  `KernelBuf`). `Pre` now asks for `BufsK` (`setup_stack` places bytes
  while the new address space takes free frames, so "not a user frame"
  alone would not last). What stays assumed is the placement: the kernel
  allocator (`linked_list_allocator` on `__heap_start..__heap_end`)
  returns blocks inside its heap (thread stacks are such blocks,
  `src/mem/stack.rs:106`), and rustc keeps a stack array on the running
  thread's stack, a heap block or a boot stack. `__boot_stacks_bottom` is
  computed from `__boot_stacks_top` and `BOOT_STACK_SIZE` as `boot.rs:320`
  does, not read from the ELF.
* **The policy functions** `max_process_pages` and
  `user_frames_available` change no page-table state (`sbrk_reach`'s
  hypotheses), and `exit_mm_steps`'s: the core's cached `TTBR0` names what
  the register holds (as for `load_ttbr0`, "The Rust code of the
  exception paths"), and for `exit_tcb` that no other thread has the
  exiting process's `TTBR0` saved (a process is one kernel thread,
  `process.rs:3`).
* **Total correctness: proved** for `map_region` and `sbrk`
  (`PtOs/MmTotal.lean`, section "Total correctness"): they return from
  every `RelF` state, given that the kernel heap can grow `map_region`'s
  VMA list once (`Vec::push` aborts on a failed allocation:
  environmental), that the two policy functions return without touching
  page-table state (`PolicyTotal`), and, for `sbrk` in debug builds, that
  the break is at most `HEAP_LIMIT` (kept by `sbrk` itself, `sbrk_total`;
  `Mm::new` sets it to 0 and `elf::load` to a page end it has checked
  against `HEAP_LIMIT`, `elf.rs:72,96`: read off the source). The other
  functions of `mm.rs` and the user copies are still proved only for the
  runs that return.

Not proved: the bytes `map_region` writes (its page-table and
allocator stores) as a footprint (what is proved is which page tables
change and which frames change owner); that the VMAs agree with the page tables (each VMA's pages
mapped with its permissions: the isolation argument rests on the
page-table translation, not on the VMAs); the compiled code of any of
these.

Findings: no isolation bug. The copies never dereference a user pointer:
they translate page by page through the process's own tables and copy
through the kernel's identity map, which the proofs confirm (whatever
`TTBR0` holds). `sbrk`'s and `map_region`'s rollbacks unmap exactly the
pages mapped. Notes: `copy_raw`'s `va + done` wraps in release builds for
a range that wraps around the address space; `copy_from_user` and
`copy_to_user` exclude it by `check` first, and `write_unchecked` is only
given ELF segments and the stack, below `USER_END`. The `Mm` drops on
`spawn`'s error paths, above, happen under the spawning thread's tables,
not the kernel's; they are fine for isolation (the address space was
never loaded), and the model now accepts them (`KStep.destroy`, item 4).
`elf::load` (translated in this round): no bug found. Its unchecked
additions `ph + 4` .. `ph + 40` cannot overflow, since `u32_at(elf, ph)`
has already checked `ph + 4` against the image's length; every segment is
page-rounded, overlap-checked against the VMAs and bounded by
`IMAGE_MIN`/`HEAP_LIMIT` before it is mapped, and the copy of `filesz`
bytes at `vaddr` stays within the mapped range (`filesz <= memsz`).

## The system call layer (`PtOs/Syscall*.lean`)

`os/src/syscall.rs` (`dispatch` and every `sys_*`, with `copy_in`,
`copy_out`, `check`, `read_cstr`, `fd_arg`, `path_arg_dir`, `path_arg`,
`writable_path_arg`) is translated by `basalt-rust` as files of the
`ptos-mm` unit (`PtOs/Generated/Mm.lean`, SHA-256-pinned), with
`Process::with_mm`, the types `Process` (an object: its `mm: Mutex<Option<Mm>>`,
`files: Mutex<FdTable>` and `cwd: Mutex<String>` are state), `FdTable`,
`Kind`, `FileKind`, `Image`, `SpawnOptions`, `Output`, `TrapFrame` (an
object: `x`) and the records `BootInfo`, `FirmwareInfo`, `KernelStats`,
`CpuStats`, `OsStats`. What `dispatch` calls outside the file is a
parameter (`rust/README.md`, trusted base item 24): the VFS (`normalize`,
`lookup`, `open`, `unlink`, `mkdir`, `pipe`, `is_read_only`, `Inode::kind`,
`Inode::size`, `File::write`, `read_as`, `readdir_peek`, `readdir_advance`,
`kind`, `available`), the fd table's methods, the process table (`find`,
`list`, `kill`, `group_in_session`, `alloc_pid`, `resolve_program`), the `Process`
accessors, the console, the scheduler (`yield_now`, `sleep_interruptible`,
`current_cpu`), the clock and the statistics, and the drops of
`Arc<File>`, `Arc<Inode>`, `FdTable`, `SpawnOptions`. `process::spawn`,
`Mm::setup_stack`, `wait_child` and the drop of an `Arc<Process>` are
translated (section "Process creation and reaping").

Proved (`σ` fixed for the opaque calls, `q` the calling process, `p` its
object, `Pre`: `Mmu.Rel`, `p`'s memory map the handle of `q`'s live address
space, the stack arrays in kernel memory and the buffers in frames the
kernel owns (`BufsK`), every other process object's memory map the handle
of a live address space other than `q`'s, no two sharing one (`Objs`), and
`TTBR0_EL1` the kernel's tables or `q`'s (`TtbrQ`)):

* `copy_in_uk`, `copy_out_uk`, `check_uk`, `read_cstr_uk`: the wrappers
  read and write user memory only through `Mm::copy_from_user`/`copy_to_user`/
  `read_cstr` of the memory map in `p.mm`, the calling process's (its own
  frames, `copy_from_user_spec`, `copy_to_user_spec`).
* **`sys_*_uk`** (every `sys_*` but `spawn`, `kill`, `setfg` and
  `procinfo`, and `sys_close_uk`; `sys_wait_uk` in `WaitRust.lean`): a run that
  returns is `UK σ q st st'`: no page table, allocator, ASID, `asm!` log,
  buffer address or memory map changes, and every byte of a page table or a
  user frame that changes is in a frame of `q` (written by `copy_to_user`);
  `uk_steps`: such a run is a `KStep.other` keeping `Mmu.Rel`.
* **`sys_kill_ran`, `sys_setfg_ran`, `sys_procinfo_ran`**
  (`SyscallProc.lean`): they drop the references `find` and `list` gave
  (`Process.dropArc`), which may be the last reference to another process
  and destroy its address space; a run that returns is `Ran`: accepted
  `Steps` to a state where `Pre` holds again, only address spaces other
  than `q`'s destroyed (`Sub`).
* **`sys_spawn_split`, `sys_spawn_done`** (`SyscallSpawn.lean`):
  `sys_spawn` is `UK` up to its call of the translated `process::spawn`,
  and the whole run is `Done`.
* **`dispatch_done`**: every run of `dispatch` that returns, from `Pre`,
  with the calling process's object referenced twice besides (`hself`:
  its thread and the process table) and the table's keys distinct
  (`hkeys`), is a run of accepted `Steps` keeping `Mmu.Rel` (`Done`), given
  the opaque functions' contracts (below) and `sbrk`'s policy functions'
  (`max_process_pages`, `user_frames_available` change no page-table
  state); the `sbrk` arm is `MmRust.sbrk_reach` (only `q`'s address space
  changes).

This discharges the "by inspection" assumption about `dispatch`'s glue and
the `sys_*` functions (item 11, "The Rust code of the exception paths";
"The memory system calls"). Assumed instead, stated precisely:

* **`KOnly`**: the opaque functions of the system call layer change no
  page table, no user frame, no frame the model has free (`Guarded`; no
  use after free, as the switch contract for `guardFree σ` says of the
  threads that run while the caller is switched out), nothing of the frame
  allocator or the ASIDs, no `asm!` log, no buffer address and no
  process's memory map, no strong count of a process object, no process's
  pid (an immutable field) and not the process table, as the
  calling thread sees them (what other threads do while it blocks in a
  pipe, the console, a wait queue or `sleep` is their own steps, as
  `SwitchOk`); they may change the fd tables and working directories and
  kernel memory. The drop of an `Arc<Process>` is no longer among them:
  it is translated (`Process.dropArc`), and the part of `KOnly` that said
  it never drops a live `Mm` is gone; it was **not true** (finding, in
  "Process creation and reaping").
* `find` and `list` return new references (`FindOk`, `ListOk`: `KOnly`
  but for the strong counts of the objects they return, one more each);
  `Process::status` (`StatusOk`): a process with an exit status has no
  memory map (`exit_process` takes it, `process.rs:478`, before it sets the
  status, `:491`, and nothing gives one back).
* `process::spawn`'s opaque functions (the VFS, the fd table, the thread
  builder, `alloc_pid`, the `Process` accessors) are `KOnlyR`/`KOnlyRM`
  (`KOnly` relative to the system of the state they run in, and they keep
  `Process::pid`), `alloc_pid` returns a pid that is not a key of the
  table it is given (`AllocOkR`), and the image reads keep the buffers
  (`PureB`). The functions both `sys_spawn` and `spawn` call carry both
  contracts.
* The state invariants `dispatch_done` takes (`Objs`, `TtbrQ`, `hself`,
  `hkeys`) are now proved of every reachable state on the translation
  (`Lifecycle.reach_pre`; section "The process lifecycle and the v1
  theorem"); `ProcLife.lean`'s model of the protocol is no longer what
  they rest on.

Findings: no isolation bug in `syscall.rs`. Every user pointer goes
through `copy_in`/`copy_out`/`check`/`read_cstr` on the caller's own
`Mm`, as the proofs confirm. In the translator: `Vec` changes inside a
loop body were carried by the loop only through `extend_from_slice` and
`&mut self` methods; `push`, `push_back`, `remove` and `drain` now are too
in the `os` crate. In the units translated before, the one list changed in
a loop (`RunQueue::pop_highest`'s `remove`) returns in the same iteration,
so their translations are unchanged and right.

Not proved: the opaque functions' contracts (the VFS, pipes, fd tables,
process table, console, scheduler); that the kernel's buffers lie in the
heap or the boot stacks (the allocator's and rustc's placement, section
"The memory system calls"); the compiled code of any of this.
`dispatch`'s state invariants in every reachable state and `RelF` through
`dispatch` are proved (section "The process lifecycle and the v1
theorem").

## Process creation and reaping (`PtOs/ProcDrop.lean`, `WaitRust.lean`, `StackRust.lean`, `SpawnRust.lean`, `ProcLife.lean`)

`process::spawn` (`process.rs:319-424`), `Mm::setup_stack`
(`mm.rs:299-324`), `wait_child` (`process.rs:508-544`) and `count` are
translated as files of the `ptos-mm` unit (`rust/README.md`, "Process
creation and reaping"): the process table `TABLE` as a list of (pid,
object) pairs, keys ascending; `Arc<Process>` counted (`St.Process_strong`,
`Unit::arcs`), its last drop running the process's drop glue
(`Process.dropArc`: the memory map's `AddressSpace` dropped, the fd table
dropped by `drop_FdTable`, the object freed); the local `Mm` with its drop
glue (`Mm.drop`); `Arc::new` at an address the run gives (`St.objs`, `ub`
unless free); `with_data` as the file's bytes then its closure; the wait
queue `EXITED` as `Rust.waitUntil`/`waitUntilI` with the blocking an opaque
step (`EXITED_block`, `EXITED_interrupted`) and a bound `St.waits`;
`Builder::spawn(move || process_main(theirs, frame))` an opaque function
that, on `Err`, has dropped what the closure held. What they call outside
is a parameter under a contract (section "The system call layer").

Proved:

* **`dropArc_ran`** (`ProcDrop.lean`): from `Pre`, dropping a reference to
  any process object is a run of accepted `Steps` back to `Pre`, if the
  object is not the calling process's or that has two more references.
  At the last reference to another process with a memory map, its address
  space is destroyed (`drop_refines`): it is not loaded (`TtbrQ`, `Objs`:
  another live address space, a different ASID).
* **`wait_child_uk`, `sys_wait_uk`** (`WaitRust.lean`): `wait_child` changes
  no page table and no user frame (`UK`): the process it reaps has an exit
  status, hence no memory map (`StatusOk`), so its drop, last or not,
  destroys nothing. Needs the table's keys distinct (`KeysNodup`, as a
  `BTreeMap`'s are; `remove` keeps it).
* **`setup_stack_reach`** (`StackRust.lean`): `Mm::setup_stack` is a run on
  its memory map's address space alone (`map_region`, `write_unchecked`),
  its argument bytes placed in kernel buffers (`BufsK`); with `Mm::new` and
  `elf::load` (`load_reachB`), a run on the new process's address space
  (`Live`), and with `Mm.drop` on an error path, `σ.destroy pn`
  (`live_drop`).
* **`spawn_done`** (`SpawnRust.lean`): every run of the translated
  `process::spawn` that returns, from a state in `Mmu.Rel` with a free
  process id and kernel-owned buffers, is a run of accepted `Steps`
  keeping `Mmu.Rel` (`Done`), on every path: the error returns before and
  after the table is locked, the doomed child (`EINTR`), `Builder::spawn`
  failing (`ENOMEM`), and success. The parent's reference is a clone of a
  table entry, so its drop is never the last; every other drop of an
  `Arc<Process>` is of the new process, whose address space was never
  loaded. `free_pn`: a system in the invariant has a free process id
  (ASIDs below 256 and injective).
* **`sys_spawn_done`** (`SyscallSpawn.lean`): `sys_spawn` is `Done`; this
  discharges `SpawnOk`, which is gone.
* **The drop discipline** (`ProcLife.lean`), on a model of the protocol
  read off `process.rs` (one object: its count, its holders: `spawn`'s
  locals, its thread, other threads, the table; and its `mm`, `status`,
  `started`, `loaded`), with an event per code site: `inv_reach`, the
  count is the number of holders, a running process with a memory map is
  held by the table and its thread, a process with a status has no memory
  map, a loaded one started; **`last_drop`**: the last drop of a process
  with a memory map is of one whose thread never started, so its tables
  were never loaded; `drop_live`: no drop happens at count 0.

Finding (not an isolation bug): the claim "the last drop of a `Process`
happens only after `exit_process` took its `Mm`", which `KOnly` stated for
the drops of `Arc<Process>`, is **false**. `ProcLife.race` exhibits the
run: `spawn` inserts the child in the table and releases the lock
(`process.rs:392`), another process's `procinfo` (`list`) or `kill`/`setfg`
(`find`) takes a reference, `Builder::spawn` fails (`ENOMEM`: no stack, or
the pinned core offline), `spawn` removes the child and drops its own
references; the other process's drop is then the last, with the child's
`Mm` still there, and it destroys the child's address space under its own
tables. That address space was never loaded and no thread points at it,
so the model accepts the destroy (`KStep.destroy`) and `dropArc_ran`
proves it accepted; the system calls' proofs now cover it.

Assumed, beyond the contracts of "The system call layer": the
translation's trusted base (`rust/README.md`, items 25-29: the wait queue
model, `Arc::new`'s addresses, the drop glue of counted objects, the
closure-method model, `Builder::spawn`, the core crate's thread values as
opaque values); `spawn`'s `TrapFrame` is a record of the fields it sets;
for `ProcLife.lean`'s results, the correspondence of its events with the
code sites. `process_main` and `exit_process` are now translated too, and
`dispatch`'s invariants (`Objs`, `TtbrQ`, `hself`, `hkeys`) are proved of
every reachable state on the translation (section "The process lifecycle
and the v1 theorem"); `ProcLife.lean` remains as a finer model of the
protocol (the interleavings inside `spawn`, `race`).

## Boot path (`PtOs/Boot*.lean`)

The boot core's path from `_start` to the call of `boot_primary`
(`src/arch/boot.rs`: `_start`, `__pt_el_to_el1` at EL1, the `BOOT_L1`,
`BOOT_L2` and `BOOT_L3` stores, `__pt_cpu_setup`, the `.bss` loop) is
proved on the machine code of the pinned `virt` ELF
(`PtOs/Generated/Pt{Start,ElToEl1,CpuSetup}.lean`, and the initial
contents of `BOOT_L1`/`BOOT_L2`, `PtBootL1.lean`/`PtBootL2.lean`,
extracted with `arm64-oracle extract [--data]` and re-checked by
`arm64/tests/extract.rs`). The model needed no change: with
`SCTLR_EL1.M = 0` it already translates every address below `2^48` to
itself (Device for data accesses, which the boot code makes aligned).

* `boot_correct`: from any `s0` with `BootPre s0`, `run n s0` reaches a
  state `s` with `BootPost s0 s` (PC at `boot_primary`, `x0 = 1`,
  `x30` the return address, EL1h, `SP_EL1 = __boot_stacks_top`, `DAIF` as
  at entry; `TCR_EL1 = TCR`, `SCTLR_EL1 = SCTLR_MMU_ON`, `MAIR_EL1`,
  `CPACR_EL1`, `TTBR0_EL1 = kernelTtbr bootK`, `VBAR_EL1 = __pt_vectors`,
  `TPIDR_EL1 = 0` (`__pt_cpu_setup`'s `msr tpidr_el1, xzr`, since pt-os
  95dd5b8); empty TLB; `KernelMem s.mem bootK`; the loader's `x0` in
  `__pt_boot_dtb`; `.bss` zero; memory outside
  `[__pt_boot_dtb, __boot_stacks_top)` as loaded). The straight-line
  parts are one lemma per instruction (`PtOs/BootSteps.lean`, generated
  by `ptos-spec/tools/gen_boot_steps.py` from the extracted words, each
  step checked by the kernel against the model); the two loops are
  proved by induction with an invariant on the memory written so far
  (`l3Loop`, 512 iterations, three paths per iteration; `bssLoop`,
  `0x1426` iterations with the MMU on, every fetch and store translated
  by a walk of `bootK`, `idT_on`). `KernelOk bootK` (`bootK_ok`) and
  `CtrlOk` (`ctrl_post`) follow.
* `boot_good` / `boot_isolation`: `s` is `Good σBoot`, where `σBoot`
  owns `[__kernel_start, __kernel_end)` by the kernel and nothing else,
  so `reachable_isolation` and the other `Good` theorems apply from it.
* `boot_rel`: `rel_boot` for `σBoot` (item 2, "Boot", for what is left).

`BootPre` is what is assumed at entry:

* **EL1h, MMU off, PC at `_start`, `PSTATE.IL = 0`.** This is how QEMU's
  `virt` machine enters a `-kernel` image (no EL2/EL3). Entry at EL2 or
  EL3 runs `__pt_el_to_el1`'s `eret` paths, which the model (EL0/EL1)
  does not have.
* **The boot core alone** (`MPIDR_EL1.Aff0 = 0`). QEMU starts every core
  at `_start`; the others loop on `wfe` and a load of their spin-table
  slot (`0xd8 + 8 * cpu`) and store nothing until released
  (`boot.rs:36-46`, read off the code, not modelled). That they do not
  disturb the boot core's run is assumed.
* **The image loaded at its link address** (`codeAt`, `tableAt`): the
  platform memory map (RAM at `0x40000000` on `virt`) and the loader
  placing the ELF's segments as linked. The addresses themselves
  (`__text_end`, `BOOT_L1`, `.bss`, the stack top) are what the code
  computes from its `adr`/`adrp`/literal words, so they are checked by
  the proof, for this ELF; the linker script's `ASSERT` that the code fits
  in one 2 MiB block is checked for this ELF only.
* **No interrupts** during the path (the model's `step` takes none;
  nothing is set up to raise one before `boot_primary`).

Semantics: the run is the model's deterministic `step`, which translates
by a fresh walk and does not fill the TLB. On hardware the TLB at
`boot_primary` may hold entries from the walks of the `.bss` loop; they
are walks of `bootK`, which does not change after the MMU goes on, but
`BootPost.tlb = []` is a fact of the model, not of the hardware.
Caches are hardware assumption 3 (see "Findings" for the tables written
with the MMU off). The Pi image (`kernel8.img`, `rpi0w2.ld`) is not
covered: its tables are checked by evaluation only (item 8).

## The Rust boot path (`PtOs/InitRust.lean`, `PtOs/InitMain.lean`)

`boot_primary` (`kernel.rs:46-83`) and what it calls before
`kernel_main` on the `virt` board are translated by `basalt-rust` (unit
`ptos-init`, `PtOs/Generated/Init.lean`) from seven SHA-256-pinned files:
`kernel.rs` (`boot_primary`, `BOOT_EL`), `platform/mod.rs`,
`platform/pl011.rs` (`Pl011::reg`, `Pl011::init`), `platform/gic.rs`
(`rd`, `wr`, `init_distributor`, `init_cpu`), `platform/psci.rs`
(`set_conduit_from_boot_el`, `USE_SMC`), `platform/virt.rs` (`UART`,
`early_init`, `irq_init_global`, `irq_init_cpu`) and `sched/percpu.rs`
(`init_this_cpu`, `PERCPU`), with `frame::init` a call into the frame
allocator's translation. The features are `qemu-virt` only
(`stack-paint` and `garbage-reset` off: their statements are left out).

What is proved:

* Each piece returns, for every device input: `pl011_init_total` (the
  bounded wait for `BUSY`, at most a million reads of `FR`, and eight
  register writes), `init_distributor_total` (whatever `GICD_TYPER`
  reads), `init_cpu_total`, `early_init_total`, `init_this_cpu_total`
  (`msr tpidr_el1` of `PERCPU[0]`), `frame_init_ok` (`frame::init`
  returns and writes no memory). Their device accesses are at the PL011
  (`0x0900_0000`) and the GIC (`0x0800_0000`, `0x0801_0000`), below
  RAM.
* `boot_primary_spec`: in both overflow modes, for every initial state,
  `boot_primary` is `kernel_main` run on a state `st1` that does not
  depend on `kernel_main`, with: no TTBR0 write logged; memory written
  only in the heap region; device accesses below RAM; the frame
  allocator exactly what one call of `frame::init` with
  `kernel_region()`, `kernel_text()` and `ram_end()` leaves (it writes
  the whole `Pool`).
* `heap_not_protected`, `heap_not_pool`: the heap region
  `0x40171000..0x44171000` holds no frame of the boot tables
  (`0x40118`-`0x4011a`), no other protected frame of `σBoot`, and no frame
  of the pool (which starts at `__kernel_end`): the disjointness the
  heap's `init` needs, from the layout.
* `init_rel`: from `BootPost`, the machine after the Rust code (its
  instructions run, its memory the translation's) is reached by `Steps`
  with `σBoot`, has `TTBR0_EL1`, `TCR_EL1`, `SCTLR_EL1` and `VBAR_EL1` as
  at `boot_primary`, and is in `Mmu.Rel` with the ASID allocator in its
  initial state and the frame allocator as `frame::init` left it.
* `reset_to_rel`, `reset_to_rel_elf`: `BootPre` → `boot_correct` → the
  Rust code → `Mmu.Rel`. For the pinned ELF's contexts (`initElf`,
  `mmuElf`, `kregion`, `ktext`, `link_elf`) the hypotheses are `BootPre`
  and the `Calls` assumptions below.

Assumed, beyond the translator's trusted base (`rust/README.md`, items
1-17 and 21):

* **The untranslated calls** (`Calls R f`: `f` returns from every state,
  logs no TTBR0 write, writes no memory of the translation outside `R`,
  accesses devices only below RAM, leaves the frame allocator):
  `print_cpu_breadcrumb` and `print_boot_info` (`println!`: `core::fmt`,
  the console's lock, the PL011's data register; and `mrs` of
  `MIDR_EL1`/`SCTLR_EL1`), with `R` empty; `mem::heap::init`
  (`linked_list_allocator::Heap::init` on `__heap_start..__heap_end`),
  with `R` the heap region; `sched::init_idle_thread(&PERCPU[0])` (the
  idle thread's `Arc<Tcb>` on the heap, `PERCPU[0].current`/`idle`), with
  `R` empty. As elsewhere, what they write outside `St.mem` (the heap's
  blocks, statics, the stack) is outside the page-table frames (trusted
  base items 11 and 13). `calls_skip` shows the assumption can hold.
* **Initial values.** The translation starts with the machine's memory
  (`memOf`) and an empty instruction log, and any value of the statics it
  sets (`BOOT_EL`, `USE_SMC`, `PERCPU[0].online`, `POOL`): the theorems
  hold for all of them. The ASID allocator is taken in its initializer's
  state (`ASIDS.init`), which the loader puts in `.data`.
* **Link-time facts** (`Link`): `kernel_region() = (0x40080000,
  0x44171000)`, `kernel_text() = (0x40080000, 0x400ab000)`, `ram_end() =
  RAM_END`, `MAX_CPUS = 4`, the board's frame constants, `BOOT_L1 =
  0x40118000`; `__heap_start..__heap_end` in `InHeap`. The symbols are
  checked against the pinned ELF (`arm64/tests/extract.rs`, skipped when
  the ELF is absent).
* **No interrupts** during the path (DAIF as `_start` left it; nothing is
  enabled before `kernel_main`).
* The secondary cores do not run (they are released only by
  `kernel::start`, after `kernel_main`).

Not proved: the untranslated calls above; `boot_primary` on its compiled
bytes (the run from the call of `boot_primary` is the translation's,
not the machine code's); the `rpi` board's path (`early_init`'s mailbox
and the BCM2836 controller); the code after `kernel_main`.

Findings: no bug on this path. `Pl011::init`'s wait for `BUSY` is bounded
(a million reads), so `early_init` returns whatever the UART answers;
`init_distributor` reads `GICD_TYPER` once and loops at most 32 times.

## Total correctness (`PtOs/{FrameList,MmuTotal,MmuLife,MmTotal,SchedTotal,KernelFree}.lean`)

Freedom from panics and undefined behaviour where isolation depends on it.
A panic aborts pt-os (`panic = "abort"`), so the refinement theorems above
are about the runs that return; these prove that they do. A result `None`
or `Err` (an allocation that fails as an input of the run, an exhausted
ASID space) is a return, not a panic.

**The frame allocator's free list** (`PtOs/FrameList.lean`, namespace
`PtOs.Frame`):

* `FreeList c p m`: following the links in memory `m` from `p.free_list`
  visits distinct frames, each handed out and free in the bitmap, and ends
  at 0 (`Chain`, `Distinct`); `p.free` is the number of those frames plus
  `(end - bump) / 4096`.
* `freeList_init` (`init` leaves an empty list and the pool's size),
  `freeList_alloc`, `freeList_tryFree`, `freeList_free`, `freeList_stats`:
  every call keeps it. `alloc_frame` unlinks the head after reading its
  link and zeroes only that frame, which holds no other link;
  `try_free_frame` writes the old head into the freed frame's first word
  (`le64_writeUsize`), and that frame was allocated, so on no list.
* `freeList_mem`: a change of memory that leaves every `Free` frame alone
  keeps it; `freeList_owner`: under `Coupled`, one that leaves every frame
  the model has `free` alone does.
* `alloc_frame_total`, `free_lt`, `free_frame_total`: in such a state
  `alloc_frame` returns, the counter is below `2^48` (`frames_len_le`:
  distinct frames of `[start, bump)` are at most `(bump - start) / 4096`),
  and freeing a `Live` frame returns, in both build profiles.
* `SafeRuns`, `safeRuns_inv`, `safeRuns_alloc`, `safeRuns_free`,
  `safeRuns_runs`: over any run from `init` (the public functions, and
  memory writes that leave `Free` frames alone) the invariant holds and
  neither call panics; such a run is a `Runs`, so `alloc_fresh` applies.

**The relation of reachable states**, `Mmu.RelF c σ st s`
(`PtOs/MmuTotal.lean`): `Mmu.Rel`, with `Frame.FreeList` and `AsidCtr` (in
debug builds the ASID allocator's `free` counter plus the bits set in its
bitmap is 256, and `next` is at most 256, so `asid_alloc`'s `next + i`
and `asid_free`'s `free += 1` cannot overflow; release builds wrap).

* From boot: `KernelFree.init_relF`, `reset_to_relF`: `reset_to_rel` with
  `RelF` at `kernel_main` (`frame::init` empties the list; the rest of the
  Rust boot path writes only the heap region; `ASIDS.init` has 255 free
  and one bit set). `Mmu.relF_boot` is `rel_boot`'s form.
* Kept by the page-table operations: `Mmu.map_relF`, `unmap_relF`
  (`map_keeps`, `unmap_keeps`: their stores go to the address space's L2
  and L3 tables, which `OwnedLive` makes allocated, and to the frame
  `alloc_frame` returned), `new_relF`, `drop_relF` (`PtOs/MmuLife.lean`),
  `MmRust.map_region_relF`, `sbrk_relF` (`PtOs/MmTotal.lean`), the exit
  sequence (`KernelFree.exit_relF`).
* Kept by the user copies: `KernelFree.write_unchecked_relF`,
  `copy_to_user_relF` (only the process's own frames, which are
  allocated), `copy_from_user_relF` (only the kernel buffer, if it lies in
  no frame the model has free; `kernelOwned_relF`: true of a buffer in
  frames the kernel owns, in every state reached from boot).
* Kept by the interrupt path: `KernelFree.irq_dispatch_exit_relF`
  (`irq_dispatch` writes no memory; `irq_exit` with the translated
  `schedule_impl(true)`), given the switch contract for `guardFree σ`.
* In general, `Mmu.relF_mem`: a step that leaves both allocators alone and
  writes no frame the model has `free` keeps `RelF`.

**What returns** (all in both build profiles unless said otherwise):

* `Mmu.map_total`, `unmap_total`: `map` and `unmap` from every `RelF`
  state with a live handle; no other hypothesis.
* `Mmu.new_total`: `AddressSpace::new` from every `RelF` state, given
  `BOOT_L1 ≠ 0` (a link-time constant, `0x40118000` in the pinned ELF):
  every path (`NoAsid`, either allocation failing with its rollback
  through `free_frame` and `asid_free`, and the 512-entry copy).
  `asid_alloc_total`, `asid_free_total`, `asidCtr_alloc`, `asidCtr_free`.
* `Mmu.drop_total`: `Drop for AddressSpace` from every `RelF` state with a
  live handle: every frame it frees is allocated when it frees it (each
  page and table frame is the address space's, `ProcOk.page_inj` and the
  owner tags make them distinct), and `asid_free` finds its bit set.
* `MmRust.map_region_total`, `sbrk_total`: see "The memory system calls"
  for the conditions (one heap growth for `map_region`; `PolicyTotal` and,
  in debug builds, the break at most `HEAP_LIMIT` for `sbrk`). Every loop
  terminates (the translation's `loopDec` is `ub` otherwise).
* `SchedTotal.schedule_impl_total`, `schedule_total`: `schedule_impl`
  returns, for both values of `preempting`, given
  - `CtxOk`: `TPIDR_EL1` is a `PerCpu` pointer (nonzero, 8-aligned), 1 to
    8 cores (pt-os has 4; `1 << cpu.id` is a `u8` shift);
  - `SInv`, pt-os invariants not proved here: IRQs masked in debug builds
    (every caller masks them), this core's id is a core (`PERCPU[i].id =
    i`), this core has a current thread and an idle thread (boot's
    `init_idle_thread`) with nonzero strong counts;
  - `SInv`, environmental: those counts below `2^63 - 2` (`Arc::clone`
    aborts past `isize::MAX`), the current thread's stack canary intact
    (no kernel stack overflowed: otherwise pt-os panics on purpose), and
    no kernel-heap allocation fails (`HeapOk`);
  - `SwitchTotal`: `switch_context` returns, handing `finish_switch` a raw
    `Arc<Tcb>` with a nonzero strong count, a core as `rq_cpu`, a stack
    size `Layout::from_size_align` accepts, and a heap that can still
    allocate (the handoff protocol of the thread that switched back).
  What `schedule_impl`'s own code needs before the switch is proved: the
  `current` slot it empties stays empty (both `Option<Arc>` drops are
  no-ops), no strong count goes down (so the handoff's is nonzero), and
  the two clones stay below `isize::MAX`.

Assumed, beyond the sections above: the conditions just listed; **no use
after free** by code that is not translated (the switch contract stated
for `guardFree σ`, the model with every free frame counted as protected:
the threads that run while the caller is switched out write no free frame;
`copy_from_user`'s buffer in no free frame); the translation's trusted
base (`rust/README.md`). The syscall layer's `KOnly` contract now says
that the kernel-object calls write no free frame, and `RelF` through
`dispatch` is composed (`SyscallLife.dispatch_life`).

## The process lifecycle and the v1 theorem (`PtOs/SyscallLife.lean`, `PtOs/Lifecycle.lean`)

`process_main` and `exit_process` (`os/src/process.rs:427-472, 474-502`)
are translated as files of the `ptos-mm` unit (`rust/README.md`, item 30,
"Process threads"): `process_main` is its prologue (`process_main.pre`:
the thread published, `set_address_space` of the process's tables), at
most `St.iters` iterations of its run loop (`process_main.loop_1`: the
kill check, `run_user`, and the trap's handling: `dispatch` for a system
call, a fault report, `yield_now`), and its end (`process_main.post`:
`exit_process`, then the drop of the thread's reference). Its untranslated
calls are parameters (`run_user`, `classify`, `set_address_space`,
`thread::current`, `Process::killed`, `FaultKind`'s `Display`, `write`,
`session_ended`, `EXITED.wake_all`).

Proved:

* **`SyscallLife.dispatch_life`**: every run of `dispatch` that returns,
  from `Pre` with the free list (`FL`), `hself`, `hkeys` and the calling
  process's memory map present, is a run of accepted `Steps` to a state
  where the calling process's invariants hold again (`Post`: `Mmu.Rel`,
  the free list, so `Mmu.RelF`; `TtbrQ`; `Objs`; its memory map the handle
  of its address space) and the process objects changed only as `LifeW`
  says: the table's keys stay distinct, every count changes by the table
  entries added or removed and one for a new process, only an object with
  no memory map leaves the table, a new process had no reference and is in
  the table with a memory map at its pid, an object that loses its memory
  map has no reference left, pids of referenced objects are kept.
  `spawn_end` (`SpawnRust.lean`) is `spawn_done` with what `spawn` does to
  the process objects and the free list (`SpEnd`).
* **`Lifecycle.Inv`**, the invariant of a configuration (model `σ`,
  machine `s`, Rust state `st`, the phase of each process object's thread:
  none, made, in its run loop, out of it; the process thread on the core):
  `Mmu.Rel` and the free list; every memory map the handle of a live
  address space, no two the same; the table's keys distinct and each its
  process's pid; every strong count the table's entries plus one if its
  thread lives; a process whose thread lives has its memory map and is in
  the table; `TTBR0_EL1` the kernel's tables or those of the process on the
  core. Kept by: `pre_life` (the prologue), `iter_life` with `inv_life`
  (an iteration; `dispatch` through `dispatch_life`), `post_life`
  (`exit_process`: the kernel's tables loaded, the address space dropped by
  `Mmu.drop_refines` and `drop_keeps`, which is safe because it is no
  longer loaded; the files closed, the children orphaned, the exited
  orphans reaped: their pid is their key (`get_of_val`) and an exited
  process has no memory map (`StatusOk`), so no running process leaves the
  table; then the thread's reference), `spawnK_life` and `waitK_life`
  (`os/src/main.rs`'s `spawn` and `wait`), `inv_kernel`, `inv_switch`.
* **`reach_inv`**: `Inv` holds in every state of `Reach`; **`reach_pre`**:
  so `dispatch_done`'s hypotheses (`Pre` with `Objs` and `TtbrQ`, `hself`,
  `hkeys`) hold whenever a process thread is on the core, in a system
  reached from `σBoot` by accepted `Steps`.
* **`ptos_v1_isolation`**: from reset, every state of `Reach` from the
  `os` crate's start state at `kernel_main` (its allocators and memory
  those of the Rust boot path, no process yet) is `Mmu.RelF`-related to a
  state of the isolation model reached by accepted `Steps` from `σBoot`,
  and satisfies `Good`.

Model and contract changes, none weakening the isolation theorem (`Good`,
`KStep` and `Isolation.lean` are unchanged): `KOnly`'s `Guarded` bytes now
include the frames the model has free, and `OK` keeps every process's pid,
so the contracts the opaque functions must meet are stronger;
`KernelBuf` asks the buffer to lie in no free frame, which
`BufLayout.lean` derives as before (kernel frames are not free);
`max_process_pages` is `KOnly` (it was only `Pure` for page-table state).

Assumed, beyond the sections above, as `Reach` states it:

* `MainOk`: `run_user` runs the process's user code, which writes only
  frames of the process's address space (`UK`; each EL0 instruction does,
  `el0_step_confined`, and interrupts in between are the kernel steps
  below); `set_address_space(v)` logs `load_ttbr0`'s write of `v`'s tables
  (the kernel's for 0) and changes nothing else of the `os` crate's state
  (`SetAsOk`; `El1Rust.set_address_space_steps` proves this of the core
  crate's translation, whose per-core cache this abstracts); the other
  calls are `KOnly`.
* The contracts hold in every system the state is related to by
  `Mmu.Rel`; the stack arrays and heap buffers lie in the heap or the boot
  stacks (`StackLayout`, `BufsLayout`).
* `kernel` steps (interrupts with the UART handler, the scheduler, kernel
  threads, the `os` crate's start-up): no `TTBR0_EL1` write, no byte of a
  protected frame or of a frame the model has free written (the switch
  contract for `guardFree σ`; `KernelFree.irq_dispatch_exit_relF` proves it
  of the translated interrupt path given `SwitchOk`), neither allocator
  nor any process object changed; `switch` steps load the kernel's
  tables or those of the incoming process thread's process, which `SchedRust`'s `TcbTtbrOk` gives for the TCB's `ttbr0`
  field, whose link to the process's memory map is assumed.
* Granularity: each step is atomic: a whole system call (with the
  iteration around it), a whole `spawn`, `wait` or `exit_process`.
  Preemption inside them is covered only by the contracts' reading "as the
  calling thread sees it" (section "The system call layer").
* The `os` crate's state and the scheduler crate's are two translations of
  one machine: they share the memory, the frame pool and the ASIDs, and the
  `os` crate's start state at `kernel_main` holds the Rust boot path's.

Findings: no isolation bug. `exit_process` can reap its own process
(detached, with its status just set): its table entry and its thread's
reference are then dropped in turn, the last with no memory map left, which
the proof covers.

## What version 1 assumes for pt-os

`PtOs.Life.ptos_v1_isolation` (`PtOs/Lifecycle.lean`) is proved over the
ARM64 model. This is the complete list of what it rests on, each item once,
with the reason it is believed; the sections above give the details and the
theorems around each item. Nothing here is an axiom of the logic: the
proofs use Lean's standard axioms only, and each item is a hypothesis of a
theorem, part of the model, or the trusted base of a translation.

**The machine**

1. **The ARM64 model is faithful** for what pt-os uses: the stage-1 walk,
   permissions, ASIDs, the TLB specification (any matching cached entry may
   be used; entries leave only by `TLBI`), exception and interrupt entry,
   and the instructions of the proved code. Why: it agrees with QEMU's
   Cortex-A53 on 100,000 random executions of each of its 150 opcodes and
   with 28,000 recorded vectors from Apple M4 and QEMU; the SIMD&FP
   extension is proved conservative (`xstep_conservative`) and checked
   against the `fppair` vectors. Not modelled: walk caches, and EL0
   instructions outside the model's subset, which decode as UNDEFINED and
   are assumed to go through the MMU if they store (hardware assumptions 1
   and 7, item 10 of "Rust code vs. the model").
2. **One core.** No other core runs: the secondary cores wait on their
   spin-table slot until `kernel::start` releases them, and each `TLBI
   ...IS` is complete before the next instruction. The exclusive monitor
   succeeds on the first try. Why: version 1's scope; pt-os issues the
   broadcast invalidations and barriers a multicore proof would need
   (hardware assumptions 2 and 4).
3. **No caches.** Memory is flat; `DSB`, `ISB`, `DC CVAU` and `IC IALLUIS`
   do nothing in the model, and the tables written with the MMU off at boot
   are what the cacheable walks then see. Why: pt-os issues the maintenance
   the architecture asks for; the boot-time case depends on the loader
   leaving no stale lines (hardware assumption 3, "Findings about pt-os").
4. **No DMA, and device registers are not memory.** Why: pt-os's `virt`
   devices (GIC, PL011, timer) do not write RAM; that every device address
   pt-os's proved paths touch lies below RAM, in no protected frame and no
   process's frame, is proved (`dev_not_protected`; hardware assumptions 5
   and 8).
5. **Physical addresses below 2^36.** pt-os's `IPS = 0` (32 bits) is
   stricter (hardware assumption 6).

**Boot**

6. **Entry:** the primary core of QEMU's `virt` machine at `_start`, at
   EL1h with the MMU off and no interrupts, the image loaded at its link
   address (`BootPre`). Why: this is how QEMU enters a `-kernel` image; the
   link-time constants the proofs use are checked against the pinned ELF by
   `arm64/tests/extract.rs` ("Boot path", "The Rust boot path").
7. **The Rust boot path's untranslated calls** (the console breadcrumbs,
   the heap's `init`, `sched::init_idle_thread`) meet `Calls`: they return,
   write no `TTBR0`, write memory only in their region (the heap's, or
   none) and leave the frame allocator alone; the ASID allocator starts in
   its initializer's state. Why: they touch only the console, the heap and
   `PERCPU`; `calls_skip` shows the contract can be met ("The Rust boot
   path").
8. **The `os` crate's start-up**, from `kernel_main` to the first process,
   is kernel code under item 12's contract, and starts from the state the
   Rust boot path leaves (its memory, frame pool and ASIDs), with no
   process. Why: it is not translated; the `os` crate's state and the
   scheduler crate's are two translations of one machine ("The process
   lifecycle and the v1 theorem").

**The translation from Rust**

9. **`basalt-rust` and its trusted base** (`rust/README.md`): the
   translator, the semantics of the Rust primitives in
   `rust/Rust/Core.lean`, the meaning of each `asm!` template
   (`rust/Rust/Arm.lean`), atomics with their `Ordering`s ignored, kernel
   objects (`PerCpu`, `Tcb`, `Process`, the run queues) as state outside
   memory, and the models of the heap, the wait queue, `Arc` and drop glue.
   Why: the translator is a small syntax-directed program over a subset of
   safe Rust, its output is SHA-256-pinned to the sources and evaluated on
   concrete calls as a sanity check (`PtOs.Frame.Examples`), but it is not
   verified.
10. **The compiled code behaves as its translation.** Proved on the bytes
    of the pinned ELF: the boot path to `boot_primary`, `__pt_switch`, all
    16 exception vectors with the EL0 entry and exit, `irq_stack_top`,
    `irq_exit`, `el0_irq_leave` and the glue words of `__pt_el0_irq`, and
    the calling-convention discipline of `irq_dispatch`, `schedule_impl`
    and the 14 functions they call. That discipline rests on A1 (each of
    210 listed stores through a pointer that is not into the function's own
    frame changes no protected byte: Rust's memory safety) and A2
    (`schedule_impl`'s two `msr ttbr0_el1` keep the translation context the
    rest of the call needs). Everything else compiled is trusted to do what
    its translation does ("The calling-convention discipline").
11. **Memory safety and layout of the rest of the kernel.** The kernel
    writes page-table frames only through the proved operations, and no
    frame on the allocator's free list (no use after free); kernel objects,
    heap blocks and stacks lie in no page table, user frame or free frame;
    buffers lie in the heap or the boot stacks (`StackLayout`,
    `BufsLayout`: the allocator places its blocks in its heap and rustc its
    stack arrays on a stack); the field offsets read off the compiled code
    (`PerCpu`, `Tcb`); the identity map of the kernel's code and data;
    `VBAR_EL1`, `TCR_EL1` and `SCTLR_EL1` unchanged after boot (proved up
    to `kernel_main`); the translation's `DAIF` agreeing with `PSTATE`;
    and `TPIDR_EL1` holding this core's `PerCpu` (8-aligned) whenever the
    interrupt paths, the scheduler or the fatal-exception handler run
    (proved 0 at boot, `BootPost.tpidr`, and set by `init_this_cpu`; no
    invariant of the whole run says so). Why: the rest of the kernel is
    safe Rust apart from the `unsafe` blocks the proofs cover; the layouts
    are from the pinned ELF ("Rust code vs. the model" items 2 and 7, "The
    memory system calls", "The Rust code of the exception paths").

**Code that is not translated, under contracts**

12. **Kernel code between process steps** (interrupt handlers, the UART
    handler among them, the scheduler, kernel threads, the `os` crate's
    start-up) writes no protected frame, no frame the model has free and no
    `TTBR0_EL1`, and changes neither allocator nor any process object; a
    switch loads the kernel's tables or those of the incoming thread's
    process (the TCB's saved `ttbr0` being its process's memory map's).
    Partly discharged: the translated `irq_dispatch`, `irq_exit` and
    `schedule_impl` meet it given the switch contract `SwitchOk` and the
    UART handler's `UartOk` (`irq_dispatch_exit_relF`), and their entry and
    exit paths keep `Good` on the bytes. What remains: `UartOk`, and the
    second half of `SwitchOk` (the threads that run while a thread is
    switched out are themselves such steps) ("The scheduler core", "The
    interrupt dispatch").
13. **The system call layer's untranslated functions** (the VFS, pipes,
    fd tables, the process table's accessors, the console, the scheduler's
    blocking calls, the clock and statistics, `Builder::spawn`, the image
    reads, `sbrk`'s two policy functions) meet `KOnly`, `KOnlyR`/`KOnlyRM`,
    `FindOk`, `ListOk`, `StatusOk`, `AllocOkR` and `PureB`; `process_main`'s
    own calls meet `MainOk` (`run_user` writes only the process's frames,
    which each EL0 instruction does by `el0_step_confined`;
    `set_address_space` loads the tables it is given, which
    `set_address_space_steps` proves of the core crate's translation).
    Why: they are safe Rust with no access to page tables (`Mm::space` is
    private to `mm.rs`, and the `os` crate's only `unsafe` blocks are
    `mm.rs`'s two copies and `process.rs`'s two `set_address_space` calls)
    ("The system call layer", "Process creation and reaping").
14. **The fatal-exception handler's console and formatter.**
    `PanicWriter::write_str` returns and writes no memory and no `TTBR0`
    (`ConsoleOk`; it writes only the PL011's registers), and `core::fmt` is
    any function from the format string and arguments to strings ("The
    fatal-exception handler").
15. **Atomic steps.** Each system call (with the run-loop iteration around
    it), `spawn`, `wait` and `exit_process` is one step, and each
    page-table operation is atomic under its locks; preemption inside them
    is covered only by reading the contracts "as the calling thread sees
    it". Why: single core with the locks pt-os takes; that a TLB fill in
    the middle of a page-table operation sees the old or the new tables is
    argued, not proved ("Rust code vs. the model" item 1).
16. **The EL0 paths' hypotheses:** the user's `PSTATE` at a trap is an
    EL0t one with `DAIF` and `IL` clear (`userPState`; EL0 writes to `DAIF`
    trap while `SCTLR_EL1.UMA = 0`), `run_user`'s `frame.spsr &=
    0xf000_0000` gives exactly such an `SPSR` (not proved in Lean), and the
    kernel's translation of its stack, code and vectors does not depend on
    what user code writes into its own frames (`UserLayout`) ("EL0
    exception entry and exit", "From `run_user` through user code to the
    trap").

**Scope**

17. **Runs that return.** The theorems are about runs that return; a
    panic aborts pt-os. Freedom from panics is proved for the frame
    allocator, `map`, `unmap`, `AddressSpace::new` and `Drop`,
    `map_region`, `sbrk`, `irq_dispatch` (release builds, if the GIC
    eventually answers spurious) and `schedule_impl` (under `SInv` and
    `SwitchTotal`); everywhere else only the runs that return are covered
    ("Total correctness").

What version 1 does not cover at all is listed in "Not proved" above.
