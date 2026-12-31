# pt-os address-space isolation: what is proved and what is assumed

The theorems in `PtOs/*.lean` are about the ARM64 model (`arm64/model/Arm64`)
and an abstract model of pt-os's memory management (`Sys`, its steps `KStep`,
the invariant `Good`). This file says what they prove about pt-os, everything
they assume, what they do not cover, and what they found. Source line numbers
refer to pt-os commit 95dd5b8 (section "Pin"). The proofs use only Lean's
standard axioms: every item below is a hypothesis of a theorem, part of the
model, or the trusted base of a translation (`rust/README.md`).

## What is proved

### The headline

* **`PtOs.Life.ptos_v1_isolation`** (`PtOs/Lifecycle.lean`): from reset
  (`Boot.BootPre`), through the assembly boot path and the Rust boot path to
  `kernel_main` (`KernelFree.reset_to_relF`), every state reachable (`Reach`)
  by any sequence of system calls (`dispatch` inside `process_main`'s run
  loop), process starts and exits (`process_main`, `exit_process`), the
  kernel's own `spawn` and `wait`, interrupts, other kernel code and switches,
  under the contracts of the untranslated code as `Reach` states them, is
  related by `Mmu.RelF` to a state of the isolation model reached by accepted
  `Steps` from `σBoot`, so satisfies `Good`; so `el0_isolation` and
  `el1_fetch_text` hold there. It rests on the 17 assumptions of the next
  section.

### The isolation model

* `el0_isolation` (`Isolation.lean`): in `Good σ s`, with `p` in `TTBR0_EL1`
  at EL0, every load, store and fetch any `AllowedTranslator` translates
  (fresh walks or matching TLB entries, however stale) reaches a frame owned
  by `user p`. Corollaries: `el0_not_kernel`, `el0_not_table`,
  `el0_not_other`, `el0_kernel_tables` (kernel tables loaded: EL0 reaches
  nothing), `el1_no_user_exec`.
* `el1_fetch_text` (`Isolation.lean`): at EL1, with the kernel's or any live
  address space's tables loaded, every fetch reaches a kernel code frame
  (`__kernel_start / 4096 .. __text_end / 4096`); hence
  `el1_no_user_frame_exec`, `reachable_el1_no_user_frame_exec`,
  `run_el1_no_user_frame_exec` (`El0Step.lean`). It rests on PXN alone;
  `SCTLR_EL1.WXN = 1` (`Concrete.sctlr_wxn`) is not used.
* `kstep_good`, `steps_good` (`System.lean`), `init_good`,
  `reachable_isolation` (`Isolation.lean`): every `KStep` keeps `Good`.
* `create_inv`, `allocL3_inv`, `mapLeaf_inv`, `unmap_inv`, `destroy_inv`,
  `freeAsid_inv` (`AddressSpace.lean`): the ownership invariant `Inv`.
* `el0_step_confined`, `el0_step_kstep`, `irq_kstep`, `run_isolation`,
  `run_step_confined` (`El0Step.lean`): one EL0 step of the model, either
  exclusive-monitor outcome, changes only `p`'s frames and EL0-writable
  registers (`TPIDR_EL0`, `FPCR`, `FPSR`, the EL0 timers, `PMCR_EL0`), or
  enters EL1 by `takeException`; both are `KStep.other`. Case analysis:
  `Arm64.Proofs.stepWith_el0`, `decode_sizes`.
* `PtOs.Examples`: without the `TLBI VAE1` in `unmap`, an allowed translator
  lets the old owner write a frame now mapped by another process.

### Boot

* `Boot.boot_correct` (`BootMain.lean`): from `BootPre`, the machine code of
  the pinned `virt` ELF runs to the call of `boot_primary` and reaches
  `BootPost`: `KernelMem` for `bootK` (all 512 `BOOT_L3` entries, by loop
  invariants), `KernelOk bootK`, `CtrlOk`, `TTBR0_EL1 = kernelTtbr bootK`,
  empty TLB, `VBAR_EL1 = __pt_vectors`, `TPIDR_EL1 = 0`,
  `SP_EL1 = __boot_stacks_top`, `.bss` zero. `boot_good`/`boot_isolation`:
  that state is `Good σBoot`; `boot_rel`: `Mmu.rel_boot` for `σBoot`.
* `PtOs.Concrete`: both boards' boot tables, `TCR`, `SCTLR_MMU_ON` and the
  descriptor expressions meet the hypotheses (by evaluation); for `virt`,
  `Boot.l1_data`, `l2_data`, `l3v_all` tie them to the ELF.
* `InitRust.boot_primary_spec`, `init_rel`, `reset_to_rel`, `reset_to_rel_elf`
  (`InitRust.lean`, `InitMain.lean`): the translated Rust boot path returns
  for every device input, calls `frame::init` once with `kernel_region()`,
  writes memory only in the heap region (`heap_not_protected`,
  `heap_not_pool`), leaves `TTBR0_EL1`, `TCR_EL1`, `SCTLR_EL1`, `VBAR_EL1`
  and the ASID allocator alone, and reaches `Mmu.Rel` for `σBoot` at
  `kernel_main`. `KernelFree.reset_to_relF`, `init_relF`: the same with
  `Mmu.RelF`.

### Frame allocator and page tables (translated from `frame.rs`, `mmu.rs`)

* `Frame.alloc_frame_some`, `try_free_frame_live`/`_double`/`_bad`,
  `free_frame_ok`, `alloc_frame_mem`, `try_free_frame_mem`,
  `alloc_frame_not_ub`, `try_free_frame_not_ub`, `init_inv`, `runs_inv`,
  `alloc_fresh` (`FrameAlloc.lean`, `FrameRuns.lean`), for both boards and
  both overflow modes: only free frames are handed out, never one twice while
  live, even when stray writes corrupt the free list (the bitmap decides);
  double and bad frees are refused; only the returned frame (zeroed) and a
  freed frame's link word are written. `Coupled`, `alloc_coupled`,
  `free_coupled`, `createPre_of_allocs`, `allocL3Pre_of_alloc`,
  `mapLeafPre_of_alloc`: the results meet the model's frame preconditions.
* `Frame.FreeList`, `alloc_frame_total`, `free_lt`, `free_frame_total`,
  `safeRuns_inv` (`FrameList.lean`): the free list is intact in every
  reachable state and the allocator never panics.
* **`FrameBin.try_free_frame_bin`** (`FrameBin*.lean`): the 71 words of
  `try_free_frame` in the ELF return within 47 steps, with the result, the
  pool and the memory of the translation's `try_free_frame`, and the lock,
  `DAIF`, `SP` and callee-saved registers restored. `FrameBin.Check.exPre`,
  `exRun`: a concrete state meets the hypotheses, and the frame is freed.
* **`FrameBin.unmap_bin`** (`UnmapBin*.lean`, `UnmapSplit.lean`): whenever
  the translation's `AddressSpace::unmap` returns, the function's words in
  the ELF return within 87 steps, with the `AddressSpace`, the pool, the
  memory and the TLB of the translation, and `SP`, `DAIF`, the system and
  the callee-saved registers restored. When `try_free_frame` is called, the
  descriptor is cleared and the TLB flushed (`Flushed`). The `bool` that the
  Rust function returns is not claimed: no caller uses it, and rustc dropped
  it. `FrameBin.UmCheck.um_exists`: every state that refines the model
  (`Mmu.Rel`), with the pool above `__heap_start`, meets the hypotheses for
  some machine state.
* `Mmu.map_refines`, `unmap_refines` (`MmuRefine.lean`), `new_refines`
  (`MmuNew.lean`), `drop_refines` (`MmuDrop.lean`): `AddressSpace::map`,
  `unmap`, `new` and `Drop` refine `allocL3`/`mapLeaf`, `unmap` (descriptor
  cleared, `TLBI VAE1IS`, then the free), `create` and
  `destroy`/`freeAsid`, from `Rel` back to `Rel`; failures map nothing.
* `Mmu.asid_alloc_some`, `asid_alloc_none`, `asid_free_spec`
  (`MmuAsid.lean`), `handle_asid_inj` (`MmuBoot.lean`): the ASID bitmap is
  the model's `asidUsed` (`AsidsOk`).
* `Mmu.pageEntry_val`, `table_val`, `tableEntry_val`, `flushArg_val`,
  `userEntry_val`, `MmuBits.writeUsize_slot`, `readUsize_desc`: the Rust
  descriptor, TLBI-operand and store expressions are the model's, for every
  frame below 2^36.
* `Mmu.map_ok`, `unmap_ok` (`MmuSafe.lean`), `map_total`, `unmap_total`
  (`MmuTotal.lean`), `new_total`, `drop_total` (`MmuLife.lean`): no panic or
  undefined behaviour in either build profile from any `RelF` state.
* `Mmu.sync_icache_ok` (`MmuIcache.lean`): returns for every `start`, `len`
  and logs only cache maintenance and barriers.
* `Mmu.rel_boot` (`MmuBoot.lean`): `Rel` from the facts boot establishes.

### Context switch, vectors and EL0 entry and exit (on the ELF's bytes)

* `pt_switch` (`Switch*.lean`), `SchedRust.pt_switch_accepted`:
  `__pt_switch`'s 43 words.
* `el0_exception_entry`, `el0_irq_entry`, `run_user_enter`, `el0_sync_exit`,
  `el0_irq_enter`, `el0_irq_resume`, `el0_irq_leave`, `syscall_round_trip`,
  `syscall_resume`, `trap_path_kstep`, `el0_paths_good` (`Trap.lean`): the
  EL0 vector entries, `__pt_run_user`, `__pt_eret_to_user`, `__pt_el0_sync`,
  `__pt_el0_irq`, `__pt_leave_user`; each path is a `KStep.other`.
* `xstep_el0`, `el0_run`, `user_run_trapped`, `user_irq_trapped`,
  **`user_trap_exit`**, `user_syscall_round_trip`, `user_irq_enter`
  (`TrapChain.lean`): from `run_user`'s `eret` through any number of user
  instructions to the trap and back to `run_user`'s caller.
* `vectors_layout`, `fatal_path`, `el1_sync_fatal`, `fatal_spin`,
  `fatal_keeps`, **`el1_irq_round_trip`**, `el1_paths_good`,
  `el1_irq_tail_good` (`El1.lean`): all 16 entries; every EL1 synchronous
  exception is fatal; no fatal path returns to EL0 or touches a user's frame.
* `ist_run`, `kx_quiet`, `kx_tail`, `irq_stack_top_bin`, `kernel_irq_exit_bin`,
  `el1_irq_round_trip_bin` (`RustCalls.lean`); `lv_run`, `el0_irq_leave_bin`,
  `el0_irq_tail`, `el0_irq_round_trip_bin` (`El0IrqBin.lean`): the compiled
  `irq_stack_top`, `kernel::irq_exit`, `el0_irq_leave` and the glue words of
  `__pt_el0_irq`, tied to their translations.
* `tf_sound`, `disc_returns`, `gam_after`, `kidCall_of_obl`,
  `returns_of_disc`, `returns0_of_disc`, `callEntry_of_root`,
  **`el1_irq_round_trip_comp`**, **`el0_irq_round_trip_comp`**
  (`Disc*.lean`): the calling-convention discipline (`Returns`, `Returns0`)
  of `irq_dispatch`, `schedule_impl` and the 14 functions they call (3,521
  words), for the runs that return, under A1 and A2 (assumption 10).
* `Arm64.xstep_conservative`: the SIMD&FP extension (`STP`/`LDP` of `D` and
  `Q` pairs, `irq_dispatch`'s vector copy) is the core model on every word
  the core model does not decode as UNDEFINED.

### Interrupts, scheduler and EL1 Rust code (translated)

* `irq_stack_top_ok`, `el0_irq_leave_ok`, `el0_irq_leave_steps`,
  `load_ttbr0_ok`, `set_address_space_ok`, `ttbr0_ok`,
  `set_address_space_tcb`, `set_address_space_steps`, `irq_exit_cases`,
  `irq_exit_steps`, `accepted_steps` (`El1Rust.lean`): every `msr ttbr0_el1`
  is the kernel's or a live address space's tables, and the calls are
  accepted `Steps` keeping `Mmu.Rel`.
* `IrqRust.irq_dispatch_kept`, `irq_dispatch_accepted`, `irq_dispatch_rel`,
  `irq_dispatch_exit_steps`, `dev_not_protected` (`IrqRust.lean`):
  `irq_dispatch` on the timer and GIC paths writes no TTBR0 and no memory,
  its device accesses lie below RAM, and with `irq_exit` it keeps `Mmu.Rel`.
  `irq_dispatch_total`: it returns (release build, under `TInv`,
  `GicQuiets`, `UartTotal`). `KernelFree.irq_dispatch_exit_relF`: it keeps
  `Mmu.RelF`.
* `SchedRust.schedule_impl_kept`, `schedOf_true`, `schedOf_false`,
  `schedule_impl_tcb`, `schedule_impl_ttbr0` (a destroyed address space is
  never switched to), `reap_frees` (reaping frees only the dead thread's
  blocks), `irq_exit_steps_sched` (`SchedRust.lean`).
  `SchedTotal.schedule_impl_total`: it returns under `CtxOk`, `SInv`,
  `SwitchTotal`.

### Fatal-exception handler (translated)

* `FatalRust.writeFmt_quiet`, `stop_other_cpus_eq`,
  **`fatal_exception_stops`**, `fatal_exception_panicked`,
  **`fatal_exception_no_return`**, `fatal_stub_relF`, `quiet_relF`,
  **`fatal_vector_stops`** (`FatalRust.lean`): `fatal_exception` sets
  `PANICKED`, prints its report and ends in `arch::halt`, with no panic or
  undefined behaviour, writing no memory and no TTBR0, for every formatter;
  it never returns. From any fatal vector entry the run to the stop is
  `Steps` with the same abstract state, keeping `Mmu.RelF` and `Good`.

### The memory system calls (translated from `os/src/mm.rs`, `elf.rs`)

All in namespace `PtOs.MmRust`, as are those of the next section.

* `map_region_reach`, `sbrk_reach` (`MmRust.lean`): page tables change only
  through `map`/`unmap` steps of the process's own address space, never
  `TTBR0_EL1`, `Ok` or `Err` after rollback.
* `translate_spec`, `check_spec`, `copy_raw_spec`, `write_unchecked_spec`,
  `copy_to_user_spec`, `copy_from_user_spec` (`MmRust.lean`): the user copies
  read and write only frames the process owns, through its own tables, or
  fail with `EFAULT`.
* `new_spec`, `fresh_user_frame`, `exit_mm_steps`, `exit_tcb`,
  `spawn_rollback` (`MmRust.lean`): `Mm::new` is `new_refines`; the exit
  sequence frees exactly the address space's frames and ASID and leaves no
  thread pointing at it; `spawn`'s error paths give everything back.
* `load_reach`, `load_local`, `spawn_load` (`ElfRust.lean`): the ELF loader
  and the stack land only in the new process's frames.
* `read_u64_spec`, `read_cstr_spec` (`ArgsRust.lean`): the argument reads
  change no page table or user frame and read only the process's frames.
* `kdata_kernelBuf`, `heap_kernelBuf`, `bootStacks_kernelBuf`,
  `stackOk_of_layout`, `bufsK_of_layout` (`BufLayout.lean`): buffers in the
  heap or the boot stacks are `KernelBuf`s.
* `map_region_total`, `sbrk_total`, `map_region_relF`, `sbrk_relF`
  (`MmTotal.lean`), `KernelFree.exit_relF`, `write_unchecked_relF`,
  `copy_to_user_relF`, `copy_from_user_relF` (`KernelFree.lean`): they
  return (given one heap growth for `map_region`, `PolicyTotal` for `sbrk`)
  and keep `Mmu.RelF`.

### System call layer and process lifecycle (`syscall.rs`, `process.rs`)

* `copy_in_uk`, `copy_out_uk`, `check_uk`, `read_cstr_uk`, the `sys_*_uk`
  theorems, `uk_steps` (`SyscallRust.lean`), `sys_kill_ran`, `sys_setfg_ran`,
  `sys_procinfo_ran` (`SyscallProc.lean`), `sys_spawn_done`
  (`SyscallSpawn.lean`), **`dispatch_done`** (`SyscallDispatch.lean`): every
  `sys_*` touches user memory only through the caller's own `Mm`, and every
  run of `dispatch` that returns is accepted `Steps` keeping `Mmu.Rel`.
* `dropArc_ran` (`ProcDrop.lean`), `wait_child_uk`, `sys_wait_uk`
  (`WaitRust.lean`), `setup_stack_reach` (`StackRust.lean`), `spawn_done`,
  `free_pn` (`SpawnRust.lean`): dropping a process reference, reaping,
  setting up the stack and every path of `process::spawn` are accepted
  `Steps`. `ProcLife.last_drop`, `ProcLife.race`: a finer model of the drop
  protocol.
* `dispatch_life` (`SyscallLife.lean`), `Life.reach_inv`, `Life.reach_pre`
  (`Lifecycle.lean`): the invariants `dispatch_done` needs (`Objs`, `TtbrQ`,
  `hself`, `hkeys`) hold whenever a process thread is on the core.

## What version 1 assumes for pt-os

This is the complete list of what `ptos_v1_isolation` rests on, each item
once, with the reason it is believed. Other documents cite it as "pt-os
assumption n". The two numbered lists after it ("Hardware assumptions",
"Rust code vs. the model") give detail that the items cite; the table after
them maps each hypothesis named in a theorem statement to its item.

**The machine**

1. **The ARM64 model is faithful** for what pt-os uses: the stage-1 walk,
   permissions, ASIDs, the TLB specification (any matching cached entry may
   be used; entries leave only by `TLBI`), exception and interrupt entry, and
   the instructions of the proved code. Why: it agrees with QEMU's Cortex-A53
   on 100,000 random executions of each of its 150 opcodes and with 32,000
   recorded vectors from Apple M4 and QEMU; the SIMD&FP extension is proved
   conservative (`xstep_conservative`) and agrees with the 1,000 `fppair`
   vectors. Not modelled: walk caches, and EL0 instructions outside the
   model's subset, which decode as UNDEFINED and are assumed to go through
   the MMU if they store (hardware assumptions 1 and 7, "Rust code vs. the
   model" item 10).
2. **One core.** No other core runs: the secondary cores wait on their
   spin-table slot until `kernel::start` releases them, and each `TLBI ...IS`
   is complete before the next instruction. The exclusive monitor succeeds on
   the first try. Why: version 1's scope; pt-os issues the broadcast
   invalidations and barriers a multicore proof would need (hardware
   assumptions 2 and 4).
3. **No caches.** Memory is flat; `DSB`, `ISB`, `DC CVAU` and `IC IALLUIS` do
   nothing in the model, and the tables written with the MMU off at boot are
   what the cacheable walks then see. Why: pt-os issues the maintenance the
   architecture asks for; the boot-time case depends on the loader leaving no
   stale lines (hardware assumption 3, "Findings about pt-os").
4. **No DMA, and device registers are not memory.** Why: pt-os's `virt`
   devices (GIC, PL011, timer) do not write RAM; that every device address
   pt-os's proved paths touch lies below RAM, in no protected frame and no
   process's frame, is proved (`dev_not_protected`; hardware assumptions 5
   and 8).
5. **Physical addresses below 2^36.** pt-os's `IPS = 0` (32 bits) is
   stricter (hardware assumption 6).

**Boot**

6. **Entry:** the primary core of QEMU's `virt` machine at `_start`, at EL1h
   with the MMU off, `PSTATE.IL = 0` and no interrupts, the image loaded at
   its link address (`BootPre`); the other cores store nothing until
   released. Why: this is how QEMU enters a `-kernel` image; the link-time
   constants the proofs use (`InitRust.Link`: `kernel_region()`,
   `kernel_text()`, `BOOT_L1 = 0x40118000`, the heap bounds) are checked
   against the pinned ELF by `arm64/tests/extract.rs`.
7. **The Rust boot path's untranslated calls** (the console breadcrumbs, the
   heap's `init`, `sched::init_idle_thread`) meet `Calls`: they return, write
   no `TTBR0`, write memory only in their region (the heap's, or none),
   access devices only below RAM and leave the frame allocator alone; the
   ASID allocator starts in its initializer's state (`ASIDS`, in `.data`).
   Why: they touch only the console, the heap and `PERCPU`; `calls_skip`
   shows the contract can be met.
8. **The `os` crate's start-up**, from `kernel_main` to the first process, is
   kernel code under item 12's contract, and starts from the state the Rust
   boot path leaves (its memory, frame pool and ASIDs), with no process. Why:
   it is not translated; the `os` crate's state and the scheduler crate's
   are two translations of one machine, sharing memory, frame pool and ASIDs.

**The translation from Rust**

9. **`basalt-rust` and its trusted base** (`rust/README.md`): the translator,
   the semantics of the Rust primitives in `rust/Rust/Core.lean`, the meaning
   of each `asm!` template (`rust/Rust/Arm.lean`), atomics with their
   `Ordering`s ignored, kernel objects (`PerCpu`, `Tcb`, `Process`, the run
   queues) as state outside memory, and the models of the heap, the wait
   queue, `Arc` and drop glue. Why: the translator is a syntax-directed
   program (about 17,000 lines) over a subset of safe Rust, its output is
   SHA-256-pinned to the sources and evaluated on concrete calls as a sanity
   check (`PtOs.Frame.Examples`), but it is not verified. Tested on 31
   functions, those of `Generated/Frame.lean` and `Generated/Mmu.lean`: on
   random calls their translation returns, panics, changes the state and
   executes instructions as the source compiled by rustc does
   (`rust/README.md`, "Tested against rustc").
10. **The compiled code behaves as its translation.** Proved on the bytes of
    the pinned ELF: the boot path to `boot_primary`, `__pt_switch`, all 16
    exception vectors with the EL0 entry and exit, `irq_stack_top`,
    `irq_exit`, `el0_irq_leave`, the glue words of `__pt_el0_irq`,
    `mem::frame::try_free_frame` and `AddressSpace::unmap` (called with the
    pool's lock free; the path that waits for the lock is not covered), and
    the calling-convention discipline of `irq_dispatch`, `schedule_impl` and
    the 14 functions they call. That discipline rests on **A1** (`BodySafe`:
    each of 210 listed stores through a pointer that is not into the function's
    own frame changes no protected byte: the function's stack, the trap frame
    and `KCTX` block, its callers' frames outside the out-parameter windows,
    `PerCpu::current`, the code and the page tables; Rust's memory safety),
    **A2** (`schedule_impl`'s two `msr ttbr0_el1` keep the translation
    context the rest of the call needs), and the contracts of the callees not
    on the bytes (`Kids`): `__pt_switch` (the switch contract), the UART
    handler, the drop glue of a thread's entry closure, and the panic sinks,
    which never return. Everything else compiled is trusted to do what its
    translation does.
11. **Memory safety and layout of the rest of the kernel.** The kernel writes
    page-table frames only through the proved operations, and no frame on the
    allocator's free list (no use after free); kernel objects, heap blocks
    and stacks lie in no page table, user frame or free frame (the kernel
    heap); buffers lie in the heap or the boot stacks (`StackLayout`,
    `BufsLayout`: the allocator places its blocks in its heap and rustc its
    stack arrays on a stack); the field offsets read off the compiled code
    (`PerCpu`, `Tcb`); the identity map of the kernel's code and data;
    `VBAR_EL1`, `TCR_EL1` and `SCTLR_EL1` unchanged after boot (proved up to
    `kernel_main`); the translation's `DAIF` agreeing with `PSTATE`; the
    core's cached `ttbr0` naming what `TTBR0_EL1` holds (`exit_mm_steps`);
    and
    `TPIDR_EL1` holding this core's `PerCpu` (8-aligned) whenever the
    interrupt paths, the scheduler or the fatal-exception handler run (proved
    0 at boot, `BootPost.tpidr`, and set by `init_this_cpu`; no invariant of
    the whole run says so). Why: the rest of the kernel is safe Rust apart
    from the `unsafe` blocks the proofs cover; the layouts are from the pinned
    ELF ("Rust code vs. the model" items 2, 7 and 11).

**Code that is not translated, under contracts**

12. **Kernel code between process steps** (interrupt handlers, the UART
    handler among them, the scheduler, kernel threads, the `os` crate's
    start-up) writes no protected frame, no frame the model has free and no
    `TTBR0_EL1`, and changes neither allocator nor any process object; a
    switch loads the kernel's tables or those of the incoming thread's
    process (the TCB's saved `ttbr0` being its process's memory map's).
    Partly discharged: the translated `irq_dispatch`, `irq_exit` and
    `schedule_impl` meet it given the switch contract `SwitchOk` and the UART
    handler's `UartOk` (`irq_dispatch_exit_relF`), and their entry and exit
    paths keep `Good` on the bytes. What remains: `UartOk`, and the second
    half of `SwitchOk` (the threads that run while a thread is switched out
    are themselves such steps, for `guardFree σ`).
13. **The system call layer's untranslated functions** (the VFS, pipes, fd
    tables, the process table's accessors, the console, the scheduler's
    blocking calls, the clock and statistics, `Builder::spawn`, the image
    reads, `sbrk`'s two policy functions) meet `KOnly`, `KOnlyR`/`KOnlyRM`,
    `FindOk`, `ListOk`, `StatusOk`, `AllocOkR`, `Pure` and `PureB`;
    `process_main`'s own calls meet `MainOk` (`run_user` writes only the
    process's frames, which each EL0 instruction does by
    `el0_step_confined`; `set_address_space` loads the tables it is given,
    `SetAsOk`, which `set_address_space_steps` proves of the core crate's
    translation); a process is one kernel thread, so no other thread has the
    exiting process's `TTBR0` saved (`exit_tcb`). Each contract holds in
    every system the state is related to by `Mmu.Rel`. Why: they are safe
    Rust with no access to page tables (`Mm::space` is private to `mm.rs`,
    and the `os` crate's only `unsafe` blocks are `mm.rs`'s two copies and
    `process.rs`'s two `set_address_space` calls).
14. **The fatal-exception handler's console and formatter.**
    `PanicWriter::write_str` returns and writes no memory and no `TTBR0`
    (`ConsoleOk`; it writes only the PL011's registers), and `core::fmt` is
    any function from the format string and arguments to strings. For
    `fatal_exception_panicked` only, the console also leaves `PANICKED`
    alone (`ConsoleKeepsPanicked`).
15. **Atomic steps.** Each system call (with the run-loop iteration around
    it), `spawn`, `wait` and `exit_process` is one step, and each page-table
    operation is atomic under its locks; the assembly paths run with
    interrupts masked; preemption inside a step is covered only by reading
    the contracts "as the calling thread sees it". Why: single core with the
    locks pt-os takes; that a TLB fill in the middle of a page-table
    operation sees the old or the new tables is argued, not proved ("Rust
    code vs. the model" item 1).
16. **The EL0 paths' hypotheses:** the user's `PSTATE` at a trap is an EL0t
    one with `DAIF` and `IL` clear (`userPState`; EL0 writes to `DAIF` trap
    while `SCTLR_EL1.UMA = 0`), `run_user`'s `frame.spsr &= 0xf000_0000`
    gives exactly such an `SPSR` (not proved in Lean), and the kernel's
    translation of its stack, code and vectors does not depend on what user
    code writes into its own frames (`UserLayout`).

**Scope**

17. **Runs that return.** The theorems are about runs that return; a panic
    aborts pt-os. Freedom from panics is proved for the frame allocator,
    `map`, `unmap`, `AddressSpace::new` and `Drop`, `map_region`, `sbrk`
    (given one heap growth and `PolicyTotal`), `irq_dispatch` (release
    builds, under `TInv`, if the GIC eventually answers spurious:
    `GicQuiets`) and `schedule_impl` (under `CtxOk`, `SInv` and
    `SwitchTotal`); everywhere else only the runs that return are covered.

### Hardware assumptions

1. **The ARM64 model is faithful** for the parts used: the stage-1 walk
   (4 KiB granule, T0SZ = 25, start level 1, TTBR0 only, EPD1 set), AP,
   UXN/PXN, PXNTable, nG and ASID matching, and the TLB specification
   (`LookupChoice`). The model has no walk caches; pt-os's `TLBI`s invalidate
   them on hardware.
2. **Single core for the TLB argument.** The model has one TLB; pt-os's
   `TLBI ...IS` with `DSB ISH`/`ISB` is assumed complete on all cores before
   the next instruction (`rust/Rust/Arm.lean` folds `IS` into the local
   `tlbi`).
3. **No caches.** Data and instruction caches, coherency and the need for
   `DSB`/`ISB` between a table store and a walk are not modelled; their
   sufficiency is assumed. This covers the boot-time stores made with the MMU
   off (tables, `__pt_boot_dtb`) being what cacheable walks and loads see,
   and `sync_icache`'s `DC CVAU`/`IC IALLUIS` making code written through the
   identity map visible to instruction fetch.
4. **Sequential consistency or locks held.** Concurrent page-table updates
   are serialized (each process's `Mm` in a `Mutex`, `os/src/process.rs:110`;
   spin locks for the frame and ASID allocators).
5. **No DMA**; physical memory is reached only through the MMU (and the
   kernel's identity map at EL1).
6. **Physical address size.** Frames are below 2^36; output-address-size
   faults are not modelled.
7. **Interrupt and exception entry** do not change the translation registers
   or the TLB (proved of the model, `exception_kstep`, `irq_kstep`; assumed
   of the hardware as part of assumption 1).
8. **Device registers are not memory.** A load or store to a device register
   (the GIC, the PL011, the interrupt controllers' IPI registers) reads what
   the device answers and changes no RAM; the model's memory at those
   addresses is not what they read or write. That the addresses lie below
   RAM is proved (`dev_not_protected`); that the devices do not write RAM is
   assumption 5.

### Rust code vs. the model

1. **Operations are atomic steps.** Each of `AddressSpace::new`, `pte`'s
   allocating branch, `map`'s store, `unmap`, `Drop` and `asid_free` is one
   `KStep` (the decomposition is proved: `map_refines`, `unmap_refines`,
   `new_refines`, `drop_refines`). A TLB fill in the middle of one walks the
   old or the new tables, both of which the proof handles; this
   interleaving is argued, not proved. That nothing runs in between is the
   lock assumption (hardware assumption 4).
2. **The frame allocator** is translated and proved (section "What is
   proved"). What remains: the translation's trusted base (raw pointers valid
   when non-null and aligned; each call atomic under `IrqSpinLock`; the
   `asm!` meanings, with `mrs ctr_el0` a constant); what `kernel_region()`
   returns, a link-time fact checked against the ELF; and, for `rel_boot`,
   `Good`, the machine's memory being the translation's, `ASIDS` in its
   initial state, `PoolInv`, the pool's frames free in the model and no frame
   owned by an address space, all established for `σBoot` by the boot proofs
   (`boot_rel`, `init_rel`). The pool starts at `max(__kernel_end, the next
   2 MiB boundary after __text_end)` (`frame.rs:103`), so it holds no code
   frame (`Inv.text_own`). `mmu.rs`'s `is_mapped` (an `AT S1E1R` probe) and
   `el1_executable` (an `i32` local) are not translated and not used by the
   operations.
3. **The ASID allocator** (`mmu.rs:282-317`) is translated and proved: its
   bitmap is `asidUsed` (`AsidsOk`), so `asid_alloc` returns an ASID no live
   address space has; `drop_refines` derives `asid_free`'s requirement from
   `Inv.asid_inj`.
4. **`Drop` order.** `KStep.destroy` requires that `TTBR0_EL1` does not hold
   the destroyed address space's tables; its TLB entries may outlive the step
   because its ASID stays allocated until `freeAsid` invalidates it
   (`TlbOk`). `exit_process` loads the kernel's tables first
   (`exit_mm_steps`); `spawn`'s error-path drops happen under the spawning
   thread's tables, on an address space never loaded (`spawn_rollback`,
   `live_drop`). On several cores the condition would be that no
   core has it loaded.
5. **`sbrk` and `map_region`** are sequences of `map`/`unmap` with rollback,
   proved on their translation (`map_region_reach`, `sbrk_reach`).
6. **Descriptor values.** `pa | FLAGS` equals the model's `mkDesc` for every
   frame below 2^36 and every permission but W+X (proved, see "What is
   proved"), for `virt`'s boot tables for every entry, and for the Pi only
   on samples (`Concrete.rust_desc_*`).
7. **Stores.** `write_volatile` of a `u64` is an aligned 8-byte store
   (`writeUsize_slot`); zeroing a frame and copying `BOOT_L1` are one
   `writeTable`. The kernel never writes a page-table frame except through
   the operations (Rust memory safety of the rest of the kernel); the
   allocator writes only the frame it returns and a freed frame's link word
   (proved).
8. **Kernel tables.** `BOOT_L1`/`BOOT_L2`/`BOOT_L3` are fixed after boot
   (`KernelOk`, `KernelMem`; `unmap_boot_blocks` only touches the Pi's L2
   blocks before any address space exists). Proved for `virt` on the ELF's
   machine code; for the Pi (`rpi0w2.ld`, `kernel8.img`) checked by
   evaluation only (`Concrete.rpi_kernelOk`). That the code lies in the
   2 MiB block holding `__kernel_start` is checked for the pinned ELF
   (`__text_end = 0x400ab000`) and is the linker scripts' `ASSERT` otherwise.
9. **Control registers.** `cpu_setup` makes `CtrlOk` hold (proved for
   `virt`); they stay so up to `kernel_main` (proved) and after it (assumed:
   the Rust code does not write them); only `TTBR0_EL1` changes, by
   `set_ttbr0` (`TtbrOk`). The ASID is `TTBR0_EL1[55:48]` (`TCR.AS = 0`).
10. **EL0 steps.** An EL0 instruction is one `stepWith` (`el0_step_kstep`).
    That EL0 cannot write EL1 registers or issue TLBI is the model's
    semantics, checked against hardware as far as the vectors go.
    Instructions outside the subset (SIMD and FP beyond the extension,
    atomics, `LDTR/STTR`, exclusive pairs, `DC ZVA`) decode as UNDEFINED, so
    the theorem says nothing about them on hardware; a store by one is
    assumed to go through the MMU. A faulting instruction leaves memory
    unchanged in the model (the Arm ARM makes partial writes UNKNOWN).
11. **Kernel instructions.** EL1 code is not stepped through the model: its
    effect is a `KStep`. For the translated Rust (`El1Rust.lean`,
    `IrqRust.lean`, `SchedRust.lean`, `MmRust.lean`, `FatalRust.lean`) this
    is proved; what their compiled stack frames and the objects they write
    occupy (outside the protected frames) is assumption 11; for the threads
    that run while a caller is switched out it is `SwitchOk` (assumption 12).

### Hypotheses named in the theorems

| Hypothesis | Where | What it says | Item |
|---|---|---|---|
| `BootPre` | `BootSpec.lean`; `boot_correct`, `reset_to_relF` | entry state | 6 |
| `Link` | `InitRust.lean`; `reset_to_rel_elf` | link-time constants | 6 |
| `Calls` | `InitRust.lean`; `init_rel`, `reset_to_rel` | untranslated boot calls | 7 |
| `SwitchPre`, `IdAt`, `CodeOk` | `SwitchSpec.lean`, `Arm64.SymExec`; `pt_switch`, the vector paths | entry layout, code in memory, identity map | 11, 15 |
| `PushPre`, `RunArg`, `UserRun` | `TrapSpec.lean`, `Trap.lean`; `run_user_enter`, `syscall_round_trip` | `KCTX` block and 800-byte frame layout, not page tables; `process_main` writes only `frame.x[0]` | 11, 13 |
| `userPState`, `UserLayout` | `Arm64.SymTrap`, `TrapChain.lean`; `user_syscall_round_trip`, `user_trap_exit` | user `PSTATE` shape, kernel translation independent of user writes | 16 |
| `El1Stack` | `El1.lean`; `el1_irq_round_trip` | `SP_EL1` 16-aligned, 800 free bytes, identity-mapped, not a table | 11 |
| `Returns`, `Returns0` | `El1.lean`, `El0IrqBin.lean` | AAPCS64 return of a Rust call; derived for the runs that return in `el1_irq_round_trip_comp`, `el0_irq_round_trip_comp` | 10 |
| `BodySafe` (A1, A2), `Kids`, `GC`, `Lay` | `Disc.lean`, `DiscCompose.lean`, `DiscEntry.lean` | the discipline's assumptions, remaining callee contracts, entry context and stack bounds; the out-parameter windows (`OUTS` in `tools/gen_disc.py`) | 10, 11 |
| `El0Lay`, `El0Code`, `KxCode` | `El0IrqBin.lean`, `RustCalls.lean` | rustc's offsets (`PerCpu`: `id` 0, `current` 8, `need_resched` `0xf1`; `Tcb::user_interrupt` `0xc2`), a current thread, identity map | 11 |
| `FreePre` | `FrameBin.lean`; `try_free_frame_bin` | `POOL` in memory is the translation's pool under rustc's layout (`Fields`) and satisfies `PoolInv`, its lock is free, and memory outside a region with `POOL` and the stack is the translation's; the code, `POOL`, the 16 bytes below `SP` and the frame freed are disjoint where the function writes, and identity-mapped | 11 |
| `UmPre` | `UnmapBin.lean`; `unmap_bin` | the same for `unmap`, with the 64 bytes below `SP` and the `AddressSpace` under rustc's layout (`SelfAt`: `l1` 0, `pages` 8, `asid` 16), disjoint from the frames of the address space; its page tables are identity-mapped; `Mmu.Rel` and `Handle`, as in `unmap_refines` | 11 |
| `TPIDR_EL1 % 8 = 0` (`hT`, `CtxOk.tp8`, `this_cpu_ok`'s `h8`) | `fatal_exception_stops`, `fatal_vector_stops`, `schedule_impl_total`, `irq_dispatch_total`, `El1Rust` | `TPIDR_EL1` 8-aligned (and nonzero where `this_cpu` is used) | 11 |
| `TtbrArg`, `TcbTtbrOk` | `El1Rust.lean`; `set_address_space_ok` | callers pass a live address space's `TTBR0` and switch to 0 before dropping it | 13 |
| `SchedOk`, `Kept`, `Accepted` | `El1Rust.lean`, `SchedRust.lean`, `IrqRust.lean` | a call is accepted: `InsOk` instructions, no protected byte, allocators alone (conclusions, and hypotheses where a callee is a parameter) | - |
| `SwitchOk` | `SchedRust.lean`; `schedule_impl_kept`, `irq_exit_steps_sched`, `irq_dispatch_exit_relF` | the switch contract | 12 |
| `UartOk`, `UartTotal` | `IrqRust.lean`; `irq_dispatch_kept`, `irq_dispatch_total` | the UART handler keeps the state, returns | 12, 17 |
| `TInv`, `GicQuiets`, `CtxOk`, `HeapOk` | `IrqRust.lean`; `irq_dispatch_total` | pt-os invariants, no interrupt storm, release build, no failed allocation | 11, 17 |
| `SInv`, `SwitchTotal`, `CtxOk` | `SchedTotal.lean`; `schedule_impl_total` | pt-os invariants (IRQs masked, ids, current and idle threads), counts below `2^63 - 2`, canary intact, no failed allocation, the handoff protocol | 17 |
| `ConsoleOk` | `FatalRust.lean`; `fatal_exception_stops`, `fatal_vector_stops` | the panic console returns, writes no memory or `TTBR0` | 14 |
| `ConsoleKeepsPanicked` | `FatalRust.lean`; `fatal_exception_panicked` only | the console leaves `PANICKED` set | 14 |
| `KernelBuf`, `StackOk`, `BufsK`, `StackLayout`, `BufsLayout` | `MmRust.lean`, `ArgsRust.lean`, `SyscallRust.lean`, `BufLayout.lean` | kernel buffers in no table, user or free frame; derived from placement in the heap or boot stacks | 11 |
| `Pure` | `ElfRust.lean`; `load_reach` | the image reads change no page-table state | 13 |
| `PolicyTotal` | `MmTotal.lean`; `sbrk_total` | `sbrk`'s policy functions return and change no page-table state (`sbrk_reach` takes the second half as `hmpp`, `hufa`) | 13, 17 |
| `KOnly`, `KOnlyR`, `KOnlyRM`, `PureB` | `SyscallRust.lean`, `StackRust.lean`; `dispatch_done`, `spawn_done` | opaque calls change no table, user frame, free frame, allocator, ASID, `asm!` log, buffer address, memory map, process count, pid or process table, as the calling thread sees it | 13 |
| `FindOk`, `ListOk`, `StatusOk`, `AllocOkR` | `ProcDrop.lean`, `SpawnRust.lean` | new references from `find`/`list`; an exited process has no memory map; a fresh pid | 13 |
| `MainOk`, `SetAsOk` | `Lifecycle.lean`; `Reach`, `ptos_v1_isolation` | `run_user` writes only the process's frames; `set_address_space` loads its argument's tables | 13 |

## Not proved

* Several cores: each core's EL0 steps against a shared TLB invalidated by
  broadcast `TLBI`s, under the Armv8 memory model (hardware assumption 2).
* Boot other than the primary core of the `virt` image entered at EL1: entry
  at EL2 or EL3 (`__pt_el_to_el1`'s `eret` paths; the model has EL0 and EL1
  only), the secondary cores' path, and the Raspberry Pi image (its tables
  are checked by evaluation only, "Rust code vs. the model" item 8; its
  `dispatch_irqs` and boot path are not translated). `boot_primary` is
  proved on its translation, not its bytes; `BootPost.tlb = []` is a fact of
  the model (on hardware the TLB may hold walks of `bootK`, which does not
  change).
* A functional simulation of the compiled Rust against its translation. On
  the bytes, `irq_dispatch`, `schedule_impl` and the functions they call are
  proved to keep the calling-convention discipline only, for the runs that
  return; `boot_primary`, the system call layer and the process lifecycle are
  proved on their translation only.
* The contracts of the untranslated code themselves (the UART handler, the
  VFS, pipes, fd tables, the process table's accessors, the console, the
  scheduler's blocking calls, `Builder::spawn`, the boot path's breadcrumbs,
  heap `init` and idle thread, the `os` crate's start-up), and that the other
  threads' code is accepted (`SwitchOk`'s second half).
* An invariant of the whole run saying what `TPIDR_EL1` holds.
* Total correctness beyond assumption 17: the `SInv` and `TInv` conditions
  that are pt-os invariants and the switch contract are stated, not proved;
  `irq_exit`, `irq_dispatch` in debug builds, the user copies, `translate`,
  the ELF loader, the system call layer and the boot path's untranslated
  calls are proved only for the runs that return.
* The bytes `map_region` writes as a footprint (what is proved is which
  tables change and which frames change owner), and that the VMAs agree with
  the page tables (isolation rests on the tables, not the VMAs).
* The rest of pt-os's `os` crate (the file system, pipes and the other
  kernel-object code beyond the contracts above).

## Findings about pt-os

No isolation bug was found: `map`, `unmap` (with `TLBI VAE1IS` before the
frame is freed), `Drop` and `asid_free` (with `TLBI ASIDE1IS` before the ASID
is reused) follow the discipline the proof needs; the negative example shows
the `TLBI` in `unmap` is necessary.

Fixed in pt-os:

* **No PXN on kernel RAM** (fixed in pt-os PR #2, d8c8d3b): the kernel's RAM
  blocks were executable at EL1 with `SCTLR_EL1.WXN = 0`, so user frames were
  executable through the identity alias ("ret2dir"). Every kernel mapping but
  the code pages is now PXN; `el1_fetch_text` proves it.
* **`free_frame` could not detect a double free** (fixed in pt-os PR #2,
  d8c8d3b); it now panics on one, so that half of the allocator assumption
  is checked at run time.
* **`sync_icache` overflow** (fixed in 95dd5b8): `start + len` or `a += line`
  overflowed near `2^64` (unreachable from callers). It now saturates and
  stops before wrapping; `sync_icache_ok` holds for every input.
* **`fatal_exception` did not call `stop_other_cpus()`** (fixed in 95dd5b8),
  so other cores kept scheduling user code after a fatal exception. It now
  does (`stop_other_cpus_eq`, `fatal_exception_panicked`).
* **`TPIDR_EL1` unzeroed at reset** (fixed in 95dd5b8): a fatal exception
  before `init_this_cpu` dereferenced a garbage `PerCpu` pointer (undefined
  behaviour, not an isolation break). `__pt_cpu_setup` now zeroes it before
  installing `VBAR_EL1` (`boot.rs:215`; `BootPost.tpidr`). The handler's
  proofs still take `TPIDR_EL1` 8-aligned as a hypothesis, since no
  whole-run invariant fixes it.

Open:

* **Stray interrupts on `virt` are not disabled** (`virt.rs:105-118`), though
  `kernel::stray_irqs` says the board code disables them. Only SGIs are
  enabled besides the timer and UART, so this cannot storm today, but a stray
  level-triggered source would keep `dispatch_irqs` looping (what `GicQuiets`
  excludes). Reported, not fixed.

Notes, not bugs:

* An exhausted kernel heap aborts the kernel (`map_region`'s VMA push,
  `RunQueue::push`, `StackPool::release`) instead of failing with `ENOMEM`.
* `sbrk`'s `page_up(old)` would overflow in debug builds for a break within a
  page of `2^64`, which no reachable `Mm` has (at most `HEAP_LIMIT`).
  `copy_raw`'s `va + done` wraps for a wrapping range, which `check` excludes.
* The claim "the last drop of a `Process` happens after `exit_process` took
  its `Mm`" is false: `ProcLife.race` exhibits a `procinfo`/`kill`/`setfg`
  reference outliving a failed `spawn`, whose drop destroys the child's
  never-loaded address space under another process's tables. The model
  accepts it and `dropArc_ran` proves it; `KOnly` does not claim otherwise.
* `__pt_el0_irq` tests `el0_irq_leave`'s `bool` with `cbnz w0` (32 bits;
  AAPCS64 defines 8); correct for the pinned build (`cset w0`), `tbnz w0, #0`
  would not depend on the compiler.
* `PT_ENTRY` has no dedicated exception stack: a kernel stack overflow
  re-enters entry 4 800 bytes lower; FIQ and SError from EL0 write their
  fatal frame below the `KCTX` block on the thread's kernel stack. Both
  paths are fatal.
* Boot tables and `__pt_boot_dtb` are written with the MMU and data cache off
  and read by cacheable walks afterwards with no `DC IVAC` in between; stale
  loader lines would be seen (hardware assumption 3; QEMU has no caches).

## Pin

* pt-os commit **95dd5b8** (`main`, PR #3 merged). The source files
  `basalt-rust` translates are copied in `rust/tests/ptos-src`; each
  generated `PtOs/Generated/*.lean` file records the SHA-256 of every file it
  read, and `rust/tests/ptos_*.rs` check the copies, re-translate them and
  (with `PTOS_SRC` set) check a pt-os checkout against the hashes.
* The byte-level proofs use one `virt` ELF built from it, SHA-256
  `d1c66bf796c2e2e1a14f2fa61c1a3a468243edbb70ef26753e2b1b51b38aa843`. Its
  words (`arm64-oracle extract`, `arm64-oracle closure`) and symbol addresses
  are re-checked by `arm64/tests/extract.rs` (skipped when the ELF is
  absent).
