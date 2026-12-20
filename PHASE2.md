# Phase 2 plan: an ARM64 model, pt-os specifications and the first proofs

Phase 2 starts once the elaborator front end and the `tactic/` crate are
usable. Its target is pt-os (the `preemptive-threads` repository):
- the core crate `src/` is about 7,100 lines;
- the OS `os/` is about 4,700 lines;
- about 60 `asm!`/`global_asm!` sites.

## Prerequisites (end of Phase 1, or Phase 1.5)

1. **Tactics (`tactic/`)**, mostly **done**: everything listed below exists, with `omega` a proof-producing omega test over Nat and Int (rounding, exact equality elimination, dark and grey shadows). The `basalt` CLI lives in `tactic/`. `intro`, `exact`, `apply`, `refine`, `rfl`,
   `rw`, `induction`/`cases`, `simp` (rewriting with a lemma set and
   congruence), `constructor`, `exists`, `decide`, plus an `omega`-style
   decision procedure for linear Nat/Int arithmetic. Every tactic produces
   a term that the kernel checks. No tactic is trusted.
2. **Well-founded recursion** in the elaborator, compiled to `Acc.rec`, so
   specifications can define functions on bit vectors and addresses
   naturally.
3. **Library:** `Fin`, `BitVec n` (as `Fin (2^n)`), `UInt8/32/64`, `List`,
   `Array` (as a list-backed structure), finite maps, and the bitwise
   operations. The Nat acceleration from Phase 1 makes `decide` on concrete
   64-bit values cheap.
4. **Export of every proof**, and re-checking by `checker2` in CI.

## The ARM64 model (`arm64/`)

The model is written in Basalt's own surface language, as `.lean`
files under `arm64/` with a Rust crate that bundles them. It is a
*semantic* model that pt-os code is proved against.

- **State:**
  - general registers X0–X30, SP_EL0/SP_EL1, PC, PSTATE (NZCV, DAIF, EL,
    SPSel);
  - the system registers pt-os touches: SCTLR_EL1, TCR_EL1, MAIR_EL1,
    TTBR0_EL1, VBAR_EL1, ELR_EL1, SPSR_EL1, ESR_EL1, FAR_EL1, TPIDR_EL1,
    CNTV_*;
  - memory as a function from physical addresses to bytes.
- **Instructions:** the subset pt-os actually executes in assembly and in
  the functions we verify. We obtain it by disassembling `kernel8.img`
  (`llvm-objdump`) and collecting the mnemonics: integer ALU, loads and
  stores (including pairs and exclusives), branches, `mrs`/`msr`,
  `svc`/`eret`, barriers (`dsb`/`isb` are no-ops in the sequential model),
  `tlbi`.
  **Measured** with `llvm-objdump -d` on
  `target/virt/aarch64-unknown-none/release/pt-os`:
  - 42,879 instructions and 128 distinct mnemonics.
  - The integer core: `mov/add/sub/and/orr/eor/lsl/lsr/csel/cset/cinc/ccmp/madd/
    msub/mul/umulh/udiv/ubfx/bfi/bfxil/extr/clz/rbit` and the flag-setting
    forms.
  - Plain loads and stores, `ldp/stp`, `ldur/stur`.
  - The branches `b/b.cond/bl/blr/br/ret/cbz/cbnz/tbz/tbnz`.
  - A heavy share of exclusives and acquire/release accesses, about 3,700 in
    all (`ldaxr(b)/stxr(b)/stlxr(b)/ldar(b)/stlr(b)/clrex`): every Rust
    atomic compiles to these. The sequential model gives them their
    single-core meaning, with an always-succeeding monitor whose failure
    is non-deterministic.
  - A small amount of SIMD (`ld1/ld4/movi/dup/ushr/addp/cmtst/...`, about
    150 in all) from `memcpy` and the compiler's string routines. It is
    modelled per lane only where a verified function reaches it.
  - System registers: DAIF (about 1,250 accesses: interrupt masking around
    every lock), TPIDR_EL1, CNTPCT/CNTFRQ/CNTP_*, ELR/SPSR/ESR/FAR_EL1,
    TTBR0/TCR/MAIR/SCTLR/VBAR_EL1, SP_EL0, and the one-shot EL3/EL2 setup
    registers in `_start`.
  - TLB maintenance: `tlbi aside1is` ×4, `vae1is` ×1, `vmalle1` ×1.
  - Cache maintenance: `ic iallu(is)`, `dc cvau`.
  - Exception instructions: `svc/eret/hvc/smc/brk/udf`.

  `tools/isa-subset.sh` recomputes this list for each pt-os
  build, and CI fails if a verified function uses an instruction the model
  lacks.
- **Exceptions:** entry (vector offset by type and source EL, saving
  ELR/SPSR, masking DAIF) and `eret`.
- **Address translation:** stage 1, EL1&0 regime, 4 KiB granule, the
  T0SZ=25 configuration pt-os uses, levels 1–3, block and page
  descriptors, AP[2:1], UXN/PXN, nG plus the ASID, and the MAIR attribute
  index. The TLB is modelled as a set of cached walks that may be stale
  until a matching `tlbi`. This is what makes the ASID-reuse and
  unmap-invalidate claims meaningful.
- **Not modelled in 2a**, with each omission listed in a `ASSUMPTIONS.md`
  that a theorem's statement must cite:
  - caches;
  - weak memory (in 2a, every theorem is about a single core or holds a
    lock);
  - the GIC and timer as devices (treated as oracles for interrupt
    arrival);
  - floating point and SIMD.

  SMP comes in 2c, against the Armv8 axiomatic memory model.
- **Validation of the model itself:** for every modelled instruction, run
  random states through both the model (via `#eval`/`#reduce` on literals)
  and QEMU's TCG or real Cortex-A53 hardware, using the `tools/` harness
  pt-os already has, and compare. A model that is only trusted is the
  weakest link, so this differential testing is required.

## Specifications (`ptos-spec/`)

Targets are ordered by value over cost:

1. **Address-space isolation**, the headline theorem. For a user address
   space built by `AddressSpace` (`os/src/mm.rs`, `src/arch/mmu.rs`):
   - every EL0 access that translates hits a frame owned by that process;
   - no kernel mapping is EL0-accessible (AP=00, UXN);
   - user pages are PXN.

   The page-table construction is modelled in the logic, and its
   correspondence with the Rust code is established as in the "code to
   logic" section below.
2. **`translate` agrees with the hardware walk** (`mm.rs::translate`
   against the model's translation function), and `check`,
   `copy_from_user` and `copy_to_user` never touch memory outside the
   checked range.
3. **Context switch** (`src/arch/context.rs`, `__pt_switch`): it preserves
   the AAPCS64 callee-saved registers (X19–X30, SP) of the outgoing thread
   in its saved frame, restores those of the incoming one, and returns into
   it. Proved directly on the assembly in the ARM64 model.
4. **Exception vectors** (`src/arch/vectors.rs`): a trap from EL0 saves the
   full user register file, and the return path restores it exactly, except
   for the registers the syscall ABI writes.
5. **Scheduler data structures** (`src/sched/runqueue.rs`, `sleep.rs`):
   functional invariants (no lost or duplicated threads), proved on a
   translation of the Rust code.
6. **Syscall layer** (`os/src/syscall.rs`): totality (every input returns
   an errno or a value) and no panics on user-controlled input.

### The system call layer: scope

For isolation, `syscall::dispatch` (`os/src/syscall.rs:161`) matters only
through what it does to the page tables, `TTBR0` and user memory. The 27
calls split as follows.

| Effect on the isolation-relevant state | Calls | Through |
|---|---|---|
| Page tables, address spaces | `exit` (0), `spawn` (6), `sbrk` (12), `wait` (7) | `exit_process` (`set_address_space(0)`, the `Mm`'s drop = `Drop for AddressSpace`); `process::spawn` (`Mm::new`, `elf::load`: `map_region`, `write_unchecked`, `sync_icache`, `init_heap`; `setup_stack`: `map_region`, `write_unchecked`); `Mm::sbrk` (`map`/`unmap` with rollback); `wait_child` (reaps a zombie whose `Mm` exit dropped) |
| User memory | `write`, `read`, `open`, `readdir`, `spawn`, `wait`, `pipe`, `procinfo`, `sysinfo`, `unlink`, `mkdir`, `chdir`, `getcwd`, `stat`, `hwinfo` | `syscall.rs`'s `copy_in`/`copy_out`/`check`/`read_cstr` (lines 205-219) on the calling process's `Mm`: `Mm::copy_from_user`, `copy_to_user`, `check`, `read_cstr` (`mm.rs:158-237`), which translate page by page through the process's own tables (`copy_raw`, `translate`) |
| Kernel objects only | `close`, `kill`, `getpid`, `sleep`, `yield`, `dup2`, `uptime`, `cpu`, `setfg`, `ioctl`, and the VFS, pipe, console and process-table parts of the others | the fd table, `TABLE`, the console, the scheduler |

Mapping and unmapping happen only in `Mm::map_region` and `Mm::sbrk`; the
`os` crate's only `unsafe` blocks are `mm.rs`'s two copies and
`process.rs`'s two `set_address_space` calls, and `Mm::space` is private
to `mm.rs`. So the memory-relevant part is `os/src/mm.rs` plus the exit
sequence, and that is what is translated (unit `ptos-mm`) and proved
(`ptos-spec/PtOs/MmRust.lean`): `map_region` and `sbrk` are runs of
`map_refines`/`unmap_refines` steps of the caller's address space with no
`TTBR0` write; the user copies touch only the caller's frames or fail
with `EFAULT`; `Mm::new` is `new_refines`; the exit sequence frees
exactly the address space's frames and ASID (`drop_refines`) and keeps
`TcbTtbrOk`. The ELF loader `elf::load` is translated too (a file of the
`ptos-mm` unit) and proved a run on the new process's address space alone
(`ptos-spec/PtOs/ElfRust.lean`, `load_local`); with `Mm::new` it maps into
the new process only frames that were free (`spawn_load`), and `spawn`'s
error paths, which drop the never-loaded `Mm` under the spawning thread's
tables, are accepted by the model since `KStep.destroy` was generalized to
any address space that is not loaded, and roll it back (`spawn_rollback`).
`dispatch` and every `sys_*` are translated too (`os/src/syscall.rs`, files
of the `ptos-mm` unit, with the calling `Process` an object holding its
`Mutex<Option<Mm>>`) and proved (`ptos-spec/PtOs/Syscall*.lean`): every
`sys_*` but `spawn` changes no page table and writes user memory only
through the calling process's `Mm` (`sys_*_uk`), `sys_spawn` is that up to
its call of `process::spawn` (`sys_spawn_split`), and `dispatch` is a run of
accepted steps keeping `Mmu.Rel` (`dispatch_done`), with `sbrk` through
`sbrk_reach`. `process::spawn`, `Mm::setup_stack` and `wait_child` are
translated too (with the process table as a list of pairs, `Arc<Process>`
counted with its drop glue, the local `Mm`'s drop, `Arc::new`, the exit
wait queue) and proved (`ptos-spec/PtOs/{ProcDrop,WaitRust,StackRust,SpawnRust,SyscallProc}.lean`):
`spawn` is a run of accepted steps keeping `Mmu.Rel` on every path
(`spawn_done`, which discharges the former `SpawnOk`), `wait_child` touches
only kernel objects (`wait_child_uk`), and dropping a process reference is
accepted (`dropArc_ran`: at the last reference, another process's
never-loaded address space destroyed); the drop discipline is proved on a
model of the lifecycle protocol (`ProcLife.last_drop`: the last drop of a
process with a memory map is of one that never started; `race`: the
stronger "only after exit took it" is false). Not translated: the VFS,
pipes, the process table's accessors and the console, parameters under
stated contracts (`KOnly`, `FindOk`, `ListOk`, `StatusOk`, `AllocOkR`;
`ptos-spec/ASSUMPTIONS.md`, "The system call layer", "Process creation
and reaping").
`process_main` and `exit_process` are translated too, and the lifecycle is
proved on the translation (`ptos-spec/PtOs/{SyscallLife,Lifecycle}.lean`):
`dispatch` keeps the calling process's invariants and `RelF`
(`dispatch_life`, with `KOnly` now excluding writes to free frames), and
an invariant of process objects, threads and `TTBR0_EL1` holds in every
state reachable by system calls, process starts and exits, the kernel's
own `spawn` and `wait`, other kernel code and switches (`reach_inv`), so
`dispatch_done`'s hypotheses do (`reach_pre`). pt-os's v1 headline,
`PtOs.Life.ptos_v1_isolation`: from reset, every such state is
`Mmu.RelF`-related to a state of the isolation model satisfying `Good`;
what it rests on is the last section of `ptos-spec/ASSUMPTIONS.md`.

## Code to logic

There are two routes, and both are used:

- **Assembly and hot paths: binary-level.** The model gives semantics to
  machine code. A small decompiler turns a function in `kernel8.img` into
  a term over the model state, the way seL4's binary verification works.
  A proof about it therefore does not trust rustc or LLVM. This applies to
  targets 3 and 4, and to the compiled `translate`/`check` once 2 holds at
  the source level.
- **Safe Rust data structures: a functional translation.** In the style of
  Aeneas, a `ptos-spec` tool translates the MIR of selected safe-Rust
  functions (borrows become pure state updates) into definitions in the
  logic. Proofs about those definitions then carry over to the code. The
  translator is in the trusted base unless its output is also related to
  the binary. Ending that trust, by relating the translation to the
  decompiled binary, is a Phase 3 goal.
  **Status:** the first translator, `rust/` (`basalt-rust`), works on the
  source with `syn` rather than on MIR. It covers the subset the frame
  allocator and the page tables (`mmu.rs`: loops, raw pointers, TLB
  maintenance `asm!`) need, and refuses everything else
  (`rust/README.md`).

## Self-verification (MetaCoq-style), Phase 2b and 3

1. Formalize the kernel's typing judgment, reduction and definitional
   equality *in the logic*, following DESIGN.md exactly, together with the
   export format's semantics.
2. Write a reference checker as a definition in the logic, mirroring
   `checker2`, and prove it sound against the judgment. It must be fast
   enough to run by evaluation on small exports.
3. Prove the meta-theory we can within our own consistency limits: subject
   reduction for the core and, for the predicative fragment, confluence of
   the reduction relation. Gödel's second incompleteness theorem rules out
   proving the system's own consistency in itself, so what we do is relative
   consistency: we prove a model construction under one extra universe,
   with the assumption stated as such.
4. Relate the Rust kernel to the reference checker by differential testing
   against `checker2` (already in place) and against the evaluated reference
   checker. A proof about the Rust source needs the Rust-to-logic route
   above. The kernel uses `Arc` sharing, so we translate a purely
   functional variant and test it for equivalence against the real kernel.

## Milestones

| Milestone | Deliverable | Done when |
|---|---|---|
| 2.0 (**done**) | tactics, well-founded recursion, BitVec/UInt64 library | the stdlib proves `BitVec` ring laws, all checked by both checkers |
| 2.1 (**done**: the model agrees with QEMU's Cortex-A53 on 15,000,000 random executions, 10^5 for each of the 150 opcodes the decoder accepts, with edge values, unaligned addresses and faults, and with the 28,000 checked-in vectors (QEMU and Apple M4); the run is evaluated by kernel reduction rules, 15,101 of its vectors also by the kernel itself, see `arm64/VECTORS.md` §10. It found three deviations, all fixed in the model before the full run: DC CVAP (Armv8.2) is UNDEFINED, WFI at EL0 traps, WFE is modelled with its event register set. Not covered: WFI at EL1, HLT, DC/IC at EL0, and the WFE event register) | ARM64 state, instruction subset, exceptions | model matches QEMU on 10^5 random instruction executions per opcode |
| 2.2 (**done**) | translation model, TLB as stale cache | the pt-os page-table layout is proved to give the documented permissions |
| 2.3 (**done**: translation, stores and every EL0 instruction step) | isolation theorem on the modelled page tables | target 1 proved; ASSUMPTIONS.md lists every gap |
| 2.4 (**done**: `pt_switch` on the 43 words extracted from the SHA-256-pinned ELF; SIMD&FP pair extension proved conservative) | decompiler plus `__pt_switch` | target 3 proved on the actual bytes of `kernel8.img` |
| 2.5 (**done**: all 16 vector entries, `__pt_run_user`, `__pt_eret_to_user`, `__pt_el0_sync`, `__pt_el0_irq`, `__pt_leave_user`, `__pt_sync_el1h`, `__pt_irq_el1h`, `__pt_trap_return` and the twelve `__pt_fatal_*` handlers on the words extracted from the pinned ELF; the chain from `run_user`'s `eret` through any number of user instructions to the exception and back to `run_user`'s caller is proved (`user_trap_exit`), as are the EL1 IRQ round trip and that fatal handlers never return to EL0 or touch user frames; the SIMD&FP pair extension (D and Q) is proved conservative and agrees with 1,000 QEMU vectors, and so is a second SIMD&FP extension for `irq_dispatch`'s vectorized copy (`LDR`/`STR Q`, `DUP Dd, Vn.D[i]`, `STP`/`LDP D` pre- and post-index: conservative, `xstep_conservative`, and 10,000 QEMU executions per form, all agreeing, arm64/VECTORS.md §10.5). The Rust code the paths call is translated and proved accepted where it can be (`irq_stack_top`, `el0_irq_leave`, `irq_exit` up to `schedule_impl`, and `set_address_space`, in `PtOs/El1Rust.lean`: their page-table, `TTBR0` and memory effects are `KStep`s the isolation theorem accepts). `irq_stack_top` and `kernel::irq_exit` are also proved on their compiled bytes and tied to the translation (`PtOs/RustCalls.lean`: same return value, same branch, only scratch registers and flags written), so `el1_irq_round_trip_bin` discharges `irq_stack_top`'s `Returns` and reduces `irq_exit`'s to `schedule_impl`'s. The glue words 44–48 of `__pt_el0_irq` and `arch::user::el0_irq_leave` (22 words, an exclusive-monitor swap) are proved on the bytes too, with `el0_irq_leave` tied to its translation (`PtOs/El0IrqBin.lean`), so `el0_irq_round_trip_bin` runs an IRQ taken at EL0 back to user mode or out of `run_user` with only `irq_dispatch`'s and `schedule_impl`'s `Returns0` assumed. `irq_dispatch` and `schedule_impl` are extracted with their call closure (`arm64-oracle closure`, 16 functions and their basic blocks) and their calling-convention discipline is proved on the bytes (`PtOs/Disc.lean`: an abstract interpreter proved sound against the model; certificates generated by `tools/gen_disc.py` and checked by evaluation), so their `Returns` follows for every run that returns (`irq_dispatch_returns`, `schedule_impl_returns`), and their `Returns0` too (`returns0_of_disc`: the discipline tracks `TPIDR_EL1`, which neither writes, and `PerCpu::current`, which `schedule_impl` writes only at `TPIDR_EL1 + 8` and leaves as the switch contract allows), composed into both IRQ round trips (`el1_irq_round_trip_disc`, `el0_irq_round_trip_disc`), under A1 (at 78 listed stores through a register other than `SP` that are not `TPIDR_EL1 + imm` stores into the `PerCpu`, which are proved exactly: they avoid the stack, the frame, `PerCpu::current` and the code; that no pointer derived from `SP` is used for a store or escapes is checked), A2 (`TTBR0` writes keep the kernel's mappings) and the AAPCS64 contracts of their callees. The 14 functions they call (`make_ready`, `finish_switch`, `pop_where`/`try_steal_work`, `allocate_first_fit`, `deallocate`, both `memmove`s, `memcpy`, `Arc<Tcb>::drop_slow`, `VecDeque::grow`/`remove`, `finish_grow`, both `grow_one`s) are checked on their bytes too: the interpreter now proves pre-index pushes and post-index pops, sub-word frame accesses and pointers into the frame (in registers and spilled), and out-parameters (a frame pointer passed for the callee to write a declared window, `gam_after` keeping the slots outside it); each checked callee's obligations (its own A1 and A2, against a protected set that includes its callers' frames outside the out-parameters, and those of its own calls) discharge its contract in every caller (`PtOs/DiscCompose.lean`, `kidCall_of_obl`, `kidTail_of_obl`; `PtOs/Generated/Disc/Closure.lean`), so both round trips hold with the whole closure on its bytes (`el1_irq_round_trip_comp`, `el0_irq_round_trip_comp`, `PtOs/DiscClosure.lean`) under A1 at 210 listed stores and the contracts of `__pt_switch` (the switch contract, item 11), the UART handler and the entry closure's drop glue (two indirect calls) and the panic sinks. The scheduler core `schedule_impl` is translated too (`PtOs/Generated/Schedule.lean`, from six pinned files: `Arc` counts, run queues as lists, the heap with allocation failure, `switch_context` as a parameter) and proved in `PtOs/SchedRust.lean`: `schedule_impl(true)` and `(false)` are `SchedOk` and keep `TcbTtbrOk`, every `TTBR0` they write is the kernel's or a live address space's, `reap` frees only the dead thread's stack and `Tcb`, and `irq_exit_steps`' hypothesis on `schedule_impl` is discharged, under the switch contract `SwitchOk` (`__pt_switch`'s part of it is `pt_switch_accepted`; the threads that run while the caller is switched out are item 11) and the kernel-heap assumption. The interrupt dispatch `irq_dispatch` is translated with its timer and GIC paths (`PtOs/Generated/Irq.lean`, from ten pinned files: the GICv2 driver's MMIO, `dispatch_irqs`'s loop while the GIC answers, `on_tick`, `wake_expired`, `wake`, `make_ready`, `select_cpu`, the run queue; the UART handler a parameter) and proved in `PtOs/IrqRust.lean`: it writes no TTBR0 and no memory, its device accesses lie in no protected or process frame, it keeps `Mmu.Rel`, never clears `need_resched` and composes with `irq_exit` (`irq_dispatch_exit_steps`), which discharges its `KStep.other` assumption; and it returns under stated conditions (`irq_dispatch_total`: release build, the GIC quiets, the sleep queue's and cores' invariants). The memory part of the system call layer is translated too (unit `ptos-mm`: `os/src/mm.rs` with `os/src/errno.rs`, calling the translation of `mmu.rs`; see "The system call layer: scope" above) and proved in `PtOs/MmRust.lean`: `map_region` and `sbrk`, `Ok` or `Err` (with their rollback), are runs of `map_refines`/`unmap_refines` steps of the calling process's address space with no `TTBR0` write, keeping `Mmu.Rel` and every other address space and its frames (`map_region_reach`, `sbrk_reach`); `copy_to_user`/`write_unchecked` write only frames the process owns and `copy_from_user` writes only the kernel buffer, each byte the one of the process's frame at the user address, translated through its own tables, or they fail with `EFAULT` (`copy_to_user_spec`, `write_unchecked_spec`, `copy_from_user_spec`); `Mm::new` is `new_refines`, after which a run on the new address space maps only frames free before (`fresh_user_frame`: what `spawn`'s loader writes lands only in the new process's frames); `elf::load` is a run on the new address space alone (`ElfRust.load_local`, `spawn_load`), and `read_u64`/`read_cstr` change no page table and no user frame (`ArgsRust`); a successful `check` means every byte is in a VMA, writable for a write (`check_vmas`); and `set_address_space(0)` followed by the `Mm`'s drop frees exactly the address space's frames and ASID and leaves no thread pointing at it (`exit_mm_steps`, `exit_tcb`). `syscall::dispatch` and its `sys_*` functions are translated and proved accepted (`PtOs/Syscall*.lean`, `dispatch_done`: user memory only through the caller's `Mm`, page tables only through `sbrk` and `spawn`), with the VFS, pipes, console and the process table's accessors as parameters under stated contracts (`KOnly` and the process table's); `process::spawn`, `setup_stack` and `wait_child` are translated and proved too (`PtOs/SpawnRust.lean`, `WaitRust.lean`, `ProcDrop.lean`), and the kernel buffers' layout is proved from the pinned ELF's symbols (`PtOs/BufLayout.lean`: buffers in the heap or the boot stacks are kernel memory in every state reached from boot). The fatal-exception handler `fatal_exception` is translated too (unit `ptos-fatal`, `PtOs/Generated/Fatal.lean`: with `fatal_stop` and `panic_blink`; `core::fmt`, the console's `PanicWriter::write_str` and `arch::halt` as parameters) and proved in `PtOs/FatalRust.lean`: it prints its report and ends in `arch::halt`, never returning and writing no memory and no `TTBR0` (`fatal_exception_stops`, `fatal_exception_no_return`), and composed with the fatal stubs on their bytes it keeps `Mmu.RelF` and `Good` up to the stop (`fatal_vector_stops`). Still assumed, see ASSUMPTIONS.md: the UART handler `console::uart_irq`, the fatal handler's console (`ConsoleOk`), those contracts, the allocator's and rustc's placement of buffers (`elf::load`, `read_u64` and `read_cstr` are now translated and proved: `PtOs/ElfRust.lean`, `PtOs/ArgsRust.lean`) (not translated; the `os` crate reaching page tables and user memory only through `Mm`'s methods rests on Rust's privacy and memory safety), the switch contract, A1, A2 and the contracts of the calls without a certificate (`__pt_switch`, the UART handler, the entry closure's drop glue, the panic sinks) under which `irq_dispatch`'s and `schedule_impl`'s `Returns` are derived, the field offsets the ties read (`PerCpu`: `id` at 0, `current` at 8, `need_resched` at `0xf1`; `user_interrupt` at `0xc2` of the `Arc<Tcb>`), the layout facts (`VBAR_EL1` unchanged after boot, now proved through the assembly boot path and the Rust one up to `kernel_main`, see 2.6, and assumed after it; identity map, stack and frame layout), and that user code keeps an EL0t `PSTATE` for the syscall resume) | vectors and the syscall entry/exit path | target 4 |
| 2.6 (**done** for `src/mem/frame.rs`; for `src/arch/mmu.rs`: everything except `is_mapped` and `el1_executable` translated, refinement proved for `map`, `unmap`, `new` and `Drop` (`map_refines`, `unmap_refines`, `new_refines`, `drop_refines`) and the ASID functions specified, `map`/`unmap` proved not to panic given allocator conditions (`map_ok`, `unmap_ok`), and those conditions proved of every reachable state: the allocator's free list, whose links live in the free frames, stays intact from `frame::init` and boot through every allocator call and every memory write that leaves free frames alone (`PtOs/FrameList.lean`: `FreeList`, `safeRuns_inv`; `Mmu.RelF`, `KernelFree.reset_to_relF`), so `alloc_frame`, `map`, `unmap`, `new` and `Drop` return in every reachable state, in both build profiles (`alloc_frame_total`, `map_total`, `unmap_total`, `new_total`, `drop_total`), as do `Mm::map_region` and `Mm::sbrk` (`MmTotal.lean`, given one heap growth for the VMA list and the untranslated policy functions) and `schedule_impl` under stated conditions (`SchedTotal.lean`); boot establishing `Rel` is reduced to stated facts (`rel_boot`); the assembly boot path is proved on the machine code of the pinned `virt` ELF (`PtOs.Boot.boot_correct`: from `_start` at EL1h with the MMU off to the call of `boot_primary`, both table loops by induction, leaving `KernelMem`/`KernelOk` for the tables written, `CtrlOk`, `VBAR_EL1 = __pt_vectors`, the stack and a zero `.bss`; `boot_good`: `Good` there; `boot_rel`: `rel_boot`'s hypotheses about the boot state discharged); the Rust code from `boot_primary` to its call of `kernel_main` is translated (`PtOs/Generated/Init.lean`, from seven pinned files: the per-core pointer, the PSCI conduit, the PL011 and GICv2 set-up as MMIO, `frame::init`) and proved (`PtOs/InitRust.lean`, `PtOs/InitMain.lean`: it returns for every device input, calls `frame::init` once with `kernel_region()`, writes memory only in the heap region, which holds no protected or pool frame, writes no TTBR0 and leaves `TTBR0_EL1`/`TCR_EL1`/`SCTLR_EL1`/`VBAR_EL1`; `reset_to_rel`: `BootPre` → assembly boot → Rust boot → `Mmu.Rel` at `kernel_main`), with the boot breadcrumbs, the heap's `init` and the idle thread assumed by a stated contract (`Calls`); the code from `kernel_main` to the first address-space operation, EL2/EL3 entry, the secondary cores and the Pi image are still not covered; the translator and the `asm!` primitives are trusted, see `rust/README.md`) | `basalt-rust`, a `syn`-based translator of a safe-Rust subset (checked arithmetic in both overflow modes, structs, bounds-checked arrays, `Option`/`Result`, `&mut self` and locked statics as state passing, panics and undefined behaviour as outcomes; `for` over ranges and `loop`/`while` with a checked measure, raw `usize` pointers into the byte memory, `static mut` through `addr_of!`, TLB maintenance, cache maintenance and barrier `asm!` as named primitives with their ARM64 meaning, `mrs` of a fixed system register as a context value, calls between units; for the exception paths: objects reached by shared reference with atomic and `UnsafeCell` fields as state, closures passed to generic functions, opaque functions as parameters, `DAIF` `asm!`, `addr_of!` of an array element, translating only listed items; for the scheduler: units of several files, `Arc` reference counts with rustc's ownership and drops, `Vec`/`VecDeque` as lists with allocation failure as an outcome, `dealloc`, locked object fields, join points, `cfg` by feature, named primitives (IPIs) and opaque functions of other modules; for the system call layer: another crate's files (pt-os's `os` crate) depending on a unit's types, constants and methods (`AddressSpace` and its `map`/`unmap`/`new`/`translate` with state passing on a field), drop glue of structs holding them, `impl From` with `.into()` and `?`, byte slices in the memory with `copy_nonoverlapping`, `i64`/`i32` as bits with signed comparisons, `checked_add`/`checked_sub`, `find`/`any`/`iter_mut().find` on a `Vec` of `Copy` structs, enum `==` and or-patterns, one measure per loop, literal types fixed by a later use; for the interrupt dispatch: MMIO reads and writes of listed device functions on a device input `Rust.Dev`, the counter as a device read, `while let` loops measured by the device reads left, the timer's `CNTP_*` writes as instructions, enum variants with fields, `compare_exchange`, `u32` arithmetic, the sleep queue's `partition_point`/`drain`/`first`, `for` over a moved `Vec` of `Arc`s, iterators over a `static` array of objects; for the boot path: `static`s of plain fields as constants with `const fn` constructors inlined, volatile accesses through `*mut u32` values, `u32` `*`/`<<`/`step_by` loops and casts, `msr tpidr_el1`, `-> !` functions ending in an `extern "Rust"` function, and the extern inputs of another unit's function), the frame allocator and `mmu.rs` translated from their SHA-256-pinned sources | the translation refines the abstract allocator: `alloc_frame` returns only free frames and never a live one twice over any run (with arbitrary memory writes in between); frees of free or foreign frames are refused and change nothing; the model's frame preconditions (`CreatePre`, `AllocL3Pre`, `MapLeafPre`) are discharged; ASSUMPTIONS.md item 2 rewritten to the remaining gaps (translator trust, no use after free); `map` and `unmap` refine `allocL3`/`mapLeaf` and `unmap` (with its `TLBI VAE1`) on the ARM64 memory and TLB, with their preconditions derived from the concrete state, so their `mmu.rs` glue is proved; `new` refines `create` (ASID and frames from the allocators, the `BOOT_L1` copy proved), `Drop` refines `tlbiAny`, `destroy`, the frees and `freeAsid` with every table and page frame back in the allocator; live address spaces have distinct ASIDs; `pages += 1` cannot overflow |
| 2b (**core, inductive types, Nat acceleration, string literals and nested inductive types done; the reference checker extracted to Rust and run on real exports; metatheory up to confluence of reduction, orthogonality of replayed environments and subject reduction for delta done; uniqueness of types and subject reduction for beta and projections done given injectivity**: `selfcheck/`. The judgment (sorts, Π, λ, application, `let`, constants with universe instantiation, conversion; beta, zeta, zeta-delta, delta, function eta, proof irrelevance; Nat literals; string literals (as abbreviations of their expansion, checked on formal-syntax tests since no export carries them); projections; iota, typed when the inductive may be a proposition; projection reduction; structure eta and unit-like types; `Quot.lift`/`Quot.ind`) is formalized as mutually inductive `HasType`/`IsDefEq`, with the admission checks for inductive blocks (mutual included: types, constructors, uniform parameters, strict positivity, universe constraints, elimination level, K) and the generated recursors and iota rules, nested blocks (elimination to a mutual block with auxiliary types, admitted by the mutual rule, and restoration to the user's types with `T.rec_k` recursors, re-checked in the final environment; restoration is proved to preserve the iota rules, `restore_iota`), and `QUOT`. A reference checker with fuel is proved sound (`checkDecls_sound`). It accelerates the sixteen Nat operations under the kernel's gate, and acceleration is a theorem, not a rule: each operation on literals is derivable from delta, typed beta, iota and the literal rules (`NatOp.eval_sound`; the gate also checks the types and rule binders of `Nat.rec`/`Bool.rec` and the operations' types, which the typed beta steps need). It does lazy delta (Nat acceleration, then the same head's arguments compared by a 20-level shortcut checker, else the later-declared head unfolded first), types most contracted arguments by a structural `quickType` and passes closed numerals by value, each proved sound in the same `Sound` induction. Evaluated inside Basalt by `decide` it agrees with `checker2` on 108 corpus files in full by default and 191 with `SELFCHECK_HEAVY=1` (including the whole Prelude, decided in parts of 10 declarations joined by `accepts_append`, `selfcheck/Selfcheck/Chunks.lean`, with the kernel's memory budget raised to 2^23 units for that file only; 9.5 minutes in all), with each accepted file's validity derived as a theorem; the 9 and 76 nested ones (`FEAT nested-inductive`, which `checker2` implements since EXPORT.md Changelog 9) are also compared with `export::replay`; 3 files are out of reach (a chain of symbolic additions whose re-reductions the kernels' structural cache comparisons make exponential, nested unary reductions beyond the kernel's memory budget, 2049 nested levels of `List`). The reference checker is also extracted to Rust (`basalt-extract`, `extract/`: the definitions the kernel checked, translated call by need, recursors through the kernel's iota rules, `Nat` as big integers with the accelerated operations, types and proofs erased, anything else refused; the generated `refcheck/src/extracted.rs` is regenerated and compared in CI) and run on exports (`basalt-refcheck`): it gives what `decide` proves on every corpus file, agrees with `checker2` and the kernel on the corpus and the Prelude (4 s, against 206 s by `decide`) and, nightly, on its own source, decides two of the three files out of `decide`'s reach, and is a third checker on `difftest`'s mutants; its trusted base is the extractor and its runtime, `rustc`, the converter from exports and `num-bigint` (`selfcheck/README.md`, "The extracted checker"). The target now covers every declaration form of the export format except string literals in exports (`ET` has Lean 4's semantics; both kernels report it `UNSUPPORTED`). The first metatheory is proved for every rule (`selfcheck/Selfcheck/Weakening.lean`, `Substitution.lean`, `CtxConv.lean`, `Inversion.lean`, `Metatheory.lean`): context weakening (`HasType.weaken`, inserting locals anywhere), environment weakening (`HasType.extend`) and that replay only extends the environment (`Replays.extends`, so derivations survive later declarations), substitution under any context suffix, for assumed and `let`-bound locals (`HasType.subst`), universe instantiation (`HasType.instL`), context conversion (`HasType.ctxConv`), inversion (`HasType.gen`), and subject reduction for zeta, given Π-injectivity for beta, and given `ProjInstOK` for delta (`HasType.delta_sr`, `Selfcheck/SubjectReduction.lean`: every value of a replayed environment has its constant's type, `Replays.valsTyped_nil`); all `IsDefEq` counterparts too. Weakening, substitution and context conversion assume `Env.Closed` (closed constant types, values and rules), which is proved for every replayed environment (`Replays.closed`, `Selfcheck/Closed.lean`, via "typed in `Γ` implies closed below `|Γ|`", `HasType.closed`), and universe instantiation assumes `ProjInstOK`, because the `proj` rule's "needs are propositions when the structure's sort is always zero" premise is not stable under instantiation (no rule was changed). Confluence (`Selfcheck/ParRed.lean`, `Confluence.lean`, `Injectivity.lean`): parallel reduction for beta, zeta, zeta-delta, delta, iota, projection reduction, the literal, string and quotient rules, with weakening and substitution; complete developments, Takahashi's triangle, the diamond, confluence of its closure and Church–Rosser, under `Env.Closed` and an orthogonality hypothesis `Env.Ortho` (recursors, constructors and quotient constants have no value and do not overlap), both proved for every replayed environment (`Replays.ortho_nil`, `Selfcheck/Ortho.lean`, through a stronger invariant `Env.OrthoInv`, since `Env.Ortho` alone is not preserved by a declaration: `ortho_not_preserved`; the nested case uses that the eliminated block's names are the line's plus one type per auxiliary type, `elimNested_sigs`, and that the auxiliary recursors' rules fire on constructors `J.c` of the environment with their own heads `T.rec_k`, so there is no overlap); hence, unconditionally in replayed environments, Π-injectivity, sort injectivity, `sort ≢ pi` and injectivity of inductive-type and constructor spines (`DefEqU.spine_inj`) for the untyped fragment of `IsDefEq` (no eta, proof irrelevance or structure eta), which is exactly the convertibility of parallel reduction. `PiInj` over every context is refuted together with sort injectivity (`piInj_sortInj_false`: in the ill-formed context `x : Prop := Prop`, proof irrelevance equates `Prop → x` and `Type → x`), so beta subject reduction is restated for well-formed contexts (`HasType.beta_sr_wf`). Injectivity of the full judgment is isolated as one hypothesis, `InjWF` (Π-injectivity, sort injectivity, `sort ≢ pi`, injectivity of inductive-type spines and `spine ≢ pi`, in well-formed contexts; `DefEqU` has all five; for every inert head the spine fields are false, since two constructors of a proposition are equal, `injWF_spine_inert_false`), and its consequences are proved: uniqueness of types up to `IsDefEq` (`HasType.unique`, with instantiation by definitionally equal terms, `IsDefEq.instSeq_congr`, for the projection case), beta subject reduction, inversion of application spines against a constant's telescope (`HasType.inv_spine`) and subject reduction for projection reduction (`HasType.projIota_sr`), unconditionally on the environment side in replayed environments (`Replays.unique`, `Replays.beta_sr`, `Replays.projIota_sr`, through the replay invariants `Replays.structShape`, `Replays.structCtor`, nested blocks included). The routes to `InjWF` itself (induction on derivation height, Church–Rosser modulo proof irrelevance, erasure, a logical relation) all need subject reduction for the typed steps, which needs injectivity; and confluence of the existing untyped reduction cannot give it, formally: `isDefEq_not_pconv` exhibits, in a closed orthogonal environment shaped like `Or`, terms equated by proof irrelevance that parallel reduction takes to `Prop` and `Type` (`selfcheck/Selfcheck/Obstruction.lean`). Beta is typed (`IsDefEq.beta` asks for the argument to have the binder's type): with untyped beta, proof irrelevance and untyped congruence made `IsDefEq` relate every two terms (`kFst := fun (x : Prop) (y z : x) => y` equals `fun x y z => z` by proof irrelevance under binders, and untyped beta then gives `a ≡ b` for any `a`, `b`), so `InjWF` was false and the judgment inconsistent; `selfcheck/Selfcheck/Collapse.lean` records the attack and that with typed beta it only equates two proofs of one proposition (`attack_typed`); the reference checker checks a redex's argument before contracting it, and the corpus agreement is unchanged. An auxiliary recursor of a nested block takes the flag of the external inductive type `J` it copies (`restoreKind` sets its `prop` to `ri.prop || J may be a proposition`; no rule changed): with the block's flag alone, its rules fired untyped on `J`'s constructors at level 0, which are proofs, so replay accepted a closed proof of `∀ p : Prop, p`; `selfcheck/tests/NestedCollapse.lean` records the attack, that it now needs typed redexes (`minors_eq_typed`), and that given `InjWF` they have no type (`attack_blocked`); the reference checker already typed such redexes, and no corpus verdict changed. It does not cover: `InjWF` for full `IsDefEq` (eta, structure eta and proof irrelevance are not reductions; lean4lean leaves the same theorems as `sorry`), so `ProjInstOK` stays a hypothesis (it quantifies over every context, so `InjWF` alone would not discharge it), subject reduction for iota (the pieces are proved given `InjWF`; the replay invariant for the rules' typing and substitution along their telescopes are not done; so restoration preserving typing is re-checked, not proved), a link from the Rust kernels to the reference checker (they are compared on the corpus only), and consistency (Phase 3); see `selfcheck/README.md`) | formalized typing and the reference checker | the reference checker is proved sound and agrees with `checker2` on the corpus |
