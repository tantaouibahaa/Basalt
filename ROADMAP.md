# Roadmap

Where Basalt stands and what remains before version 1. `PHASE2.md` is the
detailed record of each milestone; `ptos-spec/ASSUMPTIONS.md` and
`selfcheck/README.md` list exactly what is proved and what is assumed.

## Where it stands

- **The system.** The kernel, the independent second checker `checker2`
  (including nested inductive types), the export format, the elaborator and
  tactics, the language server, CI, and installation from GitHub with the
  standard library built in.
- **pt-os, over the ARM64 model** (checked against QEMU on 10^5
  random executions of each of its 150 opcodes, and against Apple M4):
  - address-space isolation;
  - on the compiled kernel's bytes: the boot path to `boot_primary`, the
    context switch, all 16 exception vectors, and the chain from user
    mode through any number of user instructions back to the kernel;
  - from the Rust source: the frame allocator, the page-table code in
    `mmu.rs`, part of the Rust the interrupt path calls, the scheduler's
    core `schedule_impl`, the interrupt dispatch `irq_dispatch` on
    the timer and GIC paths (accepted, composing with `irq_exit`, and
    returning under stated conditions), and the memory part of the system
    calls: `sbrk`, `map_region`, the copies to and from user memory,
    `Mm::new` and the exit sequence (page tables changed only through the
    proved operations of the caller's own address space, user copies only
    of its own frames, exactly its frames and ASID freed at exit);
  - total correctness where isolation depends on it: the frame
    allocator's free list is intact in every reachable state, so the
    allocator, `map`, `unmap`, `AddressSpace::new`, `Drop`, `map_region`
    and `sbrk` never panic, and `schedule_impl` returns under stated
    conditions;
  - the fatal-exception handler from its Rust source, composed with the
    fatal vector stubs on their bytes: a fault in the kernel stops it,
    through the Rust code too, writing nothing the isolation theorem sees;
  - the Rust boot code from `boot_primary` to `kernel_main`, composed
    with the assembly boot path: from reset to `Mmu.Rel` for the initial
    system state (the console breadcrumbs, the heap's `init` and the idle
    thread under a stated contract).
  - the process lifecycle on the translation (`process_main`,
    `exit_process`, `spawn`, `wait_child`, `dispatch`), and the v1
    headline `ptos_v1_isolation`: from reset, every state reachable by
    system calls, process starts and exits, interrupts and switches is
    `Mmu.RelF`-related to a state satisfying the isolation invariant
    `Good`, under the assumptions listed at the end of
    `ptos-spec/ASSUMPTIONS.md`.
- **Self-verification.** Basalt's type theory, every declaration form
  included, is formalized in Basalt. A reference checker is proved sound
  against it, extracted to Rust (`basalt-refcheck`) and run on real
  exports in CI, where it agrees with `checker2` and the kernel. Weakening,
  substitution, closedness of replayed environments and confluence of
  reduction are proved.

## Version 1

Version 1 ships when each item below is proved, or is listed as an
explicit, justified assumption.

1. **pt-os on one core.** Every piece of kernel code on the paths the
   isolation theorem relies on is proved from its Rust source or its
   compiled bytes:
   - interrupt dispatch: the timer and GIC paths are proved from their
     Rust source, and `irq_dispatch`'s compiled code with the functions it
     calls on their bytes (its `Returns`, for the runs that return, under
     A1, A2 and the contracts below); the UART handler remains;
   - the memory-changing system calls: `sbrk`, `map_region` (mapping
     with rollback), the user copies, `Mm::new` and the exit sequence are
     proved from their Rust source (`os/src/mm.rs`), and so is the ELF
     loader (`os/src/elf.rs`, a run on the new address space alone); the
     drops of a never-loaded `Mm` on `spawn`'s error paths, under the
     spawning thread's `TTBR0`, are accepted by the model and proved to
     roll it back (`spawn_rollback`); `dispatch` and every `sys_*` are
     proved from their Rust source (`os/src/syscall.rs`: user memory only
     through the calling process's `Mm`, page tables only through `sbrk`
     and `spawn`, `dispatch` a run of accepted steps keeping `Mmu.Rel`),
     with the VFS, pipes, console and the process table's accessors as
     parameters under stated contracts; `process::spawn`, `setup_stack` and
     `wait_child` are proved from their Rust source too, with the drop of
     an `Arc<Process>` translated and proved accepted, and the drop
     discipline proved on a model of the lifecycle protocol; the kernel
     buffers' layout is proved from the ELF's symbols; `process_main` and
     `exit_process` are proved from their Rust source too, the system call
     layer's state invariants hold in every reachable state, and `RelF`
     holds through `dispatch` (`ptos_v1_isolation`); the untranslated
     functions' contracts and the atomicity of each system call remain
     assumptions;
   - the fatal-exception handler: done (`fatal_exception` with
     `fatal_stop` and `panic_blink` proved from its Rust source to print
     its report and end in `arch::halt`, never returning, writing no
     memory and no `TTBR0`, and composed with the fatal vector stubs on
     their bytes, `Mmu.RelF` and `Good` kept up to the stop:
     `fatal_vector_stops`); its console's `write_str` (`ConsoleOk`) and
     `core::fmt` (a parameter) remain;
   - the Rust boot code up to the first address-space operation: proved
     from `boot_primary` to `kernel_main`; the boot breadcrumbs, the
     heap's `init` and the idle thread (assumed by a contract) and the
     `os` crate's start-up after `kernel_main` remain;
   - the scheduler's compiled code: `schedule_impl`'s and
     `irq_dispatch`'s calling-convention discipline is proved on their
     bytes, `TPIDR_EL1` and `PerCpu::current` included, and so is that of
     all 14 functions they call (pre- and post-index pushes and pops,
     frame pointers and out-parameters now in the proved domain), each
     callee's certificate discharging its contract in its callers, all
     composed into both IRQ round trips (`el1_irq_round_trip_comp`,
     `el0_irq_round_trip_comp`, for the runs that return, under A1 at 210
     listed stores, each its function's own, A2, and the contracts of
     `__pt_switch`, the UART handler, the entry closure's drop glue and
     the panic sinks), with the SIMD&FP forms of `irq_dispatch`'s
     vectorized copy modelled (a conservative extension validated against
     QEMU); a functional simulation against the translation remains;
   - freedom from panics where isolation depends on it: proved for the
     frame allocator (its free list stays intact in every reachable
     state, from boot), `map`, `unmap`, `AddressSpace::new` and `Drop`,
     `map_region` and `sbrk`, and for `schedule_impl` under stated
     conditions; the scheduler's invariants those conditions name, the
     rest of the system call layer, `irq_exit` and the user copies (proved
     for the runs that return) remain;
   - the glue words of the EL0 interrupt entry: done (words 44–48 of
     `__pt_el0_irq` and `el0_irq_leave` on the bytes,
     `el0_irq_round_trip_bin`, and with `irq_dispatch`'s and
     `schedule_impl`'s `Returns0` derived from their bytes,
     `el0_irq_round_trip_disc`).
2. **Self-verification closed.**
   - Subject reduction, and the injectivity it needs, for the full
     judgment, including function eta, structure eta and proof
     irrelevance. Uniqueness of types and subject reduction for beta and
     projections are proved given injectivity (`InjWF`). Beta is typed:
     with untyped beta the formal judgment related every two terms, so
     `InjWF` was false and the judgment inconsistent (`selfcheck/README.md`,
     "The judgment collapsed under untyped beta"). The untyped iota of
     auxiliary recursors of nested blocks made it inconsistent too; an
     auxiliary recursor now takes the flag of the inductive type it
     eliminates, so its iota is typed when that type may be a
     proposition ("The judgment collapsed through auxiliary recursors").
     Injectivity is being proved fragment by fragment
     (`selfcheck/README.md`, "Injectivity fragment by fragment"): it
     holds for the judgment without eta, proof irrelevance and structure
     eta (F1); proof irrelevance (F2), eta and structure eta (F3) and the
     full theory with iota and `ProjInstOK` (F4) remain. For F2 the
     planned induction does not close, and the route left,
     normalization, is research of many months that covers F2 and F3
     only in environments without `Eq`: Lean's theory with `Eq` is not
     normalizing, and no route to F4 is known ("F2: the route"). Version 1
     therefore ships with `InjWF` as its one stated hypothesis, as
     lean4lean does: everything downstream of it is proved, and both
     collapses of the rules are fixed.
   - A sound checker that runs on real exports: done. `basalt-extract`
     translates the reference checker's definitions, as the kernel checked
     them, into Rust (`refcheck/src/extracted.rs`, regenerated and
     compared in CI), and `basalt-refcheck` runs them on exports: it
     agrees with `checker2` and the kernel on the corpus and the Prelude
     in CI, and on the reference checker's own source nightly, gives what
     `decide` proves on every corpus file, and is a third checker on
     `difftest`'s mutants. Its trusted base is the extractor and its
     runtime, `rustc`, the converter from exports and `num-bigint`
     (`selfcheck/README.md`, "The extracted checker").
3. **Usable by others.**
   - The common Lean forms still missing are added or documented: done
     (well-founded recursion in `mutual` blocks; `for`, `break` and
     `continue` in `do`; the `Classical` module; `#print axioms`; the
     selective, hiding and renaming forms of `open`; scoped and local
     instances; `rotate_left`/`rotate_right`).
   - A tutorial, checked by CI: done (`docs/tutorial.md`, checked by
     `tactic/tests/tutorial.rs`).
   - CI kept fast, with heavy runs in a nightly job.
4. **Released.** A `v1.0.0` tag, a changelog, and an updated website.

## After version 1

- pt-os on several cores, against the Armv8 memory model with broadcast
  TLB invalidation.
- Consistency of the type theory (a model), and a proof that the Rust
  kernels implement the reference checker.
- The Raspberry Pi image and entry at EL2.
- The rest of pt-os's `os` crate (file system, processes).
