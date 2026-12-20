# Roadmap

Version 1.0.0 is Basalt's first release. This file says what version 1
covers, where each part is proved or which assumption covers it, and what
comes after it. `PHASE2.md` is the detailed record of each milestone.
Every assumption is listed in one place for each half of the work:
`ptos-spec/ASSUMPTIONS.md`, section "What version 1 assumes for pt-os"
(cited below as "pt-os assumption n"), and `selfcheck/README.md`, section
"What is assumed, and what is not proved" (cited as "selfcheck item n").

## Version 1

Version 1 ships when each item below is proved, or is listed as an
explicit, justified assumption. `[x]` marks an item that is done, `[~]` one
that is done up to a stated hypothesis, and `[ ]` one that is not done.

### 1. pt-os on one core

The headline theorem is `PtOs.Life.ptos_v1_isolation`
(`ptos-spec/PtOs/Lifecycle.lean`): from reset, every state reachable by
system calls, process starts and exits, interrupts and other kernel code,
and switches is `Mmu.RelF`-related to a state of the isolation model that
satisfies `Good`, so user mode reaches only its own process's frames
(`el0_isolation`) and the kernel executes only its own code
(`el1_fetch_text`). It is proved over the ARM64 model, on one core, under
the 17 pt-os assumptions. Proved on the compiled bytes are the paths
written in assembly, the Rust calls of the interrupt paths and the
calling-convention discipline of the scheduler and interrupt dispatch;
everything else is proved on the translation of its Rust source by the
trusted translator `basalt-rust`.

- [x] **The isolation model.** `reachable_isolation`, `el0_step_confined`,
  `run_isolation`, `el1_fetch_text` and the checked counterexample without
  `unmap`'s TLB flush (`Isolation.lean`, `El0Step.lean`, `Examples.lean`).
  Covered by pt-os assumptions 1 to 5 (the machine).
- [x] **Boot.** The assembly boot path on its bytes, from `_start` to
  `boot_primary` (`boot_correct`, `BootMain.lean`); the Rust boot code
  from `boot_primary` to `kernel_main` (`boot_primary_spec`, `init_rel`,
  `InitRust.lean`, `InitMain.lean`), composed from reset to `Mmu.RelF`
  (`reset_to_relF`, `KernelFree.lean`). Covered by pt-os assumptions 6
  (entry on QEMU `virt` at EL1), 7 (the boot path's untranslated calls)
  and 8 (the `os` crate's start-up).
- [x] **System calls.** `dispatch` and every `sys_*` (`dispatch_done`,
  `Syscall*.lean`, with `RelF` through it, `dispatch_life`); the memory
  calls `map_region`, `sbrk`, the user copies, `Mm::new` and the exit
  sequence (`map_region_reach`, `sbrk_reach`, `copy_to_user_spec`,
  `copy_from_user_spec`, `exit_mm_steps`, `MmRust.lean`); the ELF loader
  (`load_reach`); `spawn`, `setup_stack` and `wait_child` (`spawn_done`,
  `setup_stack_reach`, `wait_child_uk`); and under them the page-table
  code (`map_refines`, `unmap_refines`, `new_refines`, `drop_refines`) and
  the frame allocator (`alloc_fresh`). The process lifecycle
  (`process_main`, `exit_process`) keeps the invariant in every reachable
  state (`reach_inv`, `reach_pre`). Covered by pt-os assumptions 9 to 11
  (the translation), 13 (the untranslated functions' contracts) and 15
  (each system call one step).
- [x] **Interrupts.** All 16 exception vectors on their bytes
  (`vectors_layout`); both interrupt round trips with `irq_stack_top`,
  `irq_exit`, `el0_irq_leave`, `irq_dispatch`, `schedule_impl` and the 14
  functions they call on their bytes (`el1_irq_round_trip_comp`,
  `el0_irq_round_trip_comp`, for the runs that return); `irq_dispatch`'s
  Rust source on the timer and GIC paths (`irq_dispatch_kept`,
  `irq_dispatch_rel`, `irq_dispatch_total`), composed with `irq_exit`
  (`irq_dispatch_exit_steps`, `irq_dispatch_exit_relF`). Covered by pt-os
  assumptions 10 (A1 and A2 of the discipline) and 12 (the UART handler,
  `UartOk`).
- [x] **Scheduler.** The context switch on its bytes (`pt_switch`,
  `pt_switch_accepted`); `schedule_impl` from its Rust source
  (`schedule_impl_kept`, `schedule_impl_ttbr0`, `irq_exit_steps_sched`),
  with its calling-convention discipline on the bytes as above. Covered by
  pt-os assumption 12 (the second half of the switch contract `SwitchOk`:
  the threads that run while a thread is switched out are accepted steps).
- [x] **The fatal-exception handler.** `fatal_exception` from its Rust
  source, with `stop_other_cpus`, never returns and writes no memory and no
  `TTBR0` (`fatal_exception_no_return`), composed with the fatal vector
  stubs on their bytes (`fatal_vector_stops`, `FatalRust.lean`). Covered by
  pt-os assumptions 11 (`TPIDR_EL1` 8-aligned) and 14 (the console and
  `core::fmt`).
- [x] **The EL0 glue.** User execution chained into the trap paths on the
  bytes (`user_trap_exit`, `user_syscall_round_trip`, `TrapChain.lean`),
  and the glue words of `__pt_el0_irq` with `el0_irq_leave`
  (`el0_irq_round_trip_bin`, `el0_irq_round_trip_disc`). Covered by pt-os
  assumption 16.
- [x] **Freedom from panics where isolation depends on it.** The frame
  allocator's free list is intact in every reachable state, and
  `alloc_frame`, `map`, `unmap`, `AddressSpace::new` and `Drop`,
  `map_region`, `sbrk` and `schedule_impl` (under stated conditions)
  return (`safeRuns_inv`, `map_total`, `unmap_total`, `new_total`,
  `drop_total`, `map_region_total`, `sbrk_total`,
  `schedule_impl_total`). Elsewhere only the runs that return are covered
  (pt-os assumption 17).

What version 1 does not prove about pt-os is listed in
`ptos-spec/ASSUMPTIONS.md`, "Not proved": a functional simulation of the
compiled Rust against its translation, the contracts of the untranslated
code themselves, an invariant of the whole run for `TPIDR_EL1`, several
cores, and boot other than the primary core of the `virt` image at EL1.

### 2. Self-verification closed

- [x] **The rules.** Basalt's type theory, every declaration form included
  (inductive blocks, nested ones, projections, quotients, `Nat` literals
  and string literals), is formalized in Basalt (`selfcheck/Selfcheck/`).
  `Nat` acceleration is a theorem, not a rule (`NatOp.eval_sound`), and
  the translation of nested blocks preserves the iota rules
  (`restore_iota`).
- [x] **Soundness.** The reference checker is proved sound against the
  rules, with no hypotheses (`checkDecls_sound`, `checkDecls_valid`,
  `firstReject_sound`, `Sound.lean`).
- [x] **Metatheory.** Weakening, substitution, universe instantiation,
  context conversion and inversion (`HasType.weaken`, `HasType.subst`,
  `HasType.instL`, `HasType.ctxConv`, `HasType.gen`); closedness and
  orthogonality of replayed environments (`Replays.closed_nil`,
  `Replays.ortho_nil`); confluence of parallel reduction
  (`PConv.church_rosser`, `Replays.church_rosser`).
- [~] **Subject reduction.** Zeta is proved outright, delta given
  `ProjInstOK` (`HasType.delta_sr`), and uniqueness of types, beta and
  projection reduction given `InjWF` (`Replays.unique`, `Replays.beta_sr`,
  `Replays.projIota_sr`). Subject reduction for iota is not proved (the
  pieces are listed in `selfcheck/README.md`, "Iota and projection
  reduction").
- [~] **`InjWF` stated.** Injectivity of the full judgment is version 1's
  one stated hypothesis, as in lean4lean (selfcheck item 1). It holds for
  the fragment without eta, proof irrelevance and structure eta (F1,
  `DefEqT.lean`); both ways the rules made it false are fixed (typed beta,
  #57; auxiliary recursors' flags, #61), and given it the attacks have no
  typed redexes (`attack_blocked`); the route through an induction on
  consuming steps is refuted (`defEqP_untypedBeta`, #63). `ProjInstOK`
  (selfcheck item 2) remains a hypothesis of universe instantiation and
  of delta subject reduction; it is expected to follow from sort
  injectivity. Neither hypothesis is used by the soundness theorems.
- [x] **An extracted checker that runs on real exports.** `basalt-extract`
  translates the reference checker's definitions, as the kernel checked
  them, into Rust (`refcheck/src/extracted.rs`, regenerated and compared
  in CI), and `basalt-refcheck` runs them: it agrees with `checker2` and
  the kernel on the corpus and the Prelude in CI and on the reference
  checker's own source nightly, gives what `decide` proves on every corpus
  file, and is a third checker on `difftest`'s mutants. Its trusted base
  is the extractor and its runtime, `rustc`, the converter from exports,
  `num-bigint` and the kernel that checked the proofs (selfcheck items 3
  to 6).
- [ ] **What the extracted checker cannot yet check.** pt-os's isolation
  proof (`PtOs.El0Step` and `PtOs.Examples` with what they import, about
  310,000 lines of export, which `checker2` accepts in under a second):
  `basalt-refcheck` had no verdict after 13 minutes and 7.7 GB. pt-os's
  proofs are checked by the two Rust kernels only.

### 3. Usable by others

- [x] **The common Lean forms** are added or documented (well-founded
  recursion in `mutual` blocks; `for`, `break` and `continue` in `do`; the
  `Classical` module; `#print axioms`; the selective, hiding and renaming
  forms of `open`; scoped and local instances; `rotate_left` and
  `rotate_right`); what is missing is in the README's "Known limitations".
- [x] **A tutorial, checked by CI**: `docs/tutorial.md`, checked by
  `tactic/tests/tutorial.rs`.
- [x] **A guide**: the README's "Using it" (installing, checking files,
  exporting to both kernels, options), `lsp/README.md` for editors, and
  `DESIGN.md` and `EXPORT.md` for the kernel and the format.
- [x] **CI kept fast**, with the heavy runs in a nightly job.

### 4. Released

- [x] A changelog (`CHANGELOG.md`, 1.0.0) and every crate at version 1.0.0.
- [ ] The `v1.0.0` tag and the GitHub release (by the maintainer).
- [ ] An updated website (outside this repository).

## After version 1

- pt-os on several cores, against the Armv8 memory model with broadcast
  TLB invalidation.
- Proving `InjWF`, and with it `ProjInstOK` and subject reduction for
  iota: normalization covers the fragments without `Eq`'s large
  elimination, and no route is known for the full theory
  (`selfcheck/README.md`, "F2: the route").
- Consistency of the type theory (a model, Phase 3), and a proof that the
  Rust kernels implement the reference checker.
- The Raspberry Pi image and entry at EL2.
- The rest of pt-os's `os` crate (file system, pipes, the process table)
  and the UART handler, now under contracts.
- An invariant of the whole run saying that `TPIDR_EL1` holds this core's
  `PerCpu`, 8-aligned, which would remove that hypothesis from the
  interrupt paths, the scheduler and the fatal-exception handler.
- A functional simulation of the compiled Rust against its translation.
- An extracted checker fast enough for pt-os's export.
- Interoperability with Lean 4, such as checking exports Lean itself
  produces (both kernels report Lean's string-literal lines as
  `UNSUPPORTED` today).
