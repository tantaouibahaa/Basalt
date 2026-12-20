# Changelog

## Unreleased (1.0.0)

The first release. This section summarizes what Basalt contains, from the
repository's history and its merged pull requests (#1 to #54). Version 1
is not finished: `ROADMAP.md` lists what remains, and the open items are
repeated below where they belong.

### Kernel and checkers

- A trusted kernel (`kernel/`) for a Lean-4-style dependent type theory:
  a non-cumulative universe hierarchy with impredicative, proof-irrelevant
  `Prop`; Π, λ, application and `let`; universe-polymorphic constants;
  inductive families, mutual and nested (nested ones by elimination to an
  auxiliary mutual block, as in Lean 4), with strict positivity, universe
  checks and generated recursors; projections; built-in quotient types;
  function eta, structure eta and unit-like conversion. No `unsafe` code.
- A complete decision procedure for universe level comparison, polynomial
  in practice (`DESIGN.md` §3).
- `Nat` literals with big-integer arithmetic for sixteen operations
  (`add`, `pred`, `sub`, `mul`, `pow`, `beq`, `ble`, `mod`, `div`, `gcd`,
  `log2`, `land`, `lor`, `xor` and the two shifts), used only when the
  operation has its reference definition, and only on closed arguments
  (`DESIGN.md` §9a). String and
  character literals.
- Resource limits that turn runaway checks into errors instead of crashes:
  a recursion depth budget (`DeepRecursion`), a per-checker memory budget
  (`MemoryLimit`) and a size bound on computed `Nat` results (#37).
- `checker2/`, a second kernel written from `EXPORT.md` without reading
  `kernel/`. It implements the same type theory, including `Nat`
  acceleration and nested inductive types (#29), unfolds by the exported
  reducibility hints and caches weak head normal forms (#9, #24), has its
  own memory budget (#34), and caches open terms per context scope so
  nested structure updates check in linear time (#47).
- `DESIGN.md` records every kernel decision and flags the ones that matter
  for soundness.
- Differential testing (`difftest/`): both kernels must agree on every
  corpus file and on term-level mutations of real exports.

### Export format

- `EXPORT.md` specifies version 1.0 of a line-based export format: hash-consed
  tables of names, levels and expressions, user-level declarations, an
  optional untrusted `EXPECTED` section, the verdicts (`ACCEPT`, `REJECT`,
  `UNSUPPORTED`, `RESOURCE`) and what it means for two checkers to agree,
  and feature flags
  (`FEAT nested-inductive`). Its changelog section records the
  clarifications made while implementing two checkers against it.
- `export/`: a canonical writer, a strict reader and replay, with axiom
  classification. `basalt-replay` replays a file with the first kernel and
  lists its axioms; `--strict` rejects non-standard axioms.

### Language and tactics

- A Lean-like parser (`syntax/`) with user notation, layout, error recovery
  and a round-tripping printer.
- An elaborator (`elab/`) with unification, implicit and auto-bound
  arguments, type classes (default, scoped and local instances, priorities),
  numerals and operators through Lean's classes, structures (with parents
  and default fields), `{ s with … }` updates (linear in nesting, #44),
  `match` with structure-instance patterns, `if let`, `▸`, `Σ` types,
  string and character literals, `do` notation with `for`, `break`,
  `continue`, `let mut` and early `return` (#7, #44), `deriving
  DecidableEq`, `BEq` and `Inhabited` for enumerations, `#check`,
  `#reduce`, `#eval` (by reduction, unfolding well-founded definitions by
  their equations; not checked by the kernels), `#print` and
  `#print axioms` (#44),
  and the selective, hiding, renaming and scoped forms of `open`.
- Recursion: structural (with `brecOn`, so calls on any strict subterm),
  over mutual and nested inductive types (#35), and well-founded recursion
  on `Nat` measures with `termination_by` and `decreasing_by`, in `mutual`
  blocks too (#44).
- Tactics, all untrusted (each proof is a term the kernel checks):
  `intro`, `exact`, `apply`, `constructor`, `cases` and `induction`
  (including custom eliminators with `using`, #35), `rw`, `simp`,
  `omega` (a complete, proof-producing decision procedure for linear `Nat`
  and `Int` arithmetic), `decide`, `ring`, `calc`, `split`, `by_cases`,
  `by_contra`, `obtain`, `funext`, `rotate_left`/`rotate_right` and
  others. `decide` and `rfl` check their proofs against the kernel's
  limits before returning them (#10, #27).
- The `basalt` command-line tool (#6 renamed the tools from the working
  name `prover`), with the standard library built in so that it works from
  any directory (#11), and `--export`.
- A language server (`lsp/`): diagnostics, hover, goal view,
  go-to-definition and document symbols.
- Known limitations are listed in the README.

### Standard library

- The Prelude: logic, `Nat`, `Bool`, `Option`, `List`, `Char`, `String`,
  `Sigma`, `Subtype`, `Nonempty`, `Decidable`, the arithmetic and order
  classes, `Monad`, `Id` and `ForIn`. It declares the axioms `propext` and
  `Quot.sound`.
- Modules: `NatLemmas`, `Int`, `Fin`, `BitVec` and `UInt8` to `UInt64`.
- `Classical` (#44): `Classical.choice` and what Lean's core derives from
  it (`em`, `byContradiction`, `choose`, a low-priority instance making
  every proposition decidable). Only files that import it depend on
  `Classical.choice`.

### ARM64 model

- A semantic model of the ARM64 subset pt-os executes (`arm64/model/`):
  state, decoder for 150 opcodes, stage-1 translation with a TLB that may
  hold stale entries, exceptions and system registers.
- A test oracle (`arm64/`): an encoder, native and QEMU runners, a
  reference simulator and a test-vector format (`arm64/VECTORS.md`).
  About 28,000 checked-in vectors recorded on Apple M4 and on QEMU's
  Cortex-A53, including SIMD&FP register pairs (#13).
- Validation against QEMU on 100,000 random executions of each of the
  150 opcodes, 15,000,000 in all, with no disagreement (#19). Building the
  oracle found a QEMU bug: QEMU clears NZCV on exception entry, which the
  architecture forbids.
- `eval/` (`basalt-eval`): a call-by-need evaluator for closed terms, used
  to run the model on the vectors, with a sample re-checked by the kernel.

### pt-os proofs

All in `ptos-spec/`, over the ARM64 model; `ptos-spec/ASSUMPTIONS.md`
lists every assumption (single core, no caches, no DMA, the contracts of
the functions not translated, and others).

- Address-space isolation (`reachable_isolation`): every user-mode access
  the MMU allows, through a fresh walk or any stale TLB entry, lands in a
  frame owned by the running process, in every state reachable from boot.
  Every single user-mode instruction is confined to its process or traps
  as the architecture specifies (`el0_step_confined`, `run_isolation`). A
  checked counterexample shows that without `unmap`'s TLB flush one
  process could write another's memory.
- On the compiled kernel's bytes: the assembly boot path to
  `boot_primary` (#18), the context switch (#3), the EL0 exception entry
  and exit (#4), all 16 exception vectors (#13), `irq_stack_top` and
  `irq_exit` (#21), the glue of the EL0 interrupt entry (#49), and the
  calling-convention discipline of `irq_dispatch`, `schedule_impl` and the
  14 functions they call, composed into both interrupt round trips (#50,
  #52, #53).
- From the Rust source, translated by `basalt-rust` (`rust/`, a trusted
  translator for a subset of safe Rust, `rust/README.md`): the frame
  allocator (#8, its free list an invariant and freedom from panics, #48),
  the page-table code of `mmu.rs` refining the model (#12, #15), the Rust
  the exception paths call (#17), the scheduler core `schedule_impl`
  (#25), `irq_dispatch` on the timer and GIC paths (#38), the memory part
  of the system calls (#41), the ELF loader and `spawn`'s rollback (#43),
  the system call layer `dispatch` and every `sys_*` (#46), process
  creation and reaping (#51), the Rust boot code from `boot_primary` to
  `kernel_main` composed with the assembly boot path (#42), the process
  lifecycle (#54), and the fatal-exception handler, composed with the
  fatal vector stubs on their bytes: it never returns and writes nothing
  the isolation theorem sees.
- Pinned to pt-os 95dd5b8 (pt-os PR #3), which fixes three findings of
  these proofs: `fatal_exception` now calls `stop_other_cpus()` first
  (translated with it; `stop_other_cpus_eq`, `fatal_exception_panicked`),
  `__pt_cpu_setup` zeroes `TPIDR_EL1` before installing the vectors (the
  boot proof on the new bytes shows `TPIDR_EL1 = 0` at `boot_primary`),
  and `sync_icache` no longer overflows near the top of the address space
  (`sync_icache_ok` now holds for every argument). The translator gained
  `saturating_add` and `for c in S.iter()` over a `static` array of
  objects for them.
- The v1 statement `ptos_v1_isolation` (#54): from reset, every state
  reachable by system calls, process starts and exits, interrupts and
  switches is related to a model state satisfying the isolation
  invariant, under the assumptions listed in `ASSUMPTIONS.md`.
- Still open for version 1 (`ROADMAP.md`): the UART interrupt handler, the
  boot code after `kernel_main`, a functional simulation of the
  scheduler's compiled code against its translation, and freedom from
  panics for the rest of the system call layer.

### Self-verification

- `selfcheck/` formalizes Basalt's type theory in Basalt: terms, the
  typing judgment and definitional equality, every declaration form
  (inductive blocks, nested ones included, projections, quotients, `Nat`
  literal acceleration and string literals) and replay (#16, #20, #23,
  #26).
- A reference checker written in Basalt, proved sound against these rules
  (`checkDecls_sound`). Evaluated inside Basalt by `decide`, it agrees with
  `checker2` on the test corpus.
- Metatheory of the rules: weakening, substitution, universe
  instantiation, context conversion and inversion (#28), closedness of
  replayed environments and confluence of parallel reduction (#31),
  orthogonality of replayed environments and subject reduction for delta
  (#33), and uniqueness of types and subject reduction for beta and
  projections, given injectivity (#36).
- **The formal rules were found inconsistent (#39).** As written,
  beta is untyped, and with proof irrelevance this makes definitional
  equality relate every two terms (`IsDefEq.total`), so the replay rules
  accept `theorem bad : ∀ p : Prop, p := Prop`. The reference checker
  rejects that declaration, and the Rust kernels are not affected: the bug
  is in the formal rules. It also means that soundness against the
  current rules says less than intended. The rules are being corrected
  with typed beta (beta contracts only when the argument has the binder's
  type). A prototype (described in #39) carried the metatheory above over
  with eight local edits and kept the reference checker in agreement with
  `checker2`; the proof that `Nat` acceleration is derivable still has to
  be redone for it.
- **The formal rules were still inconsistent with typed beta (#58).**
  The auxiliary recursor of a nested block through an inductive type
  that may be a proposition (`Two : Sort u → Sort u` with two
  constructors) had untyped iota, since its block cannot be a
  proposition, yet its rules fire on `Two`'s constructors at level 0,
  which are proofs; proof irrelevance then made the replay rules accept
  a closed proof of `∀ p : Prop, p`. The reference checker and the Rust
  kernels reject it. Fixed: an auxiliary recursor may be a proposition
  when its block or the inductive type it eliminates may be one, so its
  iota is typed then (`restoreKind`; the iota rule itself is unchanged).
  `selfcheck/tests/NestedCollapse.lean` records that the attack now
  needs typed redexes and that, given injectivity, they have none; no
  corpus verdict changed.
- Injectivity is proved for the fragment of the judgment without
  function eta, proof irrelevance and structure eta, typed beta and
  typed iota included (`selfcheck/Selfcheck/DefEqT.lean`: it maps into
  the untyped fragment, where Church–Rosser holds), the first of four
  fragments in `selfcheck/README.md`.
- For the second fragment, proof irrelevance, the planned induction on
  consuming steps does not survive substitution, and the reduction of a
  Church–Rosser argument must type beta as well as iota
  (`selfcheck/Selfcheck/DefEqP.lean`, `defEqP_untypedBeta`); the route
  left is normalization, which cannot reach the full theory
  (`selfcheck/README.md`, "F2: the route").
- The reference checker runs on real exports: `basalt-extract`
  (`extract/`) translates its definitions, as the kernel checked them,
  into Rust (call by need; recursors through the kernel's iota rules;
  `Nat` as big integers with the kernel's accelerated operations; types
  and proofs erased; anything else refused), and `basalt-refcheck FILE`
  runs them. CI regenerates the code and requires it unchanged, checks
  that it gives what `decide` proves on every corpus file, and that it
  agrees with `checker2` and the kernel on the corpus and the Prelude
  (about 4 s, against 206 s by `decide`); nightly, also on its own
  source. It is a third checker in `difftest`. Its trusted base: the
  extractor and its runtime, `rustc`, the converter from exports and
  `num-bigint`.
- Still open: injectivity of definitional equality for the full judgment
  (and with it subject reduction for iota and `ProjInstOK`), stated as the
  hypothesis `InjWF`.

### Tooling and CI

- GitHub Actions CI on every pull request and push to `main` (#11, #45):
  "Build and test" (the whole test suite, sharded over parallel
  cargo-nextest jobs, plus a locked release build, the doctests and a check
  that an installed `basalt` works outside the repository) and "Clippy"
  with warnings as errors.
- A nightly workflow for the heavy runs: the full selfcheck corpus,
  twenty times the differential-test mutants and every recorded ARM64
  vector (#45).
- Installation with `cargo install`, from a clone or from GitHub.
- A tutorial, `docs/tutorial.md`, whose examples and outputs are checked
  by CI (`tactic/tests/tutorial.rs`).
