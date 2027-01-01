# Changelog

## Unreleased

- The kernel's term equality remembers the pairs it has compared, so two large shared terms built apart no longer take exponential time.
- `basalt-leanexport` (`leanexport/`) writes exports in Lean's format, and `tools/con-leche.sh` checks them with con-leche, a checker proved consistent relative to set theory. It accepts the Prelude and `PtOs.Life.ptos_v1_isolation`.
- `PtOs.walk_eq` has a proof in two steps, which con-leche can check; its statement is the same.
- `basalt-refcheck` lists the axioms a file declares, and `--strict` rejects a file with a non-standard one.
- `basalt-refcheck`, the extracted reference checker, accepts `PtOs.Life.ptos_v1_isolation` with everything it uses, in 57 minutes and 3.8 GB, and checks it nightly. Before, it gave no verdict on a smaller export.
- The reference checker compares the arguments of equal heads before unfolding, to a limited depth, and unfolds projection functions first; `checkDecls_sound` is proved for it without axioms, and no typing rule changed.
- `basalt-extract` walks shared terms once, and can replace a definition by a faster one when the kernel has checked a theorem that they are equal.
- `PtOs.Mmu.pageFlags_val`, `PtOs.Boot.l1_data` and `PtOs.Boot.l2_data` have shorter proofs that check faster; their statements are the same.
- `rust/validate/` runs pt-os's frame allocator and page-table code, compiled by rustc, against their translations on random calls, and checks that 72 planted translator bugs are caught.
- `PtOs.FrameBin.try_free_frame_bin`: the 71 instructions of pt-os's `try_free_frame` in the ELF do what the function's translation says, when its lock is free.
- `PtOs.FrameBin.unmap_bin`: the 61 instructions of pt-os's `AddressSpace::unmap` do what its translation says, including the call of `try_free_frame`: the page's descriptor is cleared and the TLB flushed before the frame is freed.
- `Selfcheck.Model.defs_consistent`: in a set-theoretic model, no file of definitions and theorems without axioms and inductive types proves `∀ p : Prop, p`. Set theory is a hypothesis of the theorem.
- Iota, projection and quotient reduction in the formalized rules ask that every argument has its declared type, which a set-theoretic model needs; the reference checker checks it. No verdict on the corpus changes.
- Fixed an inconsistency in the formalized rules: projection reduction could take data out of a proof, which made any two propositions equal. The field must now be a proof if the structure is a proposition, as the typing rule already asked. No checker accepted the resulting proof of `∀ p : Prop, p`.
- `basalt-refcheck --part=K/M` checks part of a file, and a file is accepted if all its parts are (`Selfcheck.firstRejectPart_all`). The nightly check of pt-os's headline theorem runs in four parts.

## 1.0.0 — 2026-12-20

The first release. It contains everything merged up to pull request #67;
`ROADMAP.md` says what version 1 covers and what comes after it.
`ptos-spec/ASSUMPTIONS.md` and `selfcheck/README.md` list what the proofs
assume.

### Kernel

- A trusted kernel (`kernel/`) for a Lean-4-style dependent type theory: non-cumulative universes with an impredicative, proof-irrelevant `Prop`, Π, λ, `let` and universe-polymorphic constants; no `unsafe` code.
- Inductive families, mutual blocks, strict positivity, universe checks and generated recursors, with each recursor re-checked by the kernel.
- Nested inductive types, by elimination to an auxiliary mutual block and back, as in Lean 4, with Lean's uniform-occurrence check.
- Built-in quotient types, with a check of `Eq`'s shape and the `Quot.lift`/`Quot.ind` reductions.
- Projections, function eta, structure eta, unit-like conversion and structure eta in iota.
- Universe level comparison by a complete procedure that is polynomial in practice (`DESIGN.md` §3).
- `Nat` literals with big-integer arithmetic for sixteen operations, used only when an operation has its reference definition (`DESIGN.md` §9a) and only on closed arguments.
- String literals, typed as `String.mk` lists of `Char.mk` with validity proofs once `List`, `Char`, `String` and `Nat.isValidChar` have their reference shapes.
- Resource limits that turn runaway checks into errors: a recursion depth budget (`DeepRecursion`), a per-checker memory budget (`MemoryLimit`) and a size check on computed `Nat` results (#37).
- Lazy delta with a same-head shortcut that falls back to unfolding when it runs out of depth (#10).
- Faster inductive checking: lazily instantiated domains, memoized replacement on shared nodes and layered temporary environments.
- `DESIGN.md` records every kernel decision and flags the ones that matter for soundness.

### checker2

- `checker2/`, a second kernel written from `EXPORT.md` alone, without reading `kernel/`; every proof in the repository is replayed through it.
- `Nat` acceleration gated on the reference bodies of `DESIGN.md` §9a, which also made the spec's gating precise.
- Unfolding by the exported reducibility hints, and a cache of weak head normal forms of closed terms (#9).
- A fallback to unfolding when lazy delta's same-head shortcut runs out of depth or work budget (#24).
- Nested inductive types (#29).
- A per-declaration memory budget, size checks on big `Nat` results and work charged per limb (#34).
- Caches of types, weak head normal forms and equalities of open terms per context scope, so nested structure updates check in linear time (#47).
- Differential testing (`difftest/`): the two kernels must agree on every corpus file and on term-level mutations of real exports, and the extracted checker must agree with them when they agree.

### Export format

- `EXPORT.md` specifies version 1.0 of a line-based export format: hash-consed names, levels and expressions, declarations, an optional untrusted `EXPECTED` section, verdicts, the meaning of agreement between checkers, and the `nested-inductive` feature flag; its changelog records the clarifications found while writing two checkers.
- `export/`: a canonical writer, a strict reader, replay with axiom classification, and `basalt-replay` (with `--strict` to reject non-standard axioms).
- The whole accept corpus and the Prelude round-trip through export and replay, and every expected rejection is replayed with the same verdict.

### Syntax, elaborator and tactics

- A Lean-like parser (`syntax/`) with user notation, layout, error recovery, a round-tripping printer and a fuzzer.
- An elaborator (`elab/`): metavariables, higher-order pattern unification with postponement, implicit, auto-bound and instance arguments, type classes with default, scoped and local instances and priorities, and coercions.
- Numerals through `OfNat`, operators through Lean's arithmetic and order classes, and `if`-then-`else` through `ite` and `dite`.
- Structures with parents and default fields, `{ s with … }` updates (linear in nesting, #44), structure-instance patterns and projections after any closed term.
- `match` with `h : e` equations and motives, `if let`, `▸`, `Σ` types, `⊕`, string and character literals, binder predicates and Lean's implicit lambdas.
- `do` notation with `let mut`, `for`, `break`, `continue` and early `return` (#7, #44).
- Recursion: structural through `brecOn` (calls on any strict subterm), over mutual and nested inductive types (#35), and well-founded recursion on `Nat` measures with `termination_by` and `decreasing_by`, in `mutual` blocks too (#44).
- `where` and `let rec` lifted to auxiliary definitions; `include`/`omit` (#22).
- `deriving DecidableEq`, `BEq` and `Inhabited` for enumerations.
- Commands: `#check`, `#reduce`, `#eval` (by reduction, fast on well-founded definitions, not checked by the kernels, #56), `#print` and `#print axioms` (#44), and the selective, hiding, renaming and scoped forms of `open`.
- Tactics, all untrusted: `intro`, `exact`, `apply`, `constructor`, `cases` and `induction` (with custom eliminators through `using`, #35), `rcases`/`obtain`, `rw`, `simp`, `unfold`, `split`, `calc`, `funext`, `by_cases`, `by_contra`, `injection`, `contradiction`, `rotate_left`/`rotate_right` and others.
- `omega`, a complete, proof-producing decision procedure for linear `Nat` and `Int` arithmetic, with division and modulus by literals; `ring` and `ring_nf`.
- `decide` and `rfl` check their proofs against the kernel's limits before returning them (#10, #27).
- The `basalt` command-line tool, renamed from the working name `prover` (#6), with the standard library built in so that it works from any directory, and `--export` (#11).
- A tutorial, `docs/tutorial.md`, whose examples and outputs are checked by CI (#55).

### Standard library

- The Prelude: logic, `Nat`, `Bool`, `Option`, `List`, `Char`, `String`, `Sigma`, `Subtype`, `Nonempty`, `Decidable`, the arithmetic and order classes, `Monad`, `Id` and `ForIn`; it declares the axioms `propext` and `Quot.sound`.
- Modules `NatLemmas`, `Int` (with Euclidean and truncated division), `Fin`, `BitVec` (arithmetic, bitwise operations, shifts, rotations, width changes, signed division, add-with-carry and their lemmas) and `UInt8` to `UInt64`.
- `Classical` (#44): `Classical.choice` and what Lean's core derives from it; only files that import it depend on `Classical.choice`.
- A corpus of accept and reject files with export round trips.

### Language server

- `basalt-lsp` (`lsp/`): diagnostics, hover, a goal view, go-to-definition and document symbols over JSON-RPC on stdio, with setup notes for VS Code and Neovim.

### Self-verification

- `selfcheck/` formalizes Basalt's type theory in Basalt: terms, the typing judgment and definitional equality, every declaration form (inductive blocks, nested ones included, projections, quotients) and replay (#16, #20, #26).
- `Nat` literal acceleration is a theorem, derived from the unaccelerated rules, and string literals are formalized (#23).
- A reference checker written in Basalt, proved sound against the rules (`checkDecls_sound`, `firstReject_sound`); evaluated by `decide`, it agrees with `checker2` on the corpus.
- Metatheory: weakening, substitution, universe instantiation, context conversion and inversion (#28); closedness of replayed environments and confluence of parallel reduction (#31); orthogonality of replayed environments, subject reduction for delta and spine injectivity of untyped conversion (#33).
- Uniqueness of types and subject reduction for beta and projections, given injectivity (`InjWF`), and a proof that confluence of untyped reduction cannot give injectivity (#36).
- The formal rules were found inconsistent with untyped beta (#39) and fixed by typing beta, with the reference checker checking each contracted argument and acceleration rederived (#57).
- They were still inconsistent through the untyped iota of auxiliary recursors of nested blocks (#58), fixed by giving an auxiliary recursor the flag of the inductive type it eliminates (#61); `InjWF`'s spine fields were restated for inductive types (#58).
- Injectivity for the fragment without eta, proof irrelevance and structure eta (#62).
- For the fragment with proof irrelevance, a record of why the planned induction does not close and the reduction must type beta (`defEqP_untypedBeta`), and that normalization, the route left, cannot reach the full theory (#63).
- Version 1 ships with two stated hypotheses, `InjWF` and `ProjInstOK`, neither used by the soundness theorem (#64).
- The heavy corpus, the whole Prelude included, is decided: lazy delta, a structural `quickType`, numerals by value and a faster lookup in the reference checker, all proved sound, with long files decided in parts (#59).

### Extracted checker

- `basalt-extract` (`extract/`) translates the reference checker's definitions, as the kernel checked them, into Rust (`refcheck/src/extracted.rs`), call by need, with types and proofs erased and anything else refused (#66).
- `basalt-refcheck` runs them on exports; CI regenerates the code and requires it unchanged, checks that it gives what `decide` proves on every corpus file, and that it agrees with `checker2` and the kernel on the corpus and the Prelude; nightly, also on its own source (#66).
- Its trusted base is the extractor and its runtime, `rustc`, the converter from exports and `num-bigint`; it cannot yet check pt-os's 310,000-line export in reasonable time.

### pt-os proofs

All over the ARM64 model, on one core, under the assumptions listed in `ptos-spec/ASSUMPTIONS.md`.

- Address-space isolation with stale TLB entries (`reachable_isolation`), every user-mode instruction confined to its process (`el0_step_confined`, `run_isolation`), and a checked counterexample without `unmap`'s TLB flush.
- EL1 executes only kernel code, never a frame owned by a user process (#1, after pt-os's PXN fix).
- On the compiled kernel's bytes: the context switch (#3), the EL0 exception entry and exit (#4), all 16 exception vectors with user execution chained into the trap paths (#13), the assembly boot path to `boot_primary` (#18), `irq_stack_top` and `irq_exit` (#21) and the glue of the EL0 interrupt entry (#49).
- The calling-convention discipline of `irq_dispatch`, `schedule_impl` and the 14 functions they call on their bytes, composed into both interrupt round trips (#50, #52, #53).
- From the Rust source: the frame allocator (#8), `mmu.rs` refining the page-table model (#12, #15), the Rust the exception paths call (#17), the scheduler core `schedule_impl` (#25), `irq_dispatch` on the timer and GIC paths (#38).
- The Rust boot code from `boot_primary` to `kernel_main`, composed with the assembly boot path from reset (#42).
- The memory system calls (`map_region`, `sbrk`, the user copies, `Mm::new`, the exit sequence) (#41), the ELF loader and `spawn`'s rollback (#43), the system call layer `dispatch` and every `sys_*` (#46), and process creation and reaping with the kernel buffers' layout (#51).
- Freedom from panics where isolation depends on it: the frame allocator's free list intact in every reachable state, and `alloc_frame`, `map`, `unmap`, `new`, `drop`, `map_region`, `sbrk` and, under stated conditions, `schedule_impl` (#48).
- The process lifecycle on the translation, and the version 1 theorem `ptos_v1_isolation`: from reset, every state reachable by system calls, process starts and exits, interrupts and switches is related to a model state satisfying the isolation invariant (#54).
- The fatal-exception handler from its Rust source, composed with the fatal vector stubs on their bytes: it never returns and writes nothing the isolation theorem sees (#65).
- Pinned to pt-os 95dd5b8, which fixes three findings of these proofs: the fatal path's missing `stop_other_cpus`, the unzeroed `TPIDR_EL1` at boot and an overflow in `sync_icache` (#67).

### ARM64 model

- A semantic model of the ARM64 subset pt-os executes (`arm64/model/`): state, a decoder for 150 opcodes, stage-1 translation with a TLB that may hold stale entries, exceptions and system registers, with frame lemmas for EL0 steps.
- A test oracle (`arm64/`): an encoder cross-checked against `llvm-mc`, native and QEMU runners, a reference simulator from the Arm pseudocode and a test-vector format (`arm64/VECTORS.md`).
- 32,000 checked-in vectors recorded on Apple M4 and QEMU's Cortex-A53, including SIMD&FP register pairs (#13); recording the QEMU ones found that QEMU clears NZCV on exception entry, a known deviation from the architecture (`arm64/VECTORS.md` §8).
- Validation against QEMU on 100,000 random executions of each of the 150 opcodes, with no disagreement (#19).
- `eval/` (`basalt-eval`): a call-by-need evaluator for closed terms that runs the model on the vectors.

### Rust translator

- `basalt-rust` (`rust/`) translates a subset of safe Rust into Basalt definitions; it is trusted, and `rust/README.md` lists its trusted base.
- Raw pointers, `asm!` with the ARM64 model's meaning, objects and atomics (#17), MMIO and device loops (#38), `Arc`, the heap and drop glue (#25, #51), and process threads (#54).
- Every translated pt-os file is SHA-256-pinned, and the translations are regenerated and compared in the tests.

### CI and tooling

- GitHub Actions on every pull request and push to `main` (#11): "Build and test", the whole test suite sharded over parallel cargo-nextest jobs with a locked release build, the doctests and a check that an installed `basalt` works outside the repository (#45, #60), and "Clippy" with warnings as errors.
- A nightly workflow for the heavy runs: the full selfcheck corpus, the extracted checker's slow cases, twenty times the differential-test mutants and every recorded ARM64 vector (#45).
- Installation with `cargo install`, from a clone or from GitHub.
- An experimental proof-search loop (`agent/`), not part of the trusted base.
