# Basalt

**Basalt is a proof assistant written from scratch in Rust, in the style of
Lean 4.** It is built to verify real systems code: first
[pt-os](https://github.com/tantaouibahaa/preemptive-threads), a bare-metal
multicore ARM64 kernel, and eventually Basalt's own kernel.

```lean
import BitVec

theorem add_comm' (a b : Nat) : a + b = b + a := by omega

example : (0xdeadbeefcafebabe : BitVec 64) + 0x1234 = 0xdeadbeefcafeccf2 := by decide
```

Every proof is checked twice, by two kernels written independently of each
other.

## What is proved so far

In the ARM64 model, with real stale-TLB behaviour, **pt-os isolates its
processes from each other and from the kernel.** Code running in user mode
can only ever touch memory owned by its own process. That stays true while
the kernel creates, maps, unmaps and destroys address spaces and while
interrupts arrive, as long as pt-os flushes the TLB the way it does.

- `ptos-spec/PtOs/Isolation.lean`: `reachable_isolation`. Every user-mode
  access that the MMU allows, through a fresh page-table walk or through
  any stale TLB entry the architecture permits, lands in a frame owned by
  the running process. This holds in every state reachable from boot.
- `ptos-spec/PtOs/El0Step.lean`: `el0_step_confined`. Every single
  user-mode instruction either changes only the process's own memory and
  EL0 registers, or traps into the kernel exactly as the architecture
  specifies. `run_isolation` extends this to any mix of kernel operations,
  user instructions and interrupts.
- A counterexample, also checked: if `unmap` skipped its TLB flush, one
  process could write another's memory.
- pt-os's frame allocator, translated from its Rust source by
  `basalt-rust`, never hands out a frame that is in use, even when stray
  writes corrupt its free list, and refuses double frees
  (`ptos-spec/PtOs/FrameRuns.lean`: `alloc_fresh`). The translation is
  trusted (`rust/README.md`).
- pt-os's `AddressSpace::map` and `unmap`, translated from `mmu.rs` with
  their loops, raw page-table stores and TLB maintenance `asm!`, refine
  the model's page-table steps: the tables in memory, read through the
  ARM64 walk, agree with the model before and after each call
  (`ptos-spec/PtOs/MmuRefine.lean`: `map_refines`, `unmap_refines`).
- pt-os's boot path, from `_start` to the call of `boot_primary`, run on
  the model from the machine code of its ELF, leaves the kernel page
  tables, control registers, vector base, stack and a zeroed `.bss` that
  the isolation proof assumes, so its invariant holds at boot
  (`ptos-spec/PtOs/BootMain.lean`: `boot_correct`, `boot_isolation`).

`ptos-spec/ASSUMPTIONS.md` lists every assumption: where the model
simplifies the Rust code, and what is assumed about the hardware (single
core, no caches, no DMA, and so on).

The ARM64 model itself (`arm64/model/`) agrees with QEMU's Cortex-A53 on
15,000,000 random instruction executions, 100,000 for each of its 150
opcodes (`arm64/VECTORS.md` §10), and with 28,000 checked-in test
vectors recorded on real hardware (Apple M4) and on QEMU's Cortex-A53
(including 1,000 for the SIMD&FP register pairs pt-os's context switch and
vectors use). Building the oracle turned up a QEMU bug:
QEMU clears NZCV on exception entry, and the architecture says it must not.

## How it is built

| Crate | What it is |
|---|---|
| `kernel/` | The trusted kernel: Lean-4-style dependent type theory with universes, inductive families (mutual and nested), quotients, proof irrelevance, eta, and big-integer Nat arithmetic. No `unsafe`. About 7k lines. |
| `checker2/` | A second, independent kernel, written from the export spec alone without reading `kernel/`. Every proof is replayed through it. |
| `refcheck/` | `basalt-refcheck`: a third checker, the reference checker of `selfcheck/` (proved sound against Basalt's type theory formalized in Basalt) extracted to Rust and run on exports. |
| `extract/` | `basalt-extract`: translates the reference checker's definitions, as the kernel checked them, into `refcheck/src/extracted.rs`. |
| `export/` | The proof export format (`EXPORT.md`), a writer, a reader, and `basalt-replay`. |
| `difftest/` | Differential tests: both kernels must agree on every corpus file and on thousands of mutated proofs. |
| `syntax/` | Lean-like parser with user notation, layout, error recovery and a round-tripping printer. |
| `elab/` | Elaborator: unification, implicit arguments, type classes (scoped and local instances), `match`, structural, course-of-values, mutual and well-founded recursion, `do` notation with `for`/`break`/`continue`, string literals. |
| `tactic/` | Tactics: `intro`, `apply`, `cases`, `induction`, `rw`, `simp`, `omega` (complete for linear Nat/Int arithmetic), `decide`, `ring`, `calc`, and more. Also the `basalt` command-line tool. |
| `lsp/` | Language server: diagnostics, hover, goal view, go-to-definition. |
| `stdlib/` | Prelude (with `Option`, `List`, `Char`, `String`, `Sigma`, `Subtype`, `Monad`, `Id`, `ForIn`), `Nat`, `Int`, `Fin`, `BitVec`, `UInt8`–`UInt64`, `Classical`. |
| `arm64/` | ARM64 test oracle (native and QEMU runners, test vectors, a reference simulator) and the semantic model in `arm64/model/`. |
| `ptos-spec/` | The pt-os specification and proofs. |
| `rust/` | `basalt-rust`: translates a small subset of safe Rust into Basalt definitions (trusted; `rust/README.md`). Used for pt-os's frame allocator and page tables. |
| `sexp/` | The s-expression input format used during bootstrapping. |

Soundness design:
- Tactics are untrusted. Every proof becomes a term that the kernel checks.
- The axioms are Lean's three, and which ones a file depends on follows its
  imports: the Prelude declares `propext` and `Quot.sound`; `import
  Classical` adds `Classical.choice` (with `Classical.em`,
  `Classical.propDecidable`, `byContradiction`, …). A file that does not
  import `Classical` depends on the first two only. `basalt-replay` lists
  the axioms of an export, and `#print axioms t` those `t` depends on.
- Each kernel design decision is written down in `DESIGN.md`. Decisions
  that matter for soundness are flagged.

## Using it

You need a recent stable Rust toolchain (the crates use edition 2024; CI
builds with the latest stable).

### Installing

From a clone of this repository:

```sh
cargo install --path tactic     # basalt, the proof checker
cargo install --path export     # basalt-replay, the first kernel on exported proofs
cargo install --path checker2   # checker2, the second, independent kernel
cargo install --path lsp        # basalt-lsp, the language server
```

or directly from GitHub:

```sh
cargo install --git https://github.com/tantaouibahaa/Basalt basalt-tactic basalt-export basalt-checker2 basalt-lsp
```

### Checking files

`basalt` carries a copy of the standard library (`stdlib/`), so it works
from any directory: the Prelude is loaded before your files, and
`import BitVec` (or `Fin`, `Int`, `NatLemmas`, `UInt`) finds the library
module.

```sh
basalt my.lean

# Export the proofs and check them again with both kernels.
basalt my.lean --export my.export
basalt-replay my.export
checker2 my.export
```

Errors are printed as `file:line:col: message`, and the exit status is 0
only if everything was accepted. Other options:

- `--stdlib DIR`, or the environment variable `BASALT_STDLIB=DIR`: use the
  standard library in `DIR` (its `Prelude.lean` and modules) instead of the
  built-in copy, for example while editing `stdlib/`.
- Naming a Prelude yourself, `basalt stdlib/Prelude.lean my.lean`, also
  works: it replaces the built-in one, and its directory is searched for
  imports.
- `-I DIR` adds a directory to search for imports (`import Foo.Bar` reads
  `DIR/Foo/Bar.lean`); `--no-stdlib` loads no Prelude at all.

### Working on Basalt

```sh
cargo build --release
./target/release/basalt my.lean    # or: cargo run --release --bin basalt -- my.lean

# Run everything: unit tests, both corpora, differential tests, the pt-os
# proofs (a few minutes in release mode).
cargo test --release --workspace
cargo clippy --workspace --all-targets -- -D warnings
```

`lsp/README.md` explains how to set up the language server for VS Code or
Neovim; point it at the Prelude of a clone (`preludePath` or
`BASALT_PRELUDE`).

### CI

On every pull request and push to `main`
(`.github/workflows/ci.yml`):

- **Build and test**, which passes only when all of the following pass:
  the default test suite (everything `cargo test --release --workspace`
  runs), split over eight parallel jobs with
  [cargo-nextest](https://nexte.st) (`Test (1/8)` to `Test (8/8)`: the
  first six build and run only the slowest or most memory-hungry test
  binaries, listed in `ci.yml`, and the last two every other test of
  `basalt-tactic` and of the rest of the workspace), and a job that runs
  `cargo build --release --locked`, the doctests, and installs `basalt`
  with `cargo install --locked` and checks a file outside the repository;
- **Clippy**: `cargo clippy --workspace --all-targets -- -D warnings`.

Every night on `main` (`.github/workflows/nightly.yml`, also started by
hand from the Actions tab), the heavy runs, each in its own job:
`SELFCHECK_HEAVY=1` (the selfcheck corpus with the whole Prelude and the
slow cases), `REFCHECK_HEAVY=1` (the extracted checker's slow cases and its
own source), `DIFF_SCALE=20` (twenty times the difftest mutants) and
`ARM64_VECTORS=all` (every recorded ARM64 vector rather than a sample of
each class). The validation against QEMU (`ARM64_FULL`) needs QEMU and is
not run in CI.

## Known limitations

- **Arithmetic on numerals is fast only on closed terms.** Both kernels
  evaluate `Nat` operations (`+`, `*`, `/`, `%`, `&&&`, `|||`, `^^^`,
  shifts, comparisons) with big integers only when the arguments have no
  free variables, as Lean's kernel does (`DESIGN.md` §9a). With a free
  variable they unfold the definitions, which for the bitwise operations is
  a loop with one step per unit of the operands (they recurse on the fuel
  `n + m`): `(x % 1 + 4095) &&& 1 = 1` is not decided by `decide` or
  `rfl`, and a term that makes either kernel compute such a thing is
  rejected with a resource error. Prove facts about `&&&`/`|||` with an open
  operand from lemmas (`Nat.land_mod`, `Nat.testBit_land`, …). When a local
  occurs only where it does not matter (`(PAGE_SIZE c - 1).toNat`, with
  `PAGE_SIZE` ignoring `c`), the `decide`, `rfl` and `cases` tactics close
  the proposition first and evaluate it; the term `rfl` does not.
- **The elaborator evaluates more than the kernels.** Its reduction
  evaluates a `Nat` operation whenever the arguments reduce to numerals,
  closed or not (`Nat.ble 0x40080000 (q b).pc` with `q b := ⟨0x40080004,
  b⟩`), as Lean's kernel does in `whnf`. The kernels don't (`DESIGN.md`
  §9a): they check such a proof by unary reduction, which is fine for
  small numerals and out of reach for addresses, so the term
  `example (b : Bool) : Nat.ble 0x40080000 (q b).pc = true := rfl`
  elaborates but is not accepted. (Lean 4 behaves the same way here: its
  kernel evaluates open applications in `whnf` but not when comparing
  terms, and times out on that example.) The tactics prefer a proof the
  kernels can check: when `decide`, `rfl` or `cases` needed such an
  evaluation, they first try the proposition with its irrelevant locals
  closed, as above.
- **Evaluation depth.** The elaborator's recursion budget (20000) is
  larger than the kernel's (4000, `DESIGN.md` §7a), so `decide` or `rfl`
  can evaluate a proposition the kernel cannot re-check
  (`addU 0 5000 = 5000` with a unary `addU`). Those tactics check their
  proof with the kernel's limits first and fail at the tactic with
  "checking the proof exceeds the kernel's resource limits"; the term
  `rfl` is rejected by the kernel with `DeepRecursion`. Prove such facts
  by induction or from lemmas.
- **`rw` closes goals only up to reducible `rfl`**, as Lean's `rw`
  (`try (with_reducible rfl)`): after `rw [h]` with `h : j = 0`,
  `Tm.bvar (i + 0) = Tm.bvar i` stays open (`i + 0` is `i` only by
  unfolding `Nat.add`), in Lean 4 as here; finish with `rfl`.
- **Recursion over mutual and nested inductive types.** Structural
  recursion over a mutual or nested block (`mutual def` on `T₁`/`T₂`, a
  `Tree` with its `List Tree` function, `mutual theorem`s) is compiled as
  in Lean 4, through the block's `T.below`/`T.brecOn` (and `T.below_1`,
  `T.brecOn_1`, … for the nested occurrences), so calls on any strict
  subterm are accepted. Blocks of inductive predicates (which eliminate
  only into `Prop`) and reflexive blocks have no `brecOn`: there, every
  recursive call must be on an immediate field of the matched argument
  (Lean builds an inductive `below` for these). As in Lean, a `mutual` block
  is split into the strongly connected components of its call graph, and
  the result types of a component must live in one universe. Plain
  `induction h` on a mutual or nested type is rejected, as in Lean: give
  the other motives (`induction h using T.rec (motive_2 := M)`).
  With `termination_by` or `decreasing_by` on its functions, a `mutual`
  block is compiled by well-founded recursion on `Nat` measures, all its
  functions at once (no split into components, and each function needs a
  measure: its `termination_by`, else its first `Nat` argument; Lean's
  `GuessLex` search over argument combinations is not implemented).
- **`#eval` is not checked by the kernels.** There is no compiler:
  `#eval` evaluates by the elaborator's reduction, unfolding a definition
  by well-founded recursion through its unfolding equation (`f.eq_def`)
  rather than through the proof of termination. It builds no proof term,
  so its results are outside the trusted base.
- **Large literals and `omega` in `checker2`.** `omega`'s proofs only do
  closed arithmetic on literals, which both kernels evaluate, but very
  large ones (around `2 ^ 64`) make `checker2` slow.

## Roadmap

Version 1.0.0 is the first release. It contains pt-os's isolation proved
on one core over the ARM64 model (`ptos_v1_isolation`, from reset through
boot, system calls, interrupts, the scheduler and the fatal-exception
handler, under the assumptions listed at the end of
`ptos-spec/ASSUMPTIONS.md`), and self-verification closed: a reference
checker proved sound against Basalt's type theory formalized in Basalt,
extracted to Rust and run on real exports, with injectivity of
definitional equality (`InjWF`) as its one stated hypothesis. The
extracted checker cannot yet check pt-os's own export. After version 1
come several cores, the rest of pt-os's `os` crate, the Raspberry Pi
image, a proof of `InjWF` and consistency of the type theory. See
`ROADMAP.md` for the checklist, and `PHASE1.md` and `PHASE2.md` for the
detailed record.

## Documentation

- `docs/tutorial.md`: a tutorial, from installing to checking proofs with
  both kernels (its examples are checked by CI).
- `CHANGELOG.md`: what each release contains.
- `DESIGN.md`: every kernel decision, with soundness-relevant ones flagged.
- `EXPORT.md`: the proof export format.
- `ROADMAP.md`: what version 1 covers, where each part is proved, and
  what comes after it.
- `PHASE1.md`, `PHASE2.md`: plans and status.
- `ptos-spec/ASSUMPTIONS.md`: what the pt-os proofs assume.
- `rust/README.md`: the Rust subset `basalt-rust` translates, and its
  trusted base.
- `arm64/model/README.md`, `arm64/VECTORS.md`: the ARM64 model and the
  test-vector format.

## License

Apache-2.0; see [LICENSE](LICENSE).
