# Basalt

Basalt is a proof assistant written from scratch in Rust. Its logic is a
dependent type theory close to Lean 4's (universes, inductive families,
quotients, proof irrelevance), and its surface language, elaborator and
tactics follow Lean 4 closely. It was built to verify systems code: the
first target is [pt-os](https://github.com/tantaouibahaa/preemptive-threads),
a small ARM64 kernel. A reference checker for its type theory is also
proved sound in Basalt and extracted to Rust. Current release: 1.0.0.

## Install

You need a stable Rust toolchain (the crates use edition 2024).

```sh
cargo install --git https://github.com/tantaouibahaa/Basalt --tag v1.0.0 \
    basalt-tactic basalt-export basalt-checker2 basalt-refcheck basalt-lsp
```

| Binary | What it does |
|---|---|
| `basalt` | Elaborates `.lean` files, runs their tactics and checks every declaration with the kernel. |
| `basalt-replay` | Re-checks an exported file from scratch with the same kernel, and lists its axioms. |
| `checker2` | A second kernel, written from the export spec (`EXPORT.md`) without reading the first. |
| `basalt-refcheck` | A third checker, extracted from the reference checker proved sound in `selfcheck/`. Slow: seconds on small files, an hour on pt-os's theorem. |
| `basalt-lsp` | A language server: diagnostics, hover, goal view, go-to-definition (`lsp/README.md`). |

From a clone, `cargo install --path tactic` (and `export`, `checker2`,
`refcheck`, `lsp`) does the same. `basalt` carries its own copy of the
standard library, so it works from any directory.

## Example

```lean
theorem and_swap (p q : Prop) : p ∧ q → q ∧ p := by
  intro h
  exact ⟨h.2, h.1⟩

theorem add_comm' (a b : Nat) : a + b = b + a := by omega

example : 2 ^ 10 = 1024 := by decide
```

Saved as `demo.lean`, it is checked, exported, and checked again by each
checker:

```console
$ basalt demo.lean --export demo.export
$ basalt-replay demo.export
ACCEPT
declarations: 519
axioms: 2 (0 non-standard)
  standard axiom: propext : ...
  standard axiom: Quot.sound : ...
$ checker2 demo.export
ACCEPT
declarations: 519
$ basalt-refcheck demo.export
ACCEPT
```

The export contains the Prelude too, hence the 519 declarations. Errors
are printed as `file:line:col: message`, and every tool exits with status 0
only if everything was accepted. `import BitVec` (or `Classical`, `Fin`,
`Int`, `NatLemmas`, `UInt`) loads a library module. `-I DIR` adds an import
directory, `--stdlib DIR` (or `BASALT_STDLIB`) uses another standard
library, and `--no-stdlib` loads none.

[`docs/tutorial.md`](docs/tutorial.md) is a longer walk-through, checked
by CI; its last section lists what is not supported yet.

## What has been verified

**pt-os isolation, on one core.** `PtOs.Life.ptos_v1_isolation`
(`ptos-spec/PtOs/Lifecycle.lean`): from reset, through boot, every state
reachable by system calls, process starts and exits, interrupts, the
scheduler and other kernel code corresponds to a state of the isolation
model that satisfies its invariant. So code in user mode reaches only its
own process's memory, including through any stale TLB entry the
architecture allows, and the kernel executes only its own code. This is
proved over a formal ARM64 model (`arm64/model/`). The assembly paths are
proved on pt-os's compiled bytes; the Rust code is proved on its
translation by `basalt-rust`, and that translation is trusted. Every assumption (the machine model, the translation, the
contracts of code that was not translated, what is not proved) is listed
in [`ptos-spec/ASSUMPTIONS.md`](ptos-spec/ASSUMPTIONS.md).

The ARM64 model agrees with QEMU's Cortex-A53 on 15,000,000 random
instruction executions (100,000 for each of its 150 core opcodes), on
70,000 more for the five opcodes of its second SIMD&FP extension, and on
32,000 checked-in test vectors recorded on an Apple M4 and on QEMU
(`arm64/VECTORS.md`).

**Self-verification.** `selfcheck/` formalizes Basalt's type theory in
Basalt, every declaration form included, and proves a reference checker
sound against it with no hypotheses (`checkDecls_sound`,
`selfcheck/Selfcheck/Sound.lean`). `basalt-extract` translates that
checker, as the kernel checked it, into Rust (`refcheck/src/extracted.rs`,
regenerated and compared in CI), and `basalt-refcheck` runs it on real
exports. The metatheory is partial: subject reduction is proved for zeta
outright and for delta, beta and projections from two stated hypotheses,
`InjWF` (injectivity of definitional equality) and `ProjInstOK`, which the
soundness theorem does not use; subject reduction for iota and the
consistency of the type theory are not proved. The extracted checker
accepts pt-os's headline theorem with everything it uses, in about an hour.
Details in
[`selfcheck/README.md`](selfcheck/README.md).

## What you trust

- **The kernel** (`kernel/`, about 7,000 lines, no `unsafe`). The
  elaborator and the tactics are not trusted: every proof becomes a term
  that the kernel checks. Each kernel design decision is recorded in
  `DESIGN.md`, with the ones that matter for soundness flagged.
- **Or `checker2`** (`checker2/`, about 5,000 lines), written from
  `EXPORT.md`, `DESIGN.md` and Lean's design without reading `kernel/`.
  `basalt-replay` and `checker2` replay the same export;
  `difftest/` requires them to agree on every corpus file and on thousands
  of mutated proofs.
- **Or `basalt-refcheck`**, whose trusted base is the extractor and its
  runtime, `rustc`, the converter from exports, `num-bigint` and the kernel
  that checked the soundness proof. It accepts any well-typed axiom,
  `axiom cheat : False` included; it lists them after the verdict, and
  `--strict` rejects a file with a non-standard one. The listing is ordinary
  Rust, not extracted code.
- **Or con-leche**, a Lean checker with a machine-checked proof that what it
  accepts has a model in set theory. It accepts pt-os's headline theorem,
  translated by `basalt-leanexport`; `leanexport/README.md` says what that
  shows and what it trusts.
- **The axioms**: Lean's three. The Prelude declares `propext` and
  `Quot.sound`; `import Classical` adds `Classical.choice`. `basalt-replay`
  lists an export's axioms, `basalt-replay --strict` rejects any other, and
  `#print axioms t` shows what `t` depends on.

## Layout

| Path | Contents |
|---|---|
| `kernel/` | The trusted kernel. |
| `checker2/` | The second, independent kernel. |
| `export/` | The export format's writer and reader, and `basalt-replay` (spec: `EXPORT.md`). |
| `syntax/` | Lexer, parser with user notation and error recovery, printer. |
| `elab/` | Elaborator: unification, type classes, `match`, structural and well-founded recursion, `do`. |
| `tactic/` | Tactics (`simp`, `omega`, `decide`, `induction`, `rw`, ...) and the `basalt` command. |
| `stdlib/` | Prelude, `Nat`, `Int`, `Fin`, `BitVec`, `UInt8`–`UInt64`, `Classical`. |
| `lsp/` | The language server. |
| `sexp/` | The s-expression input format used to bootstrap the kernel. |
| `difftest/` | Differential tests of the two kernels. |
| `selfcheck/` | The type theory formalized in Basalt and the reference checker's soundness proof. |
| `extract/` | `basalt-extract`: Basalt definitions to Rust. |
| `refcheck/` | `basalt-refcheck`: the extracted reference checker. |
| `leanexport/` | `basalt-leanexport`: exports in Lean's format, for con-leche. |
| `eval/` | A call-by-need evaluator by the kernel's rules (test tooling). |
| `arm64/` | The ARM64 test oracle (QEMU and native runners, recorded vectors, a reference simulator). |
| `arm64/model/` | The ARM64 model, in Basalt. |
| `arm64/validate/` | The model's validation against QEMU at scale. |
| `rust/validate/` | pt-os's compiled Rust run against its translation. |
| `rust/` | `basalt-rust`: translates a subset of safe Rust into Basalt (trusted). |
| `ptos-spec/` | The pt-os specification and proofs. |
| `tests/` | The kernel and language test corpora. |

## Development

```sh
cargo build --release
cargo test --release --workspace    # everything, including the pt-os proofs; a few minutes
cargo clippy --workspace --all-targets -- -D warnings
```

CI (`.github/workflows/`) runs the tests, the doctests, an install check
and Clippy on every pull request, and nightly the slow variants
(`SELFCHECK_HEAVY=1`, `REFCHECK_HEAVY=1`, `DIFF_SCALE=20`,
`ARM64_VECTORS=all`). The validation against QEMU (`ARM64_FULL`) is run by
hand.

## Documentation

- [`docs/tutorial.md`](docs/tutorial.md): a tutorial, checked by CI.
- [`CHANGELOG.md`](CHANGELOG.md): what each release contains.
- [`ROADMAP.md`](ROADMAP.md): what comes next.
- [`DESIGN.md`](DESIGN.md): every kernel decision.
- [`EXPORT.md`](EXPORT.md): the proof export format.
- [`ptos-spec/ASSUMPTIONS.md`](ptos-spec/ASSUMPTIONS.md): what the pt-os proofs assume.
- [`selfcheck/README.md`](selfcheck/README.md): self-verification.
- [`rust/README.md`](rust/README.md): the Rust subset `basalt-rust` translates.
- [`arm64/model/README.md`](arm64/model/README.md), [`arm64/VECTORS.md`](arm64/VECTORS.md): the ARM64 model and its test vectors.
- [`lsp/README.md`](lsp/README.md): editor setup.

## License

Apache-2.0; see [LICENSE](LICENSE).
