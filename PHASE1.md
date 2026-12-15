# Phase 1 plan

Phase 0 delivered the kernel (universes, Pi/λ/app/let, constants, environment,
inference, whnf, defeq with β/δ/ζ/η/proof irrelevance/Nat literals, mutual
inductives with positivity, recursors and iota), the s-expression front door,
the accept/reject corpus and property tests. Phase 1 turns that into a
system other components can rely on.

Phase 1 has five tracks. Kernel completion comes first, because the export
format must cover everything the kernel accepts. Export and checker2 come
next, and syntax and elab can start in parallel.

## 1. Kernel completion

| Item | Notes | Soundness review |
|---|---|---|
| Quotients | `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` as built-ins, plus `Quot.sound` as an axiom (already authorized). Reduction `Quot.lift f h (Quot.mk r a) ⇒ f a` and the same for `ind`. Quot is initialized only once `Eq` exists with the exact expected shape. | yes |
| Structure eta | `x ≡ S.mk x.1 … x.n` for non-recursive single-constructor non-indexed types. Also applied in iota when the major is not a constructor (Lean's `to_cnstr_when_structure`). | yes |
| Unit-like defeq | Values of a type with one zero-field constructor and no indices are equal. | yes |
| Nested inductives | Translate nested occurrences (`List I`) to an auxiliary mutual block, check that, and translate the recursors back. Follow Lean's `elim_nested_inductive`. | yes |
| GMP Nat acceleration | **Done** (DESIGN §9a): `Nat.add/pred/sub/mul/pow/beq/ble/mod/div/gcd/log2/land/lor/xor/shiftLeft/shiftRight` on literals, each enabled only if its body is alpha-equal to a structural (fuel-based where Lean uses well-founded recursion) reference body, its dependencies are enabled and `Bool` has the standard shape. `Nat.pow`/`shiftLeft` have an exponent bound. Cross-checked exhaustively against unary reduction. | yes |
| String literals | **Done** (DESIGN §9b): `String.mk [Char.mk c (Eq.refl true), …]` expansion over `Char.mk : (val : Nat) → Nat.isValidChar val → Char` (a simplification of Lean's UInt32-based `Char`), enabled only after exact shape checks of `List`, `Char`, `String`, `Eq` and the reference `Nat.isValidChar`/`Nat.ble`. Export replay still reports `UNSUPPORTED` for `ET` (Lean's shapes differ). | yes |
| Work stack | **Done** (DESIGN §7a): iterative structural operations and drops, a deterministic recursion-depth budget with `DeepRecursion`, level-depth limit; replay maps it to `RESOURCE`. | no |
| Kernel performance pass | **Done** (DESIGN §5): `#[ignore]` timing test `kernel/tests/perf.rs`; lazy domain instantiation in check-mode application inference, shared-only memoization in `replace`, layered (not copied) temporary environments for inductives. Mutual blocks 19.4 s → 6.4 s. | no |
| Hash-consing | Benchmark first (stdlib plus a synthetic large-numeral workload), then decide on an interner. | no |

## 2. Export format (`export/`)

- Implement the writer and reader for `EXPORT.md`. Round trip: environment →
  text → environment, re-checked by the kernel to the same constants.
- Golden files for the stdlib.
- Add `basalt-check --export FILE` to the CLI.

## 3. checker2

**Done.** `checker2/` (about 2,800 lines, written without reading `kernel/` or `export/`). It runs differentially against the kernel in `difftest/` on the whole corpus, on its own 89 cases and on term-level mutants of real exports. Nested inductives, string literals and Nat acceleration are reported as UNSUPPORTED or RESOURCE. (Nested inductives were added later: EXPORT.md Changelog 9.)

- A separate crate, written by someone who has not read `kernel/`: only
  `EXPORT.md` and the logic spec (DESIGN §3–10, but not the code).
- Minimal and slow on purpose: substitution-based, no caches beyond what's
  needed to finish the corpus.
- **Differential test:** every corpus file is exported and replayed by both
  checkers, and they must agree on every accept and reject. Disagreements
  are P0 bugs. Fuzz cases from the property tests feed the differential
  harness too.
- Compare the generated recursors against the "expected" section of the
  export.

## 4. Syntax (`syntax/`)

**Done.** `syntax/`: lexer, Pratt parser with Lean's precedences and user notations, layout, error recovery, and a printer that round-trips through the parser. It is fuzzed. Gaps (`do`, `if let`, set-builder notation, `macro`/`syntax`) are listed in the crate docs.

- A hand-written lexer and a Pratt parser for a Lean 4-like subset:
  `def/theorem/axiom/inductive/structure`, binders `(x : A) {x : A} [inst : C]`,
  `fun`, `∀`, `→`, `let`, `match` (parsed only), `by` blocks (token trees
  for tactics), notation for `=`, `+`, numerals, strings.
- A lossless concrete syntax tree with spans, plus an AST.
- **Error recovery:** synchronize on command keywords at column 0, and
  produce `Missing`/`Error` nodes instead of aborting.
- Snapshot tests on a corpus of good and broken files.

## 5. Elaborator, first slice (`elab/`)

**Done.** Meta layer plus front end (`elab::Frontend` and the `basalt` CLI). It covers:
- term elaboration with implicit arguments, instances and postponement;
- the commands, including inductives and structures/classes;
- `match` and equations compiled to recursors, and structural recursion on immediate fields;
- `stdlib/Prelude.lean`, whose Nat operations match the reference bodies and are therefore accelerated;
- `tests/lean/{accept,reject}`;
- an export round trip accepted by both checkers.

Gaps, for Phase 1.5: well-founded and mutual recursion, `where`, `if`/`Decidable`, `OfNat`/`HAdd` classes, `sorry`, and tactics.

- Metavariable context (expression and level metavariables, delayed
  assignments) on kernel `Expr`, which has `MVar` cases that the kernel
  always rejects (DESIGN §4, "Metavariables"). **Done:** `elab/src/{mctx,meta,whnf,infer,defeq,level,check}.rs`.
- Unification: first-order, plus Miller higher-order patterns. Postpone
  everything else.
- Implicit arguments and universe metavariables. Elaborate `def`/`theorem`/
  `inductive` from `syntax` into kernel `Declaration`s.
- Port `stdlib/prelude.sexp` to `.lean`-like syntax and make the corpus run
  through both front ends.
- Later in Phase 1, or in Phase 2: instances and typeclass resolution, coercions,
  `match` compilation to recursors, and structural recursion.

## Definition of done

- The corpus is green through the kernel, through export → kernel, and
  through export → checker2.
- The quotient, structure-eta, nested-inductive and Nat-GMP features each
  have accept and reject tests, and their DESIGN entries are written.
- `syntax` parses the ported stdlib with spans, and the elaborator checks
  `Nat`, `Eq`, `add_zero` and `List.length_append` written in surface
  syntax.
