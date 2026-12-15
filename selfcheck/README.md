# selfcheck: Basalt's type theory in Basalt

This directory is the first milestone of self-verification (PHASE2.md,
"Self-verification (MetaCoq-style)", milestone 2b). It contains:

- `Selfcheck/Syntax.lean`: universe levels and de Bruijn terms, mirroring
  the export format (EXPORT.md §3–§4), with lifting, instantiation and
  universe instantiation.
- `Selfcheck/Typing.lean`: environments, local contexts, and the typing
  judgment `HasType` and definitional equality `IsDefEq` as mutually
  inductive relations; declarations (`AX`/`DEF`/`THM`/`OPQ`), what replay
  checks for each (`DeclOK`), and replaying a list of them (`Replays`).
- `Selfcheck/Checker.lean`: a reference checker, an executable function
  over these terms (inference, weak head normalization and definitional
  equality with fuel, then declarations).
- `Selfcheck/Sound.lean`: the proof that the reference checker is sound
  against the judgment.
- `src/lib.rs` (`selfcheck::convert`, and the `selfcheck-convert` binary):
  converts an export file into Basalt source in the formal syntax.
- `tests/selfcheck.rs`: the formalization round trips through both kernels,
  and the reference checker, *evaluated inside Basalt by `decide`*, agrees
  with `checker2` on a corpus.
- `corpus/`: Basalt files for the corpus (core features only).

Everything here is checked by Basalt's kernel and, after export, by
`export::replay` and `checker2`, with the standard axioms only
(`propext`, `Quot.sound`; no `sorry`, no new axioms).

## What is proved

```lean
theorem Selfcheck.checkDecls_sound (n : Nat) (env : Env) (ds : List Decl) :
    checkDecls n env ds = true → Replays env ds (addDecls env ds)
```

If the reference checker, run with any fuel `n`, accepts a list of
declarations, then replaying them from `env` is valid in the formalized
type theory: for each declaration in turn, its name is fresh, its type is a
type (`HasType env U [] T (sort u)`), its value has that type
(`HasType env U [] v T`), and a theorem's type is a proposition
(`HasType env U [] T (sort zero)`).

The proof (`Sound.lean`, about 720 lines) goes one level of the checker at
a time. The checker's three procedures are the fields of a structure
`Fns`, and `step` builds one level from the previous one, so `Sound r`
(everything `r` infers is a type, everything its `whnf` returns is
definitionally equal, everything its `isDefEq` accepts is definitionally
equal) is preserved by `step`. The proof uses no metatheory of the
judgment (no weakening, substitution lemma, subject reduction or
confluence): every step the checker takes is an instance of a rule.

On the corpus, the test proves the checker's verdict by `decide` and then
derives, for each accepted file, `Replays .nil decls (addDecls .nil decls)`
as a Basalt theorem, which both kernels re-check.

## The rules

Each rule is documented in `Typing.lean` with its DESIGN.md section.

`HasType env U Γ e T` (`U` = number of universe parameters in scope):

| Rule | Statement | DESIGN.md |
|---|---|---|
| `bvar` | `Γ[i] = d → bvar i : lift (i+1) d.type` | §4 (locally nameless) |
| `sort` | `wf U l → sort l : sort (succ l)` | §3, §6 |
| `const` | `env c = ci`, `|ls| = ci.lparams`, `ls` well-formed `→ const c ls : ci.type[ls]` | §5, §6 `Const` |
| `app` | `f : pi A B → a : A → app f a : B[a]` | §6 `App` |
| `lam` | `A : sort u → b : B` under `A` `→ lam A b : pi A B` | §6 `Lam` |
| `pi` | `A : sort u → B : sort v` under `A` `→ pi A B : sort (imax u v)` | §3, §6 `Pi` |
| `letE` | `T : sort u → v : T → b : B` under `x : T := v` `→ letE T v b : B[v]` | §6 `Let` |
| `conv` | `e : A → A ≡ B → e : B` | §6 |

`IsDefEq env U Γ a b`:

| Rule | Statement | DESIGN.md |
|---|---|---|
| `refl`, `symm`, `trans` | an equivalence | §8 step 1 |
| `sort` | `l ≈ l'` (equal under every assignment) `→ sort l ≡ sort l'` | §3, §8 step 1 |
| `const` | pointwise equivalent levels `→ const c ls ≡ const c ls'` | §8 step 5 |
| `app`, `lam`, `pi` | congruence; binder bodies under one local | §8 steps 1, 6 |
| `beta` | `app (lam A b) a ≡ b[a]` | §7 `whnf_core` |
| `zeta` | `letE T v b ≡ b[v]` | §7 |
| `zetaDelta` | `Γ[i] = (x : T := v) → bvar i ≡ lift (i+1) v` | §7 |
| `delta` | definitions and theorems unfold, with the level count matching | §5, §7 |
| `eta` | `f : pi A B → lam A (app (lift f) (bvar 0)) ≡ f` | §8 step 7 |
| `proofIrrel` | `p : sort 0 → h : p → h' : p → h ≡ h'` | §8 step 2 |

Declarations (`DeclOK`, DESIGN.md §5 "Per-declaration checks"): fresh name,
type is a type, value has the type, theorem types are propositions.
Opaque constants and axioms are never unfolded; theorems are.

### Choices in the presentation

- **Conversion is untyped, as in MetaCoq**, except where the kernel itself
  needs types (function eta, proof irrelevance). Beta, zeta and delta hold
  for any terms; the kernel's `whnf` reduces without looking at types
  either. Lean4lean instead uses a typed `IsDefEq Γ a b A`.
- **`conv` has no premise that the new type is a type.** MetaCoq and
  lean4lean require `B : sort u`. The kernel never checks that the result
  of `whnf` on a type is a type: it relies on subject reduction (for
  example, it checks `f a` against the domain of the `whnf` of `f`'s type).
  The rule records exactly that reliance. In a system with subject
  reduction and confluence the two presentations derive the same
  judgments with well-formed types; proving that (or building a model of
  this presentation directly) is Phase 3 work.
- **Universe parameters are positions** (EXPORT.md §4.2), so "distinct
  parameter names" is checked by the converter, not by the judgment.
- **Constants are numbers**; the converter numbers the names of an export.

## The reference checker

`Checker.lean`. It follows the kernel (DESIGN.md §6–§8) in a simplified
form:

- type inference is the kernel's checking mode (there is no infer-only
  mode: every type it infers must come with a derivation);
- `whnf` does beta, zeta, zeta-delta and delta, unfolding definitions
  eagerly (no reducibility hints, no lazy delta, no caches);
- `isDefEq` tries alpha-equality, then compares weak head normal forms
  structurally (sorts by level equivalence, binders, application
  congruence, constants with equivalent levels), then function eta, then
  proof irrelevance;
- level equivalence is a sound but incomplete test (`Level.equiv`: a
  simplification that resolves `imax` with a never-zero or always-zero
  second argument and pushes `succ` through `max`, then a structural
  `≥` test both ways), not the kernel's complete procedure (DESIGN.md §3);
- fuel bounds the recursion depth; running out only makes it answer no.

Completeness is not proved, and is not true in general (the level test
is incomplete). The corpus measures it.

## Running it on exports

```sh
cargo test --release -p basalt-selfcheck -- --nocapture   # prints the corpus report
cargo run --release -p basalt-selfcheck --bin selfcheck-convert -- FILE.pexp Ns > Out.lean
```

`Out.lean` defines `Ns.decls : List Selfcheck.Decl`; then

```lean
import Selfcheck.Sound
import Out
theorem ok : Selfcheck.checkDecls 1000000 .nil Ns.decls = true := by decide
theorem valid : Selfcheck.Replays .nil Ns.decls (Selfcheck.addDecls .nil Ns.decls) :=
  Selfcheck.checkDecls_sound 1000000 .nil Ns.decls ok
```

The converter (`selfcheck::convert`) is the reader of the reference
checker: it checks the lexical and ordering rules of EXPORT.md §2–§6 and
duplicate universe parameters, so a malformed file is rejected at the line
`checker2` rejects, and it stops at the first line it does not support. It
is **trusted to translate faithfully**: a bug there would make the corpus
comparison meaningless, though not unsound.

## Corpus results

The corpus is `corpus/*.lean` (elaborated without the Prelude) and
`checker2/tests/cases/*.export`. For every file `checker2` decides, the
test compares the verdicts (ACCEPT, or REJECT at the same line, as
EXPORT.md §9.1 defines agreement), with the reference checker's verdict
proved in Basalt by `decide` and re-checked by both kernels:

- 36 files agree: `corpus/Core.lean` (29 declarations: polymorphism,
  Church numerals multiplied by evaluation, `let`, proof irrelevance, eta,
  `imax`/`max` universes, impredicativity), 4 accepted `checker2` cases,
  and 31 rejected ones (malformed files, a duplicate universe parameter, a
  redeclaration, loose bound variables, `Type : Type`, an undeclared
  universe parameter, a Nat literal before `Nat`);
- 75 files use inductive types or quotients, which the formalization does
  not cover yet: for those, the declarations before the first `IND`/`QUOT`
  line are checked and accepted;
- 6 are `UNSUPPORTED` for `checker2` (string literals, unknown features).

There are no disagreements.

**Performance.** Evaluation by `decide` goes through the elaborator's
`whnf` and then both kernels; all of it takes about a second for the
whole corpus, so the limit is not reached at this size. The checker
re-infers types inside definitional equality (proof irrelevance and eta
need derivations), unfolds definitions eagerly and has no caches of its
own (the kernel's `whnf` cache gives some sharing for closed terms), so
larger developments will be much slower than `checker2`.

## What is not proved

- **Consistency of the judgment.** Nothing here shows that `HasType` has
  no closed proof of `False`-like types; that needs a model, which is
  Phase 3 (and, by Gödel, a stronger metatheory). The judgment could be
  wrong (too permissive) and the soundness theorem would still hold.
- **Agreement with DESIGN.md is by inspection.** Each rule cites the
  section it formalizes; nothing checks that the Rust kernel's behaviour
  matches the rules.
- **The Rust kernel and `checker2` do not implement the reference
  checker** in any proved sense; they are only compared on the corpus.
- **The converter** (`src/lib.rs`) is trusted.
- **Metatheory**: no weakening, substitution, subject reduction,
  confluence, or uniqueness of types.
- **Completeness** of the reference checker.

## Not formalized yet

- inductive types, constructors and recursors (iota reduction), the
  admission checks for inductive blocks (positivity, universe constraints,
  elimination level), mutual and nested inductives (DESIGN.md §10);
- projections and structure eta, unit-like types, K-like reduction
  (DESIGN.md §6 `Proj`, §7, §8 steps 9–10);
- Nat literals and their acceleration, string literals (DESIGN.md §9,
  §9a, §9b);
- quotients (DESIGN.md §10a);
- the axiom report (which axioms a file uses; EXPORT.md §8.2);
- reducibility hints (they cannot change a verdict).

## Basalt findings

Writing this in Basalt went smoothly; the soundness proof is ordinary
case analysis with `cases h : f x`, `rw [h] at h'`, `by_cases`/`if_pos`,
and `<;>`/`first` combinators. Things worth knowing:

- `dsimp only at h` fails when it makes no progress, so it has to be
  wrapped in `try` in proofs that are generic over cases (`unfold` already
  reduces the `match` it exposes when the scrutinee is a constructor).
- After `rw [h] at h'` where `h'` is a `match` on the rewritten term, the
  `match` (compiled to a recursor application) is not reduced until
  `dsimp only at h'`.
- The Prelude has no `List.Mem`, `List.get?`, `Nat.max` or decidable
  equality on `Option`, so the formalization defines what it needs
  (`nth?`, `nmax`, Boolean `rejectsAt`).
- As in Lean, a `match` inside a `match` arm must be parenthesized, or it
  takes the following arms.
