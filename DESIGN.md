# Kernel design

This document records every kernel decision and the reason for it. Items
marked **[soundness]** affect what the kernel accepts; changing them needs an
explicit review. Items marked **[perf]** or **[completeness]** only affect
speed or which true judgments the kernel can confirm.

The kernel (`kernel/`) is the trusted computing base (TCB). Everything else
in this repository (the reader, elaborator, tactics, LSP, agent) produces
declarations that the kernel re-checks from scratch.

## 1. Scope and trust base

- **Logic.** A Calculus of Inductive Constructions close to Lean 4's: a
  non-cumulative hierarchy `Sort u` with impredicative, proof-irrelevant
  `Prop = Sort 0`; Pi, lambda, application, let; constants with universe
  polymorphism; inductive families (mutual and nested) with generated
  recursors; projections; Nat literals.
- **Axioms.** The kernel itself introduces no axioms. User `axiom`
  declarations are accepted (that's how `propext`, `Classical.choice` and
  `Quot.sound` enter: the first and last in the Prelude, `Classical.choice`
  in the `Classical` module, so only files importing it depend on it), but
  tooling must report every axiom a theorem depends on (`basalt-replay` for
  an export, `#print axioms` for a declaration). The project-level policy
  is that only those three are allowed.
- **TCB dependencies.** `num-bigint` / `num-traits` (arbitrary-precision
  naturals for literals) and `rustc-hash` (hash maps). Both are widely used
  and pure Rust. The kernel itself is `#![forbid(unsafe_code)]`.
- **A third checker with a proof.** `basalt-refcheck` (`refcheck/`) runs
  the reference checker of `selfcheck/`, proved sound against the
  formalized rules (`Selfcheck.checkDecls_sound`), extracted to Rust by
  `basalt-extract` (`extract/`) from the definitions the kernel checked.
  It is not part of the kernel's TCB and does not replace the kernel; its
  verdicts rest on the proof plus their own trusted base: the extractor
  and its runtime (`extract/src/lib.rs`, `refcheck/src/rt.rs`, the loader
  in `refcheck/src/lib.rs`), `rustc`, the converter from exports to the
  formal syntax (`selfcheck/src/lib.rs`) and `num-bigint`
  (`selfcheck/README.md`, "The extracted checker").
- **No unchecked insertion.** `Environment::add` is the only public way to
  extend an environment. The crate-private `insert` is used only after
  checking. **[soundness]**
- **No panics on input.** Every rejection is a `KernelError` with a stable
  `code()`. Internal invariants that would indicate a kernel bug use
  `unreachable!`, but only after the condition has been checked.

## 2. Names

Hierarchical (`Nat.rec`), with string and numeric components, shared by
`Arc`, with a cached deterministic hash (FNV + splitmix, so it doesn't depend
on std's randomized hasher). Equality is structural, with a pointer fast path.

## 3. Universe levels

`Zero | Succ | Max | IMax | Param`. `imax a b` is `0` if `b = 0`, otherwise
`max a b`. This is what makes `Prop` impredicative: `(x : A) → B` lives in
`Sort (imax u v)`.

**Decision procedure: complete, not heuristic.** **[soundness]**
`is_geq(l₁, l₂)` decides `∀σ. ⟦l₁⟧σ ≥ ⟦l₂⟧σ` over all assignments of
naturals to parameters. It uses three facts:

1. `l₁ ≥ max a b` iff `l₁ ≥ a` and `l₁ ≥ b`. So the right side is split
   into its `max` components, and `succ` is pushed through `max`.
2. A component `imax a b`, where `b` is neither syntactically zero nor
   never-zero, is handled by case analysis on one parameter `p` that decides
   whether `b` is zero: `p := 0` and `p := p+1`, substituted on both sides.
   After `p := p+1`, every occurrence of `p` is under a `succ`, so `p` is
   never chosen again.
3. **Every level is monotone in every parameter** (`imax a b` is too: it
   goes from `0` at `b = 0` to `max a b` above). So against an atom `p+k` or
   `k` on the right, all *other* parameters of `l₁` can be set to `0`, which
   is the worst case. At most one parameter is left, and the exhaustive
   procedure finishes with ≤ 2 splits. It splits every undecided `imax`
   parameter, then compares normal forms `max(c, p₁+k₁, …)`: `c₁ ≥ c₂`
   (evaluate at σ = 0), and each `p+k` of `l₂` needs a `p+k'` with `k' ≥ k`
   in `l₁` (send σ(p) to infinity).

Each step is an equivalence, so the procedure is sound and complete. The
cost is polynomial in practice: case splits only happen inside
individual right-hand `imax` components. A first version split on every
undecided parameter up front, which is 2ⁿ. The adversarial review found it
let a 33-parameter declaration hang the kernel. The regression tests are
`tests/adversarial.rs::level_decision_is_not_exponential`, plus a
brute-force evaluation oracle over 20k random level pairs.

Lean's kernel uses a normalization-based check that is sound but incomplete.
Ours accepts a superset of Lean's level equalities, and only true ones.

`is_equiv` is `geq` in both directions. `is_zero(l)` is `0 ≥ l`, and
`is_nonzero(l)` is `l ≥ 1`.

**"In Prop" always means provably zero.** A type is in Prop when its
universe level `l` satisfies `0 ≥ l` for every assignment, not when it is
literally `Sort 0`. This applies uniformly to:
- theorem types;
- the field-universe exemption for Prop inductives;
- K-like detection;
- the "is a proof" test in the elimination-level rule;
- Prop-structure projections;
- structure eta in iota;
- the `is_prop` flag.

**Non-cumulativity.** `Sort u : Sort (u+1)` only. `Prop` is not a `Type`.
Tested in `kernel/tests/basic.rs::universe_errors`.

## 4. Terms

- **Locally nameless.** De Bruijn indices for bound variables, and globally
  unique free variables (`FVarId`, from an atomic counter) when the checker
  goes under a binder. Because ids are globally unique and a local's type
  never changes after creation, caches keyed on terms with free variables
  stay valid for a checker's whole lifetime. **[soundness]**
- **Alpha-equivalence is `==`.** Binder names and binder info are excluded
  from both equality and hashing, so they cannot influence checking.
  **[soundness]**
- **Cached metadata per node:** structural hash, loose-bvar range,
  `has_fvar`, `has_lparam`, depth (§7a). Substitutions skip subterms that can't be
  affected, and every `replace` traversal memoizes on (node, depth) for
  nodes that are shared (`Arc` count > 1, as in Lean), so shared DAGs are
  processed once without hashing every node. **[perf]**
- **Hash-consing.** Not global yet. Nodes are `Arc`-shared, equality has a
  pointer fast path followed by a hash mismatch fast path, and caches hash in
  O(1). Full hash-consing (an interner, so structural equality becomes
  pointer equality) is deferred until benchmarks show it pays off. A global
  interner would also need careful design to avoid contention between
  parallel checkers. **[perf]**
- **Substitution conventions.** `instantiate_rev(xs)` replaces `BVar(i)`
  by `xs[n-1-i]` (for telescopes opened outermost first) and lifts
  substituted values that contain loose bvars. `abstract_fvars` is its exact
  inverse. Both are covered by unit tests in `expr.rs`.

### Metavariables **[soundness]**

`ExprKind::MVar` and `LevelKind::MVar` exist so the elaborator can reuse the
kernel's term representation and operations (substitution, hashing,
printing), as Lean does. The kernel never accepts them:
- `check_closed` rejects every declaration whose type or value contains one;
- `infer` fails with `HasMetavariable` on one;
- level checking rejects level metavariables.

Every node caches `has_mvar`. In `whnf` a metavariable is stuck, and in
level comparison it is an opaque atom. Covered by
`tests/basic.rs::metavariables_are_rejected`.

## 5. Environment

- Constants: Axiom, Definition (with a reducibility hint), Theorem, Opaque,
  Quot (Phase 1), Inductive, Constructor, Recursor.
- **Layered.** `Environment::extend(Arc<Environment>)` stacks a mutable
  layer on a frozen base, so a big checked library can be shared by many
  parallel proof attempts without copying. Checking an inductive moves the
  environment into an `Arc` and builds its temporary environments (types as
  axioms; generated constants for the self-check) as layers on it, so the
  cost of adding an inductive doesn't grow with the environment. **[perf]**

**Performance.** `kernel/tests/perf.rs` (`#[ignore]`; run with
`cargo test -p basalt-kernel --release --test perf -- --ignored --nocapture`)
times a synthetic environment: 2000 definitions with `rfl` theorems, Nat
arithmetic, 60 mutual blocks of 8 types × 6 constructors (8 recursive
fields each) plus 30-field structures, then 2000 small enumerations. The
mutual blocks dominate: the self-check (§10) type-checks every recursor
rule, and each rule applies the big recursors. Check-mode application
inference instantiates only each argument's domain, not the remaining
function type after every argument (identical results, since instantiation
commutes with `Pi`), which removed a quadratic term. Measured (release,
M-series laptop): mutual blocks 19.4 s → 6.4 s; 2000 small inductives
425 ms → 67 ms (the environment copies); the corpus is unchanged or faster.
- **Per-declaration checks** **[soundness]:** the name is fresh; universe
  params are distinct; type and value are closed (no loose bvars, no fvars);
  every universe param used is declared (checked in `Sort` and `Const` during
  checking-mode inference); the type is a type; the value's inferred type is
  defeq to the declared type; and a theorem's type is a `Prop`.
- **Reducibility hints are computed, not trusted.** For a regular
  definition the kernel computes its height as 1 + the maximum height of the
  definitions it mentions. The user can only ask for `Abbrev` or `Opaque`.
  Hints affect only the order of lazy delta unfolding, so a wrong hint can't
  cause unsoundness, only slowness. **[perf]**
- **Opaque declarations** are never delta-unfolded. **Theorems** can be
  unfolded (as in Lean), with the lowest priority.

## 6. Type inference

Lean's `infer_type_core` structure, with a checking mode and an
"infer only" mode (the latter assumes well-typedness and is used inside
conversion). Both modes have their own caches.

- `Sort l : Sort (l+1)`.
- `Const c.{ls}`: the number of `ls` must equal the number of `c`'s params
  (always checked, also in infer-only mode). In checking mode, the params of
  each level must be declared.
- `App f a` (checking): `f : Π (x : A), B`, and `a : A'` with `A' ≡ A`.
  The result is `B[a/x]`. Infer-only mode walks the spine and instantiates
  lazily.
- `Lam`: every binder domain must be a type. The result is a Pi over the
  inferred body type.
- `Pi`: domains and codomain must be sorts. The result is
  `Sort (imax u₁ (imax u₂ … v))`.
- `Let x : T := v; b`: `T` must be a type and `v : T'` with `T' ≡ T`. The
  body is checked with `x` as a let-bound local (zeta-delta is available in
  whnf), and `v` is substituted into the resulting type.
- `Lit (Nat n) : Nat`, but only once the environment has a `Nat` with
  exactly the standard shape (see §9). `Lit (Str s) : String`, but only
  once the string types have exactly the shapes of §9b; before that string
  literals are rejected.
- `Proj S i e`: `e : S params` where `S` is a structure (one constructor,
  no indices, not mutual; it **may** be recursive, unlike for structure eta). Field types are computed from the constructor
  type, with earlier fields instantiated by projections of `e`. **[soundness]**
  In a Prop structure, projecting a non-Prop field is rejected, and so is
  passing through a non-Prop field that later fields depend on. Without
  this, data could be extracted from a proof, as in Lean.

## 7. Reduction

- `whnf_core`: beta (multi-argument), zeta (`let`), zeta-delta (let-bound
  locals), iota (recursors), and projection of constructor applications
  (the structure argument is reduced with full `whnf`). It never unfolds
  definitions.
- `whnf`: loops `whnf_core` and delta-unfolding the head constant.
  Unfolding requires the level-argument count to match.
- **Iota** **[soundness]:** for `rec params motives minors indices major extra`,
  - `major` is put in whnf;
  - a Nat literal major becomes `Nat.zero` or `Nat.succ (n-1)`;
  - the major must be a constructor application with exactly
    `nparams + nfields` arguments, where `nparams` is the *constructor's*
    (for the auxiliary recursor `I.rec_1` of a nested block, applied to
    `List.cons (I ..) a l`, that is `List`'s, not `I`'s), and the rule must
    belong to this recursor;
  - the rule's RHS (a closed term) is instantiated with the recursor's level
    arguments and applied to `params motives minors fields extra`.
- **K-like reduction** **[soundness]:** for recursors flagged `k` (Prop,
  one type, one constructor, zero fields, e.g. `Eq`), a major premise that
  isn't a constructor is replaced by `I.ctor params`. This happens only if
  the major's type, put in whnf, is headed by the same inductive and is
  defeq to the type of that constructor application. This is what makes
  `Eq.rec` compute on any proof of `a = a`.
- **Termination.** Reduction is only run on terms that already typecheck in
  CIC, where it terminates. Deep terms are bounded by the resource limits of
  §7a.

## 7a. Resource limits

The kernel never overflows the native stack; pathological depth is reported
as `KernelError::DeepRecursion` (code `DeepRecursion`). Nor does it exhaust
the heap: past its memory budget, or before computing a too-long Nat
literal, it reports `KernelError::MemoryLimit` (code `MemoryLimit`). Both
are resource limits, not verdicts: export replay maps them to `RESOURCE`
(EXPORT.md §9.1).

- **Structural operations are iterative or depth-bounded.** Every `Expr`
  caches its nesting depth. `replace` (and so `instantiate*`,
  `abstract_fvars`, `lift`/`lower`, `instantiate_lparams`),
  `has_loose_bvar`, `for_each` and `==` recurse natively only on subterms
  shallower than 512 and use explicit work stacks above that, so the fast
  path is unchanged. `Drop` of `Expr`, `Level` and `Name` frees deep,
  uniquely owned chains iteratively (recursive `Drop` of `Arc` chains would
  overflow). `Name` and `Level` equality are loops. Printing is
  depth-limited (`…`).
- **Checker recursion budget.** Every recursion cycle of the checker goes
  through one of `infer_core`, `whnf_core`, `whnf` or `is_def_eq_core`; each
  entry counts against a per-checker budget (`tc::DEFAULT_MAX_REC_DEPTH` =
  4000, configurable with `Environment::set_max_rec_depth`). The budget is a
  count, not a stack measurement, so verdicts are deterministic across
  builds. Measured stack use is ≤ 0.75 KiB per unit in the test
  (`opt-level = 1`) and release profiles (~3 MiB at the default, safe on an
  8 MiB thread); unoptimized builds need up to ~8 KiB per unit, so they must
  run on a big stack (the CLIs use 256 MiB) or lower the budget.
- **Iterative where Lean is.** Application spines are checked argument by
  argument without recursing on the function, `let` and binder telescopes
  are opened in a loop (`infer_let`, `is_def_eq_binding` as in Lean 4),
  `whnf_core` loops over its reduction steps, and common `Nat.succ`s are
  stripped in a loop by the offset rule. So 10⁵-argument spines, 10⁵-deep
  `fun`/`Pi`/`let` telescopes are checked, while 10⁵ nested applications in
  argument position are `DeepRecursion`.
- **Memory budget.** Each checker has a memory budget
  (`tc::DEFAULT_MAX_MEMORY` = 2^22 units, configurable with
  `Environment::set_max_memory`): one unit per entry added to its caches
  (`whnf`, `whnf_core`, both inference caches, the union-find and the
  failure cache) and one unit per 32 64-bit limbs of every Nat literal it
  computes (§9a, also `n - 1` in iota and the offset rule). `whnf_core`
  pays for each intermediate term when it records it, before the entry is
  written, since its loop can run for a long time between cache writes.
  The count only grows, so once it is exceeded every later charge fails
  too. Literals are counted by size because of the class this bounds,
  unary arithmetic on growing numerals: a `Nat.beq` mutant from difftest's
  case-mutation suite (`kernel/tests/memory.rs`) recurses on
  `Nat.mul m₀ m` instead of `m₀`, so each `whnf_core` step creates a
  numeral 100 bits longer than the last and keeps it alive in the caches;
  the kernel used 7 GB (38 GB of address space) on it and was killed after
  155 s. It now stops after 0.5 s with about 1 GiB allocated (2^22 units of
  at most a few hundred bytes each). The largest use by a declaration in
  this repository's test suite (elaborated libraries, exports, case files,
  kernel tests) is 0.97M units (`ptos-spec`), a margin of 4.3×; the Nat
  tests that run thousands of unary evaluations through one checker
  (3.8M units) raise the budget, as does the selfcheck corpus for the
  `decide` proofs that evaluate its reference checker on the Prelude
  (2^23 units for that file only; `selfcheck/tests/selfcheck.rs`,
  `BUDGETS`), whose final round trip then gives `export::replay` the same
  budget (`export::Options::max_memory`) and `checker2` its own default
  scaled by the same factor (`checker2::check_export_report_with`, or
  `checker2 --memory UNITS`; its default, `tc::MEMORY` = 2^20, is
  unchanged). Raising a resource limit for one run can only turn a
  `MemoryLimit`/`RESOURCE` outcome into a verdict, never change an
  acceptance or a rejection, so it is a test-time setting and no default
  is raised. It bounds memory, not time: the kernel
  has no work budget. **[soundness]** Exceeding it is an error, never a
  `false`, and the caches and the union-find still receive only completed
  results (a failed charge leaves an entry unwritten or drops a pending
  `whnf_core` result).
- **`checker2` caches under binders.** `checker2` has no free variables:
  under a binder it pushes the binder's type (and a `let`'s value) on an
  explicit context and refers to it by de Bruijn index, so the same term
  means different things in different contexts. Its caches (`tc.rs`) are
  therefore keyed by the term and a *scope*: 0 for a closed term, whose
  type and whnf do not depend on the context, else the id of the current
  context. Every push draws a fresh id, never reused, and context entries
  are never changed once pushed (the context is private to `TC` and only
  changes at its top), so an id names the whole context below and
  including its entry: a result for an open term is found again exactly
  while the context it was computed in is current. Three caches use this:
  types (by node address), weak head normal forms (structural), and the
  pairs found definitionally equal (structural; only `true` results).
  **[soundness]** Each entry is a completed computation (a type, a reduct,
  a derivation of `t ≡ s`) in the context its scope names, so it is valid
  whenever that context is current; any of the results the checker can
  reach is valid (the shortcut of §8 may make which one depend on the work
  left). A `false` is never cached, so no comparison concludes anything
  from a computation made in another context or one that gave up.
  Not recording a result is always sound: it is only computed again.
  Two structural operations keep terms that are small as graphs from being
  treated as trees: substitution (`map_vars`) and alpha-equality (`eq`)
  remember, for the rest of one call, the results for nodes with more than
  one reference (as Lean's `replace` does), once the call has visited 64
  nodes. **Memory:** every new entry is charged to `tc::MEMORY` as before.
  Open terms can produce up to one entry per step of work (unary arithmetic
  on symbolic values, the abandoned shortcuts of §8), far more than the
  budget, so entries for open terms and of the definitional-equality cache
  may use at most a quarter of it (`OPEN_SHARE`); past that, such results
  are no longer recorded, and the rest of the budget is left to closed
  terms. Without these caches `checker2` was exponential in the nesting of
  terms with loose variables that the export shares: `n` nested structure
  updates (`tactic/tests/elab_gaps.rs`) took 2 s at `n = 8` and 16 s at
  `n = 9`; they now take milliseconds at `n = 200`
  (`checker2/tests/cases.rs`, `nested_updates_are_linear`, with its false
  twin). The caches, the sharing-preserving substitution and equality are
  each needed for that: without any one of them it is still exponential.
- **Universe levels.** Levels cache depth, `has_param`, `has_mvar` and
  "never zero", so building terms never traverses levels. The decision
  procedure recurses on level structure, so the kernel refuses (with
  `DeepRecursion`) to compare a level nested deeper than
  `level::MAX_DEPTH` = 512, and `check_level` refuses such levels in the
  input. **[soundness]** Refusing is always an error, never a `false`: a
  wrong "not in Prop" could license data projections out of a proof.
- **Errors are not swallowed.** Where an ordinary error means "don't reduce"
  (structure eta and K-like reduction in iota), a resource error still
  propagates, and the recursor self-check reports it as itself rather than
  as an internal error. Caches only ever store completed results. The one
  place a resource error is caught is the same-head shortcut of lazy delta,
  which can only conclude `true` and falls back to unfolding (§8).
- **The elaborator** is outside the TCB but must not crash either. Its
  `whnf`, `whnf_core`, `infer_type` and unification count against a
  per-thread budget (`elab/src/depth.rs`, default 20000; the test suite
  peaks near 3000 at ~0.5 KiB of stack per unit). Past it, reduction returns
  the term unreduced, inference and unification fail with a resource error,
  and everything aborts back to the outermost call; a command that fails
  after that gets a `resource limit` error. `decide` reports it as such.
  The budget is five times the kernel's, so an evaluation can succeed in
  the elaborator and still be too deep for the kernel. The tactics that
  prove by evaluation (`decide`, `rfl`, and so `trivial` and `rw`'s
  closing `rfl`) therefore check their proof with the kernel, with the
  kernel's limits, before using it (`tactic/src/decide.rs`,
  `kernel_precheck`), and report a kernel resource error at the tactic,
  naming the limit, instead of letting the declaration be rejected with
  `DeepRecursion` afterwards. Only resource errors are reported there; the
  declaration's own kernel check is unchanged, so this changes error
  messages, not what is accepted. The term `rfl` is not pre-checked (it
  is plain unification), and is still rejected by the kernel.
  The elaborator (not the kernels, §9a) also evaluates accelerated `Nat`
  operations whose arguments mention locals but reduce to numerals. Putting
  such arguments in whnf can be deep where unfolding the operation was not
  (`va - 274877906944`, `y * 1000000`), so it runs under a budget of its
  own (`depth::enter_open_nat`): at most 1024 units deeper than where the
  outermost such evaluation started; past that only that evaluation is
  abandoned (the operation is then unfolded as usual) and the application
  is not tried again.
- Tests: `kernel/tests/deep.rs` builds 10⁵–10⁶-deep applications, `succ`
  towers, lets, lambdas, Pi telescopes, levels and names, on an 8 MiB
  thread, and checks that each gives a verdict or `DeepRecursion`.

## 8. Definitional equality

Order, following Lean's `is_def_eq_core`:

1. **Quick:** alpha-equality or the union-find cache of proven equalities;
   sorts by level equivalence; Pi/Pi and Lam/Lam by comparing domains and
   then the bodies under one fresh local; literals by value.
2. **Proof irrelevance** **[soundness]:** if `t : p` with `p : Prop`, then
   `t ≡ s` iff `s`'s type is defeq to `p`. If `t` is a proof and `s` is not,
   they are different.
3. `whnf_core` on both sides, then quick again.
4. **Lazy delta:**
   - At each step, first try Nat offsets (`succ a ≡ succ b` iff `a ≡ b`,
     with literals read as numerals; `0 ≡ Nat.zero`).
   - Then unfold the side with the greater definitional height (Abbrev
     first, Opaque-hinted last), or both sides when the heights are equal.
     With equal heights and the same head constant, first try argument-wise
     congruence, and record failures in a failure cache.
   - **The same-head shortcut falls back to unfolding when it runs out of
     depth** **[completeness]**. Comparing the arguments can be far deeper
     than comparing the unfolded terms: in
     `({ p with a := p.a + 4096 }).b ≡ p.b` both sides are `P.b _`, and the
     shortcut compares `P.mk (p.a + 4096) p.b` with `p`, i.e. (by structure
     eta) `p.a + 4096` with `p.a`, a false equation that is only refuted
     after unfolding `UInt64`, `BitVec` and unary `Nat` arithmetic thousands
     of levels deep, while unfolding `P.b` gives `p.b ≡ p.b` at once. A
     `DeepRecursion` from the argument comparison is therefore treated like
     `false`: the pair goes into the failure cache and both sides are
     unfolded. Any other error still propagates, and so does a resource
     error from the unfolding itself. A `MemoryLimit` from the comparison
     is caught the same way but cannot be recovered from: the budget only
     grows, so recording the failure-cache entry fails at once and the
     error propagates. Lean 4 has no depth budget, so it
     never meets this case; it also takes the shortcut only for regular
     definitions (projection functions are abbreviations), which we don't
     copy, because our `whnf_core` reduces a projection's structure with
     full `whnf`, so unfolding a projection function first can cost more.

     *Why this is sound.* The shortcut contributes a verdict only when the
     argument comparison returns `true`. On `false` the algorithm already
     unfolds both sides, which is valid whatever the arguments are
     (`f as ≡ unfold(f) as` by delta), so treating an aborted comparison as
     `false` adds no new way to conclude `true`: every `true` still comes
     from a completed derivation. The aborted computation leaves no trace
     that could later be mistaken for a result: the depth counter is
     restored by every `enter`/`leave` pair on the error path, the
     `whnf`/`infer` caches and the union-find store only completed results,
     only proven equalities enter the union-find, and a failure-cache entry
     only ever skips the shortcut. Locals it created are fresh and
     unreferenced. Tests: `kernel/tests/lazy_delta.rs` makes the arguments
     deeper than the budget while unfolding is shallow, and checks the true
     equation is accepted, that false ones are still rejected (as a type
     mismatch when unfolding decides, as `DeepRecursion` when unfolding is
     as deep), with regular and abbreviation heads and projection
     functions, and that the checker is reusable afterwards;
     `tests/lean/stdlib/structure_update.lean` and
     `tests/lean/stdlib/reject/structure_update.lean` cover the surface
     shapes.

     `checker2` (`TC::shortcut`) falls back the same way, on either of its
     resource limits, recursion depth and its work budget; argument
     comparisons that are too costly for the budget decide false equations
     between symbolic values (unary arithmetic modulo `2^64` in
     `(is5 f y).core.rX 8 ≡ ((is4 f y).core.wX 8 v).rX 8`), which no cache
     shortens (§7a). Falling back from the work budget needs an
     allowance, or nothing would be left to unfold with: an outermost
     shortcut may spend 1/64 of the work left when it starts, and shortcuts
     nested in it share that allowance. The work is charged even when the
     shortcut gives up, so the budget still bounds a declaration's total
     work (refunding it would make every abandoned attempt free, so the
     number of attempts would no longer be bounded by the budget). The
     price is a possible `RESOURCE` where a shortcut needs more than its
     allowance to succeed and unfolding costs more still; in this
     repository's tests the costliest completed shortcut takes ~1.9M
     steps (`t5` of `tactic/tests/open_numerals.rs`; ~0.11M in the
     `ptos-spec` exports), against an allowance of ~3M. Tests:
     `checker2/tests/cases/shortcut_{depth,work}{,_wrong}.export` and
     `shortcut_falls_back_after_its_work_allowance` in
     `checker2/tests/cases.rs`.
5. If stuck: the same constant with equivalent levels; the same free
   variable; the same projection with defeq structures.
6. **Application congruence** (same arity, defeq heads and arguments).
7. **Function eta:** `(fun x => f x) ≡ f`, implemented by eta-expanding
   the non-lambda side using its whnf'd Pi type.
8. *(No separate literal-expansion step.)* Literal-vs-constructor
   comparisons go through the offset rule in lazy delta, and through iota and
   projection, which convert literals to constructor form. An earlier
   fallback that expanded literals at this point looped against `Nat.succ`
   evaluation (`1 =?= Nat.zero`), so it was removed. The loop is covered by
   `tests/nat.rs::literals_and_constructors`.

Successful results are cached in a union-find `EquivManager`. Only positive
results go there; negative results are cached only for same-head argument
congruence. Results computed under the same checker stay valid because the
local context only grows (§4).

9. **Structure eta:** `t ≡ S.mk ps a₁ … aₙ` iff the types agree and
   `t.i ≡ aᵢ` for every field, for structure-like `S` (one constructor, no
   indices, not recursive, not mutual).
10. **Unit-like:** two values of a structure-like type whose constructor
    has no fields are equal when their types are.

Iota also uses structure eta: a major premise of a non-Prop structure-like
type that isn't a constructor application is expanded to
`S.mk ps (major.1) … (major.n)`. Prop structures are excluded because their
data fields must not be projected. **[soundness]**

A string literal major premise (and a projection out of one) is first
expanded to its constructor form (§9b), as a Nat literal is to
`Nat.zero`/`Nat.succ`. Definitional equality compares a string literal with
a `String.mk …` term through the same expansion (Lean's
`try_string_lit_expansion`); two literals are equal iff the strings are.

## 9. Built-in extensions are shape-checked **[soundness]**

Lean's kernel trusts that `Nat`, `Nat.zero` and `Nat.succ` mean what their
names say. Ours enables Nat literals (`Extensions::nat`) only after verifying
the exact declaration: no universe params, no params, no indices, `Nat :
Type`, and constructors `Nat.zero : Nat` and `Nat.succ : Nat → Nat` in that
order. If anything else is declared under those names, literals are simply
unavailable.

The same holds for `Bool` (§9a) and the string types (§9b). Acceleration of
a function turns on only if its declared body is alpha-equal to a reference
body hardcoded in the kernel, so the fast path can never disagree with
ordinary reduction. This is stricter than Lean, which trusts the names.

## 9a. Nat acceleration

**Precise gating, for independent reimplementations.** `checker2`
reimplemented acceleration from this section alone, and these points came
out of that:
- Only a `DEF` (a `Definition`) with no universe parameters is eligible.
  Theorems and opaque constants with a reference body never compute.
- The kernel also requires the declared type to be alpha-equal to the
  reference type: `Nat → Nat` for `pred` and `log2`, `Nat → Nat → Bool` for
  `beq` and `ble`, `Nat → Nat → Nat` otherwise. `checker2` checks only the
  body. That difference can change resource use, never a verdict, because
  evaluation always agrees with unfolding.
- Binder types in the reference bodies are the beta-reduced motive types
  (`Nat`, `Bool`, `Nat → Bool`, `Nat → Nat → Nat`).
- Levels are compared structurally (`Nat.rec.{1}`, not `.{max 1 0}`).
- `pow` and `shiftLeft` are evaluated when the exponent or shift is at most
  2^24, inclusive.
- Evaluation fires only on applications with exactly the operation's arity
  whose arguments reduce to numerals. It is tried in `whnf` before delta,
  and at each lazy-delta step.
- **Result size (both checkers).**
  The exponent limit does not bound a result: `pow` of a 2^26-bit numeral
  to the 2^24 would have 2^50 bits. Before evaluating, each checker bounds the
  result's length from its arguments' lengths (`max + 1` for `add` and
  `Nat.succ`, the sum for `mul`, `bits(n)·m` for `pow`, `bits(n) + m` for
  `shiftLeft`, at most the longer argument for the rest) and reports
  `RESOURCE` (in the kernel `MemoryLimit`: `nat::MAX_BITS`,
  `NatOp::result_bits`) if the bound exceeds 2^26 bits (8 MiB; `2^(2^24)`
  has 2^24 + 1). In `checker2` each computed literal (also the `n - 1` of
  iota and of the offset rule on a literal) costs one unit of work per
  64-bit limb, and the arguments are charged as read (the kernel has no
  work budget). `RESOURCE` is not a verdict, so this can only make a
  checker give up where another decides; no file in this repository comes
  near the bound.
- **Memory.** The kernel's memory budget is described in §7a. In
  `checker2`, besides the work budget, each checker has a
  memory budget (`tc::MEMORY`, 2^20 units): one unit per entry added to its
  caches and one per 32 limbs of every computed literal; past it,
  `RESOURCE`. Without it a declaration that unfolds a huge numeral (a
  non-reference `Nat.div` on 10^30, `checker2/tests/cases/nat_unfold_memory`)
  fills the caches for its whole work budget, about 6 GB; with it, it stops
  after ~0.3 GB. The largest use by an export in this repository's tests is
  about 0.41M units (a test of §8's work fallback; in the elaborated
  exports 0.26M, where entries for open terms fill their quarter, §7a).
  Like any budget it can also stop a slow decision: one
  mutant of difftest's case-mutation suite, which `checker2` used to reject
  after 10 s and 0.8 GB, is now `RESOURCE` (the kernel rejects it at once).

See `kernel/src/nat.rs`. Sixteen operations are evaluated with big integers
on numerals (literals or `Nat.zero`), on terms without free variables. Each
is enabled only when its definition is alpha-equal to the kernel's reference
body, the operations that body uses are already enabled, and, if the body
mentions `Bool`, `Bool` has the standard shape (below). `Nat.succ` of a
numeral evaluates to a literal. `Nat.pow` and `Nat.shiftLeft` with an
exponent/shift above 2^24 fall back to ordinary reduction. **[soundness]**

**Bool shape** (`Extensions::bool`, checked like Nat's): `Bool : Type`, no
level params, no params, no indices, alone in its block, constructors exactly
`[Bool.false, Bool.true]`, both of type `Bool`. The order matters: `Bool.rec`
takes the `false` case first, and the reference bodies use it as `if`. With
the constructors swapped the bodies compute something else (tested:
`7 % 3` reduces to 7), so nothing that uses `Bool` is accelerated. `Nat.rec`
and `Bool.rec` themselves are generated by the kernel when the (shape-checked)
inductive is added, and their names can't be taken before (§10).

**Reference definitions**, verbatim (`kernel/src/nat.rs`, all with no
universe params; `Nat.rec`/`Bool.rec` at level 1; motives are constant
functions `fun _ => T`; binder names are irrelevant). Notation: `2` is
`Nat.succ (Nat.succ Nat.zero)`, never a literal; `if c then a else b` is
`Bool.rec (fun _ => Nat) b a c`:
```text
Nat.add  : Nat → Nat → Nat := fun n m => Nat.rec (fun _ => Nat) n (fun _ ih => Nat.succ ih) m
Nat.pred : Nat → Nat       := fun n => Nat.rec (fun _ => Nat) Nat.zero (fun k _ => k) n
Nat.sub  : Nat → Nat → Nat := fun n m => Nat.rec (fun _ => Nat) n (fun _ ih => Nat.pred ih) m
Nat.mul  : Nat → Nat → Nat := fun n m => Nat.rec (fun _ => Nat) Nat.zero (fun _ ih => Nat.add ih n) m
Nat.pow  : Nat → Nat → Nat := fun n m => Nat.rec (fun _ => Nat) (Nat.succ Nat.zero) (fun _ ih => Nat.mul ih n) m
Nat.beq  : Nat → Nat → Bool := fun n m =>
  Nat.rec (fun _ => Nat → Bool)
    (fun m => Nat.rec (fun _ => Bool) Bool.true (fun _ _ => Bool.false) m)
    (fun _ ih m => Nat.rec (fun _ => Bool) Bool.false (fun m' _ => ih m') m) n m
Nat.ble  : Nat → Nat → Bool := fun n m =>
  Nat.rec (fun _ => Nat → Bool)
    (fun _ => Bool.true)
    (fun _ ih m => Nat.rec (fun _ => Bool) Bool.false (fun m' _ => ih m') m) n m
Nat.mod  : Nat → Nat → Nat := fun n m =>
  Nat.rec (fun _ => Nat) n (fun _ r => if Nat.ble m r then Nat.sub r m else r) n
Nat.div  : Nat → Nat → Nat := fun n m =>
  if Nat.beq m Nat.zero then Nat.zero else
  Nat.rec (fun _ => Nat) Nat.zero
    (fun _ q => if Nat.ble (Nat.mul (Nat.succ q) m) n then Nat.succ q else q) n
Nat.gcd  : Nat → Nat → Nat := fun n m =>
  Nat.rec (fun _ => Nat → Nat → Nat) (fun _ y => y)
    (fun _ g x y => if Nat.beq x Nat.zero then y else g (Nat.mod y x) x) n n m
Nat.log2 : Nat → Nat := fun n =>
  Nat.rec (fun _ => Nat → Nat) (fun _ => Nat.zero)
    (fun _ l x => if Nat.ble 2 x then Nat.succ (l (Nat.div x 2)) else Nat.zero) n n
Nat.land : Nat → Nat → Nat := fun n m =>
  Nat.rec (fun _ => Nat → Nat → Nat) (fun _ _ => Nat.zero)
    (fun _ r x y => Nat.add (Nat.mul 2 (r (Nat.div x 2) (Nat.div y 2)))
                            (Nat.mul (Nat.mod x 2) (Nat.mod y 2)))
    (Nat.add n m) n m
Nat.lor  : the same, with bit `Nat.sub (Nat.add a b) (Nat.mul a b)` for `a = Nat.mod x 2`, `b = Nat.mod y 2`
Nat.xor  : the same, with bit `Nat.mod (Nat.add a b) 2`
Nat.shiftLeft  : Nat → Nat → Nat := fun n m => Nat.mul n (Nat.pow 2 m)
Nat.shiftRight : Nat → Nat → Nat := fun n m => Nat.div n (Nat.pow 2 m)
```
Dependencies (`NatOp::deps`): `sub`: pred; `mul`: add; `pow`: mul; `mod`:
ble, sub; `div`: beq, ble, mul; `gcd`: beq, mod; `log2`: ble, div; `land`,
`xor`: add, mul, div, mod; `lor`: also sub; `shiftLeft`: mul, pow;
`shiftRight`: div, pow. Bool shape: beq, ble, mod, div, gcd, log2 (the rest
reach `Bool` through their dependencies).

Lean defines `div`, `mod`, `gcd`, `log2` and the bitwise operations by
well-founded recursion, which a kernel can't use as a reducible reference.
Ours are structural, with *fuel*: a `Nat.rec` over an argument that bounds
the number of steps. **Why each big-integer evaluation equals the reference
value, for all inputs** (each by induction on the `Nat.rec`):
- `beq`/`ble`: `beq 0 m = (m = 0)`, `beq (k+1) 0 = false`,
  `beq (k+1) (m+1) = beq k m`; likewise `ble 0 m = true`, `ble (k+1) 0 =
  false`, `ble (k+1) (m+1) = ble k m`. So `beq n m = (n = m)`,
  `ble n m = (n ≤ m)`.
- `mod n m` iterates `r ↦ if m ≤ r then r - m else r` `n` times from `n`.
  With `q = n / m` and `m ≥ 1`, after `k` steps `r = n - m·min(k, q)` (a
  step subtracts iff `min(k, q) < q`), and `q ≤ n`, so the result is
  `n - m·q = n % m`. For `m = 0` every step subtracts 0: the result is `n`
  (`n % 0 = n`, as in Lean). `0 % m = 0` (no steps).
- `div n m`: `m = 0` gives `0` (Lean's `n / 0 = 0`). Otherwise
  `q ↦ if (q+1)·m ≤ n then q+1 else q` from 0; after `k` steps
  `q = min(k, n / m)` (since `(q+1)·m ≤ n ⟺ q < n / m`), and `n / m ≤ n`.
- `gcd n m` runs Euclid, `G x y = if x = 0 then y else G (y % x) x`, with
  fuel `n`. The first argument strictly decreases while nonzero, so at most
  `n` steps reach `x = 0`, and an exhausted fuel returns `y`, which is only
  reached with `x = 0`. So the result is Euclid's, i.e. Lean's
  `gcd` (with `gcd 0 0 = 0`, `gcd n 0 = n`). The evaluator runs the same
  recursion on big integers.
- `log2 n`: `L x = if 2 ≤ x then L (x / 2) + 1 else 0` is `⌊log₂ x⌋` for
  `x ≥ 1` and `0` for `x = 0` (Lean's `log2`). It needs `⌊log₂ n⌋ + 1 ≤ n`
  fuel for `n ≥ 1` (true), and `L 0 0 = 0`. Evaluated as `bits(n) - 1`.
- `land`/`lor`/`xor`: `B k x y = 2·B (k-1) (x/2) (y/2) + bit (x%2) (y%2)`,
  `B 0 _ _ = 0`. By induction on `k`, `B k x y = x op y` whenever
  `x, y < 2^k`, because `x = 2·(x/2) + x%2` and the bit formulas are `and`,
  `or`, `xor` on `{0,1}` (`a·b`, `a+b-a·b`, `(a+b)%2`). The fuel `n + m`
  satisfies `n, m < 2^(n+m)`.
- `shiftLeft n m = n·2^m`, `shiftRight n m = ⌊n / 2^m⌋` (`2^m ≥ 1`),
  evaluated as `n << m` and `n >> m` (0 once `m ≥ bits(n)`).

`beq`/`ble` evaluate to `Bool.true`/`Bool.false`. The elaborator's `whnf`
uses the same evaluator (`NatOp::eval_expr`).

**Tests** (`kernel/tests/nat.rs`): for every operation and every pair of
arguments up to 40 (exponents up to 4 for `pow`, shifts up to 6/9), the
accelerated result equals, structurally, the `whnf` of the same body under
another name with (a) the accelerated dependencies and (b) every operation
replaced by an unaccelerated copy, i.e. pure unary reduction (for `div` and
`shiftRight` (b) is limited to arguments below 25). Random larger inputs
(up to a few thousand) are checked against (a). Further tests: boundary
values (division by zero, `gcd 0 0`, `log2 0`, huge numbers), the Bool shape
gate, and dependency order.

## 9b. String literals **[soundness]**

See `kernel/src/string.rs`. A string literal `"s"` stands for
```text
String.mk [Char.mk c₁ h, …, Char.mk cₙ h]      -- List.{0} Char, via List.cons/List.nil
  where cᵢ = the Unicode scalar values of s, as Nat literals
        h  = @Eq.refl.{1} Bool Bool.true
```
It is typed (`: String`) and expanded only once all of the following exist
with exactly these shapes (`Extensions::string`, re-checked after every
declaration until it holds; then it stays on because names can't be
redeclared):
```text
Nat, Bool                              standard shapes (§9, §9a)
Eq.{u}, Eq.refl.{u}                    Lean's shape (the check used for quotients, §10a)
Nat.ble                                accelerated (its body is the reference body, §9a)
List.{u} : Type u → Type u             one param, no indices, not mutual/nested,
  List.nil  : {α : Type u} → List α     constructors in this order
  List.cons : {α : Type u} → (head : α) → (tail : List α) → List α
Nat.isValidChar : Nat → Prop := fun n =>          (definition, alpha-equal)
  @Eq.{1} Bool
    (Bool.rec.{1} (fun _ => Bool)
       (Bool.rec.{1} (fun _ => Bool) Bool.false (Nat.ble (Nat.succ n) 1114112) (Nat.ble 57344 n))
       Bool.true
       (Nat.ble (Nat.succ n) 55296))
    Bool.true
Char : Type,   Char.mk : (val : Nat) → Nat.isValidChar val → Char       (only constructor)
String : Type, String.mk : List.{0} Char → String                       (only constructor)
```
(the numerals in `Nat.isValidChar` are Nat literals). With the standard
`Bool.rec` (false case first), the body says
`n < 0xD800 ∨ (0xE000 ≤ n ∧ n < 0x110000)` (as `Bool.true = …`), Lean's
`Nat.isValidChar`.

**Why this design, not Lean's.** Lean 4's `Char` is
`structure Char where val : UInt32; valid : val.isValidChar`, where
`UInt32` is a structure over `Fin`, `Nat.isValidChar` is a disjunction of
`<`/`∧`, and literals are expanded with `Char.ofNat`, whose proof is a
decision procedure computed at elaboration time. Matching that exactly
means checking the shapes of `UInt32`, `Fin`, `LT.lt`, `Or`, `And`,
`Char.ofNat` and its `decide`-based proof terms (and they have changed
across Lean versions, e.g. String is now byte-based). Our `Char` keeps the
essential invariant (a valid code point, with a proof) but over `Nat`, and
states validity as a Boolean equation, so the proof for every literal code
point is the same closed term `Eq.refl true`, and the kernel never has to
construct a decision-procedure proof. Front ends can define Lean's
`Char.ofNat`, `UInt32` etc. on top of this.

**Soundness argument.** The gate makes expansion a pure abbreviation of a
term that the kernel would accept anyway: for every `char` of a Rust `str`
(a Unicode scalar value, i.e. `c < 0xD800 ∨ 0xE000 ≤ c < 0x110000`),
`Nat.isValidChar c` reduces, by `delta` and the reference `Nat.ble` (exact
by §9a) and `Bool.rec` on the standard `Bool`, to `@Eq Bool true true`,
which is the type of `h`. So the typing rule `"s" : String` agrees with
type-checking the expansion, and every rule (iota, projections, defeq)
treats a literal like its expansion. Nothing about `Char` is trusted beyond
what the declarations say: an invalid code point can't be packed with `h`
(tested for surrogates and `≥ 0x110000`). Each gate condition is tested: a
wrong `Nat.ble`, a different predicate, a `Char` without the proof field, a
`String` over something else all leave literals rejected.

**Export.** The export format (EXPORT.md §7) gives `ET` Lean 4 semantics,
which these shapes are not, so replay keeps reporting `UNSUPPORTED` for
string literals. The native front ends (S-expressions) can use them.

**Surface syntax.** `stdlib/Prelude.lean` declares `Nat.isValidChar`, `Char`
and `String` with exactly the shapes above (a test checks that the gate
opens). The elaborator does not emit `Lit (Str s)`: it writes a source
literal `"s"` as the expansion itself (and `'c'` as `Char.mk c (Eq.refl
true)`), which the kernel checks like any other term. So exports of `.lean`
files contain no `ET` and both checkers replay them.

## 10. Inductive types

See `kernel/src/inductive.rs`. The checks follow Lean 4's `inductive.cpp`:

- **Types.** Each type checks, has at least `nparams` leading Pis, and ends
  in a sort. All types in a mutual block share the parameter types and the
  result level.
- **Constructors** **[soundness]:**
  - The constructor's first `nparams` binder domains are defeq to the
    parameters.
  - Each field's sort is ≤ the inductive's level, unless the inductive is
    in Prop. The check uses the complete `is_geq`.
  - **Strict positivity:** after whnf, a field type either doesn't mention
    any type of the block, or it is `Π ys, I_k params ts` where `ys` and
    `ts` don't mention the block and the params are exactly the declared
    params.
  - The constructor returns its own type applied to the params and indices
    that don't mention the block.
  - **Uniform occurrences** (Lean's `check_uniform_ind_occs`): before
    anything else, every *syntactic* occurrence of a type of the block in a
    constructor type must be applied to exactly the block's universe levels
    and the constructor's own parameter binders (indices may follow). Later
    checks look at field types only modulo whnf, which can erase an
    occurrence (`(fun _ => Unit) (I Nat)`), and nested elimination can drop
    the parameters of a nested occurrence; this check makes sure no
    non-uniform occurrence escapes. Rejections are `BadConstructor`.
  - Nested occurrences (`List I`): see below.
- **Elimination level** **[soundness]:** large elimination is allowed
  unless the inductive may be a Prop (its level isn't provably ≥ 1) and
  either the block is mutual, or it has two or more constructors, or it has
  exactly one constructor with a field that is neither a proof nor one of
  the result indices. Without large elimination, the recursor has no extra
  universe param and its motive targets `Prop`. This rule is what prevents
  extracting the `Or` branch or the `Exists` witness as data.
- **Recursors.** `I.rec` has universe params `[u] ++ I's params` (where `u`
  is fresh). Its arguments are params, motives (one per type of the block),
  minors (one per constructor of the block), indices, and the major
  premise. Minor premises take fields, then induction hypotheses for
  recursive fields, including function-typed (reflexive) ones.
- **Defense in depth** **[soundness]:** after generating the recursors,
  the kernel type-checks each recursor's type and each iota rule's RHS
  against its expected type. A bug in recursor generation therefore surfaces
  as a rejected declaration rather than as an inconsistent iota rule. Lean
  doesn't do this.

### Nested inductives

See `kernel/src/inductive/nested.rs`. We follow Lean 4's
`elim_nested_inductive` / `restore_nested`:

- **What is nested.** An application `J Ds is` (in a constructor type, after
  the constructor's parameters) where `J` is an inductive type *already in
  the environment*, `Ds` are its `J.nparams` parameter arguments and some of
  them mention a type of the block. The test is syntactic and top-down, as in
  Lean: `MyList T` with `MyList := List` is not nested (and is then rejected
  by positivity), and in `List (List T)` the outer occurrence is found first.
- **Elimination.** For each distinct `J Ds` (compared up to
  alpha-equivalence, with the block's parameters abstracted), and for every
  type `J'` of `J`'s own mutual block, an auxiliary type `_nested.J'_k` is
  added to the block: its type is `Π params, (type of J')[Ds]` and its
  constructors are `J'`'s constructors with `J'`'s parameters instantiated
  by `Ds` and the block's parameters bound in front. Every `J Ds is` is
  replaced by `aux params is`. Auxiliary constructor types are processed in
  turn (a work queue), so deeper occurrences get their own auxiliary types.
  The result is an ordinary mutual block, checked by the existing code. The
  auxiliary names avoid the environment and the block's names.
- **Rejections** **[soundness]** (all as in Lean):
  - `Ds` with loose bound variables (they mention a field or other local,
    e.g. `List (Vec T n)`): `NonPositive`.
  - An occurrence of the block in an *index* of `J` is not replaced, so it
    is rejected by positivity (`aux params T` has an index mentioning the
    block). An occurrence in a function domain (`(List T → Nat) → T`) is
    negative after replacement.
  - `J` using its parameter non-positively (`Pred α | mk : (α → Nat) →
    Pred α`) is caught because the auxiliary copy's constructors are
    re-checked for positivity *with respect to the block*: we never rely on
    `J` itself having been checked. Likewise for definitions hiding a
    negative occurrence inside `Ds` (`List (Neg T)`): positivity whnf's the
    auxiliary constructor's field.
  - The auxiliary types must be types in the environment *before* the block
    and live in the block's universe (the mutual-block checks), so `J`s
    whose index types depend on `Ds` are rejected, as in Lean.
- **Parameters that disappear** **[soundness]:** if `J`'s constructors don't
  use a parameter, the corresponding `D` does not appear anywhere in the
  auxiliary block. Three checks cover it: the uniform-occurrence check
  above; the original constructor types are type-checked (in the
  environment with the block's types as axioms) before the auxiliary block
  is checked; and at the end every `fun params => J Ds` is type-checked in
  the final environment (Lean's check of `m_aux2nested`).
- **Translation back.** In every generated recursor type and rule RHS,
  `aux As is` becomes `J Ds[As] is`, `aux.c As fields` becomes
  `J.c Ds[As] fields`, and the auxiliary recursors are renamed `I.rec_1`,
  `I.rec_2`, ... where `I` is the *first* type of the block and the numbers
  follow the order in which the auxiliary types were created (Lean's
  naming, also for mutual blocks). Only the original types, their
  constructors and all recursors are added: no auxiliary constant survives
  (checked: a leftover auxiliary name is an internal error).
  - `InductiveVal.all` and `RecursorVal.all` list the original types only;
    `InductiveVal.nnested` is the number of auxiliary types; `is_rec` and
    `is_reflexive` are computed on the auxiliary block (so a nested type is
    always recursive, hence never structure-like).
  - The rules of `I.rec_k` are keyed by `J`'s constructor names
    (`List.nil`, `List.cons`), and `RecursorVal.induct` of `I.rec_k` is `J`.
    **[soundness]** Our `induct` is what Lean calls `get_major_induct` (the
    head of the major premise's type): it is what structure eta in iota and
    K-like reduction are keyed on, so `T.rec_1` on a variable of a nested
    structure type such as `Prod T T` is eta-expanded exactly as in Lean
    (tested).
  - Motives are named `motive_1 … motive_n` (one per type of the auxiliary
    block), minors after the constructor's last name component, IHs
    `<field>_ih`, as in Lean. Binder names and infos are irrelevant to
    checking anyway.
  - The constructors keep the types the user wrote. We check that they are
    (alpha-equal to) the translation of the checked auxiliary-block types.
- **Defense in depth** **[soundness]:** the self-check above runs on the
  *translated* constants in the final environment (no auxiliary constants):
  every recursor type, every rule RHS against `I.rec_k params motives
  minors indices (J.c Ds fields)`, the iota reduction of that application,
  every constructor type, and every `fun params => J Ds`.
- **Divergences from Lean** (only the first and the last change what is
  accepted: we accept user constants under `_nested`, and reject absurdly
  large nestings):
  - Lean also rejects any inductive declaration that mentions a constant
    under the `_nested` prefix. We don't need to: the original constructor
    types are type-checked without the auxiliary types in scope (so a
    reference to an auxiliary name is an unknown constant), and auxiliary
    names are chosen fresh, so a user constant named `_nested.List_1` is
    simply an unrelated constant (tested).
  - Lean derives auxiliary constructor names by replacing `J`'s prefix; we
    keep an explicit map (names are internal and never escape).
  - Errors are our usual codes; an error in an auxiliary constructor names
    it (`_nested.List_1.cons`) and says which nested occurrence it copies.
  - At most 2048 auxiliary types per declaration (Lean has no bound). The
    elimination always terminates (each auxiliary type copies an older
    inductive), but the count can grow exponentially.

## 10a. Quotients **[soundness]**

`Declaration::QuotInit` adds `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` with
the types of Lean 4's `quot.cpp`. As in current Lean, `Quot.{u}` lives in
`Sort (max 1 u)`.

- **Preconditions:**
  - `Eq` must already exist with exactly Lean's shape: one universe param,
    type `{α : Sort u} → α → α → Prop`, a single constructor
    `Eq.refl : {α} (a : α) → Eq a a`. Otherwise `f a = f b` in `Quot.lift`'s
    side condition could mean something weaker.
  - The four names must be fresh.
  - Initialization happens only once.
- **Reduction:** `Quot.lift f h (Quot.mk r a) ⇒ f a` and
  `Quot.ind h (Quot.mk r a) ⇒ h a`, with extra arguments re-applied. The
  quotient argument is put in whnf first, and `Quot.mk` must have exactly
  three arguments.
- **`Quot.sound` is not built in.** It's one of the three allowed axioms,
  declared by the library.
- **Defense in depth:** each generated type is checked to be closed and
  well-formed.

## 11. Testing strategy

- `kernel/tests/basic.rs`: lambda calculus, Church encodings, universes,
  let, eta, proof irrelevance, and structural errors, each with matching
  rejection cases.
- `kernel/src/inductive.rs` unit tests: inductive acceptance and rejection.
- `kernel/tests/nested.rs`: nested inductives (exact recursor shapes,
  iota through `I.rec_k`, structure eta on a nested `Prod`, mutual and
  multi-level nesting, and every rejection listed in §10).
- `tests/corpus/{accept,reject}`: s-expression corpus run through the
  reader. Every rejection test asserts the exact error code.
  **Any reject-corpus acceptance is a P0 soundness bug.**
- Property tests (`kernel/tests/prop.rs`): random well-typed terms must
  check; mutations must be rejected or remain well-typed; the checker never
  panics and is deterministic.

## 12. Project decisions (not kernel-internal)

- `Nat.add` in `stdlib/prelude.sexp` recurses on the **first** argument,
  so `0 + n = n` holds by computation and `n + 0 = n` needs induction, as
  the Phase 0 spec requires. This is the mirror image of Lean's convention,
  so the prelude's `Nat.add` is *not* big-integer accelerated (§9a: its body
  differs from the reference). When the stdlib is ported to surface syntax
  (Phase 1 elab), `Nat.add` switches to the reference definition, and the
  Phase 0 first-argument `add` stays in `tests/corpus/accept/nat_add.sexp`.
- The temporary input format is s-expressions (`sexp/`). It isn't trusted:
  it only builds `Declaration` values.
