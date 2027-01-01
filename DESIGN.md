# Kernel design

The kernel's decisions and the reason for each. Items marked
**[soundness]** affect what the kernel accepts; changing them needs an
explicit review. **[perf]** and **[completeness]** items only affect speed
or which true judgments the kernel can confirm.

The kernel (`kernel/`) is the trusted computing base (TCB). Everything else
in this repository (reader, elaborator, tactics, LSP) produces
declarations that the kernel re-checks from scratch.

## 1. Scope and trust base

- **Logic.** A Calculus of Inductive Constructions close to Lean 4's: a
  non-cumulative hierarchy `Sort u` with impredicative, proof-irrelevant
  `Prop = Sort 0`; Pi, lambda, application, let; universe-polymorphic
  constants; mutual and nested inductive families with generated
  recursors; projections; Nat and string literals; quotients.
- **Axioms.** The kernel introduces none. User `axiom`s are accepted
  (`propext` and `Quot.sound` in the Prelude, `Classical.choice` in
  `Classical`), tooling reports every axiom a theorem uses (`basalt-replay`,
  `#print axioms`), and project policy allows only those three.
- **TCB dependencies.** `num-bigint` / `num-traits` (big naturals for
  literals) and `rustc-hash`, both widely used pure Rust. The kernel is
  `#![forbid(unsafe_code)]`.
- **A third checker with a proof.** `basalt-refcheck` (`refcheck/`) runs
  `selfcheck/`'s reference checker, proved sound against the formalized
  rules (`Selfcheck.checkDecls_sound`) and extracted to Rust by
  `basalt-extract` (`extract/`). It is not part of the kernel's TCB; it
  trusts the proof plus the extractor and its runtime
  (`extract/src/lib.rs`, `refcheck/src/rt.rs`, the loader in
  `refcheck/src/lib.rs`), `rustc`, the converter (`selfcheck/src/lib.rs`)
  and `num-bigint` (`selfcheck/README.md`, "The extracted checker"). The
  extractor may use a faster definition only with a theorem, checked by the
  kernel without axioms, that it equals the original (`extract::FAST`).
- **A fourth checker, for Lean.** con-leche checks exports translated by
  `basalt-leanexport` (`leanexport/README.md`). It is not part of the
  kernel's TCB, and it says nothing about the consistency of Basalt's rules.
- **No unchecked insertion.** `Environment::add` is the only public way to
  extend an environment; the crate-private `insert` is used only after
  checking. **[soundness]**
- **No panics on input.** Every rejection is a `KernelError` with a stable
  `code()`. `unreachable!` marks internal invariants, only after the
  condition has been checked.

## 2. Names

Hierarchical (`Nat.rec`), with string and numeric components, shared by
`Arc`, with a cached deterministic hash (FNV + splitmix, independent of
std's randomized hasher). Equality is structural, with a pointer fast path.

## 3. Universe levels

`Zero | Succ | Max | IMax | Param`. `imax a b` is `0` if `b = 0`, otherwise
`max a b`, which makes `Prop` impredicative: `(x : A) → B` lives in
`Sort (imax u v)`.

**Decision procedure: complete, not heuristic.** **[soundness]**
`is_geq(l₁, l₂)` decides `∀σ. ⟦l₁⟧σ ≥ ⟦l₂⟧σ` over all assignments of
naturals to parameters, from three facts:

1. `l₁ ≥ max a b` iff `l₁ ≥ a` and `l₁ ≥ b`: the right side is split into
   its `max` components, and `succ` is pushed through `max`.
2. A component `imax a b`, with `b` neither syntactically zero nor
   never-zero, is split on one parameter `p` that decides whether `b` is
   zero: `p := 0` and `p := p+1`, on both sides. After `p := p+1` every
   `p` is under a `succ`, so `p` is never chosen again.
3. **Every level is monotone in every parameter** (`imax a b` too). So
   against an atom `p+k` or `k` on the right, all other parameters of `l₁`
   can be set to `0`, the worst case. Normal forms `max(c, p₁+k₁, …)` are
   then compared: `c₁ ≥ c₂` (σ = 0), and each `p+k` of `l₂` needs a `p+k'`
   with `k' ≥ k` in `l₁` (σ(p) to infinity).

Each step is an equivalence, so the procedure is sound and complete. Splits
happen only inside right-hand `imax` components, so the cost is polynomial
in practice (splitting every parameter up front is 2ⁿ:
`tests/adversarial.rs::level_decision_is_not_exponential`, plus a
brute-force oracle over 20k random level pairs). Lean's check is sound but
incomplete; ours accepts a superset of Lean's level equalities, and only
true ones.

`is_equiv` is `geq` both ways; `is_zero(l)` is `0 ≥ l`; `is_nonzero(l)` is
`l ≥ 1`.

**"In Prop" always means provably zero.** A type is in Prop when its level
`l` satisfies `0 ≥ l` for every assignment, not when it is literally
`Sort 0`. This applies to theorem types, the field-universe exemption for
Prop inductives, K-like detection, the "is a proof" test of the
elimination-level rule, Prop-structure projections, structure eta in iota,
and the `is_prop` flag.

**Non-cumulativity.** `Sort u : Sort (u+1)` only
(`kernel/tests/basic.rs::universe_errors`).

## 4. Terms

- **Locally nameless.** De Bruijn indices for bound variables; globally
  unique free variables (`FVarId`, from an atomic counter) under binders.
  Since ids are unique and a local's type never changes, caches keyed on
  terms with free variables stay valid for a checker's lifetime.
  **[soundness]**
- **Alpha-equivalence is `==`.** Binder names and binder info are excluded
  from equality and hashing, so they cannot influence checking.
  **[soundness]**
- **Cached metadata per node:** structural hash, loose-bvar range,
  `has_fvar`, `has_lparam`, depth (§7a). Substitutions skip subterms that
  can't be affected, and `replace` memoizes on (node, depth) for shared
  nodes (`Arc` count > 1, as in Lean), so shared DAGs are processed once.
  **[perf]**
- **`==` remembers the pairs it met**, once a comparison is long, so two
  DAGs built apart are compared in the number of node pairs and not of
  paths. The memo lasts for one comparison. A pair that differs ends the
  comparison, so a pair met again never hides a difference. **[soundness]**
- **Hash-consing.** Not global (`Arc` sharing, pointer then hash fast
  paths); an interner waits for benchmarks and a design for parallel
  checkers. **[perf]**
- **Substitution conventions.** `instantiate_rev(xs)` replaces `BVar(i)` by
  `xs[n-1-i]` (telescopes opened outermost first) and lifts substituted
  values with loose bvars; `abstract_fvars` is its exact inverse (unit
  tests in `expr.rs`).

### Metavariables **[soundness]**

`ExprKind::MVar` and `LevelKind::MVar` exist so the elaborator can reuse
the kernel's terms and operations, as Lean does. The kernel never accepts
them: `check_closed` rejects a declaration containing one, `infer` fails
with `HasMetavariable`, and level checking rejects level metavariables.
Every node caches `has_mvar`; in `whnf` a metavariable is stuck, in level
comparison an opaque atom (`tests/basic.rs::metavariables_are_rejected`).

## 5. Environment

- Constants: Axiom, Definition (with a reducibility hint), Theorem, Opaque,
  Quot, Inductive, Constructor, Recursor.
- **Layered.** `Environment::extend(Arc<Environment>)` stacks a mutable
  layer on a frozen base, so a checked library is shared by parallel proof
  attempts without copying, and an inductive's temporary environments are
  layers, so adding one does not cost the environment's size. **[perf]**
- **Per-declaration checks** **[soundness]:** the name is fresh; universe
  params are distinct; type and value are closed (no loose bvars, no
  fvars); every universe param used is declared (checked in `Sort` and
  `Const` during checking-mode inference); the type is a type; the value's
  inferred type is defeq to the declared type; and a theorem's type is a
  `Prop`.
- **Reducibility hints are computed, not trusted.** A regular definition's
  height is 1 + the maximum height of the definitions it mentions; the
  user can only ask for `Abbrev` or `Opaque`. Hints only order lazy delta
  unfolding, so a wrong hint costs time, not soundness. **[perf]**
- **Opaque declarations** are never delta-unfolded. **Theorems** can be
  unfolded (as in Lean), with the lowest priority.

## 6. Type inference

Lean's `infer_type_core` structure, with a checking mode and an
"infer only" mode (assumes well-typedness; used inside conversion), each
with its own caches.

- `Sort l : Sort (l+1)`.
- `Const c.{ls}`: the number of `ls` must equal `c`'s parameter count
  (checked in both modes); in checking mode each level's params must be
  declared.
- `App f a` (checking): `f : Π (x : A), B`, and `a : A'` with `A' ≡ A`.
  The result is `B[a/x]`. Infer-only mode walks the spine and instantiates
  lazily.
- `Lam`: every binder domain must be a type; the result is a Pi over the
  inferred body type.
- `Pi`: domains and codomain must be sorts; the result is
  `Sort (imax u₁ (imax u₂ … v))`.
- `Let x : T := v; b`: `T` must be a type and `v : T'` with `T' ≡ T`; the
  body is checked with `x` as a let-bound local (zeta-delta is available
  in whnf),
  and `v` is substituted into the resulting type.
- `Lit (Nat n) : Nat` only once `Nat` has exactly the standard shape (§9);
  `Lit (Str s) : String` only once the string types have the shapes of
  §9b, and string literals are rejected before.
- `Proj S i e`: `e : S params` where `S` is a structure (one constructor,
  no indices, not mutual; it **may** be recursive, unlike for structure
  eta). Field types come from the constructor type, with earlier fields
  instantiated by projections of `e`. **[soundness]** In a Prop structure,
  projecting a non-Prop field is rejected, and so is passing through a
  non-Prop field that later fields depend on; otherwise data could be
  extracted from a proof.

## 7. Reduction

- `whnf_core`: beta (multi-argument), zeta, zeta-delta, iota, and
  projection of constructor applications (the structure argument is
  reduced with full `whnf`). It never unfolds definitions.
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
  - the rule's RHS (a closed term) is instantiated with the recursor's
    level arguments and applied to `params motives minors fields extra`.
- **K-like reduction** **[soundness]:** for recursors flagged `k` (Prop,
  one type, one constructor, zero fields, e.g. `Eq`), a major premise that
  isn't a constructor is replaced by `I.ctor params`, only if the major's
  type, in whnf, is headed by the same inductive and is defeq to the type
  of that constructor application. This makes `Eq.rec` compute on any
  proof of `a = a`.
- **Termination.** Reduction runs only on terms that typecheck, which need
  not normalize (Abel and Coquand, 2020); deep terms are bounded by §7a.

## 7a. Resource limits

The kernel never overflows the native stack (pathological depth is
`KernelError::DeepRecursion`) and never exhausts the heap (past its memory
budget, or before computing a too-long Nat literal, it reports
`KernelError::MemoryLimit`). Both are resource limits, not verdicts:
export replay maps them to `RESOURCE` (EXPORT.md §9.1).

- **Structural operations are iterative or depth-bounded.** Every `Expr`
  caches its depth; `replace` (so `instantiate*`, `abstract_fvars`,
  `lift`/`lower`, `instantiate_lparams`), `has_loose_bvar`, `for_each` and
  `==` recurse natively only below depth 512 and use explicit stacks
  above; `Drop` of deep chains, and `Name`/`Level` equality, are loops.
- **Checker recursion budget.** Every recursion cycle enters `infer_core`,
  `whnf_core`, `whnf` or `is_def_eq_core`, each entry counted against a
  per-checker budget (`tc::DEFAULT_MAX_REC_DEPTH` = 4000,
  `Environment::set_max_rec_depth`): a count, not a stack measurement, so
  verdicts are deterministic across builds. Stack use is ≤ 0.75 KiB per
  unit optimized and up to ~8 KiB unoptimized, so the CLIs use a 256 MiB
  stack.
- **Iterative where Lean is.** Spines are checked argument by argument,
  `let` and binder telescopes opened in a loop (`infer_let`,
  `is_def_eq_binding`), `whnf_core` loops, and common `Nat.succ`s are
  stripped in a loop: 10⁵-argument spines and 10⁵-deep telescopes check,
  10⁵ nested applications in argument position are `DeepRecursion`.
- **Memory budget.** Each checker has a budget (`tc::DEFAULT_MAX_MEMORY`
  = 2^22 units, `Environment::set_max_memory`): one unit per cache entry
  (`whnf`, `whnf_core`, both inference caches, the union-find, the failure
  cache; `whnf_core` pays before recording) and one per 32 64-bit limbs
  of every Nat literal it computes (§9a, also `n - 1` in iota and the
  offset rule). The count only grows. It bounds unary arithmetic on
  growing numerals (a difftest mutant in `kernel/tests/memory.rs` used
  7 GB, now 0.5 s); the suite's largest use is 0.97M units (`ptos-spec`).
  A test may raise it for one run (the selfcheck Prelude uses 2^23,
  `BUDGETS`, and gives `export::replay` the same and `checker2` its
  default, `tc::MEMORY` = 2^20, scaled alike): that can only turn a
  `MemoryLimit`/`RESOURCE` into a verdict, never change one. The kernel
  has no work budget. **[soundness]** Exceeding it is an error, never a
  `false`, and caches receive only completed results.
- **`checker2` caches under binders.** `checker2` has no free variables:
  it pushes binder types (and `let` values) on an explicit context with
  de Bruijn indices. Its caches (`tc.rs`: types, weak head normal forms,
  `true` defeq pairs) are keyed by the term and a *scope*: 0 for a closed
  term, else the current context's id, fresh on every push, with pushed
  entries never changed. **[soundness]** Each entry is a completed
  computation valid in the context its scope names; a `false` is never
  cached. Substitution and alpha-equality remember shared nodes after 64
  nodes; open-term and defeq entries use at most a quarter of `tc::MEMORY`
  (`OPEN_SHARE`). The caches and the sharing-preserving substitution and
  equality are each needed to keep nested structure updates linear
  (`nested_updates_are_linear`, `checker2/tests/cases.rs`).
- **Universe levels.** Levels cache depth, `has_param`, `has_mvar` and
  "never zero". The decision procedure recurses on level structure, so the
  kernel refuses (`DeepRecursion`) to compare a level deeper than
  `level::MAX_DEPTH` = 512, and `check_level` refuses such input.
  **[soundness]** Refusing is always an error, never a `false`: a wrong
  "not in Prop" could license data projections out of a proof.
- **Errors are not swallowed.** Where an ordinary error means "don't
  reduce" (structure eta and K-like reduction in iota), a resource error
  still propagates. Caches store only completed results. The one place a
  resource error is caught is the same-head shortcut of lazy delta, which
  can only conclude `true` and falls back to unfolding (§8).
- **The elaborator** is outside the TCB but must not crash: `whnf`,
  `whnf_core`, `infer_type` and unification count against a per-thread
  budget (`elab/src/depth.rs`, 20000, five times the kernel's). So the
  evaluation tactics (`decide`, `rfl`, `trivial`, `rw`'s closing `rfl`)
  pre-check their proof with the kernel's limits (`tactic/src/decide.rs`,
  `kernel_precheck`) and report a resource error at the tactic; this
  changes messages, not what is accepted. The elaborator (not the kernels,
  §9a) also evaluates accelerated operations on open arguments that reduce
  to numerals, under its own budget (`depth::enter_open_nat`, 1024 units).
- Tests: `kernel/tests/deep.rs` builds 10⁵–10⁶-deep terms, levels and
  names on an 8 MiB thread and checks each gives a verdict or
  `DeepRecursion`.

## 8. Definitional equality

Order, following Lean's `is_def_eq_core`:

1. **Quick:** alpha-equality or the union-find cache of proven equalities;
   sorts by level equivalence; Pi/Pi and Lam/Lam by domains, then bodies
   under one fresh local; literals by value.
2. **Proof irrelevance** **[soundness]:** if `t : p` with `p : Prop`, then
   `t ≡ s` iff `s`'s type is defeq to `p`. If `t` is a proof and `s` is
   not, they are different.
3. `whnf_core` on both sides, then quick again.
4. **Lazy delta:**
   - At each step, first Nat offsets (`succ a ≡ succ b` iff `a ≡ b`, with
     literals read as numerals; `0 ≡ Nat.zero`).
   - Then unfold the side with the greater height (Abbrev first,
     Opaque-hinted last), or both when equal. With equal heights and the
     same head, first try argument-wise congruence, recording failures in
     a failure cache.
   - **The same-head shortcut falls back to unfolding when it runs out of
     depth** **[completeness]**. Comparing arguments can be far deeper than
     comparing the unfolded terms (in `({ p with a := p.a + 4096 }).b ≡
     p.b` the shortcut ends up refuting `p.a + 4096 ≡ p.a` through unary
     arithmetic, while unfolding `P.b` decides at once). So a
     `DeepRecursion` from the argument comparison is treated like `false`:
     the pair goes into the failure cache and both sides are unfolded.
     Other errors propagate, as does a resource error from the unfolding;
     a `MemoryLimit` cannot be recovered from, since the budget only grows.
     Lean has no depth budget, so it never meets this case.

     *Why this is sound.* The shortcut contributes a verdict only when it
     returns `true`; on `false` both sides are unfolded, which is valid
     whatever the arguments, so an aborted comparison treated as `false`
     adds no way to conclude `true`. It leaves no trace: the depth counter
     is restored, caches and union-find store only completed results, and
     a failure-cache entry only skips the shortcut
     (`kernel/tests/lazy_delta.rs`, `tests/lean/stdlib/structure_update.lean`).

     `checker2` (`TC::shortcut`) falls back the same way on recursion depth
     and its work budget: an outermost shortcut may spend 1/64 of the work
     left (shared with nested ones), charged even when it gives up, so the
     budget still bounds total work; the price is a possible `RESOURCE`
     (`checker2/tests/cases/shortcut_{depth,work}{,_wrong}.export`).
5. If stuck: the same constant with equivalent levels; the same free
   variable; the same projection with defeq structures.
6. **Application congruence** (same arity, defeq heads and arguments).
7. **Function eta:** `(fun x => f x) ≡ f`, by eta-expanding the non-lambda
   side using its whnf'd Pi type.
8. *(No separate literal-expansion step.)* Literal-vs-constructor
   comparisons go through the offset rule and through iota and
   projection, which convert literals to constructor form. A fallback that
   expanded literals here looped against `Nat.succ` evaluation
   (`tests/nat.rs::literals_and_constructors`).
9. **Structure eta:** `t ≡ S.mk ps a₁ … aₙ` iff the types agree and
   `t.i ≡ aᵢ` for every field, for structure-like `S` (one constructor, no
   indices, not recursive, not mutual).
10. **Unit-like:** two values of a structure-like type whose constructor
    has no fields are equal when their types are.

Successful results are cached in a union-find `EquivManager`; negative
results only for same-head argument congruence. They stay valid because
the local context only grows (§4).

Iota also uses structure eta: a major premise of a non-Prop structure-like
type that isn't a constructor application is expanded to
`S.mk ps (major.1) … (major.n)`. Prop structures are excluded because their
data fields must not be projected. **[soundness]**

A string literal major premise (and a projection out of one) is first
expanded to constructor form (§9b), as a Nat literal is. Definitional
equality compares a string literal with a `String.mk …` term through the
same expansion (Lean's `try_string_lit_expansion`); two literals are equal
iff the strings are.

## 9. Built-in extensions are shape-checked **[soundness]**

Lean's kernel trusts that `Nat`, `Nat.zero` and `Nat.succ` mean what their
names say. Ours enables Nat literals (`Extensions::nat`) only after
verifying the exact declaration: no universe params, no params, no
indices, `Nat : Type`, and constructors `Nat.zero : Nat` and
`Nat.succ : Nat → Nat` in that order. Otherwise literals are unavailable.

The same holds for `Bool` (§9a) and the string types (§9b). Acceleration of
a function turns on only if its declared body is alpha-equal to a reference
body hardcoded in the kernel, so the fast path can never disagree with
ordinary reduction. This is stricter than Lean, which trusts the names.

## 9a. Nat acceleration

See `kernel/src/nat.rs`. Sixteen operations are evaluated with big integers
on numerals (literals or `Nat.zero`), on terms without free variables. Each
is enabled only when its definition is alpha-equal to the kernel's reference
body, the operations that body uses are already enabled, and, if the body
mentions `Bool`, `Bool` has the standard shape (below). `Nat.succ` of a
numeral evaluates to a literal. `Nat.pow` and `Nat.shiftLeft` with an
exponent/shift above 2^24 fall back to ordinary reduction. **[soundness]**

**Precise gating, for independent reimplementations** (`checker2`
reimplemented acceleration from this section):

- Only a `DEF` with no universe parameters is eligible; theorems and opaque
  constants with a reference body never compute.
- The kernel also requires the declared type to be alpha-equal to the
  reference type (`Nat → Nat` for `pred` and `log2`, `Nat → Nat → Bool` for
  `beq` and `ble`, `Nat → Nat → Nat` otherwise). `checker2` checks only the
  body; that can change resource use, never a verdict, since evaluation
  agrees with unfolding.
- Binder types in the reference bodies are the beta-reduced motive types;
  levels are compared structurally (`Nat.rec.{1}`, not `.{max 1 0}`).
- `pow` and `shiftLeft` are evaluated when the exponent or shift is at most
  2^24, inclusive. Evaluation fires only on applications with exactly the
  operation's arity whose arguments reduce to numerals, in `whnf` before
  delta and at each lazy-delta step.
- **Result size.** Each checker bounds the result's length from its
  arguments' before evaluating (`max + 1` for `add`/`Nat.succ`, the sum for
  `mul`, `bits(n)·m` for `pow`, `bits(n) + m` for `shiftLeft`, at most the
  longer argument otherwise) and reports `RESOURCE` (kernel: `MemoryLimit`,
  `nat::MAX_BITS`, `NatOp::result_bits`) above 2^26 bits. `checker2`
  charges one unit of work per computed 64-bit limb and has a memory
  budget like the kernel's (`tc::MEMORY`, §7a).

**Bool shape** (`Extensions::bool`, checked like Nat's): `Bool : Type`, no
level params, no params, no indices, alone in its block, constructors
exactly `[Bool.false, Bool.true]`, both of type `Bool`. The order matters:
`Bool.rec` takes the `false` case first and the reference bodies use it as
`if`; swapped, the bodies compute something else (tested: `7 % 3` reduces
to 7), so nothing that uses `Bool` is accelerated. `Nat.rec` and
`Bool.rec` are generated by the kernel when the shape-checked inductive is
added, and their names can't be taken before (§10).

**Reference definitions**, verbatim (`kernel/src/nat.rs`, no universe
params; `Nat.rec`/`Bool.rec` at level 1; motives are constant functions
`fun _ => T`; binder names are irrelevant). Notation: `2` is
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
value, for all inputs** (each by induction on the `Nat.rec`): `beq`/`ble`
recurse as `beq (k+1) (m+1) = beq k m`; `mod` subtracts `m` while
`m ≤ r`, at most `n / m ≤ n` times (`n % 0 = n`); `div` counts up to
`n / m ≤ n` (`n / 0 = 0`); `gcd` is Euclid, whose first argument strictly
decreases, so fuel `n` suffices (`gcd 0 0 = 0`); `log2` needs
`⌊log₂ n⌋ + 1 ≤ n` steps (`log2 0 = 0`; evaluated as `bits(n) - 1`); the
bitwise loop `B k x y = 2·B (k-1) (x/2) (y/2) + bit (x%2) (y%2)` is
`x op y` for `x, y < 2^k`, and `n, m < 2^(n+m)`; `shiftLeft`/`shiftRight`
are `n·2^m` and `⌊n / 2^m⌋`. All match Lean's definitions.

`beq`/`ble` evaluate to `Bool.true`/`Bool.false`. The elaborator's `whnf`
uses the same evaluator (`NatOp::eval_expr`).

**Tests** (`kernel/tests/nat.rs`): for each operation on small arguments,
the accelerated result equals the `whnf` of the same body with accelerated
dependencies and with pure unary reduction; plus random larger inputs,
boundary values, the Bool gate and dependency order.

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
`Bool.rec`, the body says `n < 0xD800 ∨ (0xE000 ≤ n ∧ n < 0x110000)`,
Lean's `Nat.isValidChar`.

**Why this design, not Lean's.** Lean's `Char` is over `UInt32` with a
`Prop` validity disjunction and literals built by `Char.ofNat` with a
decision-procedure proof, all of which would need shape checks and change
across Lean versions. Ours keeps the invariant over `Nat` as a Boolean
equation, so every literal's proof is the closed term `Eq.refl true`.

**Soundness argument.** The gate makes expansion a pure abbreviation: for
every Unicode scalar value `c`, `Nat.isValidChar c` reduces (delta, the
exact reference `Nat.ble` of §9a, `Bool.rec`) to `@Eq Bool true true`, the
type of `h`. So `"s" : String` agrees with checking the expansion, and
every rule treats a literal like its expansion. Invalid code points and
each gate condition are tested.

**Export.** The export format (EXPORT.md §7) gives `ET` Lean 4 semantics,
which these shapes are not, so replay reports `UNSUPPORTED` for string
literals. `stdlib/Prelude.lean` declares these shapes, but the elaborator
writes a source literal `"s"` (and `'c'`) as its
expansion, so exports of `.lean` files contain no `ET`.

## 10. Inductive types

See `kernel/src/inductive.rs`. The checks follow Lean 4's `inductive.cpp`:

- **Types.** Each type checks, has at least `nparams` leading Pis, and ends
  in a sort. All types in a mutual block share the parameter types and the
  result level.
- **Constructors** **[soundness]:**
  - The first `nparams` binder domains are defeq to the parameters.
  - Each field's sort is ≤ the inductive's level, unless the inductive is
    in Prop (complete `is_geq`).
  - **Strict positivity:** after whnf, a field type either doesn't mention
    the block, or is `Π ys, I_k params ts` with `ys` and `ts` free of the
    block and exactly the declared params.
  - The constructor returns its own type applied to the params and indices
    that don't mention the block.
  - **Uniform occurrences** (Lean's `check_uniform_ind_occs`): first, every
    *syntactic* occurrence of a block type in a constructor type must be
    applied to exactly the block's levels and the constructor's own
    parameter binders. Later checks see field types only modulo whnf,
    which can erase an occurrence (`(fun _ => Unit) (I Nat)`), and nested
    elimination can drop parameters; this check stops a non-uniform
    occurrence escaping. Rejections are `BadConstructor`.
  - Nested occurrences (`List I`): see below.
- **Elimination level** **[soundness]:** large elimination is allowed
  unless the inductive may be a Prop (its level isn't provably ≥ 1) and
  either the block is mutual, or it has two or more constructors, or it has
  exactly one constructor with a field that is neither a proof nor one of
  the result indices. Without it, the recursor has no extra universe param
  and its motive targets `Prop`. This prevents extracting the `Or` branch
  or the `Exists` witness as data.
- **Recursors.** `I.rec` has universe params `[u] ++ I's params` (`u`
  fresh). Its arguments are params, motives (one per block type), minors
  (one per constructor), indices, and the major premise. Minors take
  fields, then induction hypotheses for recursive fields, reflexive ones
  included.
- **Defense in depth** **[soundness]:** after generating the recursors,
  the kernel type-checks each recursor's type and each iota rule's RHS
  against its expected type, so a recursor-generation bug surfaces as a
  rejected declaration, not an inconsistent iota rule. Lean doesn't do
  this.

### Nested inductives

See `kernel/src/inductive/nested.rs`. We follow Lean 4's
`elim_nested_inductive` / `restore_nested`:

- **What is nested.** An application `J Ds is` (in a constructor type,
  after the constructor's parameters) where `J` is an inductive type
  *already in the environment*, `Ds` are its `J.nparams` parameter
  arguments and some mention a block type. The test is syntactic and
  top-down, as in Lean: `MyList T` with `MyList := List` is not nested
  (then rejected by positivity), and in `List (List T)` the outer
  occurrence is found first.
- **Elimination.** For each distinct `J Ds` (up to alpha-equivalence, the
  block's parameters abstracted) and every type `J'` of `J`'s mutual
  block, an auxiliary type `_nested.J'_k` is added: type
  `Π params, (type of J')[Ds]`, constructors `J'`'s with `J'`'s parameters
  instantiated by `Ds` and the block's parameters bound in front. Every
  `J Ds is` becomes `aux params is`. Auxiliary constructors are processed
  in turn (a work queue), so deeper occurrences get their own auxiliary
  types. The result is an ordinary mutual block, checked by the existing
  code. Auxiliary names avoid the environment's and the block's.
- **Rejections** **[soundness]** (as in Lean): `Ds` with loose bound
  variables (`List (Vec T n)`) are `NonPositive`; an occurrence in an
  *index* of `J` is not replaced, so positivity rejects it, and one in a
  function domain is negative after replacement; `J` using its parameter
  non-positively (`Pred α | mk : (α → Nat) → Pred α`), or a definition
  hiding a negative occurrence in `Ds`, is caught because the auxiliary
  constructors are re-checked for positivity with respect to the block
  (we never rely on `J` itself having been checked); and auxiliary types
  must be types before the block, in its universe, so `J`s whose index
  types depend on `Ds` are rejected.
- **Parameters that disappear** **[soundness]:** if `J`'s constructors
  don't use a parameter, its `D` appears nowhere in the auxiliary block.
  Three checks cover it: the uniform-occurrence check; the original
  constructor types are type-checked (block types as axioms) before the
  auxiliary block; and every `fun params => J Ds` is type-checked in the
  final environment (Lean's check of `m_aux2nested`).
- **Translation back.** In every generated recursor type and rule RHS,
  `aux As is` becomes `J Ds[As] is`, `aux.c As fields` becomes
  `J.c Ds[As] fields`, and the auxiliary recursors are renamed `I.rec_1`,
  `I.rec_2`, … (`I` the *first* block type, numbered in creation order,
  Lean's naming). Only the original types, their constructors and all
  recursors are added; a leftover auxiliary name is an internal error.
  `InductiveVal.all`/`RecursorVal.all` list the original types,
  `InductiveVal.nnested` counts auxiliary types, and `is_rec`/
  `is_reflexive` come from the auxiliary block (a nested type is never
  structure-like). Binder names follow Lean (`motive_1 …`, `<field>_ih`).
  The constructors keep the user's types, checked alpha-equal to the
  translation of the checked auxiliary-block types.
  - The rules of `I.rec_k` are keyed by `J`'s constructors, and its
    `RecursorVal.induct` is `J`. **[soundness]** Our `induct` is Lean's
    `get_major_induct` (the head of the major premise's type), which
    structure eta in iota and K-like reduction are keyed on, so `T.rec_1`
    on a variable of a nested structure type such as `Prod T T` is
    eta-expanded exactly as in Lean (tested).
- **Defense in depth** **[soundness]:** the self-check runs on the
  *translated* constants in the final environment: every recursor type,
  every rule RHS against `I.rec_k params motives minors indices (J.c Ds
  fields)`, that application's iota reduction, every constructor type, and
  every `fun params => J Ds`.
- **Divergences from Lean.** We accept user constants under `_nested`
  (Lean rejects any inductive mentioning one; ours are unrelated, since
  original constructor types are checked without auxiliary types in scope
  and auxiliary names are fresh; tested), and we reject more than 2048
  auxiliary types per declaration (Lean has no bound; elimination
  terminates but can grow exponentially). Auxiliary constructor names
  come from an explicit map, and errors in them name the nested
  occurrence they copy (`_nested.List_1.cons`).

## 10a. Quotients **[soundness]**

`Declaration::QuotInit` adds `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` with
the types of Lean 4's `quot.cpp`, except that `Quot.{u}` lives in
`Sort (max 1 u)`, not Lean 4's `Sort u` (EXPORT.md, Changelog 1).

- **Preconditions:** `Eq` exists with exactly Lean's shape (one universe
  param, type `{α : Sort u} → α → α → Prop`, a single constructor
  `Eq.refl : {α} (a : α) → Eq a a`), otherwise `f a = f b` in `Quot.lift`'s
  side condition could mean something weaker; the four names are fresh;
  initialization happens once.
- **Reduction:** `Quot.lift f h (Quot.mk r a) ⇒ f a` and
  `Quot.ind h (Quot.mk r a) ⇒ h a`, extra arguments re-applied. The
  quotient argument is put in whnf first, and `Quot.mk` must have exactly
  three arguments.
- **`Quot.sound` is not built in**: it is one of the three allowed axioms,
  declared by the library.
- **Defense in depth:** each generated type is checked closed and
  well-formed.

## 11. Testing strategy

- `kernel/tests/basic.rs`: lambda calculus, Church encodings, universes,
  let, eta, proof irrelevance, structural errors, each with rejection
  cases.
- `kernel/src/inductive.rs` unit tests: inductive acceptance and rejection.
- `kernel/tests/nested.rs`: nested inductives (recursor shapes, iota
  through `I.rec_k`, structure eta on a nested `Prod`, mutual and
  multi-level nesting, every rejection of §10).
- `tests/corpus/{accept,reject}`: s-expression corpus through the reader;
  every rejection asserts the exact error code. **Any reject-corpus
  acceptance is a P0 soundness bug.**
- Property tests (`kernel/tests/prop.rs`): random well-typed terms check;
  mutations are rejected or stay well-typed; the checker never panics and
  is deterministic.

## 12. Project decisions (not kernel-internal)

- `Nat.add` in `stdlib/prelude.sexp` recurses on the **first** argument,
  so `0 + n = n` holds by computation and `n + 0 = n` needs induction; its
  body differs from the reference (§9a), so it is not accelerated.
  `stdlib/Prelude.lean` defines `Nat.add` (and the other operations) as
  the reference bodies, so they are accelerated there
  (`elab/tests/prelude.rs`).
- The s-expression input format (`sexp/`) isn't trusted: it only builds
  `Declaration` values.
- The test of the Rust translator (`rust/validate/`) plants its bugs in the
  translation, not in `basalt-rust`: the proofs see nothing else of the
  translator, and its code needs no hooks for tests.
- The formalized rules reduce iota, projection and `Quot` redexes only when
  each argument has the type its constant declares, because the untyped equations can be false in a
  set-theoretic model (`selfcheck/README.md`, "Typed reductions"). A
  projection also reduces only if the field is a proof when the structure is
  a proposition; without that the rules were inconsistent. The
  kernel does not make these checks when it reduces: it is the reference checker, which is
  proved to follow the rules, that pays for it.
