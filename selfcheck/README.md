# selfcheck: Basalt's type theory in Basalt

The kernel's type theory formalized in Basalt, for every declaration form
of the export format, with a reference checker proved sound against it,
its metatheory, and the reference checker compared with the Rust checkers
on a corpus of exports. Everything here is checked by Basalt's kernel and,
after export, by `export::replay` and `checker2`, with the standard axioms
only (`propext`, `Quot.sound`, `Classical.choice`; no `sorry`). What the
results rest on is in "What is assumed, and what is not proved".

## Files

`Selfcheck/`:

- `Syntax.lean`: universe levels and de Bruijn terms as in the export format (EXPORT.md §3–§4); lifting, instantiation, universe instantiation.
- `Typing.lean`: environments, contexts, and the judgment: `HasType` and `IsDefEq`, mutually inductive. Each rule cites its DESIGN.md section.
- `Decls.lean`: declarations (`AX`/`DEF`/`THM`/`OPQ`/`IND`/`QUOT`), the admission rule for inductive blocks (`IndOK`), the generated recursors (`BlockD.recType`, `BlockD.ruleOf`), `QuotOK`.
- `Nested.lean`: nested blocks: elimination (`elimNested`), restoration (`restore`, `nestedEnv`, `restoreKind`), admission (`NestedOK`), per-declaration replay (`DeclOK`) and `Replays`.
- `Strings.lean`, `NatOps.lean`: the gates for string literals (DESIGN.md §9b) and for the sixteen accelerated Nat operations (DESIGN.md §9a), their reference bodies and `NatOp.eval`.
- `Checker.lean`: the reference checker (inference, `whnf`, `isDefEq` with fuel; declarations, blocks, `QUOT`), and `accepts`/`firstReject`.
- `Fast.lean`: `liftF` and `instF`, which skip closed subterms, and the proofs that they equal `liftN` and `instN`; only the extracted checker runs them.
- `NatSound.lean`: acceleration is derivable (`NatOp.eval_sound`).
- `Lemmas.lean`, `SoundCore.lean`, `Sound.lean`: soundness of the checker (`checkDecls_sound`).
- `NestedSound.lean`: restoration preserves the iota rules (`restore_iota`).
- `Chunks.lean`: deciding a long file in parts (`envAfter`, `checkDecls_env`, `accepts_append`).
- Metatheory: `Subst.lean` (de Bruijn algebra), `Weakening.lean`, `Substitution.lean`, `CtxConv.lean`, `Inversion.lean`, `Metatheory.lean` (replay extends the environment), `Closed.lean` (`Env.Closed`), `SubjectReduction.lean` (delta; spine injectivity for `DefEqU`).
- Confluence: `ParRed.lean` (parallel reduction), `Confluence.lean` (developments, triangle, Church–Rosser), `Injectivity.lean` (`DefEqU` is `PConv`; `PiInj` refuted), `Ortho.lean` (`Env.Ortho` for replayed environments).
- Injectivity: `InstSeq.lean` (the hypothesis `InjWF`, `Env.StructShape`, `Env.StructCtor`), `Congr.lean` (`IsDefEq.instSeq_congr`), `Walk.lean`, `Unique.lean` (uniqueness of types), `ProjIota.lean` (spine inversion, projection reduction), `CtorShape.lean`, `InjReplay.lean` (the results in replayed environments), `Obstruction.lean` (`isDefEq_not_pconv`), `DefEqT.lean` (fragment F1), `DefEqP.lean` (fragment F2 and why its plan fails).
- `Collapse.lean`: the record of the untyped-beta collapse and of why typed beta stops it.
- Model: `Model/Sets.lean` (set theory as a hypothesis, functions as sets), `Model/Interp.lean` (terms as sets), `Model/Sound.lean` (the rules hold in the model), `Model/Defs.lean` (a model of every file of definitions).

Elsewhere in `selfcheck/`:

- `src/lib.rs`: the converter (`selfcheck::convert`, binary `selfcheck-convert`) from an export to Basalt source in the formal syntax; `selfcheck::Data` builds the same terms for `refcheck`.
- `tests/selfcheck.rs`: round trips the formalization through both kernels and runs the corpus comparison; `tests/metatheory.rs` round trips the metatheory, `tests/model.rs` the model.
- `tests/NestedCollapse.lean`: the record of the auxiliary-recursor collapse. `tests/ProjCollapse.lean`: the record of the collapse through projections out of proofs. `tests/StringLiterals.lean`: string literals on formal-syntax declarations.
- `corpus/`: Basalt corpus files (`Nested.lean` for nested blocks); `tests/nested/`: generated nested export cases.

## Running it

```sh
cargo test --release -p basalt-selfcheck -- --nocapture   # corpus report; SELFCHECK_HEAVY=1 for all of it
cargo run --release -p basalt-selfcheck --bin selfcheck-convert -- FILE.pexp Ns > Out.lean
```

`Out.lean` defines `Ns.decls : List Selfcheck.Decl`; then
`theorem ok : Selfcheck.accepts 1000000 .nil Ns.decls = true := by decide`
and `Selfcheck.checkDecls_valid ok` is a proof that the file replays
validly.

## The judgment

`HasType env U Γ e T` and `IsDefEq env U Γ a b` (`U` is the number of
universe parameters in scope) have the kernel's rules (DESIGN.md §3–§10):
sorts, Π, λ, application, `let`, constants with universe instantiation,
literals, projections, conversion; beta, zeta, zeta-delta, delta, function
eta, proof irrelevance, iota, projection reduction, structure eta and
unit-like types, `lit 0 ≡ Nat.zero` and `lit (n+1) ≡ Nat.succ (lit n)`,
`str s ≡ strExpand s`, and `Quot.lift`/`Quot.ind` on `Quot.mk`. K-like
reduction needs no rule (the major premise equals the constructor by proof
irrelevance). Nat acceleration is not a rule but a theorem
(`NatOp.eval_sound`).

Choices in the presentation:

- **Conversion is untyped, as in MetaCoq**, except where a step needs
  types: function eta, proof irrelevance, structure eta; beta, whose
  argument must have the binder's type (`IsDefEq.beta`); and iota,
  projection and quotient reduction, whose arguments must have the types
  that the recursor, the constructor or `Quot`'s constants declare. For a
  proposition, `Or.inl h ≡ Or.inr h'` would otherwise give `0 ≡ 1` through
  an ill-typed `Or.rec`. For other types no contradiction is known, but a
  set-theoretic model does not satisfy the untyped rules ("Typed
  reductions"). Lean4lean uses a typed `IsDefEq Γ a b A`.
- **`conv` has no premise that the new type is a type**, matching the
  kernel's reliance on subject reduction.
- **Universe parameters are positions and constants are numbers**; the
  converter checks distinct parameter names and numbers the names.

Admission (`DeclOK env d env'`): for `AX`…`OPQ`, a fresh name, a type that
is a type, a value of that type, a proposition for a theorem. For `IND`,
`IndOK` (types, constructors, uniform parameters, strict positivity,
field universes, elimination level, K, the generated recursors, and
`GenOK`: each recursor type is a type and each iota rule's sides have a
common type). For a nested `IND` (`Decl.nind`), `NestedOK`: the
elimination is an admissible mutual block whose restoration is the user's
block, names are fresh, and `NestedGenOK` re-checks the restored
constants in the final environment, as the kernel does. For `QUOT`,
`QuotOK`.

## Main theorems

Soundness of the reference checker (`Sound.lean`, `Chunks.lean`):

| Theorem | Statement |
|---|---|
| `checkDecls_sound` | `checkDecls n env ds = .some env' → Replays env ds env'`, for any fuel `n`; no hypotheses. |
| `checkDecls_valid` | `accepts n env ds = true → Replays env ds ((checkDecls n env ds).getD .nil)`. |
| `firstReject_sound` | no rejection by `firstReject` means the declarations replay validly (via `firstReject_none`). |
| `accepts_append` | acceptance of parts joins into acceptance of the whole file. |
| `NatOp.eval_sound` (`NatSound.lean`) | under the gate `accelOn`, each operation on literals is `IsDefEq` to `NatOp.eval`'s result, by delta, typed beta, iota and the literal rules. |
| `restore_iota` (`NestedSound.lean`) | an iota step of the eliminated block, restored, is an iota step of the final environment. |

The proof goes one level of the checker at a time: `Sound r` (what `r`
infers is a type, what its `whnf` and `isDefEq` return is definitionally
equal) is preserved by `step` (`fns_sound`, with `shortcut_sound`,
`lazyDelta_sound`, `quickType_sound`, `numArg_sound`, `natStep_sound`,
`strCtor_sound` inside), then the declaration checks (`checkInd_sound`,
`checkNested_sound`, `checkQuot_sound`, `checkDecl_sound`). It uses no
metatheory: every step the checker takes is an instance of a rule.

Metatheory (every rule, `HasType` and `IsDefEq` together):

| Theorem | File | Hypotheses |
|---|---|---|
| `HasType.weaken`, `HasType.weaken_insert` (context weakening, locals inserted anywhere) | `Weakening.lean` | `Env.Closed` |
| `HasType.extend`; `Replays.extends`, `Replays.hasType` (environment weakening) | `Weakening.lean`; `Metatheory.lean` | none |
| `HasType.subst`, `subst1`, `subst_suffix`, `subst1_let` (assumed and `let`-bound locals) | `Substitution.lean` | `Env.Closed` |
| `HasType.instL` (universe instantiation) | `Substitution.lean` | `ProjInstOK` |
| `HasType.ctxConv` (context conversion) | `CtxConv.lean` | `Env.Closed` |
| `HasType.gen` (inversion) | `Inversion.lean` | none |
| `HasType.zeta_sr` | `Inversion.lean` | `Env.Closed` |
| `HasType.delta_sr`; `HasType.delta_sr_replay`, `Replays.valsTyped_nil` | `SubjectReduction.lean` | `Env.Closed`, `Env.ValsTyped`, `ProjInstOK` for the constant's levels; in replayed environments only `ProjInstOK` |
| `HasType.closed`, `Replays.closed`, `Replays.closed_nil` | `Closed.lean` | none |
| `PRed.triangle`, `PRed.diamond`, `PRedStar.confluent`, `PConv.church_rosser` | `Confluence.lean` | `Env.Closed`, `Env.Ortho` |
| `PConv.pi_inj`, `sort_inj`, `sort_ne_pi`, `spine_inj`; `DefEqU.pi_inj`, `sort_inj`, `sort_ne_pi`, `spine_inj`, `spine_ne_pi` | `Confluence.lean`, `Injectivity.lean`, `SubjectReduction.lean`, `InjReplay.lean` | `Env.Closed`, `Env.Ortho` |
| `Replays.ortho_nil`; `Replays.church_rosser`, `Replays.defEqU_pi_inj`, `Replays.defEqU_sort_inj` | `Ortho.lean`; `SubjectReduction.lean` | none (replayed environments) |
| `piInj_sortInj_false` (`PiInj` in every context refutes sort injectivity) | `Injectivity.lean` | none |
| `HasType.beta_sr_wf` | `Injectivity.lean` | `PiInjWF`, `CtxWF` |
| `HasType.unique`, `HasType.beta_sr_inj`, `HasType.inv_spine`, `HasType.projIota_sr` | `Unique.lean`, `ProjIota.lean` | `Env.Closed`, `InjWF`, `CtxWF`; `Env.StructShape` (and `Env.StructCtor` for `projIota_sr`) except for beta; `projIota_sr` also assumes the sort condition of `projIota` for the projected and the earlier fields |
| `Replays.unique`, `Replays.beta_sr`, `Replays.projIota_sr` | `InjReplay.lean` | `InjWF`, `CtxWF`; `projIota_sr` as above |
| `Replays.structShape`, `Replays.structCtor` | `CtorShape.lean` | none |
| `isDefEq_not_pconv` (confluence of untyped reduction cannot give injectivity) | `Obstruction.lean` | none |
| `DefEqT.pi_inj` … `DefEqT.spine_ne_pi`, `Replays.defEqT_pi_inj` … (F1) | `DefEqT.lean` | as `DefEqU` |

### Hypotheses on environments, and where they are used

No rule was changed to make any of these hold.

- **`Env.Closed`** (closed constant types, values and iota right-hand
  sides): needed by weakening, substitution, context conversion and
  confluence. Proved for replay (`Replays.closed`, via `HasType.closed`,
  `IndOK.allClosed`, `NestedOK.allClosed`).
- **`Env.Ortho`** (recursors, constructors and quotient constants have no
  value and do not overlap as redex heads): needed by confluence. Replay
  carries the stronger `Env.OrthoInv`, since `Env.Ortho` alone is not
  preserved by a declaration (`ortho_not_preserved`); auxiliary
  recursors fire on `J.c` with their own heads `T.rec_k`, so nested
  blocks add no overlap (`elimNested_sigs`, `nested_own_found`).
- **`Env.ValsTyped`** (every value has its constant's type): needed by
  `HasType.delta_sr`; proved for replay (`Replays.valsTyped_nil`).
- **`Env.StructShape`, `Env.StructCtor`** (structures are inert, with one
  constructor `Π params, Π fields, S.{lv} params` whose telescope does not
  end in a variable): needed by uniqueness and projection reduction;
  proved for replay, nested blocks included.
- **`PiInjWF`** (Π-injectivity in well-formed contexts, `CtxWF`): needed
  by `HasType.beta_sr_wf`; part of `InjWF`. `PiInj` over every context
  would refute sort injectivity (`piInj_sortInj_false`).
- **`ProjInstOK`** and **`InjWF`**: not proved; items 2 and 1 below.

### Confluence

Parallel reduction `PRed` (`⇛`) covers every reduction rule, untyped,
with weakening and substitution (`PRed.lift`, `PRed.subst`, `PRed.inst`).
Complete developments (`Dev.exists`, constructive) and Takahashi's
triangle give the diamond, confluence and Church–Rosser for its
equivalence `PConv`. `DefEqU` (`IsDefEq` without function eta, proof
irrelevance and structure eta, with untyped iota) is exactly `PConv`
(`DefEqU.pconv`, `PConv.defEqU`), so it is Π-, sort- and spine-injective
with `sort ≢ pi`, unconditionally in replayed environments. Eta, structure
eta and proof irrelevance are not reductions and are not reached;
lean4lean leaves the same injectivity theorems as `sorry`.

### Iota and projection reduction

Subject reduction for projection reduction is proved given `InjWF`
(`HasType.projIota_sr`, `Replays.projIota_sr`). Subject reduction for
iota is not proved. It needs, in a well-formed context: (1) Π-injectivity
to invert the spine against the recursor's and the constructor's types;
(2) injectivity of inductive-type spines to identify the major premise's
parameters and indices; (3) universe instantiation for the recursor's
levels (`ProjInstOK`); (4) the typing of the rule (`GenOK.rules`,
`NestedGenOK.rules`) instantiated along its telescope by substitution;
(5) uniqueness of types. Given `InjWF`, (1), (2) and (5) are available
(`HasType.inv_spine`, `HasType.unique`) and substitution is proved; what
is missing is a replay invariant that every recursor's rules have
`GenOK`'s typing in the final environment (through nested restoration),
substitution along the rule's telescope, and (3).

### Injectivity of the full judgment

`InjWF env U` (`InstSeq.lean`) has five fields, each in well-formed
contexts (`CtxWF`): Π-injectivity (`pi`), sort injectivity (`sort`),
`sort ≢ pi` (`sortPi`), injectivity of inductive-type spines (`spine`,
for heads with `IndHead`) and `spine ≢ pi` (`spinePi`). `DefEqU` has all
five. The spine fields were first stated for every inert head, which is
false (two constructors of a proposition are equal by proof irrelevance:
`injWF_spine_inert_false`), so they are stated for inductive types, which
is all their uses need.

Given `InjWF`: uniqueness of types (`HasType.unique`, whose projection
case uses `IsDefEq.instSeq_congr`), beta subject reduction
(`HasType.beta_sr_inj`), spine inversion (`HasType.inv_spine`) and
projection reduction (`HasType.projIota_sr`), and in replayed
environments `Replays.unique`, `Replays.beta_sr`, `Replays.projIota_sr`.

Routes to `InjWF` itself, and where each stops: induction on derivation
height (the subject reduction its `proofIrrel` steps need copies
derivations, so height does not decrease); Church–Rosser modulo proof
irrelevance and eta, lean4lean's route (refuted for untyped reduction by
`isDefEq_not_pconv`; a typed reduction needs subject reduction, which
needs injectivity); erasure (defined by typing, so the same circle); a
logical relation (needs normalization, which no formalization of Lean's
theory has). So `InjWF` is the single stated hypothesis of everything
downstream of injectivity. It does not discharge `ProjInstOK`, which
quantifies over every context, including those `IsDefEq.lam`/`pi` reach
under arbitrary binder types.

### Injectivity fragment by fragment

1. **F1** (`DefEqT.lean`, done): every rule but function eta, proof
   irrelevance and structure eta, with the typing premises `IsDefEq` has.
   It is a fragment of `IsDefEq` (`DefEqT.isDefEq`) and maps into `DefEqU`
   (`DefEqT.defEqU`), so every field of `InjWF` holds for it in every
   context, with `DefEqU` (not `DefEqT`) conclusions for the domains and
   arguments (`DefEqT.pi_inj`, `DefEqT.spine_inj`, …).
2. **F2** (`DefEqP.lean`): plus proof irrelevance, without large
   elimination from `Prop`. Not proved; see "F2: the route".
3. **F3**: plus function eta and structure eta.
4. **F4**: the full theory: `InjWF` for replayed environments, then
   `ProjInstOK`, subject reduction for iota, and restoration preserving
   typing.

### F2: the route

The plan was Church–Rosser modulo proof irrelevance for a reduction `⇛ₜ`
whose consuming steps keep their typing premises, by induction on their
number. It fails. `⇛ₜ` must type beta too (`defEqP_untypedBeta`,
`isDefEq_untypedBeta`: terms equal in `DefEqP`, in a well-formed context,
that untyped beta takes to `Prop` and `Prop → Prop`), and then its
diamond already needs subject reduction. The count of consuming steps
does not decrease into premises, and every measure that does grows when
`HasType.subst` grafts an argument's derivation under the body's typing
premises. The fragment must also leave out `QUOT` (`Quot.lift` from a
quotient of a proposition into a type would make `Prop` a proof).

What remains is normalization, a logical relation with reducibility
candidates for impredicative `Prop` (as for Coq's `SProp`), covering F2
and F3 at once: months of research. It cannot reach F4: Lean's `Eq`
eliminates into every sort, and that theory is not normalizing (Abel and
Coquand, 2020), while the Prelude and every corpus file with `Eq` need
it. No route is known for F4; version 1 ships with `InjWF` as a
hypothesis (ROADMAP.md).

## The judgment collapses: two soundness incidents

Both were bugs in the formalized rules. Neither checker was affected:
the reference checker rejected the bad theorems
(`reference_checker_rejects_bad` in `tests/selfcheck.rs`,
`checker_rejects_bad`), and the kernels never compare the ill-typed terms
the attacks need. No corpus verdict changed when they were fixed.

**Untyped beta (`Collapse.lean`).** With untyped beta, proof irrelevance
and untyped congruence made `IsDefEq` relate every two terms:
`kFst := fun (x : Prop) (y z : x) => y` equals `fun x y z => z` by proof
irrelevance under binders (`kFst_kSnd`, in well-formed contexts,
`ctxXYZ_wf`), and beta on `kFst Prop a b` then gave `a ≡ b` for any `a`,
`b`, so replay accepted a closed proof of `∀ p : Prop, p`. The fix is
typed beta (`IsDefEq.beta` asks `a : A`), a one-rule change: an
equation under a binder is now instantiated only with typed arguments
(`IsDefEq.inst_typed`), and the attack only equates two proofs of one
proposition (`attack_typed`). The reference checker checks a redex's
argument before contracting it (`argOK`, via `quickType` or inference).

**Auxiliary-recursor iota (`tests/NestedCollapse.lean`).** With typed
beta, a nested block `T` through `Two : Sort u → Sort u` (two
constructors, may be a proposition) still broke the judgment: `T`'s
block has level 1, so its auxiliary recursor `T.rec_1` kept the block's
`prop = false` and its iota fired untyped on `Two.a.{0} P` and
`Two.b.{0} P`, which are equal proofs; replay accepted a closed proof of
`∀ p : Prop, p`. The fix: `restoreKind` sets an auxiliary recursor's flag
to `ri.prop || J may be a proposition` (`auxProp`); `IsDefEq.iota` was
unchanged. Iota has since become typed for every recursor ("Typed
reductions"), so no rule depends on the flag any more. The attack now
needs both major premises to have the type that `T.rec_1` declares
(`minors_eq_typed`, `replays_bad_typed`), and given `InjWF` they do not
(`attack_blocked`).

Whether the fixed judgment is consistent and satisfies `InjWF` is not
proved (item 1 and "Not proved"), except for the fragment below.

## Typed reductions

`IsDefEq.iota`, `IsDefEq.projIota`, `IsDefEq.quotLift` and
`IsDefEq.quotInd` ask that each argument of the recursor (or of
`Quot.lift` or `Quot.ind`) and of the constructor has the type that the
constant's declaration gives it (`declTypes`), for every type and not only
for possible propositions. In the model a function applied outside
its domain is the empty set, so the untyped equations can be false there:
`Nat.rec (fun _ => Nat) true s 0 ≡ true`, `(mk a b).1 ≡ a` when `a` does
not have the field's type, and `Quot.lift f h (Quot.mk r a) ≡ f a` when `h`
does not prove that `f` respects `r`. No proof of `False` through these
equations was known.

"The redex has a type" would not be enough. A derivation of it may pass
through equal function types, and to get the declared argument types back
from it one needs injectivity (`InjWF`), which is not proved.

**Projections out of proofs (`tests/ProjCollapse.lean`).** `projIota` also
asks that the field's declared type is a proposition when the structure
is one, as the typing rule of projections does. Without it the rules were
inconsistent, a third time: for `inductive W : Prop | mk (p : Prop) : W`,
`W.mk A ≡ W.mk B` by proof irrelevance, so their projections are equal, so
`A ≡ B` for any two propositions. `Exists` has the same shape. The kernels
reject a projection of data out of a proof, and the reference checker
rejected the resulting proof of `∀ p : Prop, p`. It was found while
building the model.

The reference checker checks each argument before it contracts a redex
(`argsOK`; and `projFieldOK` for a projection), first with functions that are the same at every level of fuel,
so that results are shared. No verdict changed. The extracted checker
takes 349 s of CPU time on a 16 MB pt-os export, and took 304 s before.
Under `decide` two files are now out of reach ("Corpus results"). The
kernels reduce without this check, as they do for beta.

## Consistency, first stage

`Model.defs_consistent`: let `T : SetTheory` and let a file of
definitions, theorems and opaque constants replay to `env`. Then no closed
term has type `∀ p : Prop, p` in `env`. The proof interprets each term as a
set (`interp`) and shows that a term is an element of its type
(`interp_sound`) and that equal terms are the same set (`interp_defEq`).

- **Covered:** functions, universes, `let`, definitions, beta, eta and proof
  irrelevance, as the rules of `Typing.lean` state them.
- **Not covered:** axioms, inductive types, `Nat` and string literals, and
  `Quot`. A file that declares one of them is outside the theorem, and pt-os
  and the standard library are such files.
- **Assumed:** `SetTheory` (`Model/Sets.lean`): ZF without infinity, with
  separation and replacement for the functions of the logic, and an infinite
  chain of Grothendieck universes. It is an argument of the theorem, not an
  axiom, and the theorem uses no axiom but `Quot.sound`. By Gödel's second
  theorem some such assumption is needed for the full logic.

## The reference checker

`Checker.lean` follows the kernel (DESIGN.md §6–§8) in simplified form:
checking-mode inference only; `whnf` with beta (after `argOK`), zeta,
zeta-delta, eager delta (no hints, no caches), iota, projections and
quotients, and closed numerals passed by value (`numArg`); an application
whose head is a definition or a projection is reduced as a whole
(`headStep`), so that acceleration sees `2 ^ 36` with both its arguments
and `Nat.pow` is not unfolded; acceleration
under the kernel's gate (`accelOn`); a string literal typed `String` only
under `strOn` and after checking its expansion; `isDefEq` by
alpha-equality, one step at a time (beta, zeta, iota and projections before
any delta, then lazy delta: acceleration, then the same head's arguments
by a `shortcut` checker with one level for every 50000 units of fuel, else the later-declared head unfolded
first), weak head normal forms, then function eta, proof irrelevance,
structure eta and unit-like types. Level equivalence and `≤`
(`Level.equiv`, `Level.geq`) are sound but incomplete simplifications,
not the kernel's complete procedure (DESIGN.md §3). Running out of fuel
only answers no. Completeness is not proved; the corpus measures it.

The converter (`selfcheck::convert`) checks EXPORT.md §2–§6's lexical and
ordering rules, numbers names (well-known ones fixed, `Selfcheck.WK`),
names auxiliary recursors up to `T.rec_32` (`AUX_RECS`; more is a
completeness limit), and stops at `ET` and features other than
`nested-inductive`.

## Corpus results

The corpus is `corpus/*.lean`, `tests/nested/`, `checker2/tests/cases`
and, with `SELFCHECK_HEAVY=1`, the whole Prelude. For every file
`checker2` decides, the test proves the reference checker's verdict by
`decide` (re-checked by both kernels), requires agreement with `checker2`
(ACCEPT, or REJECT at the same line, EXPORT.md §9.1), and derives each
accepted file's `Replays` as a theorem. Nested files are also compared
with `export::replay`. Long files are decided in parts of 10 or 20
declarations joined by `accepts_append` (`PARTS`); the Prelude needs a
kernel memory budget of 2^23 units (`BUDGETS`).

- **Default: 106 files agree**, 9 of them nested.
- **`SELFCHECK_HEAVY=1`: 189 files agree**, 76 nested, including the
  Prelude (517 declarations, 177 s in 47 parts); 9.5 minutes in all.
- **5 are out of reach** (`BLOCKED` in the test): `nested_updates` and
  `nested_updates_wrong` (each projection step checks the constructor's arguments, and `decide`
  does not share that work; the extracted checker decides both in under a
  second), `nat_accel_symbolic` (a
  chain of 60 symbolic additions; the kernel's caches compare re-reduced
  copies structurally, so the cost is exponential in the length),
  `nat_accel_user_add` (nested unary reductions beyond the kernel's
  memory budget even at twice the default), `nested_too_many_aux` (2049
  nested levels of `List`; not finished in 3 minutes).
- 5 are `UNSUPPORTED` for `checker2`. There are no disagreements.

## The extracted checker

`basalt-extract` (`extract/`) translates the reference checker into
`refcheck/src/extracted.rs`, and `basalt-refcheck FILE.export` runs it.
It reads about 480 definitions and recursors (from the roots
`checkDecls`, `accepts`, `firstReject`) from the kernel's environment, as
the kernel checked them, and translates them call by need: definitions
become functions of thunks, a recursor continues with the kernel's iota
rule for its major premise's constructor, `Nat` values are big integers
with the accelerated operations computed exactly when the kernel
accelerates them, types and proofs are erased, and anything else
(computational quotients, opaque constants, non-propositional axioms,
string literals) is refused. Lookups, the functions that walk a term
(substitution, equality) and one level of `whnf`, inference and conversion
are memoized (`extract::MEMO`). For the functions that walk a term the
extractor replaces each recursive result by a call of the function itself,
so that shared subterms are walked once; the kernel checks that each case
is definitionally equal to the original. Two definitions are replaced by
faster ones (`extract::FAST`: `liftN` and `instN` by `liftF` and `instF`),
each with a theorem that they are equal for all arguments; the extractor
checks the theorem's statement and that it uses no axiom. The memo keeps
the results used recently and forgets older ones, which only costs time.
CI regenerates `extracted.rs` and requires it byte-identical.

A verdict is the value of `firstReject 6000000 .nil decls 0` (1600000 where
it is compared with `decide`, which cannot afford a shortcut of 120 levels;
the theorems hold for any fuel), so no
rejection means the declarations replay validly (`firstReject_sound`);
it does not depend on `InjWF`. Its trusted base is items 3 to 6 below.

- On every file `decide` checks it gives the verdict `decide` proves: 108
  by default (1.5 s against 42 s), 191 heavy (13 s against 427 s).
- On real exports (`refcheck/tests/corpus.rs`) it agrees with `checker2`
  and the kernel on 190 files, the Prelude included (3–4 s against 177 s
  by `decide`); nightly (`REFCHECK_HEAVY=1`) on 194, adding
  `nat_accel_symbolic` (3 s), `nested_updates` (3 s), `nested_updates_wrong`
  and its own source (`Selfcheck.Checker` with the Prelude). `difftest`
  uses it as a third checker on mutants (`refcheck_agrees_on_mutants`).
- It decides `nat_accel_user_add` and `nat_accel_symbolic`, out of
  `decide`'s reach, but not `nested_too_many_aux`.
- **pt-os.** It accepts the export of `PtOs.Life.ptos_v1_isolation` with
  everything it uses (5,745 Basalt declarations, 4.7 million lines), and
  the only axioms are `propext` and `Quot.sound`. This took 57 minutes and
  3.8 GB on an Apple laptop with 16 GB; `checker2` takes 17 seconds. It runs
  nightly (`refcheck-ptos` in `.github/workflows/nightly.yml`), in four
  parts on four machines (`--part=K/4`): each checks every fourth
  definition and theorem and assumes the others, and if no part rejects,
  the whole file is accepted (`firstRejectPart_all`, `Sound.lean`).
- It is 30 to 60 times faster than `decide`, and one to two orders of
  magnitude slower than `checker2` (200 times on pt-os), whose caches do
  not depend on a fuel level.

## What is assumed, and what is not proved

This is the one list of what self-verification rests on.

**Hypotheses of the theorems**

1. **`InjWF`** (`InstSeq.lean`): Π-injectivity, sort injectivity,
   `sort ≢ pi`, and injectivity of inductive-type spines with
   `spine ≢ pi`, for the full `IsDefEq`, in well-formed contexts. It is a
   hypothesis of uniqueness of types and of subject reduction for beta and
   projection reduction (`Replays.unique`, `Replays.beta_sr`,
   `Replays.projIota_sr`), not of `checkDecls_sound` or
   `firstReject_sound`. Version 1 ships with it and item 2 as stated
   hypotheses, as lean4lean leaves the same theorems open. Why it is
   believed: it holds for the fragment without eta, proof irrelevance and
   structure eta (F1, `DefEqT.lean`); both known ways the rules made it
   false are fixed and the attacks are blocked given it (`attack_typed`,
   `attack_blocked`; "The judgment collapses"); no other counterexample
   was found when iota, projections, structure eta, literals, quotients
   and binder congruence were re-examined. Why it is not proved: the
   induction on consuming steps does not close (`defEqP_untypedBeta`),
   confluence of untyped reduction cannot give it (`isDefEq_not_pconv`),
   and normalization, the route left, is months of research that would
   not reach the theory with `Eq` ("F2: the route").
2. **`ProjInstOK env U U' ls`** (`Substitution.lean`): in every context,
   for each projection whose structure's sort is not `alwaysZero` but
   becomes so after instantiating the levels with `ls`, the field types
   the `proj` rule needs (`projWalk`'s `needs`) are propositions after
   instantiation, and likewise the declared field types that `projIota`
   asks about. It is a hypothesis of `HasType.instL` and of subject
   reduction for delta (`HasType.delta_sr`). Why it is believed: in a
   replayed environment each field's sort is `≤` the structure's level
   (`FieldsOK`), so it should follow from sort injectivity in the contexts
   binder congruence reaches; `InjWF` alone does not give it, since
   `ProjInstOK` quantifies over every context, not only well-formed ones.

**Trusted base**

3. **Basalt's kernel**, which checked every proof here, and `checker2` and
   `export::replay`, which re-check the exports. The proofs use the
   standard axioms only (`propext`, `Quot.sound`, `Classical.choice`).
4. **The converter** (`selfcheck/src/lib.rs`) translates an export into
   the formal syntax faithfully. For `decide` on the corpus a bug there
   would only make the comparison meaningless; for a verdict of
   `basalt-refcheck` on a real export it decides which declarations are
   checked. Its Basalt source and the data `refcheck` loads are built by
   the same code (`selfcheck::Data`).
5. **The extractor and its runtime**, for `basalt-refcheck`:
   `extract/src/lib.rs` translates the definitions the kernel checked
   faithfully, together with `refcheck/src/rt.rs` (thunks, application,
   constructors, the memo, the sixteen operations on numbers) and the
   loader in `refcheck/src/lib.rs`; and `rustc` compiles the generated
   code correctly. Why: the translation is mechanical; CI regenerates
   `extracted.rs` and requires it byte-identical; the extracted checker
   gives the verdict `decide` proves on every corpus file. The elaborator
   is not trusted: the extractor reads what the kernel accepted. The list
   of axioms after the verdict, and `--strict`, come from
   `refcheck/src/axioms.rs`: ordinary Rust, which uses `basalt-export` and
   the Rust kernel to recognize the three standard axioms.
6. **`num-bigint`** computes the accelerated operations correctly, as the
   kernels already trust it (DESIGN.md §1).

**Not proved**

- **Consistency of the judgment.** It was inconsistent before each of
  three fixes ("The judgment collapses", "Typed reductions"). Whether it is
  consistent with all three needs a model, which so far covers files of
  definitions ("Consistency, first stage"). The soundness theorem
  holds either way, which is why it cannot detect a too-permissive
  judgment.
- **That the Rust kernel and `checker2` implement the reference
  checker**; they are compared with it on the corpus and real exports.
  Agreement of the rules with DESIGN.md is by inspection: each rule cites
  its section.
- **Subject reduction for iota** (the missing pieces are under "Iota and
  projection reduction") and **that restoration preserves typing**: the
  admission rule re-checks the restored constants (`NestedGenOK`,
  `restored`), as the kernel does; what is proved about the translation
  is `restore_iota`.
- **That the string gate (`strOn`) implies a literal's expansion has
  type `String`**: the reference checker checks it per literal.
- **That `kernel/src/nat.rs` and `checker2/src/nat.rs` implement the gate
  of `NatOp.eval_sound`**, or that the kernels' big-integer arithmetic
  agrees with Basalt's `Nat` functions (the corpus compares them).
- **Completeness** of the reference checker (incomplete level test; at
  most 32 auxiliary types per nested block, `AUX_RECS`), and the
  extracted checker's reach ("The extracted checker").

## Not formalized yet

The axiom report (EXPORT.md §8.2), and reducibility hints (they cannot
change a verdict).

## Basalt findings

- `decide` can succeed in the elaborator and fail in the kernel, whose
  recursion budget (4000, DESIGN.md §7a) is far below the elaborator's
  (20000); the reference checker met it on nested evaluation
  (`nat_arith`, fixed; `nat_accel_user_add`, still blocked).
- The kernel's `Expr` equality (`expr_eq`) had no memo for pairs of
  shared nodes, so cache lookups walked separately built equal terms as
  trees (fixed after 1.0: it remembers the pairs it met).
- The Prelude's `Nat` operations are the same `Nat.rec` loops as the
  reference bodies (DESIGN.md §9a), so their equations hold by `rfl` and
  the kernel evaluates them with big integers inside `decide`; the
  acceleration proof relies on both.
