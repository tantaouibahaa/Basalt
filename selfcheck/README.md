# selfcheck: Basalt's type theory in Basalt

This directory is self-verification milestone 2b (PHASE2.md,
"Self-verification (MetaCoq-style)"): the core type theory (first
milestone), inductive types, projections and quotients (second), Nat
literal acceleration as a theorem and string literals (third), and nested
inductive types (fourth). It contains:

- `Selfcheck/Syntax.lean`: universe levels and de Bruijn terms, mirroring
  the export format (EXPORT.md §3–§4), with lifting, instantiation and
  universe instantiation.
- `Selfcheck/Typing.lean`: environments (constants with their kind:
  axiom, definition, theorem, opaque, inductive type, constructor,
  recursor with its iota rules, quotient constant), local contexts, and
  the typing judgment `HasType` and definitional equality `IsDefEq` as
  mutually inductive relations.
- `Selfcheck/Decls.lean`: declarations (`AX`/`DEF`/`THM`/`OPQ`/`IND`/`QUOT`),
  the admission checks for inductive blocks and the recursors they
  generate, and `QUOT`.
- `Selfcheck/Nested.lean`: nested inductive types: elimination
  (`elimNested`), restoration (`restore`, `nestedEnv`), the admission rule
  (`NestedOK`), then what replay checks for each declaration (`DeclOK`)
  and replaying a list of them (`Replays`).
- `Selfcheck/Strings.lean`: the gate for string literals (DESIGN.md §9b):
  the shapes `List`, `Nat.isValidChar`, `Char` and `String` must have.
- `Selfcheck/NatOps.lean`: the sixteen accelerated Nat operations
  (DESIGN.md §9a): their reference bodies as terms, the gate that enables
  each one, and their evaluation on numbers (`NatOp.eval`).
- `Selfcheck/Checker.lean`: a reference checker, an executable function
  over these terms (inference, weak head normalization with Nat
  acceleration, and definitional equality with fuel, then declarations,
  inductive blocks and `QUOT`).
- `Selfcheck/NatSound.lean`: acceleration is derivable: each operation,
  evaluated on literals, is definitionally equal to its result by delta,
  beta, iota and the literal rules (`NatOp.eval_sound`).
- `Selfcheck/Lemmas.lean`, `Selfcheck/SoundCore.lean`, `Selfcheck/Sound.lean`:
  the proof that the reference checker is sound against the judgment
  (helper lemmas; one level of inference, `whnf` (including acceleration,
  `natStep_sound`) and `isDefEq`; declarations, nested blocks included).
- `Selfcheck/NestedSound.lean`: restoration preserves the iota rules
  (`restore_iota`).
- `Selfcheck/Chunks.lean`: deciding a long file in parts (`envAfter`,
  `checkDecls_env`, `accepts_append`), which the corpus uses for the
  Prelude and `corpus/Nested.lean` (see "Corpus results").
- The metatheory of the judgment (see "Metatheory" below):
  `Selfcheck/Subst.lean` (the algebra of lifting, instantiation and
  universe instantiation), `Selfcheck/Weakening.lean` (context and
  environment weakening), `Selfcheck/Substitution.lean` (substitution and
  universe instantiation), `Selfcheck/CtxConv.lean` (context conversion),
  `Selfcheck/Inversion.lean` (inversion and the subject reduction steps
  that do not need confluence), `Selfcheck/Metatheory.lean` (replay
  only extends the environment), `Selfcheck/Closed.lean` (typed terms are
  closed, and replayed environments are closed), `Selfcheck/ParRed.lean`
  (parallel reduction, with weakening and substitution),
  `Selfcheck/Confluence.lean` (complete developments, the triangle,
  confluence and Church–Rosser, injectivity) and
  `Selfcheck/Injectivity.lean` (the untyped fragment of `IsDefEq` is the
  convertibility of parallel reduction; `PiInj` refuted in ill-formed
  contexts), `Selfcheck/Ortho.lean` (replayed environments are
  orthogonal, so confluence holds in them unconditionally),
  `Selfcheck/SubjectReduction.lean` (subject reduction for delta;
  injectivity of inductive-type and constructor spines), and the
  consequences of injectivity of the full judgment (see "Injectivity of
  the full judgment"): `Selfcheck/InstSeq.lean` (the hypothesis `InjWF`
  and the definitions), `Selfcheck/Congr.lean` (instantiation respects
  definitional equality), `Selfcheck/Walk.lean` (walking a constructor's
  type is an instantiation), `Selfcheck/Obstruction.lean` (why
  confluence of untyped reduction cannot give injectivity),
  `Selfcheck/Unique.lean` (uniqueness of types),
  `Selfcheck/ProjIota.lean` (subject reduction for projection reduction),
  `Selfcheck/CtorShape.lean` (the shape of structures in replayed
  environments) and `Selfcheck/InjReplay.lean` (the results in replayed
  environments); `Selfcheck/DefEqT.lean`, the first fragment of
  injectivity, and `Selfcheck/DefEqP.lean`, the second one and why its
  planned proof does not go through (see "Injectivity fragment by
  fragment" and "F2: the route");
  and `Selfcheck/Collapse.lean`, the record of how
  `IsDefEq` related every two terms while beta was untyped, and of why
  typed beta stops it (see "The judgment collapsed under untyped
  beta"); and `tests/NestedCollapse.lean`, the record of how the untyped
  iota of an auxiliary recursor made the judgment inconsistent, and of
  why typing it stops that (see "The judgment collapsed through
  auxiliary recursors").
- `src/lib.rs` (`selfcheck::convert`, and the `selfcheck-convert` binary):
  converts an export file into Basalt source in the formal syntax.
- `tests/metatheory.rs`: the metatheory round trips through both
  kernels.
- `tests/selfcheck.rs`: the formalization round trips through both kernels,
  and the reference checker, *evaluated inside Basalt by `decide`*, agrees
  with `checker2` on a corpus; it also runs `tests/NestedCollapse.lean`.
- `corpus/`: Basalt files for the corpus (core features, and nested
  inductive types in `Nested.lean`; other inductive types come from
  `checker2`'s cases and the Prelude); `tests/nested/`: nested export
  cases generated with `checker2`'s test builder.

Everything here is checked by Basalt's kernel and, after export, by
`export::replay` and `checker2`, with the standard axioms only
(`propext`, `Quot.sound`, `Classical.choice`; no `sorry`, no new
axioms).

## What is proved

```lean
theorem Selfcheck.checkDecls_sound (n : Nat) (env : Env) (ds : List Decl) (env' : Env) :
    checkDecls n env ds = .some env' → Replays env ds env'

theorem Selfcheck.checkDecls_valid {n : Nat} {env : Env} {ds : List Decl} :
    accepts n env ds = true → Replays env ds ((checkDecls n env ds).getD .nil)
```

If the reference checker, run with any fuel `n`, accepts a list of
declarations and builds `env'`, then replaying them from `env` is valid in
the formalized type theory and builds `env'`: for each declaration in turn,
`DeclOK env d env'` holds. For `AX`…`OPQ` that is: the name is fresh, the
type is a type, the value has that type, and a theorem's type is a
proposition. For `IND` it is `IndOK` (below), and the environment grows by
the constants `blockEnv` generates from the block's witnesses. For an
`IND` line under `FEAT nested-inductive` (`Decl.nind`) it is `IndOK` when
the elimination finds no nested occurrence, and `NestedOK` (below)
otherwise, with the environment growing by the restored constants
(`nestedEnv`). For `QUOT` it is `QuotOK`.

`Replays` is relational (`DeclOK env d env'`) because what an inductive
block adds depends on witnesses (the types' indices, each constructor's
parameter and field telescope, which fields are recursive) that the
checker finds by reduction: the recursor is a *function* of those
witnesses (`BlockD.recType`, `BlockD.ruleOf`), and `IndOK` states that the
witnesses describe the declared block. The checker computes the witnesses
and calls the same functions, so "the recursor the checker generates is
the one the rules require" holds by construction; what is proved is that
the witnesses it finds satisfy `IndOK`.

The proof goes one level of the checker at a time. The checker's three
procedures are the fields of a structure `Fns`, and `step` builds one level
from the previous one, so `Sound r` (everything `r` infers is a type,
everything its `whnf` returns is definitionally equal, everything its
`isDefEq` accepts is definitionally equal) is preserved by `step`
(`fns_sound`); `step` also takes the checker that lazy delta's
same-head shortcut uses (`shortcut`, a fixed number of levels of the
same construction, sound by the same induction: `shortcut_sound`), and
the optimizations are proved inside this induction (`lazyDelta_sound`,
`unfoldHead_sound`, `quickType_sound`, `numArg_sound`,
`Env.findC_eq`), so `checkDecls_sound` has no new hypotheses. The
declaration checks are then proved against `Sound`
(`checkInd_sound`, `checkNested_sound`, `checkQuot_sound`, `checkDecl_sound`). The proof uses no
metatheory of the judgment (no weakening, substitution lemma, subject
reduction or confluence): every step the checker takes is an instance of a
rule.

### Nat acceleration is a theorem

The judgment has no rule for big-number arithmetic: the only Nat rules are
`lit 0 ≡ Nat.zero` and `lit (n+1) ≡ Nat.succ (lit n)`. Acceleration
(DESIGN.md §9a) is instead proved admissible:

```lean
theorem Selfcheck.NatOp.eval_sound {op : NatOp} (h : accelOn env op = true)
    {ns : List Nat} {v : Expr} (he : NatOp.eval op ns = .some v) :
    IsDefEq env U Γ (Expr.apps (.const (NatOp.const op) .nil) (List.map Expr.lit ns)) v
```

`NatOp.eval` computes the sixteen operations (`add`, `pred`, `sub`, `mul`,
`pow`, `beq`, `ble`, `mod`, `div`, `gcd`, `log2`, `land`, `lor`, `xor`,
`shiftLeft`, `shiftRight`) on numbers with Basalt's own `Nat` functions
(the Prelude's, which the kernel evaluates with big integers), giving a
literal or `Bool.true`/`Bool.false`; it is defined only at the
operation's exact arity, and for `pow`/`shiftLeft` only up to exponent
2^24, as in the kernel. `accelOn env op` is the gate of
`checker2/src/nat.rs` (`maybe_enable`): `Nat` has the standard shape; the
operation and every operation its body mentions (`NatOp.closure`) are
definitions without universe parameters whose values are *exactly* the
reference bodies (`NatOps.lean`, written out from DESIGN.md §9a); and
`Bool` has the standard shape when a body mentions it. It also checks
that `Nat.rec` and `Bool.rec` have the generated recursor info, types and
iota rules (binder types included), which holds in every valid replay,
and that each operation's constant has its reference type (`NatOp.type`),
which holds for the Prelude and the corpus; `checker2` does not check the
last, and an environment that failed it would only lose acceleration, not
change a verdict. Beta is typed, so the derivation types every argument it
contracts, which is what these checks are for.

The proof is by induction, following the reference bodies: each body is a
`Nat.rec` loop (on the second argument for `add`, `sub`, `mul`, `pow`; on
a fuel argument for `mod`, `div`, `gcd`, `log2` and the bitwise
operations), and each step is one delta, beta and iota step plus
`litSucc`; each beta step comes with the typing of its argument (literals,
the motives, the reference bodies' minors and the recursive calls:
`recT`, `iteT` and the `_ty` lemmas). The Prelude defines its `Nat` operations by the same loops, so
every step of the induction closes by `rfl`: no arithmetic lemma is
needed, and the theorem relates the formal terms to Basalt's `Nat`
functions directly. Where the reference uses fuel (`mod`, `div`, `gcd`,
`log2`, bitwise), the theorem is about the fuelled definition the export
contains, not about a mathematical `mod`; the Prelude's functions are the
same fuelled loops.

The checker calls the evaluator in `whnf` (`natStep`, before any other
reduction of an application): when the head is an enabled operation and
every argument's weak head normal form is a numeral (`lit n`,
`Nat.zero`, or `Nat.succ` of a numeral), the result is
`NatOp.eval`'s; `natStep_sound` derives that from `NatOp.eval_sound`.
`Nat.succ` of a numeral becomes a literal, but, unlike the kernel, the
argument of `Nat.succ` is not reduced first (without a `whnf` cache that
would make a chain `Nat.add (… (Nat.add c 1) …) 1` exponential); a
literal is compared with `Nat.succ x` by comparing its predecessor with
`x`.

**What this says about the Rust kernels.** Nothing directly: the kernels
are not proved to implement the reference checker (see "What is
assumed, and what is not proved"). What it does show is that the
*design* is sound: an export checker that accelerates exactly these
sixteen operations under this gate, with big integers computing what
`NatOp.eval` computes, only
concludes definitional equalities that the unaccelerated rules derive.
So acceleration adds no theory, and a disagreement between a kernel's
arithmetic and unfolding is a kernel bug, not a design question. The
proof covers the gate as written in `checker2/src/nat.rs`; it does not
check that `kernel/src/nat.rs` and `checker2/src/nat.rs` implement it, nor
that GMP and Basalt's `Nat` agree (the corpus compares them).

### String literals

`Expr.str s` is the kernel's string literal (DESIGN.md §9b), a list of
code points. The judgment treats it as an abbreviation of its expansion
`strExpand s` = `String.mk [Char.mk c₁ (Eq.refl.{1} Bool Bool.true), …]`
built with `List.cons.{0} Char`/`List.nil.{0} Char`: `IsDefEq.strLit`
relates the two, and `HasType.str` gives the literal the types of its
expansion. The kernel's rule `"s" : String` is not taken as an axiom:
the reference checker types a literal as `String` only when the gate
holds (`strOn`: `Nat`, `Bool`, `Eq`, an accelerated `Nat.ble`, and
`List`, `Nat.isValidChar`, `Char`, `String` exactly as in
`kernel/src/string.rs`), every code point is a Unicode scalar value, and
it *checks* that the expansion has type `String` (each `Eq.refl` proves
`Nat.isValidChar c` by evaluation). Whether the gate alone implies that
typing is not proved, only checked per literal. `whnf` leaves a literal
alone; iota and projections expand it first (`toCtor`, `strCtor`), and
`isDefEq` compares two literals by their code points and a literal with
anything else through its expansion, as the kernel does. Soundness is
`strCtor_sound` and the `str` cases of `stepInfer_sound`,
`toCtor_sound` and `defEqCore_sound`.

The export format's `ET` has Lean 4's semantics (EXPORT.md §7.2), which
both kernels report as `UNSUPPORTED`, so no export contains the kernel's
literals and the converter still stops at `ET`. `tests/StringLiterals.lean`
exercises the checker on declarations written in the formal syntax
instead: `"hi"` equals its expansion and itself through it, `String.data
"hi"` reduces, U+10FFFF is accepted, and `"hi" = "hj"`, a surrogate code
point and a literal without `String` are rejected; the verdicts are
proved by `decide` and re-checked by both kernels.

On the corpus, the test proves `accepts F .nil decls = true` (or
`firstReject F .nil decls 0 = .some k`) by `decide` and then derives, for
each accepted file, `Replays .nil decls (...)` as a Basalt theorem, which
both kernels re-check.

### Metatheory

The first metatheory milestone: the structural lemmas of the judgment,
proved for every rule, including those with typing premises (eta, proof
irrelevance, typed iota, projections, projection reduction, structure eta,
the literal and quotient rules). `HasType` and `IsDefEq` are proved
together, through their recursor with one lemma per rule (Basalt's
`induction` does not handle mutual inductives).

The de Bruijn algebra (`Subst.lean`): lifting composes and commutes with
lifting (`Expr.liftN_liftN`, `Expr.liftN_liftN_comm`), instantiation
cancels a lift (`Expr.instN_lift_cancel`) and commutes with lifting and
with instantiation (`Expr.liftN_instN`, `Expr.instN_liftN_comm`,
`Expr.instN_instN`: `(e[t/j])[s/k+j] = (e[s/k+j+1])[t[s/k]/j]`); closed
terms (`Expr.closedN`) are fixed by both; universe instantiation commutes
with all of them and with itself (`Expr.instL_instL`, `Expr.instL_liftN`,
`Expr.instL_instN`), and preserves level equivalence and well-formedness
(`Level.equiv_inst`, `Level.wf_inst`); the auxiliary functions of the
rules (`instParams`, `projWalk`, `iotaArgs`, `projs`, `strExpand`)
commute with the three operations.

```lean
-- Context weakening: insert locals anywhere (CtxLift n k Γ Γ' : Γ' is Γ
-- with n locals inserted below its k innermost ones, which are lifted).
theorem HasType.weaken (hc : Env.Closed env) (h : HasType env U Γ e T) :
    ∀ n k Γ', CtxLift n k Γ Γ' → HasType env U Γ' (Expr.liftN n k e) (Expr.liftN n k T)
theorem IsDefEq.weaken  -- likewise
theorem HasType.weaken_insert (hc : Env.Closed env) (Ξ : Ctx) (h : HasType env U (Δ ++ Γ) e T) :
    HasType env U (liftCtx (List.length Ξ) Δ ++ (Ξ ++ Γ))
      (Expr.liftN (List.length Ξ) (List.length Δ) e) (Expr.liftN (List.length Ξ) (List.length Δ) T)

-- Environment weakening (Env.Extends env env': every constant of env is in
-- env' with the same info).
theorem HasType.extend (hx : Env.Extends env env') : HasType env U Γ e T → HasType env' U Γ e T
theorem IsDefEq.extend  -- likewise
theorem Replays.extends (h : Replays env ds env') : Env.Extends env env'
theorem Replays.hasType (h : Replays env ds env') : HasType env U Γ e T → HasType env' U Γ e T

-- Substitution, under any suffix (CtxInst a A Γ0 k Γ Γ': Γ has x : A, or
-- x : A := a, below k locals; Γ' is Γ with x instantiated by a).
theorem HasType.subst (hc : Env.Closed env) (ha : HasType env U Γ0 a A) (h : HasType env U Γ e T) :
    ∀ k Γ', CtxInst a A Γ0 k Γ Γ' → HasType env U Γ' (Expr.instN a k e) (Expr.instN a k T)
theorem IsDefEq.subst  -- likewise
theorem HasType.subst1 (hc : Env.Closed env) (hb : HasType env U (⟨A, none⟩ :: Γ) b B)
    (ha : HasType env U Γ a A) : HasType env U Γ (Expr.inst b a) (Expr.inst B a)
theorem HasType.subst_suffix (hc : Env.Closed env) (hb : HasType env U (Δ ++ ⟨A, none⟩ :: Γ) b B)
    (ha : HasType env U Γ a A) :
    HasType env U (instCtxN a Δ ++ Γ) (Expr.instN a (List.length Δ) b) (Expr.instN a (List.length Δ) B)
theorem HasType.subst1_let  -- the same for x : A := a

-- Universe instantiation, given ProjInstOK (below).
theorem HasType.instL (hls : Level.allWf U' ls = true) (hP : ProjInstOK env U U' ls)
    (h : HasType env U Γ e T) :
    HasType env U' (instCtx ls Γ) (Expr.instL ls e) (Expr.instL ls T)
theorem IsDefEq.instL  -- likewise

-- Context conversion (CtxConv: pointwise definitionally equal locals).
theorem HasType.ctxConv (hc : Env.Closed env) (h : HasType env U Γ e T) :
    ∀ Δ, CtxConv env U Γ Δ → HasType env U Δ e T
theorem IsDefEq.ctxConv  -- likewise

-- Inversion: Gen env U Γ e T decomposes e by its head, up to conversion of T
-- (HasType.inv_app, inv_lam, inv_pi, inv_letE, ... for each shape).
theorem HasType.gen (h : HasType env U Γ e T) : Gen env U Γ e T

-- Subject reduction for zeta, and for beta given Π-injectivity.
theorem HasType.zeta_sr (hc : Env.Closed env) (h : HasType env U Γ (.letE X v b) T) :
    HasType env U Γ (Expr.inst b v) T
theorem HasType.beta_sr (hc : Env.Closed env) (hpi : PiInj env U)
    (h : HasType env U Γ (.app (.lam A b) a) T) : HasType env U Γ (Expr.inst b a) T

-- Subject reduction for delta (SubjectReduction.lean): in a replayed
-- environment every value has its constant's type (Env.ValsTyped), so
-- the unfolding has the constant's type, in every context, given the
-- hypothesis of universe instantiation for the constant's levels.
theorem Replays.valsTyped_nil (h : Replays .nil ds env') : Env.ValsTyped env'
theorem HasType.delta_sr (hc : Env.Closed env) (hV : Env.ValsTyped env)
    (hf : Env.find env c = .some ci) (hv : ci.value = .some v) (hP : ProjInstOK env ci.lparams U ls)
    (h : HasType env U Γ (.const c ls) T) : HasType env U Γ (Expr.instL ls v) T
theorem HasType.delta_sr_replay (hr : Replays .nil ds env) (hf : Env.find env c = .some ci)
    (hv : ci.value = .some v) (hP : ProjInstOK env ci.lparams U ls)
    (h : HasType env U Γ (.const c ls) T) : HasType env U Γ (Expr.instL ls v) T
```

**Hypotheses, and what they say about the rules.** No rule was changed.

- `Env.Closed env`: every constant's type, value and iota right-hand
  sides are closed terms. Context weakening and substitution need it (a
  constant whose type is `bvar 0` would make the lemmas false: lifting
  does not touch the constant, but its type mentions a local). It holds
  for every replayed environment (`Closed.lean`):

  ```lean
  theorem HasType.closed (h : HasType env U Γ e T) : Expr.closedN (List.length Γ) e = true
  theorem Replays.closed (h : Replays env ds env') (hc : Env.Closed env) : Env.Closed env'
  theorem Replays.closed_nil (h : Replays .nil ds env') : Env.Closed env'
  ```

  `AX`…`OPQ` follow from `HasType.closed` (for every rule, by the
  recursor). For `IND`, the generated types, constructors, recursor
  types and iota right-hand sides are closed because the block's types
  and constructors are typed in the empty context and `recType`/`ruleOf`
  only abstract over what they build (`IndOK.allClosed`). For nested
  blocks the restored constants are closed because the translation
  (`elimNested`) only introduces auxiliary types `lams pbs (apps
  (const I ls) ds)` built from typed pieces (`elimNested_auxOK`), and
  restoration replaces closed subterms by closed terms
  (`NestedOK.allClosed`). `QUOT` adds four closed constants.
- `ProjInstOK env U U' ls` (universe instantiation): the `proj` rule asks
  for the projected fields to be propositions only when the structure's
  sort `l` satisfies `Level.alwaysZero l`, and that premise is not stable
  under instantiation (`param 0` is not always zero, `zero` is). So an
  instance of the lemma needs, for each projection whose structure becomes
  a proposition only after instantiation, that its fields are
  propositions; `ProjInstOK` asks for exactly that and nothing else. In
  a replayed environment it should follow from `FieldsOK` (each field's
  sort is `≤` the structure's level), but deriving it needs sort
  injectivity (`sort l ≡ sort l'` implies `l ≈ l'`) of the full
  conversion, proof irrelevance included, which confluence does not give
  (see "Confluence" below), and in every context, not only well-formed
  ones, since `ProjInstOK` quantifies over all of them ("Injectivity of
  the full judgment"). A formulation of the premise that is stable under
  instantiation (for example, "unless `l` is never zero, each needed field
  has a sort `≤ l`") would remove the hypothesis, but it changes the rule,
  so it is not done here.
- `PiInj env U` (beta): `pi A B ≡ pi A' B'` implies `A ≡ A'` and
  `B ≡ B'`, in every context. As stated it is too strong:
  `piInj_sortInj_false` (below) shows it fails in an ill-formed context
  unless sort injectivity does. `PiInjWF` asks for it in well-formed
  contexts only (`CtxWF`), which is all `HasType.beta_sr_wf` needs;
  `InjWF` (below) contains it.

### Confluence

`IsDefEq` is untyped conversion closed under symmetry and transitivity,
so `pi A B ≡ pi A' B'` can pass through arbitrary terms; Π-injectivity
(what beta subject reduction needs: inversion gives `fun x : A => b :
pi A B₀` convertible to `pi A' B'`) and sort injectivity (what
`ProjInstOK` needs) are the standard consequences of confluence.

**The plan.**

1. *Parallel reduction* `PRed env L a b` (`ParRed.lean`) over a context
   `L : LCtx = List (Option Expr)` of `let` values (binders push
   `none`): congruence for every former, with levels up to equivalence;
   beta, zeta, zeta-delta, delta, iota, projection reduction, the
   literal and string rules and `Quot.lift`/`Quot.ind`. It is untyped:
   the typing premises of iota and projection reduction are dropped, and
   the redex rules carry *spine premises* (`apps (const c ls) args ⇛ apps
   (const c ls₂) args₂`, so arguments reduce in parallel with the
   contraction). Weakening and substitution (`PRed.lift`, `PRed.subst`,
   `PRed.inst`) need `Env.Closed`.
2. *Complete development* `Dev env L a a*` (`Confluence.lean`): the
   relation contracting every redex of `a` at once, with negative
   premises (`¬AppRedex`, `¬ProjRedex`, `¬DeltaRedex`) on its congruence
   rules. Existence (`Dev.exists`) is by structural induction, deciding
   each redex shape constructively (no classical logic; Basalt's Prelude
   has none). Takahashi's triangle (`PRed.triangle`: `a ⇛ b` and `Dev a
   a*` give `b ⇛ a*`) then gives the diamond, confluence of `⇛*` and
   Church–Rosser for the equivalence `PConv` it generates.
3. *Injectivity*: Π-injectivity, sort injectivity and `sort ≢ pi` for
   `PConv`, and for the untyped fragment of `IsDefEq` (`DefEqU`,
   `Injectivity.lean`), which is exactly `PConv`.
4. *The rules that are not reductions*: function eta, structure eta and
   proof irrelevance. The standard route (lean4lean's
   `Theory/Typing/ChurchRosser.lean`, the only formalization of Lean's
   type theory with these rules) proves Church–Rosser *up to* a
   "normal equality" containing eta and proof irrelevance, under
   well-formed contexts, and leaves Π-injectivity, sort injectivity and
   `sort ≢ pi` for the full system as `sorry`
   (`Theory/Typing/Injectivity.lean`: "important structural theorems
   which we can't prove"); its own reduction of them to typing is open.
   So this step is research, not engineering, and is not done here.

Redexes overlap only through constants (an iota redex whose head
unfolds, a constructor that is a recursor, `Quot.lift` declared as an
ordinary constant), so confluence needs an orthogonality hypothesis on
the environment, `Env.Ortho`: recursors have no value and, once `QUOT`
is declared, are not `Quot.lift`/`Quot.ind`; the constructors iota and
projection reduction fire on have no value and are not redex heads; the
quotient constants have no value and are not recursors. Replay
establishes it (`Ortho.lean`, below), so confluence and the injectivity
of `DefEqU` hold unconditionally in every replayed environment.

**Orthogonality of replayed environments** (`Ortho.lean`).

```lean
structure Env.OrthoInv (env : Env) : Prop where
  value : ∀ c ci v, Env.find env c = .some ci → ci.value = .some v → ci.kind = .defn ∨ ci.kind = .thm
  quot : quotOn env = true →
    (∃ ci, Env.find env WK.quotLift = .some ci ∧ ci.kind = .quot .lift) ∧
    (∃ ci, Env.find env WK.quotInd = .some ci ∧ ci.kind = .quot .ind)
  rules : ∀ c ci ri j rule, Env.find env c = .some ci → ci.kind = .recursor ri →
    List.get? ri.rules j = .some rule →
    ∃ ck, Env.find env rule.ctor = .some ck ∧ ConstKind.inert ck.kind = true  -- inductive type or constructor
theorem Env.OrthoInv.nil : Env.OrthoInv .nil
theorem Env.OrthoInv.ortho (hI : Env.OrthoInv env) : Env.Ortho env
theorem DeclOK.orthoInv (h : DeclOK env d env') (hI : Env.OrthoInv env) : Env.OrthoInv env'
theorem Replays.orthoInv (h : Replays env ds env') (hI : Env.OrthoInv env) : Env.OrthoInv env'
theorem Replays.ortho (h : Replays env ds env') (hI : Env.OrthoInv env) : Env.Ortho env'
theorem Replays.ortho_nil (h : Replays .nil ds env') : Env.Ortho env'
theorem Env.Ortho.nil : Env.Ortho .nil
theorem ortho_not_preserved : ∃ env d env', DeclOK env d env' ∧ Env.Ortho env ∧ ¬ Env.Ortho env'
```

`Replays env ds env' → Env.Ortho env → Env.Ortho env'` is false as
stated, but not because of an overlap in any environment replay builds:
`Env.Ortho` asks only that the constant an iota rule names be inert *if
it is there*, and a later `DEF` may then give that name a value
(`ortho_not_preserved`: a recursor whose rule names an absent constant
41, then `DEF 41`). Replay never builds such a rule, so the proof
carries the stronger `Env.OrthoInv`, which holds for `.nil` and implies
`Env.Ortho`; `Env.Ortho` itself is not changed, and no rule is.

The cases: `AX`…`OPQ` add one constant, with a value only for `DEF` and
`THM`; `QUOT` adds the four quotient constants with their kinds and no
values; an ordinary block adds types, constructors and recursors without
values, and each recursor's rules name the block's constructors
(`BlockD.rulesFor`), which the new environment finds as constructors
because the block's names are distinct (`IndOK.fresh`: a recursor never
shadows a constructor).

Nested blocks are where the auxiliary recursors' rules point elsewhere.
A restored rule for an auxiliary constructor `aux.c` is a rule for the
constructor `J.c` (or, if a table name were reused, the inductive type
`J`) that it copies, and the elimination recorded that `J.c` is a
constructor of the environment when it was copied (`AuxOK`, from
`copyCtors`), so it still is. The rules of `T.rec_k` and of `J.rec`
thus fire on the same constants `J.c`, but they are different redex
heads (`T.rec_k` is a fresh name), and the major premise `J.c Ds fields`
is inert in both: there is no overlap, and `Env.Ortho` needs no change.
A rule for one of the block's own constructors names a constant that is
not auxiliary; to show the final environment finds it as a constructor,
the proof needs the elimination's bookkeeping: the eliminated block's
types are the line's types followed by one type per auxiliary type, with
the same recursor and constructor names (`elimNested_sigs`, an invariant
of the work queue). So a non-auxiliary constructor is one of the line's
(`own_ctor_line`), every auxiliary recursor's internal name is a
recursor name of the eliminated block (`aux_rec_mem`), hence the
constructor is not renamed by restoration, and neither a renamed
`T.rec_k` (distinct by `NestedOK.fresh`) nor another recursor (distinct
by `IndOK.fresh`) shadows it (`nested_own_found`).

**What is proved.**

```lean
-- ParRed.lean
inductive PRed (env : Env) : LCtx → Expr → Expr → Prop   -- ⇛
theorem PRed.lift (hc : Env.Closed env) (h : PRed env L a b) :
    ∀ k L0 Ξ, L = nones k ++ L0 →
      PRed env (nones k ++ (Ξ ++ L0)) (Expr.liftN |Ξ| k a) (Expr.liftN |Ξ| k b)
theorem PRed.subst (hc : Env.Closed env) (h : PRed env L b b') :
    ∀ k L0, L = nones k ++ (none :: L0) → ∀ a a', PRed env L0 a a' →
      PRed env (nones k ++ L0) (Expr.instN a k b) (Expr.instN a' k b')

-- Confluence.lean
theorem Dev.exists (ho : Env.Ortho env) (e : Expr) (L : LCtx) : ∃ X, Dev env L e X
theorem PRed.triangle (hc : Env.Closed env) (ho : Env.Ortho env) (h : PRed env L a b) :
    ∀ X, Dev env L a X → PRed env L b X
theorem PRed.diamond (hc : Env.Closed env) (ho : Env.Ortho env)
    (h1 : PRed env L a b) (h2 : PRed env L a c) : ∃ d, PRed env L b d ∧ PRed env L c d
theorem PRedStar.confluent (hc : Env.Closed env) (ho : Env.Ortho env) (h1 : PRedStar env L a b) :
    ∀ c, PRedStar env L a c → ∃ d, PRedStar env L b d ∧ PRedStar env L c d
theorem PConv.church_rosser (hc : Env.Closed env) (ho : Env.Ortho env) (h : PConv env L a b) :
    ∃ d, PRedStar env L a d ∧ PRedStar env L b d
theorem PConv.pi_inj (hc) (ho) (h : PConv env L (.pi A b) (.pi A' b')) :
    PConv env L A A' ∧ PConv env (none :: L) b b'
theorem PConv.sort_inj (hc) (ho) (h : PConv env L (.sort l) (.sort l')) : Level.Equiv l l'
theorem PConv.sort_ne_pi (hc) (ho) (h : PConv env L (.sort l) (.pi A b)) : False

-- Injectivity.lean: DefEqU is IsDefEq without eta, proofIrrel and
-- structEta, with untyped iota and projection reduction, plus let
-- congruence; it reads only the let values of the context.
theorem DefEqU.pconv (h : DefEqU env L a b) : PConv env L a b
theorem PConv.defEqU (ho : Env.Ortho env) (h : PConv env L a b) : DefEqU env L a b
theorem DefEqU.pi_inj (hc) (ho) (h : DefEqU env L (.pi A B) (.pi A' B')) :
    DefEqU env L A A' ∧ DefEqU env (none :: L) B B'
theorem DefEqU.sort_inj (hc) (ho) (h : DefEqU env L (.sort l) (.sort l')) : Level.Equiv l l'
theorem DefEqU.sort_ne_pi (hc) (ho) (h : DefEqU env L (.sort l) (.pi A B)) : False
theorem piInj_sortInj_false (hpi : PiInj env U) (hs : SortInj env U) : False
theorem HasType.beta_sr_wf (hc : Env.Closed env) (hpi : PiInjWF env U) (hΓ : CtxWF env U Γ)
    (h : HasType env U Γ (.app (.lam A b) a) T) : HasType env U Γ (Expr.inst b a) T
```

So (a) parallel reduction and (b) its confluence are done, for every
reduction rule of the judgment, under `Env.Closed` and `Env.Ortho`, both
proved for every replayed environment (`Replays.church_rosser`,
`Replays.defEqU_pi_inj`, `Replays.defEqU_sort_inj` state the
consequences without hypotheses). (c) holds for the untyped fragment: any
`IsDefEq` derivation that uses neither eta, nor proof irrelevance, nor
structure eta is a `DefEqU` derivation, and for those Π-injectivity
holds in exactly the form `PiInj` states.

**Where it stops.** For full `IsDefEq` no injectivity is proved, and
`PiInj` as stated (every context) cannot be proved without also
refuting sort injectivity: typing does not require well-formed contexts,
and in `x : Prop := Prop` both `Prop → x` and `Type → x` are proofs of
the proposition `x` (their sorts `imax 1 0` and `imax 2 0` are
equivalent to `0`, and `Prop ≡ x` by zeta-delta), so proof
irrelevance equates them and `PiInj` would equate `Prop` and `Type`
(`piInj_sortInj_false`). Subject reduction only needs the well-formed
case (`PiInjWF`, `HasType.beta_sr_wf`). What follows from injectivity in
well-formed contexts, why the confluence above cannot give it, and the
routes that were evaluated are in "Injectivity of the full judgment"
below.

**Subject reduction for delta** is proved (`HasType.delta_sr`, under
"Metatheory" above): replay checks each value against its constant's
type, and only `DEF`/`THM` add values. Its one hypothesis is
`ProjInstOK` for the constant's levels (universe instantiation), not
injectivity.

**Iota and projection reduction.** What is proved towards them is the
conversion half of constructor inversion, for `DefEqU`:

```lean
-- SubjectReduction.lean: inert heads (inductive types, constructors) stay heads.
theorem PConv.spine_inj (hc) (ho) (hi : Inert env c) (hi' : Inert env c')
    (h : PConv env L (Expr.apps (.const c ls) xs) (Expr.apps (.const c' ls') ys)) :
    c = c' ∧ Level.Equivs ls ls' ∧ PConvs env L xs ys
theorem DefEqU.spine_inj (hc) (ho) (hi : Inert env c) (hi' : Inert env c')
    (h : DefEqU env L (Expr.apps (.const c ls) xs) (Expr.apps (.const c' ls') ys)) :
    c = c' ∧ Level.Equivs ls ls' ∧ List.length xs = List.length ys ∧
      ∀ i x y, List.get? xs i = .some x → List.get? ys i = .some y → DefEqU env L x y
theorem Replays.inert (hr : Replays .nil ds env) (hf : Env.find env c = .some ci)
    (hk : ConstKind.inert ci.kind = true) : Inert env c
```

Subject reduction for iota (`rec params motives minors idx (c ps
fields)` to the rule's reduct) still needs, in a well-formed context:

1. Π-injectivity of `IsDefEq` (`PiInjWF`), to invert the application
   spine against the recursor's type `Π params motives minors indices
   (t : I params indices), motive indices t` and against the
   constructor's type, so that each argument has the telescope's type;
2. injectivity of inductive-type spines for `IsDefEq` (the statement
   above with `IsDefEq` for `DefEqU`), so that the major premise's type `I ps' idx'`
   (from the constructor's type) and the expected `I params idx` give
   `ps ≡ params` and `idx ≡ idx'`;
3. universe instantiation for the recursor's levels (`ProjInstOK`);
4. the typing of the rule (`GenOK.rules`/`NestedGenOK.rules`: left-hand
   side and reduct have a common type over `prefix ++ fields`),
   instantiated by substitution (`HasType.subst`, proved) along the
   telescope;
5. uniqueness of types up to conversion, to identify that common type,
   instantiated, with the redex's type (the redex and the instantiated
   left-hand side differ in `ps`/`idx` only up to conversion).

Projection reduction (`proj S i (c ps fields)` to `fields[i]`) needs 1,
2 and 5 the same way; it is now proved given injectivity
(`HasType.projIota_sr`, below). For iota, 1, 2 and 5 are available given
`InjWF` (`HasType.inv_spine` inverts an application spine against a
constant's telescope, `HasType.unique`), and 4 and substitution are
proved; what is not done is the bookkeeping: a replay invariant that
every recursor's rules have `GenOK`'s typing in the final environment
(through nested restoration), substitution along the rule's telescope,
and 3 (`ProjInstOK`, see below).

### Injectivity of the full judgment

Π-injectivity, sort injectivity, `sort ≢ pi` and injectivity of
inductive-type spines for full `IsDefEq` (proof irrelevance, function eta and structure
eta included) are **not proved**. Until beta was typed they were false:
`IsDefEq` related every two terms ("The judgment collapsed under untyped
beta" below). With typed beta they were still false in an environment
with a nested block through an inductive type that may be a proposition
and has two constructors, until auxiliary recursors took that type's
flag ("The judgment collapsed through auxiliary recursors"). Everything
below that takes `InjWF` as a hypothesis is proved unchanged (the beta
cases take the new premise). What is proved is everything this
development needs from them, with injectivity as one hypothesis, and a
formal reason why the confluence proved above cannot give it.

```lean
-- InstSeq.lean: the hypothesis. DefEqU has all five fields
-- (DefEqU.pi_inj, sort_inj, sort_ne_pi, spine_inj, spine_ne_pi); for IsDefEq it is
-- open (it was false while beta was untyped: Collapse.lean; and in the environment
-- of NestedCollapse.lean while auxiliary iota was untyped). The spine fields are for inductive types:
def IndHead (env : Env) (c : Nat) : Prop :=
  ∃ ci np ni all cs r p, Env.find env c = .some ci ∧ ci.kind = .induct np ni all cs r p
structure InjWF (env : Env) (U : Nat) : Prop where
  pi : ∀ Γ, CtxWF env U Γ → ∀ A B A' B', IsDefEq env U Γ (.pi A B) (.pi A' B') →
    IsDefEq env U Γ A A' ∧ IsDefEq env U (LocalDecl.mk A .none :: Γ) B B'
  sort : ∀ Γ, CtxWF env U Γ → ∀ l l', IsDefEq env U Γ (.sort l) (.sort l') → Level.Equiv l l'
  sortPi : ∀ Γ, CtxWF env U Γ → ∀ l A B, IsDefEq env U Γ (.sort l) (.pi A B) → False
  spine : ∀ Γ, CtxWF env U Γ → ∀ c c' ls ls' xs ys, Inert env c → Inert env c' →
    IndHead env c → IndHead env c' →
    IsDefEq env U Γ (Expr.apps (.const c ls) xs) (Expr.apps (.const c' ls') ys) →
    c = c' ∧ Level.Equivs ls ls' ∧ IsDefEqs env U Γ xs ys
  spinePi : ∀ Γ, CtxWF env U Γ → ∀ c ls xs A B, Inert env c → IndHead env c →
    IsDefEq env U Γ (Expr.apps (.const c ls) xs) (.pi A B) → False

-- Collapse.lean: spine for every inert head, as first stated, is false: the two
-- constructors of `P : Prop` in `orEnv` are equal by proof irrelevance.
theorem injWF_spine_inert_false : ¬ (∀ Γ, CtxWF orEnv 0 Γ → ∀ c c' ls ls' xs ys,
    Inert orEnv c → Inert orEnv c' → IsDefEq orEnv 0 Γ (Expr.apps (.const c ls) xs) (Expr.apps (.const c' ls') ys) →
    c = c' ∧ Level.Equivs ls ls' ∧ IsDefEqs orEnv 0 Γ xs ys)

-- Unique.lean: uniqueness of types, and beta.
theorem HasType.unique (hc : Env.Closed env) (hI : InjWF env U) (hsh : Env.StructShape env)
    (hΓ : CtxWF env U Γ) (h : HasType env U Γ e T) (h' : HasType env U Γ e T') : IsDefEq env U Γ T T'
theorem HasType.beta_sr_inj (hc : Env.Closed env) (hI : InjWF env U) (hΓ : CtxWF env U Γ)
    (h : HasType env U Γ (.app (.lam A b) a) T) : HasType env U Γ (Expr.inst b a) T

-- ProjIota.lean: inverting an application spine against a constant's telescope
-- (its end a spine of an inductive type), and subject reduction for projection reduction.
theorem HasType.inv_spine (hc) (hI : InjWF env U) (hsh : Env.StructShape env) (hΓ : CtxWF env U Γ)
    (hf : Env.find env c = .some ci) (hZ : TeleEnd env ci.type)
    (h : HasType env U Γ (Expr.apps (.const c ls) args) T) :
    List.length ls = ci.lparams ∧
    IsDefEq env U Γ (Expr.instSeqAt 0 args (Expr.instL ls (Expr.telDrop (List.length args) ci.type))) T ∧
    ∀ k x, List.get? args k = .some x → ∃ A B, Expr.telDrop k ci.type = .pi A B ∧
      HasType env U Γ x (Expr.instSeqAt 0 (ltake k args) (Expr.instL ls A))
theorem HasType.projIota_sr (hc) (hI : InjWF env U) (hsh : Env.StructShape env) (hsc : Env.StructCtor env)
    (hΓ : CtxWF env U Γ) (hco : Env.ctorOf env c = .some (S, (np, nf))) (hlen : List.length args = np + nf)
    (ha : List.get? args (np + i) = .some a)
    (h : HasType env U Γ (.proj S i (Expr.apps (.const c ls) args)) T) : HasType env U Γ a T

-- Congr.lean: instantiating with definitionally equal terms and equivalent levels.
theorem IsDefEq.instSeq_congr (hc : Env.Closed env) (hl : Level.Equivs ls ls') (ha : IsDefEqs env U Γ as as') :
    ∀ X Δ, IsDefEq env U (Δ ++ Γ) (Expr.instSeqAt |Δ| as (Expr.instL ls X)) (Expr.instSeqAt |Δ| as' (Expr.instL ls' X))

-- Obstruction.lean: in a closed, orthogonal environment shaped like `Or`.
theorem isDefEq_not_pconv : ∃ a b, IsDefEq orEnv 0 .nil a b ∧ ¬ PConv orEnv .nil a b ∧
    PRedStar orEnv .nil a (.sort .zero) ∧ PRedStar orEnv .nil b (.sort (.succ .zero))

-- CtorShape.lean, InjReplay.lean: replay gives the side conditions.
theorem Replays.structShape (hr : Replays .nil ds env) : Env.StructShape env
theorem Replays.structCtor (hr : Replays .nil ds env) : Env.StructCtor env
theorem Replays.unique (hr : Replays .nil ds env) (hI : InjWF env U) (hΓ : CtxWF env U Γ)
    (h : HasType env U Γ e T) (h' : HasType env U Γ e T') : IsDefEq env U Γ T T'
theorem Replays.beta_sr (hr) (hI : InjWF env U) (hΓ : CtxWF env U Γ)
    (h : HasType env U Γ (.app (.lam A b) a) T) : HasType env U Γ (Expr.inst b a) T
theorem Replays.projIota_sr (hr) (hI : InjWF env U) (hΓ : CtxWF env U Γ) ... -- as projIota_sr
theorem DefEqU.spine_ne_pi (hc) (ho) (hi : Inert env c)
    (h : DefEqU env L (Expr.apps (.const c ls) xs) (.pi A B)) : False
```

**Uniqueness** goes by induction on the first derivation, inverting the
second (`HasType.gen`). Application uses Π-injectivity and substitution,
`pi` sort injectivity, `let` substitution for a `let`-bound local. The
projection case is the only delicate one: both derivations give the
structure's spine, `e : S.{ls} ps` and `e : S.{ls'} ps'`, so spine
injectivity gives `ls ≈ ls'` and `ps ≡ ps'`, and the field types are
then compared by congruence, not by Π-injectivity. Walking the
constructor's type (`instParams`, then `projWalk`) instantiates one fixed
part of it, the field's domain, with the parameters and the projections
of the earlier fields (`instParams_seq`, `projWalk_seq`), as long as the
telescope does not end in a variable (`Env.StructShape`), and
instantiation respects definitional equality and level equivalence
(`IsDefEq.instSeq_congr`, by induction on a size in which a `let`-bound
variable weighs its value, so that the `let` case can go through
`zeta`, since `IsDefEq` has no `let` congruence). Walking with
Π-injectivity instead does not work: the field types of a proposition
may depend on data fields whose projections are untyped, so substitution
does not apply to them.

**Projection reduction.** `proj S i (c ps fields) : T` inverts to `c ps
fields : S.{ls} ps'`, and the field type `T₀ ≡ T` is the walk of the
constructor's type with `ps'` and the projections `proj S j (c ps
fields)` for `j < i`. Inverting the spine `c ps fields` against the
constructor's telescope (`HasType.inv_spine`: Π-injectivity and
uniqueness at each argument, `spine ≢ pi` at the end) types `fields[i]`
by the same domain instantiated with `ps` and the earlier fields, and
gives `S.{lv[ls₀]} ps ≡ S.{ls} ps'`, so spine injectivity relates the
levels and parameters. The two instantiations then agree by
`IsDefEq.instSeq_congr` once each projection is replaced by its field:
if the field type mentions field `j`, the walk needs `j` (its `needs`
contain everything later fields depend on), so `proj S j (c ps fields)`
is typed and `IsDefEq.projIota` applies even for a proposition; if it
does not, the two instantiations are syntactically equal. The side
conditions on the environment (`Env.StructShape`: structures are inert
and their constructors' telescopes do not end in a variable;
`Env.StructCtor`: a structure's only constructor has type `Π params,
Π fields, S.{lv} params`) are proved for every replayed environment,
nested blocks included (`Replays.structShape`, `Replays.structCtor`,
through replay invariants in the style of `Env.OrthoInv`).

**The routes to injectivity, and where each stops.**

1. *Induction on derivation height* (the idea recorded in the previous
   version of this file: Π-injectivity, sort injectivity, `sort ≢ pi`
   and "no sort or Π-type is a proof" together, since `proofIrrel`'s
   typing premises are strict subderivations). It handles a `proofIrrel`
   step between two Π-types or sorts. But `pi A B ≡ pi A' B'` is a chain
   through arbitrary terms (`trans`), and its `proofIrrel` steps relate
   proofs that are only *convertible* to Π-types or sorts. To use the
   induction on them one needs "a proof that reduces to a sort makes a
   sort a proof", which is subject reduction for the steps of the chain,
   and subject reduction does not respect height: `(fun x => b) a : T`
   gives `b[a] : T` by substitution (`HasType.subst`), which copies the
   derivation of `a` at every occurrence of `x`. Uniqueness has the same
   defect (its application case builds `B[a] ≡ B'[a]` by substitution).
   So the measure does not decrease where the induction needs it, and a
   height-indexed uniqueness lemma does not close the step; a measure
   that bounds substitution is what normalization proofs provide.
2. *Church–Rosser modulo proof irrelevance and eta on the parallel
   reduction proved above* (lean4lean's route): refuted by
   `isDefEq_not_pconv`. With `P : Prop` with constructors `k1`, `k2`
   (like `Or`), `P.rec M Prop Type k1` and `P.rec M Prop Type k2` are
   definitionally equal (`k1 ≡ k2` by proof irrelevance, and congruence
   is untyped), while parallel reduction, whose iota is untyped, takes
   them to `Prop` and `Type`; so no relation generated by `⇛` and
   preserving sorts contains `IsDefEq`. The reduction has to leave out
   iota and projection reduction on propositions (as `IsDefEq` does
   unless the redex is typed), and they join proof irrelevance, eta and
   structure eta as typed steps. It has to leave out untyped beta too
   (`defEqP_untypedBeta`, see "F2: the route"), so every consuming step
   of the reduction keeps its typing premise. This was first thought to
   leave a smaller untyped reduction whose confluence is engineering; it
   does not: with typed beta, already the confluence of the reduction
   needs subject reduction (a redex whose argument the other step
   reduces must still have a typed argument), and so does commuting the
   typed steps with it: from `h ≡ h'` by proof irrelevance and `h ⇛ h₁`
   one needs `h₁` to be a proof of the same proposition. Subject
   reduction needs Π- and spine injectivity (`beta_sr_inj`,
   `projIota_sr` take them as hypotheses). The circle closes only with
   an induction that both the confluence and the subject reduction
   respect, which is the open part; "F2: the route" shows that counting
   consuming steps is not such an induction.
3. *Erasure* (proofs to one irrelevant constant, β/δ/ι/ζ plus η on the
   erased terms): erasure is defined by typing, the middle terms of a
   `trans` chain are untyped, and "the erasure of a redex reduces to the
   erasure of its reduct" is subject reduction again. Iota for
   propositions with large elimination (`Eq.rec`, `Acc.rec`, `And.rec`)
   also needs erased rules that recover the constructor's fields from the
   indices, which is spine injectivity. Same circle, moved.
4. *A logical relation or model.* A semantic model (sets and levels;
   Phase 3 here) gives consistency, not injectivity: injectivity is about
   derivable equalities of syntax, so a model would have to recover
   syntax up to `IsDefEq`, which is a term model, that is route 3. A
   Kripke logical relation over typed terms (as for Martin-Löf type
   theory with typed conversion) proves injectivity through
   normalization; for this theory (impredicative `Prop` with proof
   irrelevance, large elimination of subsingletons, structure eta,
   quotients) that is a normalization proof, which no formalization of
   Lean's theory has (lean4lean leaves the same theorems as `sorry`;
   MetaCoq's PCUIC has neither proof irrelevance nor definitional
   structure eta).

**Chosen route.** Prove everything downstream of injectivity, with
injectivity as the single hypothesis `InjWF`, so that the open problem is
exactly `InjWF` and the rest of subject reduction does not wait for it;
and record the obstruction formally. `InjWF` is stated for well-formed
contexts, which is all its uses need.

**Findings about the rules.** Untyped beta made the judgment collapse,
and beta is now typed: see "The judgment collapsed under untyped beta"
below. So did the untyped iota of auxiliary recursors, which is now
typed when their external inductive type may be a proposition: see "The
judgment collapsed through auxiliary recursors". The two points recorded
here before those findings stand.

- `IsDefEq.lam` and `IsDefEq.pi` compare bodies under the left-hand
  binder type, which nothing requires to be a type, so the subderivations
  of an `IsDefEq` derivation need not have well-formed contexts (those of
  `HasType` do). An inductive proof of injectivity therefore has to run
  over contexts whose `let` values have their types but whose binder
  types are arbitrary; every rule preserves that class, and no
  counterexample to injectivity is known in it (variables without values
  do not reduce, so they cannot make a sort a proof). A typing premise on
  binder congruence would make `CtxWF` itself an invariant; nothing here
  needed it.
- `ProjInstOK` quantifies over every context (universe instantiation goes
  through the same binder congruences), so `InjWF` does not discharge it:
  that needs injectivity in the class of contexts above, plus inverting
  the structure's spine against its constructor's type, for which
  `HasType.unique` and the spine inversion of `ProjIota.lean` are the
  pieces.

### Injectivity fragment by fragment

`InjWF` is approached through fragments of `IsDefEq`, each adding rules
to the previous one, each with its own statements:

1. **F1** (`DefEqT.lean`, done): every rule but function eta, proof
   irrelevance and structure eta, with typed beta and the typing
   premises of iota and projection reduction as `IsDefEq` states them.
2. **F2** (`DefEqP.lean`): plus proof irrelevance, with no large
   elimination from `Prop`. The plan was Church–Rosser modulo proof
   irrelevance: `a ≡ b` gives `a ⇛ₜ* a'`, `b ⇛ₜ* b'` and `a'`, `b'`
   equal up to proofs of a common proposition, where `⇛ₜ` is the
   parallel reduction whose iota and projection reduction on possible
   propositions (auxiliary recursors through such a `J` included) keep
   their typing premises, by induction on the number of consuming steps
   rather than on derivation height (route 1 above fails on height).
   That induction does not close, `⇛ₜ` has to type beta as well, and
   the fragment has to exclude large elimination from quotients of
   propositions; the remaining route is normalization: see "F2: the
   route", which records the decision. Not proved.
3. **F3**: plus function eta and structure eta.
4. **F4**: the full theory: `InjWF` for replayed environments, then
   `PiInj` in well-formed contexts, `ProjInstOK`, subject reduction for
   iota, and that restoration preserves typing. Lean's theory, with
   `Eq` eliminating into types, is not normalizing, so the route chosen
   for F2 cannot reach it ("F2: the route").

**F1.** `DefEqT` is `IsDefEq` without `eta`, `proofIrrel` and
`structEta`, every other rule stated as in `IsDefEq` (typing premises
included), so it is a fragment of it (`DefEqT.isDefEq`). Forgetting its
typing premises maps it into the untyped fragment, which is the
convertibility of parallel reduction, so Church–Rosser gives every
field of `InjWF` for it, in every context, well formed or not:

```lean
theorem DefEqT.isDefEq (h : DefEqT env U Γ a b) : IsDefEq env U Γ a b
theorem DefEqT.defEqU (h : DefEqT env U Γ a b) : DefEqU env (lctx Γ) a b
theorem DefEqT.church_rosser (hc : Env.Closed env) (ho : Env.Ortho env) (h : DefEqT env U Γ a b) :
    ∃ d, PRedStar env (lctx Γ) a d ∧ PRedStar env (lctx Γ) b d
theorem DefEqT.pi_inj (hc) (ho) (h : DefEqT env U Γ (.pi A B) (.pi A' B')) :
    DefEqU env (lctx Γ) A A' ∧ DefEqU env (lctx (LocalDecl.mk A .none :: Γ)) B B'
theorem DefEqT.sort_inj (hc) (ho) (h : DefEqT env U Γ (.sort l) (.sort l')) : Level.Equiv l l'
theorem DefEqT.sort_ne_pi (hc) (ho) (h : DefEqT env U Γ (.sort l) (.pi A B)) : False
theorem DefEqT.spine_inj (hc) (ho) (hi : Inert env c) (hi' : Inert env c')
    (h : DefEqT env U Γ (Expr.apps (.const c ls) xs) (Expr.apps (.const c' ls') ys)) :
    c = c' ∧ Level.Equivs ls ls' ∧ List.length xs = List.length ys ∧
      ∀ i x y, List.get? xs i = .some x → List.get? ys i = .some y → DefEqU env (lctx Γ) x y
theorem DefEqT.spine_ne_pi (hc) (ho) (hi : Inert env c)
    (h : DefEqT env U Γ (Expr.apps (.const c ls) xs) (.pi A B)) : False
-- and, in replayed environments, without hypotheses, with IndHead for the spine fields:
theorem Replays.defEqT_pi_inj (hr : Replays .nil ds env) ...   -- likewise defEqT_sort_inj,
theorem Replays.defEqT_spine_inj (hr) (hi : IndHead env c) (hi' : IndHead env c') ...
    -- defEqT_sort_ne_pi, defEqT_spine_ne_pi
```

The conclusions of `sort_inj`, `sort_ne_pi` and `spine_ne_pi`, and the
heads and levels of `spine_inj`, are those of `InjWF`. The domains and
codomains of `pi_inj` and the arguments of `spine_inj` come out as
`DefEqU`, not `DefEqT`: the common reduct of Church–Rosser is reached by
untyped steps, and an untyped beta or iota step is not a step of
`IsDefEq`. Getting them back as typed equalities is what the later
fragments need subject reduction for. Spine injectivity holds for
constructors too here, since without proof irrelevance two constructors
of a proposition are not equal.

### F2: the route

The plan for F2 left one risk to settle before any proof: whether an
induction on the number of consuming steps (beta, and iota and
projection reduction on possible propositions) survives subject
reduction, which copies an argument's derivation through
`HasType.subst`. It does not, and the fallback, normalization, is the
only route left. This section records why, and the decision.

**Why the reduction must type beta.** `DefEqP` (`DefEqP.lean`) is
`IsDefEq` without function eta and structure eta. Under `P : Prop` (a
well-formed context, and no constant is needed), the bodies of
`fun x : (Type → P) => x Prop` and `fun x => x (Prop → Prop)` are two
proofs of `P`, so the functions are equal, and by congruence so are
their applications to the identity on `Type`, which does not have type
`Type → P`. Untyped beta takes these to `Prop` and to `Prop → Prop`:

```lean
theorem DefEqP.isDefEq (h : DefEqP env U Γ a b) : IsDefEq env U Γ a b
theorem DefEqT.defEqP (h : DefEqT env U Γ a b) : DefEqP env U Γ a b
theorem defEqP_untypedBeta (hc : Env.Closed env) (ho : Env.Ortho env) :
    ∃ Γ a b, CtxWF env U Γ ∧ DefEqP env U Γ a b ∧ ¬ PConv env (lctx Γ) a b ∧
      PRedStar env (lctx Γ) a (.sort .zero) ∧ PRedStar env (lctx Γ) b propToProp
theorem isDefEq_untypedBeta  -- the same for IsDefEq
```

So no equivalence containing untyped beta and `DefEqP` keeps sorts
apart from Π-types, as `isDefEq_not_pconv` showed for untyped iota: the
reduction `⇛ₜ` of a Church–Rosser argument has to type every consuming
step, beta included (beta's premise is on an arbitrary argument, not
only on proofs). Then already the *confluence* of `⇛ₜ` needs subject
reduction: in the diamond, when one step contracts `(fun x : A => b) a`
and the other reduces `A` and `a`, contracting the second result needs
the reduced argument to have the reduced type. Route 2 above assumed
the reduction could stay untyped outside iota; it cannot.

**The induction on consuming steps does not close.** Commuting `⇛ₜ`
with the proof-irrelevance pairs, and confluence of `⇛ₜ`, both need
subject reduction for the typing premises they carry. Subject reduction
for a beta step inverts the typing of the redex and applies Π-injectivity
to a conversion *inside* that typing derivation, which is itself a
premise (of a `proofIrrel` step, or of a typed step of `⇛ₜ`). So the
induction has to go from a conversion into the conversions nested in its
premises, and it has to apply again to the typings that subject
reduction produces, since a Church–Rosser proof reduces the same proofs
repeatedly. Counting steps:

- *What survives.* `IsDefEq.subst` sends each step of a conversion to
  one step of the same rule (a beta step stays one beta step, its
  premise substituted), so the number of consuming steps of each single
  conversion is preserved by `HasType.subst`.
- *What does not.* That count does not decrease into premises: a
  conversion nested in a premise can have more steps than the one
  containing it, so it cannot be the measure. A measure that does
  decrease into premises (height, nesting depth of conversions, or the
  count summed over the whole derivation) is increased by substitution,
  because `HasType.subst` grafts the argument's derivation, conversions
  included, under every typing premise of the body's derivation that
  mentions the variable. Example: under `P : Prop`, `A : Type`,
  `g : (z : A) → (fun w : A => P) z` and `k : (fun _ : Type => A) Prop`,
  `k : A` needs one conversion (a beta step with premise `Prop : Type`),
  and `g x : P` for `x : A` needs one (a beta step with premise `x : A`,
  a leaf). In `(fun x : A => g x) k : P` the two conversions sit side by
  side; in the reduct `g k : P`, built by substitution, the premise of
  `g`'s beta step is `k : A`, so a conversion now sits inside a
  conversion's premise. Each reduction can deepen the nesting by the
  argument's, and duplicate it (`fun x => h (g x) (g x)`): the subject
  reduction a later step needs is about derivations above the bound.

No measure on derivations both decreases into premises and is stable
under that grafting; this is why subject reduction and Church–Rosser for
dependent types with typed conversion are proved through normalization,
or, for pure type systems without proof irrelevance, through annotated
syntax (Adams, "Pure type systems with judgemental equality", 2006;
Siles and Herbelin, "Pure type system conversion is always typable",
2012), whose first step (typed equality implies untyped conversion)
proof irrelevance breaks. Two variants were checked and fail the same
way: replacing a typing premise of `⇛ₜ` by "a reduct of a typed term"
makes the diamond go through without subject reduction, but not the
substitution lemma the triangle needs (substituting a reduct of
`u₀ : A₀` for `x : A` needs `A₀ ≡ A`, which is subject reduction again),
and closing it under substitution as well moves the whole problem into
"no such reduct of a proof is a type", which is subject reduction and
uniqueness.

**The fragment needs a second restriction.** "No large elimination
from `Prop`" must exclude `Quot.lift` on a quotient of a proposition
into a type, not only recursors. With `α : Prop`, `r`, `q : Quot r` and
`a : α` in a well-formed context, `q ≡ Quot.mk r a` by proof
irrelevance, so `Quot.lift (fun _ : α => Prop) h q ≡ Prop` (untyped
`quotLift`, then typed beta), though `Quot.lift … q` is stuck and not a
proof: Church–Rosser modulo proof irrelevance fails for it (it would
make `Prop` a proof). This is K-like large elimination, the case
normalization proofs exclude; it is a restriction on terms, not on
environments, so the simplest F2 has no `QUOT`.

**Normalization.** A logical relation for the theory without large
elimination from `Prop` is plausible: Coq's `SProp` (Gilbert, Cockx,
Sozeau and Tabareau, "Definitional proof-irrelevance without K", 2019)
has definitional proof irrelevance and no such elimination, and its
metatheory goes through a logical relation in which propositions get
the trivial relation; Abel and Coquand's non-normalization ("Failure of
normalization in impredicative type theory with proof-irrelevant
propositional equality", 2020) needs an equality in an impredicative,
proof-irrelevant `Prop` that eliminates into types. It would give `InjWF`
directly, for full `IsDefEq` (a logical relation handles function and
structure eta as well), so it covers F2 and F3 at once. Its cost:

- *Impredicativity.* The formalized relation for `SProp` is
  predicative. With an impredicative `Prop`, a proposition
  `(A : Type 5) → B` quantifies over a higher universe, so a relation
  defined by recursion on levels is not well founded, and the known fix
  is reducibility candidates, as in the normalization proofs of the
  Calculus of Constructions and of CIC (Werner, 1994). On top of that:
  universe parameters (levels are not numbers), mutual, nested and
  indexed inductive types, structure eta, literals. No formalization of
  this exists for a Lean-like theory; it is a project of many months.
- *Reach.* It cannot give F4. Lean's `Eq` eliminates into every sort
  (one constructor, no fields), and Lean's theory with it is not
  normalizing (Abel and Coquand's counterexample uses exactly
  impredicative `Prop`, definitional proof irrelevance and such an
  equality), so no normalizing logical relation exists for it. The
  Prelude and every corpus file with `Eq` (every one with `QUOT`, which
  needs it) are outside the fragment.

**Decision.** The induction on consuming steps is refuted as a proof
method; normalization is the only route left, so it is the route for F2
and F3: `InjWF env U` for environments without large elimination from
`Prop` and without `QUOT`. It is not started here: it is research of
many months, and its result covers no real export. For F4 no route is
known: the full theory is not normalizing, and the syntactic route needs
subject reduction, which needs F4's own injectivity. `InjWF` stays the
single, stated hypothesis of everything downstream of injectivity
("Injectivity of the full judgment"); version 1 ships with it
(`ROADMAP.md`). A change of
syntax would make proof irrelevance syntactic (Coq marks binders and
case expressions with their relevance), and with it Church–Rosser of
erased terms; that is a change of the export format and of the kernels,
and is not proposed here.

### The judgment collapsed under untyped beta (`Collapse.lean`)

Until beta was typed, `IsDefEq` related every two terms, in every
environment, context and number of universe parameters: `InjWF` was false
everywhere, `Prop` was a closed proof of `∀ p : Prop, p`, and replay
accepted that as a theorem (PR 39: `IsDefEq.total`, `not_injWF`,
`hasType_false`, `replays_bad`). Two derivations were found independently:

- *Binder congruence.* Beta and application congruence were untyped, so an
  equation proved under a binder held for *any* instance of it:
  `b ≡ b'` under `x : A` gives `(fun x : A => b) a ≡ (fun x : A => b') a`
  by `lam` and `app`, hence `b[a] ≡ b'[a]` by beta on both sides, for `a`
  of any type or none. Proof irrelevance proves equations under binders:
  under `x : Prop`, `y : x`, `z : x`, the variables `y` and `z` are two
  proofs of `x`, so `kFst := fun (x : Prop) (y z : x) => y` and
  `kSnd := fun x y z => z` are equal (`kFst_kSnd`), and
  `kFst Prop a b ≡ kSnd Prop a b` contracted to `a ≡ b`. Every context
  this passes through is well formed (`ctxXYZ_wf`), so typed binder
  congruence, or well-formed contexts as an invariant, would not block it.
- *A probe.* For `a b : A`, `fun (x : A → ∀ p : Prop, p) => x a` and
  `fun x => x b` are proofs of `(A → ∀ p, p) → ∀ p, p`, so proof
  irrelevance equates them; untyped congruence applies both to the
  identity on `A`, which does not have the domain type, and beta
  contracts them to `a` and `b`. So any two terms of a common type were
  equal (`Prop ≡ Prop → Prop` at `Type`; `∀ p, p → p ≡ ∀ p, p` at `Prop`,
  so `fun p h => h` proved `∀ p : Prop, p`).

Both are the failure the typed iota rule guards against (`Or.inl h ≡
Or.inr h'`, then an ill-typed `Or.rec` computes `0 ≡ 1`; see "Why iota on
propositions is typed"): two proofs equated by proof irrelevance, placed by
untyped congruence where an untyped reduction makes them compute. There
the proof is eliminated by a recursor; here it is a function (or a binder
body), eliminated by beta. The reference checker always rejected the bad
theorem (`reference_checker_rejects_bad` in `tests/selfcheck.rs`), and the
kernels never compare the ill-typed applications the collapse needs: the
bug was in the rules, not in the checkers.

**The fix: typed beta.** `IsDefEq.beta` asks for the argument to have the
binder's type:

```lean
| beta {Γ : Ctx} {A b a : Expr} : HasType env U Γ a A →
    IsDefEq env U Γ (.app (.lam A b) a) (Expr.inst b a)
```

This is the only rule change. Why it stops both derivations: beta is the
only rule that consumes a λ, so the only rule through which a proof that
is a function, or a binder body rewritten by congruence, can compute. The
other rules through which a proof could compute are typed already (iota
and projection reduction on propositions, eta, structure eta) or only move
terms: `zeta` substitutes untyped, but `IsDefEq` has no `let` congruence,
so a `let` body cannot be rewritten under its binder; iota and projection
reduction on data, and the quotient rules, apply user terms to arguments
without instantiating user binders (an iota rule's right-hand side is a
closed λ, whose contraction now goes through typed beta); delta and
universe instantiation substitute no terms. With the premise, an equation
under a binder is instantiated only with typed arguments
(`IsDefEq.inst_typed`, the one-variable substitution lemma), and
`kFst x a b` contracts only for `x : Prop`, `a b : x`, where `a ≡ b` is
proof irrelevance anyway. Lean's own presentation (Carneiro's typed
judgmental equality, lean4lean) has typed beta. Typing premises on
`IsDefEq.app` would also block the collapse, but they break every
congruence argument over arbitrary terms (`IsDefEq.instSeq_congr`, the
acceleration proof) and make the checker's spine comparison depend on
subject reduction.

`Collapse.lean` is now the regression record:

```lean
theorem IsDefEq.inst_typed (ha : HasType env U Γ a A) (h : IsDefEq env U (LocalDecl.mk A .none :: Γ) b b') :
    IsDefEq env U Γ (Expr.inst b a) (Expr.inst b' a)
theorem kFst_kSnd (Γ : Ctx) : IsDefEq env U Γ kFst kSnd          -- still holds
theorem ctxXYZ_wf (hΓ : CtxWF env U Γ) : CtxWF env U (ctxXYZ Γ)
theorem kFst_beta (hx : HasType env U Γ x (.sort .zero)) (ha : HasType env U Γ a x) (hb : HasType env U Γ b x) :
    IsDefEq env U Γ (Expr.apps kFst [x, a, b]) a                   -- kSnd_beta likewise
theorem attack_typed (hx : HasType env U Γ x (.sort .zero)) (ha : HasType env U Γ a x)
    (hb : HasType env U Γ b x) : IsDefEq env U Γ a b                -- only proof irrelevance
```

`IsDefEq.total`, `not_injWF`, `hasType_false` and `replays_bad` are
removed: their proofs contracted `kFst Prop a b` with `a`, `b` arbitrary,
which is no longer a step of the judgment. That they are now false, i.e.
that the fixed judgment is consistent and injective, is not proved (the
first needs a model, the second is `InjWF`).

**What the fix changed.**

- *Metatheory*: weakening, environment extension, substitution, universe
  instantiation and context conversion take the premise through their
  induction hypotheses (the `beta` cases, as `eta` already did);
  inversion, closedness and uniqueness only see one more argument.
- *Reference checker*: `whnfApp` contracts `(fun x : A => b) a` only if
  `argOK`: `a`'s structural type (`quickType`: literals, locals,
  constants without universe levels and applications of those whose
  argument types match syntactically, one pass and no reduction) is
  `A`, or else `r.check Γ a A`, the pattern `projStep` already used for
  propositions. `whnfApp_sound` gets the premise from `quickType_sound`
  or `Sound r` (`IsDefEq.beta (argOK_sound hr hk)`). No metatheory, so
  `checkDecls_sound` keeps its one-level-at-a-time proof.
- *Acceleration* (`NatSound.lean`): every beta step of the derivation
  carries a typing of its argument at the binder's type. The arguments
  are literals, the motives `fun _ => T` (`T` among `Nat`, `Bool`,
  `Nat → Nat`, `Nat → Bool`, `Nat → Nat → Nat`), the reference bodies'
  minors and the recursive calls `Nat.rec (fun _ => T) z s k`, all typed
  (`recT`, `iteT`, `addS_ty` … `bitStep_ty`). That needs the types of
  `Nat.rec`, `Bool.rec`, their rules' binders and the operations'
  constants, so the gate checks them: `Nat.rec` and `Bool.rec` have
  exactly the types and rule right-hand sides `BlockD.recType` and
  `BlockD.ruleOf` generate for the standard blocks (`natRecType`,
  `natZeroRhs`, …, in `NatOps.lean`), and each operation's constant has
  its reference type (`NatOp.type`: `Nat → Nat → Nat`, `Nat → Nat → Bool`
  for `beq`/`ble`, `Nat → Nat` for `pred`/`log2`). Every environment a
  valid replay builds satisfies the first; the second holds for the
  Prelude and for every corpus file (`checker2`'s gate does not check it:
  a definition whose value is a reference body has that type up to
  conversion, but could be declared at a convertible, syntactically
  different type, and would then be unfolded instead of accelerated by
  the reference checker, which changes speed, not verdicts).
- *Corpus*: see "Corpus results"; the agreement counts are unchanged.

**Whether typed beta makes `InjWF` true**: it removes every derivation of
the two shapes above, but not the one of the next section, which needed
its own fix.

### The judgment collapsed through auxiliary recursors (`tests/NestedCollapse.lean`)

With typed beta, the judgment was still inconsistent (PR 58): replay
accepted a closed proof of `∀ p : Prop, p` after a nested inductive
block that both kernels and the reference checker accept.

```lean
inductive Two (α : Sort u) : Sort u where   -- may be a proposition
  | a : Two α
  | b : Two α
inductive T where                            -- level 1
  | mk : Two T → T
def M1 : T → Type := fun _ => Prop
def M2 : Two T → Type := fun _ => Prop
def MK : (x : Two T) → M2 x → M1 (T.mk x) := fun _ _ => ((p : Prop) → p → p)
def MA : M2 (@Two.a T) := (p : Prop) → p → p
def MB : M2 (@Two.b T) := (p : Prop) → p
```

`IsDefEq.iota` is typed only when the recursor's `RecInfo.prop` is set,
that is when its block's level may be zero. `T`'s block has level 1, so
its auxiliary recursor `T.rec_1` (for `Two.{1} T`) had `prop = false`
(`restoreKind` kept the block's flag, while setting the recursor's
inductive to `Two`), and its rules fire on `Two.a` and `Two.b`. The iota
rule does not look at the major premise's constructor levels or
parameters, and `Two.{0} P` is a proposition (`P := ∀ p : Prop, p`), so:

1. `Two.a.{0} P ≡ Two.b.{0} P` by proof irrelevance, in the empty context
   (`majA_majB`);
2. `T.rec_1.{1} M1 M2 MK MA MB` applied to each is equal, by congruence;
3. iota, untyped, took each side to its rule's right-hand side applied
   to `M1 M2 MK MA MB`, and five typed beta steps (each argument has its
   binder's type exactly) give `MA` and `MB`;
4. delta gives `(∀ p : Prop, p → p) ≡ ∀ p : Prop, p`, so
   `fun p h => h : ∀ p : Prop, p`, and replay accepted it as a theorem.

It is the shape of the `Or.rec` example ("Why iota on propositions is
typed"), with the recursor's flag describing the wrong inductive type:
the major premise is a proof because `Two` may be a proposition, while
`T.rec_1`'s flag said `T` cannot be. The reference checker rejects `bad`,
and the kernels never compare such terms: they only reduce redexes of
terms they have typed, and a typed major premise of `T.rec_1` has type
`Two.{1} T`, which is not a proposition. So the checkers were right and
the rules were wrong.

**The fix: an auxiliary recursor takes `J`'s flag.** `restoreKind`
(`Nested.lean`) gives the auxiliary recursor of an auxiliary type copying
`J'` the flag

```lean
ri.prop || auxProp R ri.induct   -- auxProp: J' may be a proposition (its `induct` flag)
```

which is what `RecInfo.prop`'s documentation says ("the inductive type
may be a proposition"), since `restoreKind` already sets `ri.induct` to
`J'`. `elimNested` records `J'`'s flag when it creates the auxiliary type
(`AuxD.prop`, carried into the restorer's table as `AuxName.prop`). This
is the only change to the rules, and `IsDefEq.iota` is untouched: the
existing premise (`ri.prop = true →` the redex is typed) now applies to
these recursors. For an ordinary recursor, and for an auxiliary recursor
through a `J'` whose level is never zero, the flag is unchanged.

`tests/NestedCollapse.lean` is now the regression record:

```lean
-- decls: the block and definitions above, exported and converted by the test;
-- env: what the reference checker builds from them
theorem decls_ok : accepts 1000000 .nil decls = true        -- still accepted
theorem rec1_prop : ∃ ci ri, Env.find env 77 = .some ci ∧ ci.kind = .recursor ri ∧ ri.prop = true
theorem majA_majB : IsDefEq env 0 .nil majA majB             -- still holds
theorem iota_rec1 (h : recOK env 77 1 0 2 3 0 k 1 0 (rhsOf body) = true)
    (ht : HasType env 0 .nil (redex (.app (.const k [.zero]) falseP)) T) : IsDefEq env 0 .nil (redex ...) ...
theorem minors_eq_typed (hA : HasType env 0 .nil (redex majA) TA) (hB : HasType env 0 .nil (redex majB) TB) :
    IsDefEq env 0 .nil (.const 114 []) (.const 115 [])
theorem replays_bad_typed (hA : ...) (hB : ...) :
    Replays .nil badDecls ((116, ConstInfo.mk 0 falseP (.some idProof) .thm) :: env)
theorem attack_blocked (hI : InjWF env 0) :
    ¬ HasType env 0 .nil (redex majA) TA ∧ ¬ HasType env 0 .nil (redex majB) TB
theorem checker_rejects_bad : accepts F .nil badDecls = false
```

The attack now goes through only for typed redexes (`minors_eq_typed`,
`replays_bad_typed`), as the beta attack does only for typed arguments
(`attack_typed`). And given injectivity those typings do not exist
(`attack_blocked`): inverting a typing of `T.rec_1.{1} M1 M2 MK MA MB
(Two.a.{0} P)` against `T.rec_1`'s telescope (`inv_spine_pis`, the
spine inversion of `ProjIota.lean` without its condition on the
telescope's end, which a recursor's type does not meet) types the major
premise at `Two.{1} T`; uniqueness of types gives `Two.{0} P ≡ Two.{1}
T`, and spine injectivity `0 ≈ 1`. `minors_eq`, `idProp_falseP`,
`idProof_false` and `replays_bad` are removed: their proofs used iota on
an untyped redex, which is no longer a step of the judgment. That they
are now false needs `InjWF` (or a model), which is open.

**What the fix changed.**

- *Rules*: `restoreKind` only; `IsDefEq.iota` and every other rule are
  unchanged.
- *Reference checker*: no code change. `iotaStep` already checks the
  redex (`r.infer`) when the recursor's flag in its environment is set,
  and the environment it builds for a nested block is `nestedEnv`, so it
  now checks the redexes of auxiliary recursors through a `J'` that may
  be a proposition. `checkDecls_sound` keeps its statement and proof (no
  new hypotheses).
- *`restore_iota`*: its typing premise is now for the translated
  recursor's flag, `(restoreRecInfo R ri).prop = true → HasType ...`
  (`restoreRecInfo` mirrors `restoreKind`).
- *Metatheory*: nothing beyond the new field of `AuxName` in the proofs
  that build table entries (`CtorShape.lean`, `Ortho.lean`,
  `NestedSound.lean`). Weakening, substitution, context conversion,
  inversion and closedness are over the rules, which did not change, and
  the replay invariants (`Env.OrthoInv`, `Env.Closed`, `StructShape`,
  `StructCtor`) do not look at a recursor's flag.
- *Corpus*: no file changes verdict (see "Corpus results"). No
  auxiliary recursor of the corpus is affected (`L`, `Opt`, `Pair`,
  `List` and the other `J`s of the nested cases have level `≥ 1`), and
  where one would be, the checker types the redex, as the kernels do.

**`InjWF`'s spine fields were misstated.** As first written they covered
every inert head, but two constructors of a proposition, or two axioms
of one, are equal by proof irrelevance in the empty context
(`injWF_spine_inert_false`, on `orEnv`). They are now stated for
inductive types (`IndHead`), which is all their uses need: the
structure's type in `HasType.unique` and `HasType.projIota_sr`, and the
end of a constructor's telescope (`TeleEnd`) in `HasType.inv_spine`. This
corrects the hypothesis, not a rule.

**The other suspicious points, re-examined under typed beta.** No other
collapse, and no other counterexample to `InjWF`, was found; each point
reduces to a case of the injectivity proof, not to a derivation:

- *Iota typed only on propositions*, for ordinary recursors: `prop =
  false` means the block's level is never zero (`Level.neverZero`,
  complete), which is stable under instantiation, so the block's
  constructors at any levels have types whose sort is not zero; proof
  irrelevance relates two of them only if such a type is convertible to
  a proposition, which sort injectivity excludes. For an auxiliary
  recursor, `prop = false` now means that both the block's level and
  `J`'s are never zero, so the same argument applies to `J`'s
  constructors, on which its rules fire.
- *Projection reduction* is typed when the constructor's own inductive
  type may be a proposition (`Env.ctorOf`, then `Env.indProp`), the test
  iota lacked for auxiliary recursors.
- *Structure eta and unit-like types* are typed (`t : S ps`). For a
  proposition with a data field (`Ex : Prop` with `intro : Nat → Ex`),
  `t ≡ Ex.intro (proj Ex 0 t)` holds with a projection that has no type,
  but projection reduction on `Ex` is typed, so the field is never
  exposed.
- *`ProjInstOK` and `alwaysZero`*: `alwaysZero` decides `l ≈ 0`, so the
  `proj` premise holds for every sort a structure has up to
  equivalence; after instantiation a field of a structure of level `u`
  has a sort `≤ u` (`FieldsOK`), so it is a proposition when the
  structure is. `ProjInstOK` should follow from sort injectivity in the
  contexts binder congruence reaches.
- *Literals*: `litZero`/`litSucc` relate closed terms of `Nat`, `strLit`
  expands a literal, and `HasType.str` gives a literal its expansion's
  types; no proof flows into them.
- *Quotients*: `quotLift`/`quotInd` are untyped and ignore `Quot.mk`'s
  levels, so `Quot.mk.{0} α r a` is a proof when `α : Prop`. But
  `Quot.mk` is the only constructor and its argument is then itself a
  proof, so two such proofs give `f a ≡ f a'` with `a ≡ a'` already (given
  injectivity of the `Quot` spine, an obligation of the proof).
- *`IsDefEq.lam`/`pi` under arbitrary binder types*: with typed beta an
  equation proved under `x : A` reaches the outside only through typed
  beta (an argument of type `A`) or typed eta; variables without values
  do not reduce. Unchanged from "Findings about the rules".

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
| `lit` | `Nat` has the standard shape `→ lit n : Nat` | §6, §9 |
| `str` | `strExpand s : T → str s : T` | §9b |
| `proj` | `e : S ps`, `S` a structure (one type, one constructor, no indices), the field's type from the constructor's type with earlier fields replaced by projections; if `S ps` is a proposition, the field and every earlier field a later type depends on are propositions | §6 `Proj` |
| `conv` | `e : A → A ≡ B → e : B` | §6 |

`IsDefEq env U Γ a b`:

| Rule | Statement | DESIGN.md |
|---|---|---|
| `refl`, `symm`, `trans` | an equivalence | §8 step 1 |
| `sort` | `l ≈ l'` (equal under every assignment) `→ sort l ≡ sort l'` | §3, §8 step 1 |
| `const` | pointwise equivalent levels `→ const c ls ≡ const c ls'` | §8 step 5 |
| `app`, `lam`, `pi` | congruence; binder bodies under one local | §8 steps 1, 6 |
| `beta` | `a : A → app (lam A b) a ≡ b[a]` (**typed**: untyped beta collapses the judgment) | §7 `whnf_core` |
| `zeta` | `letE T v b ≡ b[v]` | §7 |
| `zetaDelta` | `Γ[i] = (x : T := v) → bvar i ≡ lift (i+1) v` | §7 |
| `delta` | definitions and theorems unfold, with the level count matching | §5, §7 |
| `eta` | `f : pi A B → lam A (app (lift f) (bvar 0)) ≡ f` | §8 step 7 |
| `proofIrrel` | `p : sort 0 → h : p → h' : p → h ≡ h'` | §8 step 2 |
| `proj` | congruence | §8 step 5 |
| `iota` | `rec.{ls} params motives minors indices (c ps fields) ≡ rhs[ls] params motives minors fields` for the recursor's rule for `c`, level count matching, `ps` the constructor's own parameters (the rule records how many: for an auxiliary recursor of a nested block they are `J`'s, not the block's); **typed when the inductive may be a proposition** (for an auxiliary recursor, when the block or `J` may be one) | §7 |
| `projIota` | `proj S i (c ps fields) ≡ fields[i]`; typed when `S` may be a proposition | §7 |
| `structEta` | `t : S ps`, `S` structure-like (not recursive) `→ t ≡ S.mk ps (proj S 0 t) …` | §8 steps 9, 10 |
| `litZero`, `litSucc` | `lit 0 ≡ Nat.zero`, `lit (n+1) ≡ Nat.succ (lit n)` (standard `Nat` only); acceleration (§9a) is derived from these, not a rule | §9, §9a, EXPORT.md §7.2 |
| `strLit` | `str s ≡ strExpand s` | §9b |
| `quotLift`, `quotInd` | `Quot.lift f h (Quot.mk r a) ≡ f a`, `Quot.ind h (Quot.mk r a) ≡ h a`, once `QUOT` is declared | §10a |

K-like reduction needs no rule: the major premise is a proof, equal to the
constructor by `proofIrrel`. Unit-like types are `structEta` with no
fields.

### Inductive blocks (`Decls.lean`)

`IndOK env L np ts b` (DESIGN.md §10), for an `IND` line with `L`
universe parameters, `np` parameters and types `ts`, and witnesses `b`:

- `input`: the witnesses describe exactly the declared types and
  constructors; the block is nonempty, and has `np` parameters;
- `fresh`: every type, constructor and recursor name is new and distinct;
- each type is a type and is `Π params, Π indices, Sort level` up to
  definitional equality, with the block's parameters and level (one level
  for the whole block);
- each constructor (checked with the block's types as axioms):
  - is a type;
  - is syntactically `Π params', Π fields, I params idx`, with `params'`
    definitionally equal to the block's parameters;
  - the result is applied to the parameter variables and the right number
    of indices, and the indices do not mention the block;
  - every occurrence of a block type is applied to the block's levels and
    parameters (Lean's `check_uniform_ind_occs`);
  - each field is typed, has a sort `≤` the block's level unless the block
    is `Prop`, and up to definitional equality either does not mention the
    block or is `Π ys, I_t params idx` with `ys` and `idx` free of it
    (strict positivity, mutual blocks included);
- the generated constants: each type (`induct`, with its kind data), each
  constructor (`ctor`), each recursor (`recursor` with `RecInfo`: counts,
  K flag, whether the type may be a proposition, and one iota rule per
  constructor). The recursor's type and rules are the functions
  `BlockD.recType`/`BlockD.ruleOf` of the witnesses, following EXPORT.md
  §7.1: large elimination (`BlockD.large`: not `Prop`, or no constructor
  or one constructor whose fields are all propositions or appear in its
  result indices) gives the motive universe as an extra first level; the
  K flag is `Prop`, one type, one constructor, no fields;
- defense in depth (`GenOK`): in the final environment each recursor type
  is a type, and each iota rule's left-hand side and reduct have a common
  type.

Mutual blocks are covered; nested blocks are the next section.

### Nested inductive types (`Nested.lean`)

Under `FEAT nested-inductive` (EXPORT.md §5.6) an `IND` line may use a
block type inside the parameters of an inductive `J` already declared
(`Tree.node : List Tree → Tree`). DESIGN.md §10 "Nested inductives"
admits such a block by translating it to a mutual block and back, as
`kernel/src/inductive/nested.rs` does (after Lean 4's
`elim_nested_inductive`/`restore_nested`). The formalization states both
translations as functions:

- **Elimination** (`elimNested env L np ts`): a work queue over the
  block's types. Each constructor type (after its parameters) is
  rewritten top-down; the first occurrence on a path of `J.{ls} Ds is`
  with `J` an inductive type of `env`, at least `J`'s parameter count of
  arguments, and `Ds` mentioning a type of the block is replaced by
  `aux params is` (the auxiliary types get numbers above every number in
  the environment and the line, so they never occur in unrewritten
  terms). `Ds` must not mention
  the constructor's own locals, and `ls` must have `J`'s level count. An
  auxiliary type stands for `J.{ls} Ds` with the block's parameters
  abstracted, and is reused when the same `J.{ls} Ds` (up to
  alpha-equivalence) is met again; the first time, every type `J'` of
  `J`'s mutual block gets a copy `aux' : Π params, (type of J')[ls][Ds]`
  whose constructors are `J'`'s with `J'`'s parameters instantiated by
  `Ds` (at most 2048 auxiliary types, the kernel's `MAX_AUX`). The copies
  join the queue, so `List (List T)` gets two levels. The result
  (`Elim.types`) is an ordinary mutual block, original types first.
- **Restoration** (`restore R`): `aux As is` becomes `J.{ls} Ds[As] is`,
  `aux.c As fields` becomes `J.c.{ls} Ds[As] fields`, and the recursor of
  the `k`-th auxiliary type is renamed `T.rec_k` (`T` the block's first
  type; the converter numbers these names). `nestedEnv` adds the original
  types (with the original names as their block), their constructors, and
  every recursor of the eliminated block, auxiliary ones included, with
  types and rules translated: an auxiliary recursor's major premise is
  `J Ds[As]`, and its rule for `aux.c` becomes the rule for `J.c`, with
  `J`'s parameter count (hence the parameter count in `RecRule`); its
  inductive is `J`, and it may be a proposition when the block or `J`
  may be one, so its iota is typed when `J`'s constructors may be proofs
  ("The judgment collapsed through auxiliary recursors").

`NestedOK env L np ts rs E b` is the admission rule. The judgment for a
nested block is the mutual judgment of its elimination plus the
restoration:

- `elim`, `nested`: `E = elimNested env L np ts`, and it has auxiliary
  types (otherwise the line is an ordinary block, `DeclOK.nindMutual`);
- `uniform`: every occurrence of the block in the constructor types as
  written is applied to the block's parameters (Lean's
  `check_uniform_ind_occs`);
- `ctorsTyped`: each constructor type as written is a type with the
  block's types as axioms (catches an ill-typed `Ds` whose parameters
  disappear in the copy, such as `Ph E (Nat.succ Nat)` for a `Ph` that
  ignores them);
- `block`: `IndOK env L np E.types b`: the eliminated block is an
  admissible mutual block, with its own defense in depth;
- `restored`: the user's constructor types are exactly the translation of
  the eliminated block's original types (so elimination lost nothing);
- `names`, `fresh`, `noAux`: there is a name for each auxiliary
  recursor, all new names are fresh and distinct (`T.rec_1` already
  declared, or used as a constructor name, is rejected), and no auxiliary
  name occurs in the translated constants;
- `gen` (`NestedGenOK`): in the final environment each translated
  recursor type is a type, each translated iota rule's left-hand side
  and reduct have a common type in the translated context, each user
  constructor type is a type, and each `fun params => J Ds` is typed (the
  kernel's defense-in-depth check after restoration).

What makes the translation the right one for computation is a theorem
(`NestedSound.lean`):

```lean
theorem Selfcheck.restore_iota (R : Restorer) ... :
    IsDefEq env' U Γ
      (restore R (.app (Expr.apps (.const c ls) args) (Expr.apps (.const k ls') cargs)))
      (restore R (Expr.apps (Expr.instL ls rule.rhs) (iotaArgs ri rule.nparams args cargs)))
```

an iota step of the eliminated block (recursor `c`, constructor `k` with
the block's parameters and the rule's fields), translated, is an iota
step of the final environment, given that the final environment holds the
translated recursor (`restoreKind`, `restoreRecInfo`) with the translated
rule for the translated constructor (`restoreRule`), and, when the
translated recursor's flag is set (the block or, for an auxiliary
recursor, `J` may be a proposition), that the translated redex is typed. When `k`
is an auxiliary constructor, `aux.c As fields` becomes `J.c Ds[As] fields`
with `J`'s parameter count, and the rule's reduct is unchanged up to
translation (`restore_ctorApp`; `restorerOf_table` discharges the table
premise for the checker's restorer). The proof is syntactic: `restore`
commutes with application spines and universe instantiation
(`restoreSp_instL`, from `instL_instL`, `instL_instN`, `instL_instRev`).

That translation preserves *typing* is not proved as a lemma; the rule
instead re-checks the translated constants (`restored`, `gen`), as the
kernel does.

`QuotOK env` (§10a): `Eq` has Lean's shape (EXPORT.md §8.2), the four
names are fresh, and the four types (`quotType`, …, written out in
`Decls.lean`) are types.

Declarations (`DeclOK`, DESIGN.md §5 "Per-declaration checks"): fresh name,
type is a type, value has the type, theorem types are propositions.
Opaque constants and axioms are never unfolded; theorems are.

### Choices in the presentation

- **Conversion is untyped, as in MetaCoq**, except where the kernel itself
  needs types (function eta, proof irrelevance, structure eta) and for
  iota and projection reduction on types that may be propositions, and
  for beta, whose argument must have the binder's type (untyped beta made
  the judgment collapse with proof irrelevance and congruence: "The
  judgment collapsed under untyped beta"). Zeta and delta hold for any
  terms. Lean4lean instead uses a typed `IsDefEq Γ a b A`.
- **Why iota on propositions is typed.** Untyped iota together with proof
  irrelevance and congruence is inconsistent: `Or.inl h ≡ Or.inr h'` (two
  proofs of `a ∨ b`), so `Or.rec (fun _ => Nat) (fun _ => 0) (fun _ => 1)`
  applied to either gives `0 ≡ 1`, although that motive is ill-typed (`Or`
  eliminates only into `Prop`). The same holds for `Exists.rec` and for
  projections out of propositional structures. So `iota` requires the
  redex to have a type when the recursor's inductive may be a proposition
  (`RecInfo.prop`: its level is not never-zero; for an auxiliary
  recursor of a nested block, whose rules fire on the constructors of an
  external `J`, also when `J`'s is not), and `projIota` when the
  structure may be one. The reference checker infers that type before
  reducing.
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
- `whnf` does beta (after checking the argument against the binder's
  type, `argOK`, since beta is typed), zeta, zeta-delta and delta, unfolding definitions
  eagerly (no reducibility hints, no caches), iota (with a
  Nat literal, K-like and structure-eta major premise turned into a
  constructor application first), projections of constructor
  applications, and `Quot.lift`/`Quot.ind` on `Quot.mk`. An argument
  for a binder of type `Nat` whose weak head normal form is a numeral is
  substituted as that literal (`numArg`: call by value for numerals, so
  a unary loop does not re-reduce its loop variable at every step);
- `argOK` types the argument with `quickType` when it can: inference by
  structure for literals, locals, constants, sorts, applications,
  abstractions and function types, which compares an argument's type
  with the binder's syntactically before falling back to `isDefEq`,
  so it costs about one pass over the term; only what it cannot type
  goes to the checker's inference;
- `isDefEq` tries alpha-equality, then lazy delta when both sides are
  applications of definitions (`lazyDelta`: Nat acceleration first; the
  same head's arguments compared before anything is unfolded, by a
  checker with 16 levels of fuel, `shortcut`, so that a comparison that
  would go deep is abandoned and both sides unfolded, as the kernels
  bound their same-head shortcut; otherwise the head declared later is
  unfolded first, since the converter numbers constants in order and a
  definition only mentions earlier ones, which is what reducibility
  heights do in the kernels), then compares weak head normal forms
  structurally (sorts by level equivalence, binders, application and
  projection congruence, constants with equivalent levels, a Nat literal
  against its constructor form, a string literal against its expansion), then function eta, proof irrelevance,
  structure eta both ways and unit-like types;
- level equivalence and `≤` are sound but incomplete tests
  (`Level.equiv`, `Level.geq`: a simplification that resolves `imax` with
  a never-zero or always-zero second argument and pushes `succ` through
  `max`, then a structural `≥` test), not the kernel's complete procedure
  (DESIGN.md §3);
- inductive blocks: the types' telescopes by `whnf` (`peel`), then each
  constructor split syntactically, its fields classified after `whnf`
  (`classify`, `recShape`), then the generated constants and `GenOK`
  (`checkBlock`);
- nested blocks (`checkNested`): `elimNested`, then the checks of
  `NestedOK` in order (uniformity and the constructor types as written,
  `checkBlock` on the eliminated block, the restored constructor types
  compared syntactically with the user's, freshness, no auxiliary name
  left, then `NestedGenOK`); `checkNested_sound`;
- Nat operations are accelerated (DESIGN.md §9a) under the kernel's gate,
  by `NatOp.eval` (above); otherwise they unfold;
- fuel bounds the recursion depth; running out only makes it answer no.

Completeness is not proved, and is not true in general (the level test is
incomplete). The corpus measures it.

## Running it on exports

```sh
cargo test --release -p basalt-selfcheck -- --nocapture   # prints the corpus report
cargo run --release -p basalt-selfcheck --bin selfcheck-convert -- FILE.pexp Ns > Out.lean
```

`Out.lean` defines `Ns.decls : List Selfcheck.Decl`; then

```lean
import Selfcheck.Sound
import Out
theorem ok : Selfcheck.accepts 1000000 .nil Ns.decls = true := by decide
theorem valid : Selfcheck.Replays .nil Ns.decls
    (Option.getD (Selfcheck.checkDecls 1000000 .nil Ns.decls) .nil) :=
  Selfcheck.checkDecls_valid ok
```

The converter (`selfcheck::convert`) is the reader of the reference
checker: it checks the lexical and ordering rules of EXPORT.md §2–§6 and
duplicate universe parameters, so a malformed file is rejected at the line
`checker2` rejects, and it stops at the first line it does not support
(string literals, features other than `nested-inductive`). Under
`FEAT nested-inductive` every `IND` line becomes `Decl.nind`, with the
numbers of the names `T.rec_1` … `T.rec_32` (`AUX_RECS`; a block with
more auxiliary types is rejected by the reference checker, which the
kernel would accept: a completeness limit, not a soundness one). It numbers the
well-known names (`Nat`, `Nat.zero`, `Nat.succ`, `Eq`, `Eq.refl`, the
quotient constants, `Bool`, the Nat operations, `List`, `Char`, `String`
and their constructors, `Nat.isValidChar`; `Selfcheck.WK`) with fixed
numbers, which the shape checks refer to, and names the recursor of `T`
`T.rec`. It is **trusted to translate faithfully**: a bug there would make
the corpus comparison meaningless, though not unsound.

## Corpus results

The corpus is `corpus/*.lean` (elaborated without the Prelude), the
nested cases of `tests/nested/`, `checker2/tests/cases/*.export`, and,
with `SELFCHECK_HEAVY=1`, the whole Prelude (`stdlib/Prelude.lean`,
exported). For every file `checker2` decides, the test compares the
verdicts (ACCEPT, or REJECT at the same line, as EXPORT.md §9.1 defines
agreement), with the reference checker's verdict proved in Basalt by
`decide` and re-checked by both kernels. Files that declare `FEAT
nested-inductive` are also compared with `export::replay` (the kernel),
which must give `checker2`'s verdict too (before `checker2` implemented
nested inductive types, EXPORT.md Changelog 9, they were compared with the
kernel only); no file of `stdlib/`, `tests/lean/`, `tactic/tests/`,
`elab/tests/` or `ptos-spec/` uses a nested inductive type, so the nested
corpus is `corpus/Nested.lean`, the 22 generated cases (the shapes of
`kernel/tests/nested.rs`) and `checker2`'s 48 `nested_*` cases and 5
`lean_nested_*` exports of `difftest/nested/*.lean`.

The kernel re-checks each `decide` proof as one declaration, within its
memory budget (DESIGN.md §7a). Long files are decided in parts
(`PARTS` in the test; `Chunks.lean`): the Prelude, `corpus/Nested.lean`
and `nat_accel_matches_unfolding` in parts of 10, 10 and 20
declarations, each part a theorem decided in the environment the parts
before it build (`envAfter`, which rebuilds that environment without
re-checking the axioms, definitions and theorems before, only the
inductive blocks and `QUOT`), joined into `accepts … = true` by
`accepts_append`. Each part then has the kernel's caches and budget to
itself. One part of the Prelude, with `List.length_take` and
`List.length_zipWith` (structural recursion on two arguments against
`Nat.min`), still needs more than the default 2^22 units, so the
Prelude is checked with 2^23 (`BUDGETS`; the round trip of the corpus
theorems then gives `export::replay` the same budget and `checker2`
twice its default). A larger budget can only turn a resource error into
a verdict, never change one.

- by default, 108 files agree in full (the itemized counts below
  predate two cases added since, one of them nested, and do not count
  `hint_abbrev_first`, an abbreviation compared by lazy delta before
  `Nat.land x c` would unfold into a 2^64-step loop, and
  `nat_accel_bool_swapped`, both out of reach before), none is checked
  only up to a prefix, 9 of them nested ones (also agreeing with the kernel, as does
  `lex_feat_after_body`): from `tests/nested`, `nested_tree_iota`, a tree
  of `List` children whose size is computed through `Tree.rec` and
  `Tree.rec_1`, accepted; `nested_tree_wrong`, a wrong size,
  `nested_negative_param` (`List (Tree → Nat)`), `nested_rec_name_taken`
  (`V.rec_1` already declared), rejected; `nested_dropped_ok`, an
  auxiliary block whose parameters disappear, accepted; from `checker2`,
  `nested_with_feat` (a negative occurrence under the feature, rejected),
  `nested_rule_tampered` (`sizeL (a :: l)` computed as if `Tree.rec_1`'s
  rule for `List.cons` dropped the head, rejected) and
  `lean_nested_structure` (a structure nested in itself through a list,
  elaborated by `basalt`, accepted). The 96 others are the four `shortcut_*` of
  `checker2`'s lazy-delta fallback, all agreeing, and the 83 of the
  second milestone (23 accepted: `corpus/Core.lean`,
  Church numerals, `Eq` symmetry and transitivity, mutual `Even`/`Odd` and
  `Tree`/`Forest`, indexed and reflexive families, `Acc`, `Vec`, `Prod`
  projections, `Subtype` eta, quotients, recursor shapes, universe
  constraints on fields, the worked example, …; 60 rejected: malformed
  files, bad positivity, non-uniform parameters, wrong constructor
  results, universe violations, mutual blocks with mismatched levels or
  parameters, nested inductives without the feature, `QUOT` without or
  with a wrong `Eq`, `Quot.lift` misuse, large elimination of
  propositions, redeclarations, …), `nat_arith` (a user addition, so
  `300 + 200` is unary: it passes since the checker compares a literal
  with a `Nat.succ` chain in a loop, see `litDefEq`, instead of one nested
  `isDefEq` call per layer, which exceeded the kernel's recursion limit
  when it re-checked the `decide` proof) and 8 that need acceleration:
  `nat_accel_big` (every operation on literals up to 10^30, accepted),
  four of the sixteen `nat_wrong_*` (a wrong fact on big numbers for
  `add`, `mod`, `gcd`, `xor`, rejected at that line), and the gate cases
  `nat_accel_fake_add` (a
  `Nat.add` that is not the reference), `nat_accel_opaque_add`,
  `nat_accel_dep_not_reference` (a reference body over a non-reference
  dependency), all rejected where `checker2` rejects them;
- with `SELFCHECK_HEAVY=1`, 191 files agree, 76 of them nested ones
  (with `checker2` and the kernel): the other 49 nested cases of
  `checker2` (1 to 7 s each; trees, options of pairs, structures and
  rose trees elaborated by `basalt` or written by hand, nesting through
  a mutual block or an indexed family, two levels, tampered recursor
  types, missing auxiliary recursors, parameters mentioning binders,
  defeq but different parameters, …), the other 18 nested cases
  (`corpus/Nested.lean`, 23 s in 6 parts: `Tree`/`L` with `Tree.rec_1`,
  `R` nested in `Opt (Pair R R)` with structure eta through `R.rec_2` on a
  variable, two levels `L (L T2)`, a nested mutual block, nesting through
  the mutual `EvenL`/`OddL`, a universe-polymorphic `PTree`, a reflexive
  `F` with `N → L F`, `T1 : Type 1` in `L.{1}`, each with computations
  by `Eq'.refl`; rejected: negative occurrences, a block type in an index
  or only in an index, nesting through a definition or an alias, a
  negative use of the parameter, parameters depending on locals, an
  ill-typed or non-uniform dropped parameter, a universe mismatch, an
  unknown auxiliary name, `T.rec_1` as a constructor name; accepted: a
  user constant named `_nested.List_1`, a nested proposition, two nested
  blocks), the other twelve `nat_wrong_*` (under a second each),
  `whnf_cache_shared_states` and `whnf_cache_wrong` (4 to 6 s),
  `nat_accel_matches_unfolding` (39 s in 10 parts; it was out of reach,
  exponential without call by value for numerals, `numArg`), and the
  Prelude (517 declarations, accepted in full in 206 s, 47 parts);
- 3 files are out of reach and counted, not compared (`BLOCKED` in the
  test, with the reason): `nat_accel_symbolic` (a chain of 60 symbolic
  additions `Nat.add (… (Nat.add c 1) …) 1` against `Nat.succ^60 c`:
  each level is reduced again through copies of the same term, which
  the kernel's caches compare structurally (`Expr` equality has no memo
  for shared subterms), so the cost is exponential in the length: 12
  additions take about 3 s and every 2 more about 2.5 times as long; the
  same happens in the elaborator's evaluation), `nat_accel_user_add`
  (`Nat.mul 30 20` over a user `Nat.add` that recurses on its first
  argument nests 20 reductions of a major premise; it used to exceed the
  kernel's recursion limit, and since numerals are passed by value it
  exceeds the memory budget instead, even at twice the default, with
  10 GB resident; see "Basalt findings"), and `checker2`'s
  `nested_too_many_aux` (2049 nested levels of `List`, rejected by both
  kernels for exceeding the auxiliary-type limit; the reference checker
  did not finish in 3 minutes). `hint_abbrev_first` (lazy delta),
  `nat_accel_bool_swapped` (the gate is off, so `Nat.mod 7 3` unfolds;
  3 s now, with numerals passed by value) and
  `nat_accel_matches_unfolding` were on this list and are compared now;
- 5 are `UNSUPPORTED` for `checker2` (string literals, format version 2,
  unknown features and line kinds).

There are no disagreements.

**Performance.** With `SELFCHECK_HEAVY=1` the selfcheck tests took
9.5 minutes of wall time on an Apple-silicon laptop (581 s of CPU, 5.1 GB
resident at most): 371 s deciding the corpus (Prelude 206 s,
`nat_accel_matches_unfolding` 39 s, `corpus/Nested.lean` 23 s, every
other file under 7 s) and 197 s for the round trip of all the corpus
theorems through both kernels. The default run took 57 s (it was 44 s
before: the 20-level shortcut costs a few seconds on `shortcut_work`). Before
this the heavy run did not finish: the Prelude's and
`corpus/Nested.lean`'s `decide` proofs exceeded the kernel's memory
budget, and raising it let the Prelude use more memory than the machine
had. What made it fit, measured on `List.length_take` (one declaration of
the Prelude, decided alone in the Prelude's environment): the original
checker took 31 s and 9 GB; lazy delta and `quickType` bring that to
7 s and 2 GB, mostly because comparing two applications of the same
definition no longer unfolds both, and inference of contracted
arguments (typed beta) mostly goes through `quickType` (3.5 times fewer
inference steps); the same-head shortcut needs nested levels of its own
(with a flat 16-level shortcut the declaration took 27 s again), but a
deeper one is exponential when it fails (`shortcut_work`: 4 s at 20
levels, 20 s at 32), hence 20. Splitting into parts gives each part the
budget; `Env.findC` cuts a fifth of the kernel's unfoldings of `ite`.
Passing numerals by value (`numArg`) is what decides
`nat_accel_bool_swapped` and `nat_accel_matches_unfolding`, and halves
`nat_arith`; applied to open arguments it made `List.length_take` four
times slower (they are rarely numerals), so it only applies to closed
ones. The checker still has no caches of its own: the kernel memoizes
its evaluation within one level of fuel, and the same question asked at
different levels is answered again (on `List.length_take`, 121k `whnf`
calls for 45k distinct ones); a cache would have to be threaded through
every procedure as state, with its invariant in `Sound`.

## The extracted checker (`refcheck/`)

The reference checker also runs as Rust: `basalt-extract` (`extract/`)
translates its definitions into `refcheck/src/extracted.rs`, and
`basalt-refcheck FILE.export` runs them on an export.

```sh
cargo run --release -p basalt-extract            # regenerate refcheck/src/extracted.rs
cargo run --release -p basalt-refcheck -- FILE.export   # ACCEPT, REJECT line N, or UNSUPPORTED line N
```

**What is extracted.** The extractor elaborates the Prelude and
`Selfcheck.Checker` and reads the definitions from the kernel's
environment, exactly as the kernel checked them (`match` compiled to
recursors, structural recursion to `T.rec` and `T.brecOn`), from the roots
`Selfcheck.checkDecls`, `Selfcheck.accepts` and `Selfcheck.firstReject`:
about 480 definitions and recursors (`Checker.lean`, what it uses from
`Syntax.lean` to `Strings.lean`, and the Prelude's `List`, `Option`, `Bool`,
`Nat` and `Decidable` functions). Nothing of `Checker.lean` was changed:
`checkDecls_sound` is about the same definitions. The translation is
mechanical and call by need, the order in which the kernel evaluates by
`decide`:

- a definition `fun x₁ … xₖ => b` becomes a Rust function of `k` thunks
  (`rt::Th`, evaluated at most once, when needed); a definition without
  abstractions becomes a value computed once;
- an application passes its arguments unevaluated; a constructor
  application becomes a constructor value (its position in its type and
  its fields; parameters are dropped); a projection evaluates its argument
  and takes the field;
- a recursor evaluates its major premise and continues with the
  right-hand side of the kernel's iota rule for its constructor
  (`RecursorRule::rhs`), translated like any other term, so `match`,
  structural recursion and `brecOn` need no special case;
- `Nat` values are numbers (`rt::N`, machine words or `num-bigint`
  integers): `Nat.zero`, `Nat.succ` and literals build them, `Nat.rec`
  takes them apart, and the sixteen accelerated operations are computed on
  numbers exactly when the kernel accelerates them in this environment,
  that is when their definitions are the reference bodies of DESIGN.md §9a
  (`Extensions::nat_op`), whose values they compute;
- types and proofs are erased: inductive types, theorems, axioms whose type
  is a proposition, definitions whose type is a type former, sorts and
  function types become one value that nothing inspects (evaluation that
  reaches it in a computational position stops with an error, never with
  a verdict). The recursor of an inductive proposition does not evaluate
  its major premise: with one constructor (`Eq`, `And`, …) it continues
  with that constructor, each field taken from the recursor's indices
  where it occurs among them and erased otherwise (it is a proof, or the
  motive is a proposition); with none (`False`) it is unreachable; with
  several (`Or`) the motive is a proposition and the result is erased.

Anything outside this subset is refused, naming the constant: quotients in
computational positions (`Quot.mk`, `Quot.lift`), opaque constants, axioms
whose type is not a proposition (`Classical.choice`), string literals,
free variables and metavariables, over-applied constructors
(`extract/tests/extract.rs` checks each refusal, and that a small program
with structural recursion, a match, accelerated operations, a projection
and an erased proof is translated). CI regenerates `extracted.rs` and
requires it to be byte-identical to the checked-in file.

**Sharing.** The kernel's `decide` shares evaluation through its caches;
the extracted code shares it through a memo (`rt::memo`, the list
`extract::MEMO`): the environment lookups and gates (`Env.find`,
`Env.findC`, `natStd`, `strOn`, `quotOn`, `eqStd`, `accelOn`), keyed by
their arguments' identity, and one level of `whnf` (`stepWhnf`), keyed by
the structure of the term (constructor values are numbered in a table of
distinct values, so equal terms get equal keys). The code is pure, so a
memoized call returns what the call would; the tables are bounded and
forgetting an entry only costs time. Without the lookups' memo
`nat_accel_matches_unfolding` takes 22 s instead of 2 s; without the
`whnf` memo the Fibonacci states of `whnf_cache_shared_states` are
exponential. The checker's substitutions (`Expr.inst`, `Expr.liftN`) are
structural recursions and do not keep sharing: `nested_updates`, seven
nested structure updates each using its source six times, becomes a tree
of 6^7 nodes, and takes about a minute and 3 GB (the kernels substitute
with a cache, DESIGN.md §7a).

**Trusted base.** A verdict of `basalt-refcheck` is the value of
`Selfcheck.firstReject 1000000 .nil decls 0`, where `decls` is the
converted export, and hence a statement about the formal judgment: no
rejection means the declarations replay validly (`firstReject_sound`,
through `firstReject_none`, which gives `checkDecls` accepting, and
`checkDecls_sound`). What that rests on (the extractor and its runtime,
`rustc`, the converter, `num-bigint`, and the kernel that checked the
proofs; the elaborator is not trusted, since the extractor reads what the
kernel accepted) is listed with the rest in "What is assumed, and what is
not proved", items 3 to 6. Soundness of the checker against the rules
does not depend on `InjWF`.

**Agreement with `decide`.** `tests/selfcheck.rs` runs the extracted
checker on every file it decides and requires the answer `decide` proves
(`accepts … = true`, or `firstReject … = .some k`): 108 files by
default (1.5 s in all for the extracted checker, 42 s for `decide`),
191 with `SELFCHECK_HEAVY=1` (13 s against 427 s, apart from
`nested_updates` and `nested_updates_wrong`, where `decide` takes 4 s
each, its kernel substituting with sharing, and the extracted checker 76
to 115 s), no difference.

**Real exports.** `refcheck/tests/corpus.rs` compares `basalt-refcheck`
with `checker2` and the kernel (`export::replay`) on the whole corpus and
the Prelude: 190 files agree (12 s for the extracted checker in all); 6
that neither checker decides (unsupported features or format versions, a
resource limit) are not compared, and 4 are left to the heavy run. With `REFCHECK_HEAVY=1` (nightly) it adds
`nat_accel_symbolic`, `nested_updates`, `nested_updates_wrong` and the
export of `Selfcheck.Checker` itself (the reference checker checks its own
source): 194 files agree (165 s in all, at most 5 GB), and
`nested_too_many_aux` is not run (the 2049 auxiliary types are eliminated
one by one; no answer in two minutes). pt-os's isolation proof (`PtOs.El0Step`
and `PtOs.Examples` with what they import, 310,000 lines, which `checker2`
accepts in 0.9 s) is out of reach so far: the extracted checker had no
verdict after 13 minutes of computation and 7.7 GB, and is not run on it. `difftest` uses it as a
third checker on mutants of real exports (`refcheck_agrees_on_mutants`):
it must give the kernels' verdict whenever they agree.

**Times** (Apple-silicon laptop, release build, under load):

| file | `decide` | `basalt-refcheck` | `checker2` |
|---|---|---|---|
| the 108 corpus files `decide` checks by default | 42 s | 1.5 s | |
| the Prelude (`stdlib/Prelude.lean`) | 206 s, in 47 parts | 3–4 s, 300 MB | 0.1 s |
| `selfcheck/corpus/Nested.lean` | 23 s | 0.8 s | |
| `nat_accel_user_add` | out of reach | 1.1 s | |
| `nat_accel_symbolic` | out of reach | 22 s, 1.1 GB | |
| `Selfcheck.Checker` with the Prelude (42,000 lines) | | 12–17 s, 1.2 GB | 0.1 s |
| `nested_updates` | 4.4 s | 45–115 s, 3 GB | |
| `Selfcheck/Chunks.lean` with what it imports, `checkDecls_sound` included (228,000 lines; by hand, once) | | 398 s, 7.4 GB | 0.4 s |

Apart from `nested_updates`, the extracted checker is about thirty to
sixty times faster than `decide`, and one to two orders of magnitude
slower than `checker2`, which caches and shares what the reference
checker recomputes.

## What is assumed, and what is not proved

This is the one list of what self-verification rests on, with the reason
for each item; the sections above give the details.

**Hypotheses of the theorems**

1. **`InjWF`** (`InstSeq.lean`): Π-injectivity, sort injectivity, `sort ≢
   pi`, and injectivity of inductive-type spines for the full `IsDefEq`,
   in well-formed contexts. It is a hypothesis of uniqueness of types and
   of subject reduction for beta and projection reduction
   (`Replays.unique`, `Replays.beta_sr`, `Replays.projIota_sr`), not of
   `checkDecls_sound` or `firstReject_sound`. Version 1 ships with it as
   its one stated hypothesis, as lean4lean leaves the same theorems open.
   Why it is believed: it holds for the fragment without eta, proof
   irrelevance and structure eta (F1, `DefEqT.lean`); both known ways the
   rules made it false (untyped beta, the untyped iota of auxiliary
   recursors) are fixed, and the attacks are now blocked given it
   (`attack_typed`, `attack_blocked`); no other counterexample was found
   when the suspicious points were re-examined ("The judgment collapsed
   through auxiliary recursors"). Why it is not proved: the induction on
   consuming steps does not close (`defEqP_untypedBeta`), confluence of
   untyped reduction cannot give it (`isDefEq_not_pconv`), and
   normalization, the route left, is research of many months that would
   not reach the theory with `Eq` ("F2: the route").
2. **`ProjInstOK`** (universe instantiation): for each projection whose
   structure becomes a proposition only after instantiating its levels,
   the fields are propositions. It is a hypothesis of `HasType.instL` and
   of subject reduction for delta (`HasType.delta_sr`). Why it is
   believed: in a replayed environment each field's sort is `≤` the
   structure's level (`FieldsOK`), so it should follow from sort
   injectivity in the contexts binder congruence reaches; `InjWF` alone
   does not give it, since it quantifies over every context ("Metatheory").

**Trusted base**

3. **Basalt's kernel**, which checked every proof here, and `checker2` and
   `export::replay`, which re-check the exports. The proofs use the
   standard axioms only (`propext`, `Quot.sound`, `Classical.choice`).
4. **The converter** (`selfcheck/src/lib.rs`) translates an export into the
   formal syntax faithfully. For `decide` on the corpus a bug there would
   only make the comparison meaningless; for a verdict of
   `basalt-refcheck` on a real export it decides which declarations are
   checked. Its Basalt source and the data `refcheck` loads are built by
   the same code, node for node (`selfcheck::Data`).
5. **The extractor and its runtime**, for `basalt-refcheck`:
   `extract/src/lib.rs` translates the definitions the kernel checked
   faithfully, together with `refcheck/src/rt.rs` (thunks, application,
   constructors, the memo, the sixteen operations on numbers) and the
   loader in `refcheck/src/lib.rs`; and `rustc` compiles the generated code
   correctly. Why: the translation is mechanical and call by need; CI
   regenerates `extracted.rs` and requires it byte-identical, and the
   extracted checker gives the verdict `decide` proves on every corpus
   file.
6. **`num-bigint`** computes the accelerated operations correctly, as the
   kernels already trust it (DESIGN.md §1).

**Not proved**

- **Consistency of the judgment.** While beta was untyped the judgment
  was *inconsistent* (`Prop : ∀ p : Prop, p` in every environment; "The
  judgment collapsed under untyped beta"), and so it was, with typed
  beta, after a nested block through an inductive type that may be a
  proposition, while auxiliary recursors kept their block's flag ("The
  judgment collapsed through auxiliary recursors"). With both fixed,
  consistency needs a model, which is Phase 3 (and, by Gödel, a stronger
  metatheory). The soundness theorem holds either way, which is why it
  cannot detect a too-permissive judgment.
- **The Rust kernel and `checker2` do not implement the reference
  checker** in any proved sense; they are compared with it on the corpus
  and on real exports, nested blocks included. Agreement of the rules with
  DESIGN.md is by inspection: each rule cites the section it formalizes.
- **Subject reduction for iota** (the pieces are listed under "Iota and
  projection reduction"), and **that restoration preserves typing**: the
  admission rule re-checks the restored constants (`NestedGenOK`,
  `restored`), as the kernel does; what is proved about the translation
  is that it preserves the iota rules (`restore_iota`).
- **What is proved of the metatheory**, for reference: weakening,
  substitution, universe instantiation (given `ProjInstOK`), context
  conversion and inversion, under `Env.Closed`, which is proved for
  replayed environments (`Replays.closed_nil`); confluence of parallel
  reduction for every reduction rule in every replayed environment
  (`Env.Ortho` is proved for them, `Replays.ortho_nil`), so the untyped
  fragment of `IsDefEq` is Π-, sort- and spine-injective there; every
  field of `InjWF` for F1, with `DefEqU` conclusions; subject reduction
  for zeta outright and for delta given `ProjInstOK`.
- **Completeness** of the reference checker (for nested blocks: at most
  32 auxiliary types, the converter's `AUX_RECS`), and the extracted
  checker's reach: pt-os's 310,000-line export is beyond it so far
  ("The extracted checker").

## Not formalized yet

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
- `List.Mem`, `List.get?`, `Nat.max` and `DecidableEq (Option α)` were
  missing from the Prelude; this milestone adds them (with
  `List.mem_of_get?`, `List.get?_map`, `Nat.le_max_left`/`right`,
  `Nat.max_le`), and the formalization uses them instead of local copies.
- A structure field or constructor named `rec` clashes with the generated
  recursor `.rec`; a structure field shadows a parameter of the same name
  in later fields.
- `fun` binders passed to `List.map` and similar often need type
  annotations for field notation on them to elaborate.
- As in Lean, a `match` inside a `match` arm must be parenthesized, or it
  takes the following arms.
- `decide` can succeed in the elaborator and then fail in the kernel: the
  kernel's recursion budget (4000, DESIGN.md §7a) is far below the
  elaborator's (20000). Minimal reproduction:

  ```lean
  def addU (n : Nat) : Nat → Nat
    | 0 => n
    | m + 1 => Nat.succ (addU n m)
  theorem t : addU 0 5000 = 5000 := by decide
  -- (kernel) declaration `t` rejected: DeepRecursion: resource limit:
  -- checker recursion depth exceeds 4000
  ```

  The reference checker meets this when its evaluation nests: a literal
  compared with a unary `Nat.succ` chain one nested `isDefEq` call per
  layer (`nat_arith`, fixed by comparing in a loop) or reductions of
  major premises nested inside each other (`nat_accel_user_add`, which
  since numerals are passed by value exceeds the memory budget instead;
  still blocked). The kernel's limit is not raised.
- The kernel's `Expr` equality (`kernel/src/expr.rs`, `expr_eq`) stops
  early on pointer-equal nodes but has no memo for pairs of shared nodes,
  so comparing two equal terms built separately visits them as trees.
  The reference checker's data is evaluated lazily, so its terms are
  chains of unevaluated substitutions (`Expr.rec` applications hundreds
  of levels deep), and every cache lookup that finds an equal but
  separately built one pays for the whole tree. On `nat_accel_symbolic`
  almost all of the kernel's time goes there, and the number of nodes
  visited grows by about 3.5 times for every two more additions in the
  chain, while the number of unfoldings grows by a third (measured on
  chains of 8 to 12). A memo for shared pairs in `expr_eq` (as Lean's
  kernel's `eqv_manager` does for definitional equality) would very
  likely make it feasible; changing the kernel was out of scope here.
- In proofs about a function whose recursive calls change an argument
  that comes before the matched one (like `quickType`'s context), `unfold`
  leaves the calls as `(fun Γ => quickType env r e Γ) Γ`, which `rw` does
  not see through and `dsimp only`/`simp only []` do not reduce;
  equation lemmas proved by `rfl` (`quickType_app`) work.
- When `corpus/Nested.lean` was written the elaborator declared nested
  inductive types (with `T.rec_1`, …) but did not compile pattern
  matching or structural recursion on them, so the file calls the
  recursors directly; structural recursion on nested blocks is compiled
  now (`README.md`, "Known limitations").
- As in Lean, a `Prop` structure's data fields cannot be projected, so a
  property bundling witnesses has to take them as parameters. `0 + x = x` is not definitional (as in Lean): use
  `Nat.zero_add`.
- The Prelude's `Nat` operations are written as the same `Nat.rec` loops
  as the kernel's reference bodies (DESIGN.md §9a), so equations like
  `Nat.beq (k+1) (m+1) = Nat.beq k m` hold by `rfl`, and the kernel
  evaluates them with big integers inside `decide`. The acceleration
  proof relies on both.
- `induction` on the mutual `HasType`/`IsDefEq` needs the other motive
  given explicitly (`using HasType.rec (motive_2 := …)`, as in Lean);
  the metatheory applies `@HasType.rec` directly with one top-level lemma
  per rule (34 minor premises), which elaborates fast (the six metatheory
  files take about 2 s together in the CLI).
- Inside `theorem Env.Extends.natStd`, `unfold natStd` resolves `natStd`
  to the theorem being defined (namespace-relative resolution through
  `Env.Extends`) and fails with "unknown constant"; renaming the theorem
  avoids it. A theorem that fails to elaborate then shows up at its uses
  as "invalid field notation".
- `omega` only proves linear arithmetic goals: from contradictory
  hypotheses it cannot close an arbitrary goal, so `exact absurd h (by
  omega)` (or `exfalso; omega`) is needed.
- `have x := e` where `e` leaves a `_` unassigned does not fail as in
  Lean ("don't know how to synthesize placeholder"): the `_` becomes a
  new goal *before* the main one, so the error shows up later and
  elsewhere. Minimal reproduction:

  ```lean
  theorem bar : True := by
    have s1 := List.length (α := Nat) _
    have s2 : s1 = s1 := rfl   -- unknown identifier `s1`
    exact True.intro
  ```
- There is no `Classical` in the Prelude, so `by_cases` needs a
  `Decidable` instance; the confluence proof decides its redex shapes
  by hand (`AppRedex.dec`, `ProjRedex.dec`, `DeltaRedex.dec`).
- `induction h with | c x y => …` names only the explicit fields; the
  implicit ones are inaccessible, and `rename_i` names the last ones, so
  every explicit field and `intro` has to be named for `rename_i` to pick
  the intended variables.
