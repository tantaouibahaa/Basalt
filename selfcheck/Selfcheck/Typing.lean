/-!
# The typing judgment

Environments, local contexts, and the two judgments of Basalt's core type
theory as mutually inductive relations:

* `HasType env U Γ e T`: in environment `env`, with `U` universe
  parameters in scope, under the local context `Γ`, the term `e` has type
  `T`;
* `IsDefEq env U Γ a b`: `a` and `b` are definitionally equal.

Each rule names the place in DESIGN.md it formalizes. See
`selfcheck/README.md` for how this presentation relates to the kernel and
to Lean's and MetaCoq's presentations; the main choices are:

* **Conversion is untyped, as in MetaCoq**, except for the rules that need
  types in the kernel too (function eta, proof irrelevance, structure
  eta), for iota, projection and quotient reduction, whose arguments must
  have their declared types, and for beta, whose argument must have the binder's type:
  `IsDefEq` relates terms, not terms at a type. Zeta and delta are stated
  for any terms. Beta cannot be: with proof irrelevance and congruence,
  untyped beta equates every two terms (`Collapse.lean`).
* **The conversion rule has no premise that the new type is a type.** The
  kernel never checks that the result of `whnf` on a type is a type: it
  relies on subject reduction. The rule `HasType.conv` records exactly that
  reliance; it is part of what a model of the type theory has to justify.
-/

import Selfcheck.Syntax

namespace Selfcheck

/-! ## Local contexts -/

/-- A local: its type, and its value if it is `let`-bound (DESIGN.md §6,
`Let`: the body is checked "with `x` as a let-bound local"). -/
structure LocalDecl where
  type : Expr
  val : Option Expr

/-- Index 0 is the innermost local, matching `bvar 0`. -/
abbrev Ctx := List LocalDecl

/-! ## Environments (DESIGN.md §5) -/

/-- An iota rule (EXPORT.md §7.1): the constructor it fires on, the
constructor's number of parameters and of fields, and the closed right-hand
side `fun params motives minors fields => minor fields ihs`.

The constructor's parameters are the recursor's, except for the auxiliary
recursors of a nested block (DESIGN.md §7, §10): `T.rec_1` fires on
`List.cons (T ..) a l`, whose parameters are `List`'s. -/
structure RecRule where
  ctor : Nat
  nparams : Nat
  nfields : Nat
  rhs : Expr

/-- What iota reduction needs to know about a recursor (DESIGN.md §7).
`prop` is set when the inductive type may be a proposition (its level is
not provably `≥ 1`). No rule reads it: iota is typed for every recursor
(`IsDefEq.iota`). -/
structure RecInfo where
  induct : Nat
  nparams : Nat
  nmotives : Nat
  nminors : Nat
  nindices : Nat
  k : Bool
  prop : Bool
  rules : List RecRule

/-- The four constants of `QUOT` (DESIGN.md §10a). -/
inductive QuotKind where
  | type : QuotKind
  | mk : QuotKind
  | lift : QuotKind
  | ind : QuotKind

/-- The kind of a constant (DESIGN.md §5). An inductive type records its
number of parameters and indices, the types of its block, its
constructors, whether a constructor argument mentions the block
(`isRec`), and whether it may be a proposition. -/
inductive ConstKind where
  | ax : ConstKind
  | defn : ConstKind
  | thm : ConstKind
  | opq : ConstKind
  | induct (nparams nindices : Nat) (all ctors : List Nat) (isRec prop : Bool) : ConstKind
  | ctor (induct cidx nparams nfields : Nat) : ConstKind
  | recursor (ri : RecInfo) : ConstKind
  | quot (k : QuotKind) : ConstKind

/-- What the type theory needs to know about a constant: its number of
universe parameters, its type, its value if delta may unfold it
(definitions and theorems; not axioms or opaque constants, DESIGN.md §5),
and its kind. -/
structure ConstInfo where
  lparams : Nat
  type : Expr
  value : Option Expr
  kind : ConstKind

/-- An environment: constants by number, the most recent first. -/
abbrev Env := List (Prod Nat ConstInfo)

def Env.find : Env → Nat → Option ConstInfo
  | .nil, _ => .none
  | .cons p env, c => if Nat.beq p.1 c then .some p.2 else Env.find env c

/-- A recursor's iota data. -/
def Env.recInfo (env : Env) (c : Nat) : Option RecInfo :=
  match Env.find env c with
  | .some ci =>
    (match ci.kind with
     | .recursor ri => .some ri
     | _ => .none)
  | .none => .none

/-- A constructor's inductive type, number of parameters and of fields. -/
def Env.ctorOf (env : Env) (c : Nat) : Option (Prod Nat (Prod Nat Nat)) :=
  match Env.find env c with
  | .some ci =>
    (match ci.kind with
     | .ctor ind _ np nf => .some (ind, (np, nf))
     | _ => .none)
  | .none => .none

/-- Whether the inductive type `S` may be a proposition (`true` for
anything that is not an inductive type, to be safe). -/
def Env.indProp (env : Env) (S : Nat) : Bool :=
  match Env.find env S with
  | .some ci =>
    (match ci.kind with
     | .induct _ _ _ _ _ p => p
     | _ => true)
  | .none => true

/-- A structure (DESIGN.md §6 `Proj`): one type in its block, one
constructor, no indices; its number of parameters, its constructor, and
whether it is recursive. -/
def Env.structInfo (env : Env) (S : Nat) : Option (Prod Nat (Prod Nat Bool)) :=
  match Env.find env S with
  | .some ci =>
    (match ci.kind with
     | .induct np ni all cs r _ =>
       (match all, cs with
        | .cons a .nil, .cons c .nil => if Nat.beq a S && Nat.beq ni 0 then .some (np, (c, r)) else .none
        | _, _ => .none)
     | _ => .none)
  | .none => .none

/-- A structure-like type (DESIGN.md §8 step 9: not recursive either): its
number of parameters, its constructor and the constructor's number of
fields. -/
def Env.structLike (env : Env) (S : Nat) : Option (Prod Nat (Prod Nat Nat)) :=
  match Env.structInfo env S with
  | .some (np, (c, r)) =>
    if r then .none
    else
      (match Env.ctorOf env c with
       | .some (_, (_, nf)) => .some (np, (c, nf))
       | .none => .none)
  | .none => .none

/-- The iota rule of a constructor. -/
def findRule : List RecRule → Nat → Option RecRule
  | .nil, _ => .none
  | .cons r rs, c => if Nat.beq r.ctor c then .some r else findRule rs c

/-- `Nat` has exactly the standard shape (DESIGN.md §9, EXPORT.md §7.2):
`Nat : Sort 1`, no universe or ordinary parameters, no indices, alone in
its block, constructors `Nat.zero : Nat` and `Nat.succ : Nat → Nat` in
this order. Nat literals are available only then. -/
def natStd (env : Env) : Bool :=
  match Env.find env WK.nat, Env.find env WK.natZero, Env.find env WK.natSucc with
  | .some n, .some z, .some s =>
    (match n.kind, z.kind, s.kind with
     | .induct np ni all cs _ _, .ctor zi _ _ _, .ctor si _ _ _ =>
       Nat.beq n.lparams 0 && Nat.beq np 0 && Nat.beq ni 0 &&
         Expr.beq n.type (.sort (.succ .zero)) &&
         (match all, cs with
          | .cons a .nil, .cons c₁ (.cons c₂ .nil) =>
            Nat.beq a WK.nat && Nat.beq c₁ WK.natZero && Nat.beq c₂ WK.natSucc
          | _, _ => false) &&
         Nat.beq zi WK.nat && Nat.beq si WK.nat &&
         Nat.beq z.lparams 0 && Nat.beq s.lparams 0 &&
         Expr.beq z.type (.const WK.nat .nil) &&
         Expr.beq s.type (.pi (.const WK.nat .nil) (.const WK.nat .nil))
     | _, _, _ => false)
  | _, _, _ => false

/-- `QUOT` has been declared (DESIGN.md §10a). -/
def quotOn (env : Env) : Bool :=
  match Env.find env WK.quotMk with
  | .some ci =>
    (match ci.kind with
     | .quot .mk => true
     | _ => false)
  | .none => false

/-- The arguments `as` of a term of type `F`, each with the type that `F`
declares for it, when `F` is syntactically a function type of enough
arguments (the types of recursors, constructors and `Quot`'s constants
are). -/
def argTypes : Expr → List Expr → Option (List (Prod Expr Expr))
  | _, .nil => .some .nil
  | F, .cons a as =>
    (match F with
     | .pi A B =>
       (match argTypes (Expr.inst B a) as with
        | .some ts => .some (.cons (a, A) ts)
        | .none => .none)
     | _ => .none)

/-- The arguments of `c.{ls}`, each with the type that `c`'s declaration
gives it. -/
def declTypes (env : Env) (c : Nat) (ls : List Level) (as : List Expr) : Option (List (Prod Expr Expr)) :=
  match Env.find env c with
  | .some ci => if Nat.beq (List.length ls) ci.lparams then argTypes (Expr.instL ls ci.type) as else .none
  | .none => .none

/-- Instantiate the first binders of a constructor type with the
parameters. -/
def instParams : Expr → List Expr → Option Expr
  | t, .nil => .some t
  | .pi _ b, .cons a as => instParams (Expr.inst b a) as
  | _, _ => .none

/-- The type of field `i` of `e : S params`, from the constructor type
with the parameters instantiated, each earlier field `j` instantiated by
`proj S j e` (DESIGN.md §6 `Proj`). It also returns the field types that
must be propositions when `S` is a proposition: field `i`, and every
earlier field that a later type depends on. -/
def projWalk (S : Nat) (e : Expr) : Nat → Nat → Expr → Option (Prod Expr (List Expr))
  | _, 0, .pi A _ => .some (A, .cons A .nil)
  | j, i + 1, .pi A b =>
    (match projWalk S e (j + 1) i (Expr.inst b (.proj S j e)) with
     | .some (T, ps) => .some (T, if Expr.looseBVar 0 b then .cons A ps else ps)
     | .none => .none)
  | _, _, _ => .none

/-- The iota reduct's arguments: the recursor's parameters, motives and
minors, then the fields of the constructor application (`cnp` is the
constructor's number of parameters). -/
def iotaArgs (ri : RecInfo) (cnp : Nat) (args cargs : List Expr) : List Expr :=
  ltake (ri.nparams + ri.nmotives + ri.nminors) args ++ ldrop cnp cargs

/-! ## String literals (DESIGN.md §9b) -/

/-- The character `c` of a literal: `Char.mk c (@Eq.refl.{1} Bool Bool.true)`. -/
def charOf (c : Nat) : Expr :=
  Expr.apps (.const WK.charMk .nil)
    (.cons (.lit c) (.cons (Expr.apps (.const WK.eqRefl (.cons (.succ .zero) .nil))
      (.cons (.const WK.bool .nil) (.cons (.const WK.boolTrue .nil) .nil))) .nil))

/-- `[charOf c₁, …]` as a `List.{0} Char`, with `List.cons`/`List.nil`. -/
def charList : List Nat → Expr
  | .nil => .app (.const WK.listNil (.cons .zero .nil)) (.const WK.char .nil)
  | .cons c cs =>
    Expr.apps (.const WK.listCons (.cons .zero .nil)) (.cons (.const WK.char .nil) (.cons (charOf c) (.cons (charList cs) .nil)))

/-- What a string literal stands for (DESIGN.md §9b):
`String.mk [Char.mk c₁ h, …, Char.mk cₙ h]`. -/
def strExpand (s : List Nat) : Expr := .app (.const WK.stringMk .nil) (charList s)

/-! ## The judgments -/

mutual

inductive HasType (env : Env) (U : Nat) : Ctx → Expr → Expr → Prop where
  /-- A local's type, lifted over the locals introduced after it
  (DESIGN.md §4, locally nameless: the kernel's fvars). -/
  | bvar {Γ : Ctx} {i : Nat} {d : LocalDecl} :
      List.get? Γ i = .some d → HasType env U Γ (.bvar i) (Expr.liftN (i + 1) 0 d.type)
  /-- `Sort l : Sort (l+1)`, for a level whose parameters are declared
  (DESIGN.md §3 non-cumulativity, §6). -/
  | sort {Γ : Ctx} {l : Level} :
      Level.wf U l = true → HasType env U Γ (.sort l) (.sort (.succ l))
  /-- A constant applied to as many well-formed levels as it has
  parameters has its type with the parameters instantiated (DESIGN.md §6,
  `Const`). -/
  | const {Γ : Ctx} {c : Nat} {ls : List Level} {ci : ConstInfo} :
      Env.find env c = .some ci → List.length ls = ci.lparams →
      Level.allWf U ls = true →
      HasType env U Γ (.const c ls) (Expr.instL ls ci.type)
  /-- Application (DESIGN.md §6, `App`). -/
  | app {Γ : Ctx} {f a A B : Expr} :
      HasType env U Γ f (.pi A B) → HasType env U Γ a A → HasType env U Γ (.app f a) (Expr.inst B a)
  /-- Abstraction: the domain is a type (DESIGN.md §6, `Lam`). -/
  | lam {Γ : Ctx} {A b B : Expr} {u : Level} :
      HasType env U Γ A (.sort u) → HasType env U (LocalDecl.mk A .none :: Γ) b B →
      HasType env U Γ (.lam A b) (.pi A B)
  /-- Function types, impredicative through `imax` (DESIGN.md §3, §6 `Pi`). -/
  | pi {Γ : Ctx} {A B : Expr} {u v : Level} :
      HasType env U Γ A (.sort u) → HasType env U (LocalDecl.mk A .none :: Γ) B (.sort v) →
      HasType env U Γ (.pi A B) (.sort (.imax u v))
  /-- `let`: the body is typed with a let-bound local, and the value is
  substituted into its type (DESIGN.md §6, `Let`). -/
  | letE {Γ : Ctx} {T v b B : Expr} {u : Level} :
      HasType env U Γ T (.sort u) → HasType env U Γ v T →
      HasType env U (LocalDecl.mk T (.some v) :: Γ) b B →
      HasType env U Γ (.letE T v b) (Expr.inst B v)
  /-- A Nat literal has type `Nat`, once `Nat` has the standard shape
  (DESIGN.md §6, §9). -/
  | lit {Γ : Ctx} {n : Nat} : natStd env = true → HasType env U Γ (.lit n) (.const WK.nat .nil)
  /-- Projection out of a structure (DESIGN.md §6 `Proj`): `e : S params`,
  and the field's type comes from the constructor's type. If `S params` is
  a proposition, the field and every earlier field a later one depends on
  must be propositions too. -/
  | proj {Γ : Ctx} {e : Expr} {S i np c : Nat} {r : Bool} {ls : List Level} {ps : List Expr}
      {ci : ConstInfo} {l : Level} {t T : Expr} {needs : List Expr} :
      HasType env U Γ e (Expr.apps (.const S ls) ps) →
      Env.structInfo env S = .some (np, (c, r)) → Env.find env c = .some ci →
      List.length ps = np →
      instParams (Expr.instL ls ci.type) ps = .some t →
      projWalk S e 0 i t = .some (T, needs) →
      HasType env U Γ (Expr.apps (.const S ls) ps) (.sort l) →
      (Level.alwaysZero l = true → ∀ (k : Nat) (A : Expr), List.get? needs k = .some A →
        HasType env U Γ A (.sort .zero)) →
      HasType env U Γ (.proj S i e) T
  /-- A string literal has the types of its expansion (DESIGN.md §9b: the
  literal is an abbreviation; the kernel's rule `"s" : String` under its
  gate is not a rule here: the reference checker checks the expansion). -/
  | str {Γ : Ctx} {s : List Nat} {T : Expr} : HasType env U Γ (strExpand s) T → HasType env U Γ (.str s) T
  /-- Conversion (DESIGN.md §6: "`a : A'` with `A' ≡ A`"). -/
  | conv {Γ : Ctx} {e A B : Expr} :
      HasType env U Γ e A → IsDefEq env U Γ A B → HasType env U Γ e B

inductive IsDefEq (env : Env) (U : Nat) : Ctx → Expr → Expr → Prop where
  /-- Alpha-equality (DESIGN.md §8 step 1). -/
  | refl {Γ : Ctx} (e : Expr) : IsDefEq env U Γ e e
  | symm {Γ : Ctx} {a b : Expr} : IsDefEq env U Γ a b → IsDefEq env U Γ b a
  | trans {Γ : Ctx} {a b c : Expr} :
      IsDefEq env U Γ a b → IsDefEq env U Γ b c → IsDefEq env U Γ a c
  /-- Sorts are equal when their levels are equivalent (DESIGN.md §3, §8
  step 1). -/
  | sort {Γ : Ctx} {l l' : Level} : Level.Equiv l l' → IsDefEq env U Γ (.sort l) (.sort l')
  /-- The same constant with equivalent levels (DESIGN.md §8 step 5). -/
  | const {Γ : Ctx} {c : Nat} {ls ls' : List Level} :
      Level.Equivs ls ls' →
      IsDefEq env U Γ (.const c ls) (.const c ls')
  /-- Application congruence (DESIGN.md §8 step 6). -/
  | app {Γ : Ctx} {f g a b : Expr} :
      IsDefEq env U Γ f g → IsDefEq env U Γ a b → IsDefEq env U Γ (.app f a) (.app g b)
  /-- Binder congruence, bodies compared under one local (DESIGN.md §8
  step 1). -/
  | lam {Γ : Ctx} {A A' b b' : Expr} :
      IsDefEq env U Γ A A' → IsDefEq env U (LocalDecl.mk A .none :: Γ) b b' →
      IsDefEq env U Γ (.lam A b) (.lam A' b')
  | pi {Γ : Ctx} {A A' B B' : Expr} :
      IsDefEq env U Γ A A' → IsDefEq env U (LocalDecl.mk A .none :: Γ) B B' →
      IsDefEq env U Γ (.pi A B) (.pi A' B')
  /-- Beta (DESIGN.md §7, `whnf_core`), for an argument of the binder's
  type. Untyped beta would make the judgment collapse with proof
  irrelevance and the congruence rules: `fun (x : Prop) (y z : x) => y`
  and `fun x y z => z` are equal (`y`, `z` are proofs of `x`), and
  applied to `Prop`, `a` and `b` they would give `a ≡ b` for every two
  terms (`Collapse.lean`). The kernel only contracts redexes of terms it
  has typed. -/
  | beta {Γ : Ctx} {A b a : Expr} :
      HasType env U Γ a A → IsDefEq env U Γ (.app (.lam A b) a) (Expr.inst b a)
  /-- Zeta: `let` is its body with the value substituted (DESIGN.md §7). -/
  | zeta {Γ : Ctx} {T v b : Expr} : IsDefEq env U Γ (.letE T v b) (Expr.inst b v)
  /-- Zeta-delta: a let-bound local is its value (DESIGN.md §7). -/
  | zetaDelta {Γ : Ctx} {i : Nat} {T v : Expr} :
      List.get? Γ i = .some (LocalDecl.mk T (.some v)) → IsDefEq env U Γ (.bvar i) (Expr.liftN (i + 1) 0 v)
  /-- Delta: a definition or theorem is its value, with the universe
  parameters instantiated; the level count must match (DESIGN.md §5, §7). -/
  | delta {Γ : Ctx} {c : Nat} {ls : List Level} {ci : ConstInfo} {v : Expr} :
      Env.find env c = .some ci → ci.value = .some v → List.length ls = ci.lparams →
      IsDefEq env U Γ (.const c ls) (Expr.instL ls v)
  /-- Function eta: `fun x => f x ≡ f` for `f` of a function type with
  that domain (DESIGN.md §8 step 7). -/
  | eta {Γ : Ctx} {f A B : Expr} :
      HasType env U Γ f (.pi A B) →
      IsDefEq env U Γ (.lam A (.app (Expr.liftN 1 0 f) (.bvar 0))) f
  /-- Proof irrelevance: two proofs of the same proposition are equal
  (DESIGN.md §8 step 2). -/
  | proofIrrel {Γ : Ctx} {p h h' : Expr} :
      HasType env U Γ p (.sort .zero) → HasType env U Γ h p → HasType env U Γ h' p →
      IsDefEq env U Γ h h'
  /-- Projection congruence (DESIGN.md §8 step 5). -/
  | proj {Γ : Ctx} {s i : Nat} {e e' : Expr} :
      IsDefEq env U Γ e e' → IsDefEq env U Γ (.proj s i e) (.proj s i e')
  /-- Iota (DESIGN.md §7): a recursor applied to its parameters, motives,
  minors and indices and to a constructor application of `nparams +
  nfields` arguments (the constructor's parameters, which are `J`'s for
  the auxiliary recursor `T.rec_k` of a nested block) is the rule's
  right-hand side, instantiated with the recursor's levels, applied to the
  parameters, motives and minors and to the constructor's fields. The
  level count must match, as for delta.

  Each argument of the recursor and of the constructor must have the type
  that its declaration gives it (`declTypes`). In a set-theoretic model a recursor is a
  function on the elements of its arguments' types, so the equation can be
  false for other arguments (`Nat.rec (fun _ => Nat) true s 0 ≡ true`). For
  a type that may be a proposition, untyped iota would even be inconsistent
  with proof irrelevance and the congruence rules: `Or.inl h ≡ Or.inr h'` (two proofs of `a ∨ b`), so
  `Or.rec (fun _ => Nat) (fun _ => 0) (fun _ => 1)` applied to either
  would make `0 ≡ 1`. Typing forbids that motive (`Or` eliminates only
  into `Prop`). That the redex has some type would not do: the declared
  types of the arguments follow from it only with injectivity (`InjWF`),
  which is not proved. A K-like major premise (DESIGN.md §7) needs no rule of its
  own: it is a proof, equal by proof irrelevance to the constructor. -/
  | iota {Γ : Ctx} {c k : Nat} {ls ls' : List Level} {ci : ConstInfo} {ri : RecInfo} {rule : RecRule}
      {args cargs : List Expr} {ts ts' : List (Prod Expr Expr)} :
      Env.find env c = .some ci → ci.kind = .recursor ri → List.length ls = ci.lparams →
      List.length args = ri.nparams + ri.nmotives + ri.nminors + ri.nindices →
      findRule ri.rules k = .some rule → List.length cargs = rule.nparams + rule.nfields →
      declTypes env c ls (args ++ .cons (Expr.apps (.const k ls') cargs) .nil) = .some ts →
      declTypes env k ls' cargs = .some ts' →
      (∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → HasType env U Γ p.1 p.2) →
      IsDefEq env U Γ (.app (Expr.apps (.const c ls) args) (Expr.apps (.const k ls') cargs))
        (Expr.apps (Expr.instL ls rule.rhs) (iotaArgs ri rule.nparams args cargs))
  /-- Projection of a constructor application (DESIGN.md §7). Typed, for
  the reasons given at `iota`. As in `HasType.proj`, if the structure
  `S params` is a proposition then so is the field's type. Without this,
  two proofs `W.mk A ≡ W.mk B` of `inductive W : Prop | mk (p : Prop)`
  would make any two propositions `A` and `B` equal
  (`tests/ProjCollapse.lean`). -/
  | projIota {Γ : Ctx} {S i c np nf : Nat} {ls : List Level} {args : List Expr} {a : Expr}
      {ts : List (Prod Expr Expr)} {l : Level} :
      Env.ctorOf env c = .some (S, (np, nf)) → List.length args = np + nf →
      List.get? args (np + i) = .some a →
      declTypes env c ls args = .some ts →
      (∀ (i : Nat) (p : Prod Expr Expr), List.get? ts i = .some p → HasType env U Γ p.1 p.2) →
      HasType env U Γ (Expr.apps (.const S ls) (ltake np args)) (.sort l) →
      (Level.alwaysZero l = true → ∀ (p : Prod Expr Expr), List.get? ts (np + i) = .some p → HasType env U Γ p.2 (.sort .zero)) →
      IsDefEq env U Γ (.proj S i (Expr.apps (.const c ls) args)) a
  /-- Structure eta (DESIGN.md §8 step 9): a value of a structure-like
  type is the constructor applied to its projections. Unit-like types
  (step 10) are the case of no fields. -/
  | structEta {Γ : Ctx} {t : Expr} {S np c nf : Nat} {ls : List Level} {ps : List Expr} :
      HasType env U Γ t (Expr.apps (.const S ls) ps) →
      Env.structLike env S = .some (np, (c, nf)) → List.length ps = np →
      IsDefEq env U Γ t (Expr.apps (.const c ls) (ps ++ Expr.projs S t 0 nf))
  /-- Nat literals are constructor applications (DESIGN.md §9,
  EXPORT.md §7.2). -/
  | litZero {Γ : Ctx} : natStd env = true → IsDefEq env U Γ (.lit 0) (.const WK.natZero .nil)
  | litSucc {Γ : Ctx} {n : Nat} :
      natStd env = true → IsDefEq env U Γ (.lit (n + 1)) (.app (.const WK.natSucc .nil) (.lit n))
  /-- A string literal is its expansion (DESIGN.md §9b). -/
  | strLit {Γ : Ctx} {s : List Nat} : IsDefEq env U Γ (.str s) (strExpand s)
  /-- `Quot.lift f h (Quot.mk r a) ≡ f a` (DESIGN.md §10a). Typed: when `h`
  does not prove that `f` respects `r`, no function on the quotient
  satisfies it. -/
  | quotLift {Γ : Ctx} {ls ls' : List Level} {α r β f h α' r' a : Expr}
      {ts ts' : List (Prod Expr Expr)} :
      quotOn env = true →
      declTypes env WK.quotLift ls
          (.cons α (.cons r (.cons β (.cons f (.cons h
            (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons a .nil)))) .nil)))))) = .some ts →
      declTypes env WK.quotMk ls' (.cons α' (.cons r' (.cons a .nil))) = .some ts' →
      (∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → HasType env U Γ p.1 p.2) →
      IsDefEq env U Γ
        (Expr.apps (.const WK.quotLift ls)
          (.cons α (.cons r (.cons β (.cons f (.cons h
            (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons a .nil)))) .nil)))))))
        (.app f a)
  /-- `Quot.ind h (Quot.mk r a) ≡ h a` (DESIGN.md §10a), typed like
  `quotLift`. -/
  | quotInd {Γ : Ctx} {ls ls' : List Level} {α r β h α' r' a : Expr}
      {ts ts' : List (Prod Expr Expr)} :
      quotOn env = true →
      declTypes env WK.quotInd ls
          (.cons α (.cons r (.cons β (.cons h
            (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons a .nil)))) .nil))))) = .some ts →
      declTypes env WK.quotMk ls' (.cons α' (.cons r' (.cons a .nil))) = .some ts' →
      (∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → HasType env U Γ p.1 p.2) →
      IsDefEq env U Γ
        (Expr.apps (.const WK.quotInd ls)
          (.cons α (.cons r (.cons β (.cons h
            (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons a .nil)))) .nil))))))
        (.app h a)

end

end Selfcheck
