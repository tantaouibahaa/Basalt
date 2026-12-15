/-!
# Declarations

What replaying a declaration line checks and what it adds (EXPORT.md §5,
DESIGN.md §5, §10, §10a):

* `AX`/`DEF`/`THM`/`OPQ` (`DeclOK.ax` …);
* `IND`: an inductive block. `IndOK` states the admission checks of
  DESIGN.md §10 about *witnesses* (`BlockD`): the decomposition of each
  type into parameters, indices and a sort, of each constructor into
  parameters, fields and result indices, each field's sort, and the shape of
  each recursive field after reduction. The constants the block adds,
  recursors included, are *functions* of the witnesses (`blockEnv`,
  `recType`, `rulesFor`), written after EXPORT.md §7.1;
* `QUOT`: the four quotient constants with the fixed types of EXPORT.md
  §7.3, once `Eq` has Lean's shape.

Replaying produces the new environment (`DeclOK env d env'`): what an
inductive block adds depends on the witnesses, which come from reduction,
so it is not a function of the declaration line alone.
-/

import Selfcheck.Typing

namespace Selfcheck

/-! ## Declaration lines -/

/-- One type of an `IND` line: its name and type, its constructors (names
and types), and the name of its recursor (`T.rec`, numbered by the
converter). -/
structure IndType where
  name : Nat
  type : Expr
  ctors : List (Prod Nat Expr)
  recName : Nat

/-- A declaration line: `AX`, `DEF`, `THM`, `OPQ` with name, number of
universe parameters, type and value; `IND` with the number of universe
parameters, of parameters, and the types of the block; `QUOT`. -/
inductive Decl where
  | ax (c U : Nat) (T : Expr) : Decl
  | defn (c U : Nat) (T v : Expr) : Decl
  | thm (c U : Nat) (T v : Expr) : Decl
  | opq (c U : Nat) (T v : Expr) : Decl
  | ind (L np : Nat) (types : List IndType) : Decl
  | quot : Decl

/-! ## Inductive blocks: witnesses (DESIGN.md §10) -/

/-- A recursive field `(ys) → T_target params idx` (EXPORT.md §7.1), as
found after reduction. `ys` is a telescope over the parameters and the
earlier fields; `idx` is over those and `ys`. -/
structure RecField where
  ys : List Expr
  target : Nat
  idx : List Expr

/-- A field: its type as written in the constructor type (over the
parameters and the earlier fields), its sort, and its recursive shape. -/
structure FieldD where
  type : Expr
  sort : Level
  recf : Option RecField

/-- A constructor: name, declared type, and its decomposition into
parameter binders, fields and result indices (over parameters and
fields). -/
structure CtorD where
  name : Nat
  type : Expr
  params : List Expr
  fields : List FieldD
  idx : List Expr

/-- A type of the block: name, declared type, recursor name, index
telescope (over the parameters) and constructors. -/
structure TypeD where
  name : Nat
  type : Expr
  recName : Nat
  indices : List Expr
  ctors : List CtorD

/-- The block: the shared parameter telescope, the shared level, the
types. -/
structure BlockD where
  params : List Expr
  level : Level
  types : List TypeD

/-- What the checks of a constructor need to know about the block: the
names of its types, their numbers of indices, and its level. -/
structure Shape where
  names : List Nat
  nidx : List Nat
  level : Level

namespace BlockD

def ctorInput (c : CtorD) : Prod Nat Expr := (c.name, c.type)

def typeInput (t : TypeD) : IndType := IndType.mk t.name t.type (List.map ctorInput t.ctors) t.recName

/-- The `IND` line the witnesses describe. -/
def input (b : BlockD) : List IndType := List.map typeInput b.types

/-- The names of the types. -/
def names (b : BlockD) : List Nat := List.map TypeD.name b.types

def recNames (b : BlockD) : List Nat := List.map TypeD.recName b.types

def ctorNamesOf (t : TypeD) : List Nat := List.map CtorD.name t.ctors

def allCtorNames : List TypeD → List Nat
  | .nil => .nil
  | .cons t ts => ctorNamesOf t ++ allCtorNames ts

/-- Every name the block adds. -/
def allNames (b : BlockD) : List Nat := names b ++ allCtorNames b.types ++ recNames b

/-- The constructors of the block, each with the position of its type, in
block order (EXPORT.md §7.1: minor premises are in this order). -/
def flatCtors : Nat → List TypeD → List (Prod Nat CtorD)
  | _, .nil => .nil
  | j, .cons t ts => List.map (fun (c : CtorD) => (j, c)) t.ctors ++ flatCtors (j + 1) ts

def ctors (b : BlockD) : List (Prod Nat CtorD) := flatCtors 0 b.types

def shape (b : BlockD) : Shape :=
  Shape.mk (names b) (List.map (fun (t : TypeD) => List.length t.indices) b.types) b.level

/-- `I_j`'s universe levels in its own declarations. -/
def lv (L : Nat) : List Level := lvlsFrom 0 L

/-- The binder domains of a Pi telescope mention a constant of `cs`. -/
def domsMention (cs : List Nat) : Expr → Bool
  | .pi A b => Expr.mentions cs A || domsMention cs b
  | _ => false

/-- A constructor argument mentions the block (Lean's `is_rec`, computed
syntactically on the declared constructor types). -/
def isRec (b : BlockD) : Bool :=
  lany (fun (p : Prod Nat CtorD) => domsMention (names b) p.2.type) (ctors b)

/-- The block may be a proposition: its level is not provably `≥ 1`. -/
def prop (b : BlockD) : Bool := !Level.neverZero b.level

/-- Field `i` of a constructor with `nf` fields is a proof or one of the
result indices (Lean's syntactic subsingleton elimination). -/
def fieldOK (c : CtorD) : Nat → List FieldD → Bool
  | _, .nil => true
  | i, .cons f fs =>
    (Level.alwaysZero f.sort ||
      lany (fun (x : Expr) => Expr.beq x (.bvar (List.length c.fields - 1 - i))) c.idx) &&
      fieldOK c (i + 1) fs

/-- Large elimination (DESIGN.md §10 "Elimination level", EXPORT.md §7.1):
always unless the block may be a proposition; for a proposition, only for
a single type with no constructor, or one constructor each of whose fields
is a proof or a result index. -/
def large (b : BlockD) : Bool :=
  Level.neverZero b.level ||
    (match b.types with
     | .cons t .nil =>
       (match t.ctors with
        | .nil => true
        | .cons c .nil => fieldOK c 0 c.fields
        | _ => false)
     | _ => false)

/-- K-like reduction (DESIGN.md §7): a proposition, one type, one
constructor, no fields. -/
def kflag (b : BlockD) : Bool :=
  Level.alwaysZero b.level &&
    (match b.types with
     | .cons t .nil =>
       (match t.ctors with
        | .cons c .nil => Nat.beq (List.length c.fields) 0
        | _ => false)
     | _ => false)

/-- The recursors' universe parameters: `[u] ++ lparams` with large
elimination (EXPORT.md §7.1). -/
def recL (b : BlockD) (L : Nat) : Nat := if large b then L + 1 else L

/-- The motives' sort. -/
def elim (b : BlockD) : Level := if large b then .param 0 else .zero

/-- The block's levels inside the recursors (shifted past `u`). -/
def lv' (b : BlockD) (L : Nat) : List Level := if large b then lvlsFrom 1 L else lvlsFrom 0 L

/-! ## Recursor generation (EXPORT.md §7.1)

The recursor of type `dj` is
`Π params, Π motives, Π minors, Π indices, Π (t : I_dj params indices), motive_dj indices t`.
Each piece below says at which depth it lives (what is bound outside it,
outermost first); a piece taken from a constructor or a type is lifted
over the binders inserted since. -/

/-- `liftN b cb ∘ liftN a ca`. -/
def lift2 (a ca b cb : Nat) (e : Expr) : Expr := Expr.liftN b cb (Expr.liftN a ca e)

/-- Lift a telescope `[y₀, …]` over the parameters and `i` earlier fields
(`yₖ` is under `k` more binders): the fields' references by `a`, the
parameters' by `b`. -/
def liftTele2 (a b i : Nat) : Nat → List Expr → List Expr
  | _, .nil => .nil
  | k, .cons y ys => .cons (lift2 a k b (k + i + a) y) (liftTele2 a b i (k + 1) ys)

/-- Motive `j`, under the parameters and the motives before it:
`Π indices, Π (t : I_j params indices), Sort elim`. -/
def motiveTy (np : Nat) (lv : List Level) (el : Level) (j : Nat) (t : TypeD) : Expr :=
  let ni := List.length t.indices
  Expr.pis (Expr.liftTele j 0 (Expr.instLs lv t.indices))
    (.pi (Expr.apps (.const t.name lv) (Expr.vars np (ni + j) ++ Expr.vars ni 0)) (.sort el))

def motivesFrom (np : Nat) (lv : List Level) (el : Level) : Nat → List TypeD → List Expr
  | _, .nil => .nil
  | j, .cons t ts => .cons (motiveTy np lv el j t) (motivesFrom np lv el (j + 1) ts)

/-- The induction hypothesis for recursive field `i`, the `r`-th one, of
constructor `q` with `nf` fields, under the parameters, the `m` motives,
the minors before `q`, the fields and the hypotheses before it:
`Π ys, motive_t idx (field ys)`. -/
def ihType (np m q nf : Nat) (lv : List Level) (i r : Nat) (rf : RecField) : Expr :=
  let ny := List.length rf.ys
  let a := nf - i + r
  Expr.pis (liftTele2 a (m + q) i 0 (Expr.instLs lv rf.ys))
    (.app (Expr.apps (.bvar (ny + r + nf + q + (m - 1 - rf.target)))
        (List.map (lift2 a ny (m + q) (ny + i + a)) (Expr.instLs lv rf.idx)))
      (Expr.apps (.bvar (ny + r + (nf - 1 - i))) (Expr.vars ny 0)))

def ihTypes (np m q nf : Nat) (lv : List Level) : Nat → Nat → List FieldD → List Expr
  | _, _, .nil => .nil
  | i, r, .cons f fs =>
    (match f.recf with
     | .some rf => .cons (ihType np m q nf lv i r rf) (ihTypes np m q nf lv (i + 1) (r + 1) fs)
     | .none => ihTypes np m q nf lv (i + 1) r fs)

/-- The field types of a constructor. -/
def fieldTypes (c : CtorD) : List Expr := List.map FieldD.type c.fields

/-- Minor premise `q`, for constructor `c` of type `j`, under the
parameters, the motives and the minors before it:
`Π fields, Π ihs, motive_j idx (c params fields)`. -/
def minorTy (np m : Nat) (lv : List Level) (q j : Nat) (c : CtorD) : Expr :=
  let nf := List.length c.fields
  let ihs := ihTypes np m q nf lv 0 0 c.fields
  let nr := List.length ihs
  Expr.pis (Expr.liftTele (m + q) 0 (Expr.instLs lv (fieldTypes c)) ++ ihs)
    (.app (Expr.apps (.bvar (nr + nf + q + (m - 1 - j)))
        (List.map (lift2 nr 0 (m + q) (nf + nr)) (Expr.instLs lv c.idx)))
      (Expr.apps (.const c.name lv) (Expr.vars np (nr + nf + q + m) ++ Expr.vars nf nr)))

def minorsFrom (np m : Nat) (lv : List Level) : Nat → List (Prod Nat CtorD) → List Expr
  | _, .nil => .nil
  | q, .cons p ps => .cons (minorTy np m lv q p.1 p.2) (minorsFrom np m lv (q + 1) ps)

/-- Parameters, motives and minors: the recursors' common prefix. -/
def prefixOf (b : BlockD) (L : Nat) : List Expr :=
  let np := List.length b.params
  let m := List.length b.types
  Expr.instLs (lv' b L) b.params ++ motivesFrom np (lv' b L) (elim b) 0 b.types ++
    minorsFrom np m (lv' b L) 0 (ctors b)

/-- The type of the recursor of type `dj`. -/
def recType (b : BlockD) (L dj : Nat) (t : TypeD) : Expr :=
  let np := List.length b.params
  let m := List.length b.types
  let nc := List.length (ctors b)
  let ni := List.length t.indices
  Expr.pis (prefixOf b L ++ Expr.liftTele (m + nc) 0 (Expr.instLs (lv' b L) t.indices))
    (.pi (Expr.apps (.const t.name (lv' b L)) (Expr.vars np (ni + m + nc) ++ Expr.vars ni 0))
      (.app (Expr.apps (.bvar (ni + 1 + nc + (m - 1 - dj))) (Expr.vars ni 1)) (.bvar 0)))

/-- The argument of the minor premise for recursive field `i`, under the
prefix and the fields: `fun ys => rec_t params motives minors idx (field ys)`. -/
def ihArg (b : BlockD) (L nf i : Nat) (rf : RecField) : Expr :=
  let np := List.length b.params
  let m := List.length b.types
  let nc := List.length (ctors b)
  let ny := List.length rf.ys
  let a := nf - i
  Expr.lams (liftTele2 a (m + nc) i 0 (Expr.instLs (lv' b L) rf.ys))
    (Expr.apps (.const ((List.get? (recNames b) rf.target).getD 0) (lvlsFrom 0 (recL b L)))
      (Expr.vars np (ny + nf + nc + m) ++ Expr.vars m (ny + nf + nc) ++ Expr.vars nc (ny + nf) ++
        List.map (lift2 a ny (m + nc) (ny + i + a)) (Expr.instLs (lv' b L) rf.idx) ++
        .cons (Expr.apps (.bvar (ny + nf - 1 - i)) (Expr.vars ny 0)) .nil))

def ihArgs (b : BlockD) (L nf : Nat) : Nat → List FieldD → List Expr
  | _, .nil => .nil
  | i, .cons f fs =>
    (match f.recf with
     | .some rf => .cons (ihArg b L nf i rf) (ihArgs b L nf (i + 1) fs)
     | .none => ihArgs b L nf (i + 1) fs)

/-- The body of the iota rule of constructor `q`, under the prefix and the
fields: `minor_q fields ihs`. -/
def ruleBody (b : BlockD) (L q : Nat) (c : CtorD) : Expr :=
  let nf := List.length c.fields
  let nc := List.length (ctors b)
  Expr.apps (.bvar (nf + (nc - 1 - q))) (Expr.vars nf 0 ++ ihArgs b L nf 0 c.fields)

/-- The field telescope of constructor `c` under the prefix. -/
def ruleFields (b : BlockD) (L : Nat) (c : CtorD) : List Expr :=
  Expr.liftTele (List.length b.types + List.length (ctors b)) 0 (Expr.instLs (lv' b L) (fieldTypes c))

/-- The iota rule of constructor `q` (EXPORT.md §7.1). -/
def ruleOf (b : BlockD) (L q : Nat) (c : CtorD) : RecRule :=
  RecRule.mk c.name (List.length c.fields) (Expr.lams (prefixOf b L ++ ruleFields b L c) (ruleBody b L q c))

/-- The rules of the recursor of type `dj`. -/
def rulesFor (b : BlockD) (L dj : Nat) : Nat → List (Prod Nat CtorD) → List RecRule
  | _, .nil => .nil
  | q, .cons p ps =>
    if Nat.beq p.1 dj then .cons (ruleOf b L q p.2) (rulesFor b L dj (q + 1) ps)
    else rulesFor b L dj (q + 1) ps

/-! ## The constants a block adds -/

def typeConsts (b : BlockD) (L : Nat) : List (Prod Nat ConstInfo) :=
  List.map (fun (t : TypeD) => (t.name, ConstInfo.mk L t.type .none
    (.induct (List.length b.params) (List.length t.indices) (names b) (ctorNamesOf t) (isRec b) (prop b))))
    b.types

def ctorConstsOf (b : BlockD) (L : Nat) (I : Nat) : Nat → List CtorD → List (Prod Nat ConstInfo)
  | _, .nil => .nil
  | k, .cons c cs =>
    .cons (c.name, ConstInfo.mk L c.type .none (.ctor I k (List.length b.params) (List.length c.fields)))
      (ctorConstsOf b L I (k + 1) cs)

def ctorConsts (b : BlockD) (L : Nat) : List TypeD → List (Prod Nat ConstInfo)
  | .nil => .nil
  | .cons t ts => ctorConstsOf b L t.name 0 t.ctors ++ ctorConsts b L ts

def recInfoOf (b : BlockD) (L dj : Nat) (t : TypeD) : RecInfo :=
  RecInfo.mk t.name (List.length b.params) (List.length b.types) (List.length (ctors b))
    (List.length t.indices) (kflag b) (prop b) (rulesFor b L dj 0 (ctors b))

def recConstsFrom (b : BlockD) (L : Nat) : Nat → List TypeD → List (Prod Nat ConstInfo)
  | _, .nil => .nil
  | dj, .cons t ts =>
    .cons (t.recName, ConstInfo.mk (recL b L) (recType b L dj t) .none (.recursor (recInfoOf b L dj t)))
      (recConstsFrom b L (dj + 1) ts)

/-- Push constants onto an environment, in order. -/
def pushAll : Env → List (Prod Nat ConstInfo) → Env
  | env, .nil => env
  | env, .cons p ps => pushAll (.cons p env) ps

/-- The environment after the block (EXPORT.md §5: types, then
constructors, then recursors). -/
def blockEnv (b : BlockD) (L : Nat) (env : Env) : Env :=
  pushAll env (typeConsts b L ++ ctorConsts b L b.types ++ recConstsFrom b L 0 b.types)

/-- The types of the block as axioms: the environment constructors are
checked in (DESIGN.md §10). -/
def axEnv (ts : List IndType) (L : Nat) (env : Env) : Env :=
  pushAll env (List.map (fun (t : IndType) => (t.name, ConstInfo.mk L t.type .none .ax)) ts)

/-- The iota rule's left-hand side, under the prefix and the fields:
`rec_dj params motives minors idx (c params fields)` (for the self-check). -/
def ruleLhs (b : BlockD) (L : Nat) (t : TypeD) (c : CtorD) : Expr :=
  let np := List.length b.params
  let m := List.length b.types
  let nc := List.length (ctors b)
  let nf := List.length c.fields
  Expr.apps (.const t.recName (lvlsFrom 0 (recL b L)))
    (Expr.vars (np + m + nc) nf ++ List.map (Expr.liftN (m + nc) nf) (Expr.instLs (lv' b L) c.idx) ++
      .cons (Expr.apps (.const c.name (lv' b L)) (Expr.vars np (nf + nc + m) ++ Expr.vars nf 0)) .nil)

end BlockD

/-! ## Admission checks (DESIGN.md §10) -/

/-- Push a telescope onto a context. -/
def pushTele : Ctx → List Expr → Ctx
  | Γ, .nil => Γ
  | Γ, .cons A As => pushTele (.cons (LocalDecl.mk A .none) Γ) As

/-- Pointwise definitional equality of two telescopes, each element under
the left one's earlier elements. -/
inductive TeleDefEq (env : Env) (U : Nat) : Ctx → List Expr → List Expr → Prop where
  | nil {Γ : Ctx} : TeleDefEq env U Γ .nil .nil
  | cons {Γ : Ctx} {A A' : Expr} {As As' : List Expr} :
      IsDefEq env U Γ A A' → TeleDefEq env U (.cons (LocalDecl.mk A .none) Γ) As As' →
      TeleDefEq env U Γ (.cons A As) (.cons A' As')

/-- Lean's `check_uniform_ind_occs` (DESIGN.md §10): every occurrence of a
type of the block `cs` is applied to the block's levels `lv` and to the
`np` parameter binders (`off` binders are above, `k` arguments are
applied to the current term). -/
def uniformOK (cs : List Nat) (np : Nat) (lv : List Level) : Nat → Nat → Expr → Bool
  | off, k, .app f a =>
    uniformOK cs np lv off (k + 1) f &&
      (if headIn cs f then
         (if Nat.ble (nargs f + 1) np then Expr.beq a (.bvar (off - 1 - nargs f))
          else uniformOK cs np lv off 0 a)
       else uniformOK cs np lv off 0 a)
  | off, k, .const n ls =>
    if memNat n cs then Nat.ble np k && Nat.ble np off && levelsBeq ls lv else true
  | off, _, .lam A b => uniformOK cs np lv off 0 A && uniformOK cs np lv (off + 1) 0 b
  | off, _, .pi A b => uniformOK cs np lv off 0 A && uniformOK cs np lv (off + 1) 0 b
  | off, _, .letE T v b =>
    uniformOK cs np lv off 0 T && uniformOK cs np lv off 0 v && uniformOK cs np lv (off + 1) 0 b
  | off, _, .proj _ _ e => uniformOK cs np lv off 0 e
  | _, _, _ => true
where
  headIn (cs : List Nat) : Expr → Bool
    | .app f _ => headIn cs f
    | .const n _ => memNat n cs
    | _ => false
  nargs : Expr → Nat
    | .app f _ => nargs f + 1
    | _ => 0

/-- No term of the list mentions the block. -/
def free (cs : List Nat) (es : List Expr) : Bool := lall (fun (e : Expr) => !Expr.mentions cs e) es

/-- A field's shape (DESIGN.md §10, strict positivity): up to definitional
equality, it does not mention the block, or it is
`Π ys, I_t params idx` with `ys` and `idx` free of the block and the
`np` parameters exactly the block's (`i` fields precede it). -/
inductive FieldKindOK (env : Env) (L : Nat) (sh : Shape) (np : Nat) : Ctx → Nat → FieldD → Prop where
  | nonrec {Γ : Ctx} {i : Nat} {f : FieldD} {F : Expr} :
      f.recf = .none → IsDefEq env L Γ f.type F → Expr.mentions sh.names F = false →
      FieldKindOK env L sh np Γ i f
  | recur {Γ : Ctx} {i : Nat} {f : FieldD} {rf : RecField} {I ni : Nat} :
      f.recf = .some rf → List.get? sh.names rf.target = .some I → List.get? sh.nidx rf.target = .some ni →
      List.length rf.idx = ni →
      free sh.names rf.ys = true → free sh.names rf.idx = true →
      IsDefEq env L Γ f.type
        (Expr.pis rf.ys (Expr.apps (.const I (BlockD.lv L))
          (Expr.vars np (i + List.length rf.ys) ++ rf.idx))) →
      FieldKindOK env L sh np Γ i f

/-- The fields of a constructor, each in the context of the parameters and
the earlier fields: its sort, the universe constraint (DESIGN.md §10: the
field's sort is `≤` the block's level unless the block is a proposition),
and its shape. -/
inductive FieldsOK (env : Env) (L : Nat) (sh : Shape) (np : Nat) : Ctx → Nat → List FieldD → Prop where
  | nil {Γ : Ctx} {i : Nat} : FieldsOK env L sh np Γ i .nil
  | cons {Γ : Ctx} {i : Nat} {f : FieldD} {fs : List FieldD} :
      HasType env L Γ f.type (.sort f.sort) →
      (Level.alwaysZero sh.level = true ∨ Level.Le f.sort sh.level) →
      FieldKindOK env L sh np Γ i f →
      FieldsOK env L sh np (.cons (LocalDecl.mk f.type .none) Γ) (i + 1) fs →
      FieldsOK env L sh np Γ i (.cons f fs)

/-- A constructor of the type `I` with `ni` indices (DESIGN.md §10
"Constructors"), checked in `envAx` (the block's types as axioms), for a
block with parameters `params`. -/
structure CtorOK (envAx : Env) (L : Nat) (params : List Expr) (sh : Shape) (I ni : Nat) (c : CtorD) : Prop where
  uniform : uniformOK sh.names (List.length params) (BlockD.lv L) 0 0 c.type = true
  typed : ∃ s, HasType envAx L .nil c.type (.sort s)
  shape : c.type = Expr.pis (c.params ++ BlockD.fieldTypes c)
    (Expr.apps (.const I (BlockD.lv L))
      (Expr.vars (List.length params) (List.length c.fields) ++ c.idx))
  paramsOK : TeleDefEq envAx L .nil c.params params
  nidx : List.length c.idx = ni
  idxFree : free sh.names c.idx = true
  fields : FieldsOK envAx L sh (List.length params) (pushTele .nil c.params) 0 c.fields

/-- A type of the block (DESIGN.md §10 "Types"): it is a type, and it is
`Π params, Π indices, Sort level` up to definitional equality, with the
block's parameters and level. -/
structure TypeOK (env envAx : Env) (L : Nat) (params : List Expr) (sh : Shape) (t : TypeD) : Prop where
  typed : ∃ s, HasType env L .nil t.type (.sort s)
  shape : IsDefEq env L .nil t.type (Expr.pis (params ++ t.indices) (.sort sh.level))
  ctors : ∀ (k : Nat) (c : CtorD), List.get? t.ctors k = .some c →
    CtorOK envAx L params sh t.name (List.length t.indices) c

/-- Defense in depth (DESIGN.md §10): in the final environment, each
recursor's type is a type, and each iota rule's left-hand side and its
reduct have a common type. -/
structure GenOK (env' : Env) (L : Nat) (b : BlockD) : Prop where
  recTypes : ∀ (dj : Nat) (t : TypeD), List.get? b.types dj = .some t →
    ∃ s, HasType env' (BlockD.recL b L) .nil (BlockD.recType b L dj t) (.sort s)
  rules : ∀ (q dj : Nat) (c : CtorD) (t : TypeD), List.get? (BlockD.ctors b) q = .some (dj, c) →
    List.get? b.types dj = .some t →
    ∃ T, HasType env' (BlockD.recL b L) (pushTele .nil (BlockD.prefixOf b L ++ BlockD.ruleFields b L c))
        (BlockD.ruleLhs b L t c) T ∧
      HasType env' (BlockD.recL b L) (pushTele .nil (BlockD.prefixOf b L ++ BlockD.ruleFields b L c))
        (BlockD.ruleBody b L q c) T

/-- Every name is fresh in `env`, and the names are distinct. -/
def freshNames (env : Env) (ns : List Nat) : Bool :=
  nodupNat ns && lall (fun (n : Nat) => match Env.find env n with
    | .some _ => false
    | .none => true) ns

/-- An inductive block is admissible with witnesses `b`, and adds the
constants of `blockEnv` (DESIGN.md §10). -/
structure IndOK (env : Env) (L np : Nat) (ts : List IndType) (b : BlockD) : Prop where
  input : BlockD.input b = ts
  nonempty : 0 < List.length b.types
  nparams : List.length b.params = np
  fresh : freshNames env (BlockD.allNames b) = true
  types : ∀ (j : Nat) (t : TypeD), List.get? b.types j = .some t →
    TypeOK env (BlockD.axEnv ts L env) L b.params (BlockD.shape b) t
  gen : GenOK (BlockD.blockEnv b L env) L b

/-! ## Quotients (DESIGN.md §10a, EXPORT.md §7.3) -/

/-- `Eq.{u} : {α : Sort u} → α → α → Prop`. -/
def eqType : Expr := .pi (.sort (.param 0)) (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero)))

/-- `Eq.refl.{u} : {α : Sort u} → (a : α) → @Eq.{u} α a a`. -/
def eqReflType : Expr :=
  .pi (.sort (.param 0)) (.pi (.bvar 0) (Expr.apps (.const WK.eq [.param 0]) [.bvar 1, .bvar 0, .bvar 0]))

/-- `Eq` has exactly Lean's shape (EXPORT.md §8.2): one universe
parameter, two parameters, the type above, the single constructor
`Eq.refl`. -/
def eqStd (env : Env) : Bool :=
  match Env.find env WK.eq, Env.find env WK.eqRefl with
  | .some e, .some r =>
    (match e.kind, r.kind with
     | .induct np _ all cs _ _, .ctor ri _ _ _ =>
       Nat.beq e.lparams 1 && Nat.beq np 2 && Expr.beq e.type eqType &&
         (match all, cs with
          | .cons a .nil, .cons c .nil => Nat.beq a WK.eq && Nat.beq c WK.eqRefl
          | _, _ => false) &&
         Nat.beq ri WK.eq && Nat.beq r.lparams 1 && Expr.beq r.type eqReflType
     | _, _ => false)
  | _, _ => false

/-- `α → α → Prop`, under `α`. -/
def relType : Expr := .pi (.bvar 0) (.pi (.bvar 1) (.sort .zero))

/-- `Quot.{u} : {α : Sort u} → (r : α → α → Prop) → Sort (max 1 u)`. -/
def quotType : Expr :=
  .pi (.sort (.param 0)) (.pi relType (.sort (.max (.succ .zero) (.param 0))))

/-- `Quot.mk.{u} : {α : Sort u} → (r : α → α → Prop) → (a : α) → @Quot.{u} α r`. -/
def quotMkType : Expr :=
  .pi (.sort (.param 0)) (.pi relType
    (.pi (.bvar 1) (Expr.apps (.const WK.quot [.param 0]) [.bvar 2, .bvar 1])))

/-- `Quot.lift.{u,v} : {α : Sort u} → {r : α → α → Prop} → {β : Sort v} →
(f : α → β) → (∀ a b : α, r a b → @Eq.{v} β (f a) (f b)) → @Quot.{u} α r → β`. -/
def quotLiftType : Expr :=
  .pi (.sort (.param 0)) (.pi relType (.pi (.sort (.param 1)) (.pi (.pi (.bvar 2) (.bvar 1))
    (.pi (.pi (.bvar 3) (.pi (.bvar 4) (.pi (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
        (Expr.apps (.const WK.eq [.param 1]) [.bvar 4, .app (.bvar 3) (.bvar 2), .app (.bvar 3) (.bvar 1)]))))
      (.pi (Expr.apps (.const WK.quot [.param 0]) [.bvar 4, .bvar 3]) (.bvar 3))))))

/-- `Quot.ind.{u} : {α : Sort u} → {r : α → α → Prop} → {β : @Quot.{u} α r → Prop} →
(mk : ∀ a : α, β (@Quot.mk.{u} α r a)) → ∀ q : @Quot.{u} α r, β q`. -/
def quotIndType : Expr :=
  .pi (.sort (.param 0)) (.pi relType
    (.pi (.pi (Expr.apps (.const WK.quot [.param 0]) [.bvar 1, .bvar 0]) (.sort .zero))
      (.pi (.pi (.bvar 2) (.app (.bvar 1) (Expr.apps (.const WK.quotMk [.param 0]) [.bvar 3, .bvar 2, .bvar 0])))
        (.pi (Expr.apps (.const WK.quot [.param 0]) [.bvar 3, .bvar 2]) (.app (.bvar 2) (.bvar 0))))))

/-- The four constants `QUOT` adds. -/
def quotConsts : List (Prod Nat ConstInfo) :=
  [(WK.quot, ConstInfo.mk 1 quotType .none (.quot .type)),
   (WK.quotMk, ConstInfo.mk 1 quotMkType .none (.quot .mk)),
   (WK.quotLift, ConstInfo.mk 2 quotLiftType .none (.quot .lift)),
   (WK.quotInd, ConstInfo.mk 1 quotIndType .none (.quot .ind))]

/-- `QUOT` is admissible (DESIGN.md §10a): `Eq` has Lean's shape, the
names are fresh (so it happens once), and, as defense in depth, the four
types are types. -/
structure QuotOK (env : Env) : Prop where
  eq : eqStd env = true
  fresh : freshNames env [WK.quot, WK.quotMk, WK.quotLift, WK.quotInd] = true
  types : ∀ (k : Nat) (c : Nat) (ci : ConstInfo), List.get? quotConsts k = .some (c, ci) →
    ∃ s, HasType (BlockD.pushAll env quotConsts) ci.lparams .nil ci.type (.sort s)

/-! ## Replay -/

/-- What replay checks for each declaration (DESIGN.md §5,
per-declaration checks; §10; §10a) and the environment it builds. For
`AX`…`OPQ`: the name is fresh, the type is a type, the value has the
type, and a theorem's type is a proposition. (Distinct universe
parameters are automatic: parameters are positions.) -/
inductive DeclOK (env : Env) : Decl → Env → Prop where
  | ax {c U : Nat} {T : Expr} {u : Level} :
      Env.find env c = .none → HasType env U .nil T (.sort u) →
      DeclOK env (.ax c U T) (.cons (c, ConstInfo.mk U T .none .ax) env)
  | defn {c U : Nat} {T v : Expr} {u : Level} :
      Env.find env c = .none → HasType env U .nil T (.sort u) → HasType env U .nil v T →
      DeclOK env (.defn c U T v) (.cons (c, ConstInfo.mk U T (.some v) .defn) env)
  | thm {c U : Nat} {T v : Expr} :
      Env.find env c = .none → HasType env U .nil T (.sort .zero) → HasType env U .nil v T →
      DeclOK env (.thm c U T v) (.cons (c, ConstInfo.mk U T (.some v) .thm) env)
  | opq {c U : Nat} {T v : Expr} {u : Level} :
      Env.find env c = .none → HasType env U .nil T (.sort u) → HasType env U .nil v T →
      DeclOK env (.opq c U T v) (.cons (c, ConstInfo.mk U T .none .opq) env)
  | ind {L np : Nat} {ts : List IndType} {b : BlockD} :
      IndOK env L np ts b → DeclOK env (.ind L np ts) (BlockD.blockEnv b L env)
  | quot : QuotOK env → DeclOK env .quot (BlockD.pushAll env quotConsts)

/-- Replaying a list of declarations, in order, from `env`: every
declaration is checked in the environment built by the ones before it. -/
inductive Replays : Env → List Decl → Env → Prop where
  | nil {env : Env} : Replays env .nil env
  | cons {env env' env'' : Env} {d : Decl} {ds : List Decl} :
      DeclOK env d env' → Replays env' ds env'' → Replays env (.cons d ds) env''

end Selfcheck
