/-!
# The reference checker

An executable type checker for the judgment of `Selfcheck.Typing`, written
to be evaluated by the kernel (`decide`) on small exports.

**Structure.** The checker's three mutually recursive procedures, type
inference, weak head normalization and definitional equality, are the
fields of a structure `Fns`. `step env U r` builds one level of the
checker out of the previous level `r`: every recursive call goes to `r`.
`fns env U n` iterates `step` `n` times from `bot`, which gives up on
everything, so `n` is the fuel: running out of it only makes the checker
answer "no" (`none`, `false`) or stop reducing. Soundness is then proved
one level at a time (`Selfcheck.Sound`).

**What it does**, following the kernel (DESIGN.md §6–§8) in a simplified
form:
* inference is the kernel's checking-mode `infer`; there is no
  infer-only mode, since every inferred type must come with a derivation;
* `whnf` does beta, zeta, zeta-delta and delta, unfolding definitions
  eagerly (no reducibility hints);
* `isDefEq` tries alpha-equality, then reduces the sides one step at a time
  (`lazySteps`: everything but delta first, then `lazyDelta`), then compares
  weak head normal forms
  structurally (sorts by level equivalence, binders, application
  congruence, constants with equivalent levels), then function eta, then
  proof irrelevance.
* Universe-level equivalence is decided by a sound but incomplete test
  (`Level.leq`), not the kernel's complete procedure.
-/

import Selfcheck.Strings

namespace Selfcheck

/-! ## Universe levels -/

namespace Level

/-- `succ l`, pushed through `max`. -/
def succMax : Level → Level
  | max a b => max (succMax a) (succMax b)
  | l => succ l

/-- Simplification preserving the value: `imax a b` is `max a b` when `b`
is never zero and `0` when `b` is always zero, and `succ` is pushed
through `max`. -/
def simp : Level → Level
  | zero => zero
  | succ l => succMax (simp l)
  | max a b => max (simp a) (simp b)
  | imax a b =>
    if neverZero b then max (simp a) (simp b)
    else if alwaysZero b then zero
    else imax (simp a) (simp b)
  | param i => param i

/-- A sound test for `l₂ ≤ l₁` under every assignment, with fuel. -/
def geqF : Nat → Level → Level → Bool
  | 0, _, _ => false
  | n + 1, l₁, l₂ =>
    if beq l₁ l₂ then true else
    match l₂ with
    | zero => true
    | max a b => geqF n l₁ a && geqF n l₁ b
    | imax a b => geqF n l₁ a && geqF n l₁ b
    | _ =>
      match l₁ with
      | succ a =>
        (match l₂ with
         | succ b => geqF n a b
         | _ => false) || geqF n a l₂
      | max a b => geqF n a l₂ || geqF n b l₂
      | imax _ b => geqF n b l₂
      | _ => false

/-- A sound test for level equivalence. -/
def equiv (l₁ l₂ : Level) : Bool :=
  beq l₁ l₂ ||
    (let a := simp l₁
     let b := simp l₂
     geqF 1000 a b && geqF 1000 b a)

/-- A sound test for `l₂ ≤ l₁` under every assignment. -/
def geq (l₁ l₂ : Level) : Bool := geqF 1000 (simp l₁) (simp l₂)

def equivs : List Level → List Level → Bool
  | .nil, .nil => true
  | .cons a as, .cons b bs => equiv a b && equivs as bs
  | _, _ => false

end Level

/-! ## Environment lookup -/

/-- `Env.find` with a `match` on `Nat.beq` where `Env.find` has an `if`:
the kernel's evaluation (`decide`) then does not unfold the `Decidable`
instance of `if` at every entry it passes, which was most of its work on
the Prelude. `Env.findC_eq` shows the two equal. -/
def Env.findC : Env → Nat → Option ConstInfo
  | .nil, _ => .none
  | .cons p env, c =>
    (match Nat.beq p.1 c with
     | true => .some p.2
     | false => Env.findC env c)

/-! ## Option helpers -/

def obind {α β : Type} (o : Option α) (f : α → Option β) : Option β :=
  match o with
  | .some a => f a
  | .none => .none

def oguard {α : Type} (c : Bool) (x : Option α) : Option α :=
  match c with
  | true => x
  | false => .none

def obool {α : Type} (o : Option α) (f : α → Bool) : Bool :=
  match o with
  | .some a => f a
  | .none => false

def isNone {α : Type} : Option α → Bool
  | .none => true
  | .some _ => false

def headOpt {α : Type} : List α → Option α
  | .nil => .none
  | .cons x _ => .some x

/-- `f k x₀ && f (k+1) x₁ && …`. -/
def allIdx {α : Type} (f : Nat → α → Bool) : Nat → List α → Bool
  | _, .nil => true
  | k, .cons x xs => f k x && allIdx f (k + 1) xs

/-- Pointwise structural equality of term lists. -/
def exprsBeq : List Expr → List Expr → Bool
  | .nil, .nil => true
  | .cons a as, .cons b bs => Expr.beq a b && exprsBeq as bs
  | _, _ => false

namespace Expr

def asPi : Expr → Option (Prod Expr Expr)
  | pi A B => .some (A, B)
  | _ => .none

def asConst : Expr → Option (Prod Nat (List Level))
  | const c ls => .some (c, ls)
  | _ => .none

/-- `[A₀, …, Aₙ₋₁]` and the body, for the first `n` Pi binders (syntactically). -/
def splitN : Nat → Expr → Option (Prod (List Expr) Expr)
  | 0, e => .some (.nil, e)
  | n + 1, pi A B =>
    (match splitN n B with
     | .some p => .some (.cons A p.1, p.2)
     | .none => .none)
  | _ + 1, _ => .none

/-- All the Pi binders (syntactically). -/
def splitAll : Expr → Prod (List Expr) Expr
  | pi A B => (.cons A (splitAll B).1, (splitAll B).2)
  | e => (.nil, e)

end Expr

/-- A Nat literal in constructor form. -/
def litCtor : Nat → Expr
  | 0 => .const WK.natZero .nil
  | n + 1 => .app (.const WK.natSucc .nil) (.lit n)

/-! ## One level of the checker -/

/-- Type inference, weak head normalization and definitional equality. -/
structure Fns where
  infer : Ctx → Expr → Option Expr
  whnf : Ctx → Expr → Expr
  isDefEq : Ctx → Expr → Expr → Bool
  /-- A cheap type for an argument (`quickType`), if there is one. -/
  argType : Ctx → Expr → Option Expr
  /-- Inference for `typed`, the same function at every level of `fns`. -/
  redexArg : Ctx → Expr → Expr → Bool

/-- The checker with no fuel left. -/
def bot : Fns := Fns.mk (fun _ _ => .none) (fun _ e => e) (fun _ _ _ => false) (fun _ _ => .none) (fun _ _ _ => false)

namespace Fns

/-- `e : T`: infer, then compare. -/
def check (r : Fns) (Γ : Ctx) (e T : Expr) : Bool :=
  match r.infer Γ e with
  | .some T' => r.isDefEq Γ T' T
  | .none => false

/-- The sort of a type: infer, then reduce to `Sort u`. -/
def inferSort (r : Fns) (Γ : Ctx) (A : Expr) : Option Level :=
  match r.infer Γ A with
  | .some S =>
    (match r.whnf Γ S with
     | .sort u => .some u
     | _ => .none)
  | .none => .none

/-- `A` is a proposition. -/
def isProp (r : Fns) (Γ : Ctx) (A : Expr) : Bool := obool (r.inferSort Γ A) Level.alwaysZero

end Fns

/-- Inference of an application `f a`, once `f : F`: reduce `F` to a
function type and check the argument against its domain. -/
def inferApp (r : Fns) (Γ : Ctx) (F a : Expr) : Option Expr :=
  match r.whnf Γ F with
  | .pi A B => if r.check Γ a A then .some (Expr.inst B a) else .none
  | _ => .none

/-- Inference of a constant (DESIGN.md §6, `Const`). -/
def inferConst (env : Env) (U : Nat) (c : Nat) (ls : List Level) : Option Expr :=
  match Env.findC env c with
  | .some ci =>
    if Nat.beq (List.length ls) ci.lparams && Level.allWf U ls then .some (Expr.instL ls ci.type) else .none
  | .none => .none

/-- The type of `e.i` (DESIGN.md §6, `Proj`), given the type `E` of `e`. -/
def projType (env : Env) (r : Fns) (Γ : Ctx) (S i : Nat) (e E : Expr) : Option Expr :=
  let W := r.whnf Γ E
  obind (Expr.asConst (Expr.spine W).1) (fun h =>
    oguard (Nat.beq h.1 S) (
      obind (Env.structInfo env S) (fun si =>
        oguard (Nat.beq (List.length (Expr.spine W).2) si.1) (
          obind (Env.findC env si.2.1) (fun ci =>
            obind (instParams (Expr.instL h.2 ci.type) (Expr.spine W).2) (fun t =>
              obind (projWalk S e 0 i t) (fun Tn =>
                obind (r.inferSort Γ W) (fun l =>
                  oguard (!Level.alwaysZero l || lall (r.isProp Γ) Tn.2) (.some Tn.1)))))))))

/-- Inference of a projection. -/
def inferProj (env : Env) (r : Fns) (Γ : Ctx) (S i : Nat) (e : Expr) : Option Expr :=
  obind (r.infer Γ e) (projType env r Γ S i e)

/-- Type inference (DESIGN.md §6, checking mode). -/
def stepInfer (env : Env) (U : Nat) (r : Fns) (Γ : Ctx) : Expr → Option Expr
  | .bvar i =>
    (match List.get? Γ i with
     | .some d => .some (Expr.liftN (i + 1) 0 d.type)
     | .none => .none)
  | .sort l => if Level.wf U l then .some (.sort (.succ l)) else .none
  | .const c ls => inferConst env U c ls
  | .app f a =>
    (match r.infer Γ f with
     | .some F => inferApp r Γ F a
     | .none => .none)
  | .lam A b =>
    (match r.inferSort Γ A with
     | .some _ =>
       (match r.infer (LocalDecl.mk A .none :: Γ) b with
        | .some B => .some (.pi A B)
        | .none => .none)
     | .none => .none)
  | .pi A B =>
    (match r.inferSort Γ A with
     | .some u =>
       (match r.inferSort (LocalDecl.mk A .none :: Γ) B with
        | .some v => .some (.sort (.imax u v))
        | .none => .none)
     | .none => .none)
  | .letE T v b =>
    (match r.inferSort Γ T with
     | .some _ =>
       if r.check Γ v T then
         (match r.infer (LocalDecl.mk T (.some v) :: Γ) b with
          | .some B => .some (Expr.inst B v)
          | .none => .none)
       else .none
     | .none => .none)
  | .lit _ => if natStd env then .some (.const WK.nat .nil) else .none
  | .str t =>
    if strOn env && lall validChar t && r.check Γ (strExpand t) (.const WK.string .nil)
    then .some (.const WK.string .nil) else .none
  | .proj S i e => inferProj env r Γ S i e

/-! ### Reduction -/

/-- The first constructor of an inductive type. -/
def Env.firstCtor (env : Env) (I : Nat) : Option Nat :=
  match Env.findC env I with
  | .some ci =>
    (match ci.kind with
     | .induct _ _ _ (.cons c _) _ _ => .some c
     | _ => .none)
  | .none => .none

/-- The head is a constructor. -/
def isCtorApp (env : Env) (e : Expr) : Bool :=
  obool (Expr.asConst (Expr.spine e).1) (fun h => Option.isSome (Env.ctorOf env h.1))

/-- K-like reduction (DESIGN.md §7): a proof `m : I params indices` is the
constructor `I.c params`, when their types agree. -/
def kCtor (env : Env) (r : Fns) (Γ : Ctx) (ri : RecInfo) (m : Expr) : Option Expr :=
  obind (r.infer Γ m) (fun T =>
    let W := r.whnf Γ T
    obind (Expr.asConst (Expr.spine W).1) (fun h =>
      oguard (Nat.beq h.1 ri.induct && Nat.ble ri.nparams (List.length (Expr.spine W).2)) (
        obind (Env.firstCtor env h.1) (fun c =>
          let capp := Expr.apps (.const c h.2) (ltake ri.nparams (Expr.spine W).2)
          obind (r.infer Γ capp) (fun T' =>
            oguard (r.isDefEq Γ T' W && r.isProp Γ W) (.some capp))))))

/-- Structure eta for a major premise (DESIGN.md §8): `m : S params` of a
structure-like type that is not a proposition is `S.mk params m.1 … m.n`. -/
def etaMajor (env : Env) (r : Fns) (Γ : Ctx) (ri : RecInfo) (m : Expr) : Option Expr :=
  obind (Env.structLike env ri.induct) (fun sl =>
    obind (r.infer Γ m) (fun T =>
      let W := r.whnf Γ T
      obind (Expr.asConst (Expr.spine W).1) (fun h =>
        oguard (Nat.beq h.1 ri.induct && Nat.beq (List.length (Expr.spine W).2) sl.1 && !r.isProp Γ W) (
          .some (Expr.apps (.const sl.2.1 h.2) ((Expr.spine W).2 ++ Expr.projs ri.induct m 0 sl.2.2))))))

/-- K-like reduction or structure eta, unless the major premise is a
constructor application. -/
def toCtor' (env : Env) (r : Fns) (Γ : Ctx) (ri : RecInfo) (m : Expr) : Expr :=
  if isCtorApp env m then m
  else if ri.k then (kCtor env r Γ ri m).getD m
  else (etaMajor env r Γ ri m).getD m

/-- The major premise (in whnf) as a constructor application, if it can be
made one: a Nat literal, K-like reduction, or structure eta. -/
def toCtor (env : Env) (r : Fns) (Γ : Ctx) (ri : RecInfo) (m : Expr) : Expr :=
  match m with
  | .lit n => if natStd env then litCtor n else m
  | .str t => if strOn env then strExpand t else m
  | _ => toCtor' env r Γ ri m

/-- The arguments of `c.{ls}` have the types that `c` declares, as the
reduction rules ask. `r.redexArg` comes first: it is the same function at
every level of `fns`, so its results are shared between them, and
`r.check`'s are not. -/
def argsOK (env : Env) (r : Fns) (Γ : Ctx) (c : Nat) (ls : List Level) (as : List Expr) : Bool :=
  match declTypes env c ls as with
  | .some ts =>
    lall (fun (p : Prod Expr Expr) => (match r.argType Γ p.1 with
      | .some T => Expr.beq T p.2 || r.isDefEq Γ T p.2
      | .none => false) || r.redexArg Γ p.1 p.2 || r.check Γ p.1 p.2) ts
  | .none => false

/-- Iota (DESIGN.md §7) for `c.{ls} pre a`, where `c` may be a recursor
and `a` its major premise. -/
def iotaStep (env : Env) (r : Fns) (Γ : Ctx) (c : Nat) (ls : List Level) (pre : List Expr) (a : Expr) :
    Option Expr :=
  obind (Env.findC env c) (fun ci =>
    obind (match ci.kind with
           | .recursor ri => .some ri
           | _ => .none) (fun ri =>
      oguard (Nat.beq (List.length ls) ci.lparams &&
          Nat.beq (List.length pre) (ri.nparams + ri.nmotives + ri.nminors + ri.nindices)) (
        let m := toCtor env r Γ ri (r.whnf Γ a)
        obind (Expr.asConst (Expr.spine m).1) (fun h =>
          obind (findRule ri.rules h.1) (fun rule =>
            oguard (Nat.beq (List.length (Expr.spine m).2) (rule.nparams + rule.nfields) &&
                argsOK env r Γ c ls (pre ++ .cons m .nil) && argsOK env r Γ h.1 h.2 (Expr.spine m).2) (
              .some (Expr.apps (Expr.instL ls rule.rhs) (iotaArgs ri rule.nparams pre (Expr.spine m).2))))))))

/-- `[_, _, x]`. -/
def args3 : List Expr → Option Expr
  | .cons _ (.cons _ (.cons x .nil)) => .some x
  | _ => .none

/-- `[_, _, _, f, _]`: `f` and the last argument. -/
def args5 : List Expr → Option (Prod Expr Expr)
  | .cons _ (.cons _ (.cons _ (.cons f (.cons q .nil)))) => .some (f, q)
  | _ => .none

/-- `[_, _, _, f, _, _]`: `f` and the last argument. -/
def args6 : List Expr → Option (Prod Expr Expr)
  | .cons _ (.cons _ (.cons _ (.cons f (.cons _ (.cons q .nil))))) => .some (f, q)
  | _ => .none

/-- The argument of `Quot.mk _ _ x`, after whnf, when `Quot.mk`'s arguments
have their declared types. -/
def quotMkArg (env : Env) (r : Fns) (Γ : Ctx) (q : Expr) : Option Expr :=
  obind (Expr.asConst (Expr.spine (r.whnf Γ q)).1) (fun h =>
    oguard (Nat.beq h.1 WK.quotMk && argsOK env r Γ h.1 h.2 (Expr.spine (r.whnf Γ q)).2) (args3 (Expr.spine (r.whnf Γ q)).2))

/-- `Quot.lift` and `Quot.ind` on `Quot.mk` (DESIGN.md §10a), for
`c.{ls} args`. -/
def quotStep (env : Env) (r : Fns) (Γ : Ctx) (c : Nat) (ls : List Level) (args : List Expr) : Option Expr :=
  oguard (quotOn env) (
    if Nat.beq c WK.quotLift then
      obind (args6 args) (fun p => obind (quotMkArg env r Γ p.2) (fun x =>
        oguard (argsOK env r Γ c ls (ltake 5 args ++ .cons (r.whnf Γ p.2) .nil)) (.some (.app p.1 x))))
    else if Nat.beq c WK.quotInd then
      obind (args5 args) (fun p => obind (quotMkArg env r Γ p.2) (fun x =>
        oguard (argsOK env r Γ c ls (ltake 4 args ++ .cons (r.whnf Γ p.2) .nil)) (.some (.app p.1 x))))
    else .none)

/-- Iota or quotient reduction of `f' a`, `f'` in whnf and not an
abstraction. -/
def reduceApp (env : Env) (r : Fns) (Γ : Ctx) (f' a : Expr) : Option Expr :=
  obind (Expr.asConst (Expr.spine f').1) (fun h =>
    match iotaStep env r Γ h.1 h.2 (Expr.spine f').2 a with
    | .some e => .some e
    | .none => quotStep env r Γ h.1 h.2 ((Expr.spine f').2 ++ .cons a .nil))

/-- Iota or quotient reduction, then `whnf`. -/
def whnfRed (env : Env) (r : Fns) (Γ : Ctx) (f' a : Expr) : Expr :=
  match reduceApp env r Γ f' a with
  | .some e => r.whnf Γ e
  | .none => .app f' a

/-- `S` as a sort: syntactically, or after `whnf`. -/
def sortOf (r : Fns) (Γ : Ctx) (S : Expr) : Option Level :=
  match S with
  | .sort u => .some u
  | _ =>
    (match r.whnf Γ S with
     | .sort u => .some u
     | _ => .none)

/-- `F` as a function type: syntactically, or after `whnf`. -/
def piOf (r : Fns) (Γ : Ctx) (F : Expr) : Option (Prod Expr Expr) :=
  match F with
  | .pi A B => .some (A, B)
  | _ =>
    (match r.whnf Γ F with
     | .pi A B => .some (A, B)
     | _ => .none)

/-- A cheap type for the arguments beta usually meets (literals, locals,
constants, sorts, applications, abstractions, function types and
projections built from those): inference by structure at this level, without re-inferring an
argument whose type already matches syntactically, so it costs about one
pass over the term. Leaves the checker handles in one step (constants with
universe levels, sorts) and conversions of argument types go to `r`. -/
def quickType (env : Env) (r : Fns) : Expr → Ctx → Option Expr
  | .lit _, Γ => if natStd env then .some (.const WK.nat .nil) else .none
  | .bvar i, Γ =>
    (match List.get? Γ i with
     | .some d => .some (Expr.liftN (i + 1) 0 d.type)
     | .none => .none)
  | .const c ls, Γ =>
    (match ls with
     | .nil =>
       (match Env.findC env c with
        | .some ci => if Nat.beq ci.lparams 0 then .some (Expr.instL .nil ci.type) else .none
        | .none => .none)
     | .cons _ _ => r.infer Γ (.const c ls))
  | .sort l, Γ => r.infer Γ (.sort l)
  | .app f a, Γ =>
    (match quickType env r f Γ with
     | .some F =>
       (match piOf r Γ F with
        | .some p =>
          (match quickType env r a Γ with
           | .some A' => if Expr.beq A' p.1 || r.isDefEq Γ A' p.1 then .some (Expr.inst p.2 a) else .none
           | .none => .none)
        | .none => .none)
     | .none => .none)
  | .lam A b, Γ =>
    (match quickType env r A Γ with
     | .some S =>
       (match sortOf r Γ S with
        | .some _ =>
          (match quickType env r b (LocalDecl.mk A .none :: Γ) with
           | .some B => .some (.pi A B)
           | .none => .none)
        | .none => .none)
     | .none => .none)
  | .pi A B, Γ =>
    (match quickType env r A Γ with
     | .some S =>
       (match sortOf r Γ S with
        | .some u =>
          (match quickType env r B (LocalDecl.mk A .none :: Γ) with
           | .some S' =>
             (match sortOf r (LocalDecl.mk A .none :: Γ) S' with
              | .some v => .some (.sort (.imax u v))
              | .none => .none)
           | .none => .none)
        | .none => .none)
     | .none => .none)
  | .proj S i e, Γ =>
    (match quickType env r e Γ with
     | .some E => projType env r Γ S i e E
     | .none => .none)
  | _, _ => .none

/-- `a : A`, by `quickType` when it applies, else by the checker. The
quick type comes from `r.argType`, which is the same function at every level
of `fns` (`step`): reading entry `i` of a list literal contracts `i` redexes
whose argument is the rest of the list, and its type must not be found again
at each level. -/
def argOK (env : Env) (r : Fns) (Γ : Ctx) (a A : Expr) : Bool :=
  (match r.argType Γ a with
   | .some T => Expr.beq T A || r.isDefEq Γ T A
   | .none => false) || r.check Γ a A

/-- The value of a numeral: a literal, `Nat.zero`, or `Nat.succ` of a
numeral (syntactically: the argument of `Nat.succ` is not reduced, see
`natAccel`). -/
def numVal : Expr → Option Nat
  | .lit n => .some n
  | .const c .nil => if Nat.beq c WK.natZero then .some 0 else .none
  | .app (.const c .nil) x => if Nat.beq c WK.natSucc then obind (numVal x) (fun n => .some (n + 1)) else .none
  | _ => .none

/-- No local below `k` occurs in the term (a cheap syntactic test). -/
def closedE (k : Nat) : Expr → Bool
  | .bvar i => Nat.ble (i + 1) k
  | .sort _ => true
  | .const _ _ => true
  | .app f a => closedE k f && closedE k a
  | .lam A b => closedE k A && closedE (k + 1) b
  | .pi A b => closedE k A && closedE (k + 1) b
  | .letE T v b => closedE k T && closedE k v && closedE (k + 1) b
  | .lit _ => true
  | .str _ => true
  | .proj _ _ e => closedE k e

/-- The value of a closed argument for a binder of type `Nat` whose weak
head normal form is a numeral: beta then substitutes the literal (call by
value for numerals), so a unary loop does not re-reduce its loop variable
at every step. Open arguments (a function's own parameters, which are
rarely numerals) are left alone: reducing them would be wasted work. -/
def numArg (env : Env) (r : Fns) (Γ : Ctx) (A a : Expr) : Option Nat :=
  match A with
  | .const c .nil => if Nat.beq c WK.nat && closedE 0 a && natStd env then numVal (r.whnf Γ a) else .none
  | _ => .none

/-- Beta-reduce `f' a` if `f'` (already in weak head normal form) is an
abstraction and `a` has its binder's type (beta is typed, see
`IsDefEq.beta`); else try iota and quotient reduction. -/
def whnfApp (env : Env) (r : Fns) (Γ : Ctx) (f' a : Expr) : Expr :=
  match f' with
  | .lam A b =>
    (match numArg env r Γ A a with
     | .some n => r.whnf Γ (Expr.inst b (.lit n))
     | .none => if argOK env r Γ a A then r.whnf Γ (Expr.inst b a) else .app f' a)
  | _ => whnfRed env r Γ f' a

/-- Field `i` of `c.{ls} as`, a constructor of `S` with `np` parameters,
may be projected out: `S params` is not a proposition, or the field's
declared type is one too (`IsDefEq.projIota`). -/
def projFieldOK (env : Env) (r : Fns) (Γ : Ctx) (S c np i : Nat) (ls : List Level) (as : List Expr) : Bool :=
  obool (r.inferSort Γ (Expr.apps (.const S ls) (ltake np as))) (fun l =>
    !Level.alwaysZero l ||
      obool (declTypes env c ls as) (fun ts =>
        obool (List.get? ts (np + i)) (fun (p : Prod Expr Expr) => r.isProp Γ p.2)))

/-- Projection of a constructor application (DESIGN.md §7). -/
def projStep (env : Env) (r : Fns) (Γ : Ctx) (s i : Nat) (w : Expr) : Option Expr :=
  obind (Expr.asConst (Expr.spine w).1) (fun h =>
    obind (Env.ctorOf env h.1) (fun ci =>
      oguard (Nat.beq ci.1 s && Nat.beq (List.length (Expr.spine w).2) (ci.2.1 + ci.2.2)) (
        obind (List.get? (Expr.spine w).2 (ci.2.1 + i)) (fun a =>
          oguard (argsOK env r Γ h.1 h.2 (Expr.spine w).2 && projFieldOK env r Γ s h.1 ci.2.1 i h.2 (Expr.spine w).2) (.some a)))))

/-- A string literal as a constructor application (DESIGN.md §9b), once
string literals are available. -/
def strCtor (env : Env) : Expr → Expr
  | .str t => if strOn env then strExpand t else .str t
  | e => e

def whnfProj (env : Env) (r : Fns) (Γ : Ctx) (s i : Nat) (e : Expr) : Expr :=
  match projStep env r Γ s i (strCtor env (r.whnf Γ e)) with
  | .some a => r.whnf Γ a
  | .none => .proj s i e

/-- Unfold a let-bound local. -/
def whnfBVar (r : Fns) (Γ : Ctx) (i : Nat) : Expr :=
  match List.get? Γ i with
  | .some d =>
    (match d.val with
     | .some v => r.whnf Γ (Expr.liftN (i + 1) 0 v)
     | .none => .bvar i)
  | .none => .bvar i

/-- Unfold a definition or theorem (delta). -/
def whnfConst (env : Env) (r : Fns) (Γ : Ctx) (c : Nat) (ls : List Level) : Expr :=
  match Env.findC env c with
  | .some ci =>
    (match ci.value with
     | .some v => if Nat.beq (List.length ls) ci.lparams then r.whnf Γ (Expr.instL ls v) else .const c ls
     | .none => .const c ls)
  | .none => .const c ls

/-! ### Nat literal acceleration (DESIGN.md §9a) -/

/-- The values of terms whose weak head normal forms are numerals. -/
def numerals (r : Fns) (Γ : Ctx) : List Expr → Option (List Nat)
  | .nil => .some .nil
  | .cons a as => obind (numVal (r.whnf Γ a)) (fun n => obind (numerals r Γ as) (fun ns => .some (.cons n ns)))

/-- The arguments have no free variables. -/
def closedArgs : List Expr → Bool
  | .nil => true
  | .cons a as => closedE 0 a && closedArgs as

/-- Acceleration of `c args` (DESIGN.md §9a): an enabled operation
(`accelOn`) applied to arguments whose weak head normal forms are numerals
is evaluated (`NatOp.eval`: `pow` and `shiftLeft` only up to the exponent
limit), and `Nat.succ` of a numeral is a literal. The arity is checked
before the arguments are reduced.

As in the kernel, only closed arguments are evaluated: in `x + 1` with a
large open `x`, looking for its value would unfold all of `x`. The argument
of a closed `Nat.succ` is evaluated: without
that, `1 + Nat.succ (2 ^ 64)` has an argument that is no numeral, and
`Nat.add` unfolds into `2 ^ 64` steps. On a chain
`Nat.add (… (Nat.add c 1) …) 1` over a stuck `c` each level evaluates the
level below twice, which only a memo of `whnf` makes linear; the extracted
checker has one (`extract::MEMO`). -/
def natAccel (env : Env) (r : Fns) (Γ : Ctx) (c : Nat) (args : List Expr) : Option Expr :=
  if Nat.beq c WK.natSucc then
    oguard (natStd env)
      (match args with
       | .cons x .nil => oguard (closedE 0 x) (obind (numVal (r.whnf Γ x)) (fun n => .some (.lit (n + 1))))
       | _ => .none)
  else
    obind (NatOp.ofConst c) (fun op =>
      oguard (Nat.beq (List.length args) (NatOp.arity op) && closedArgs args && accelOn env op)
        (obind (numerals r Γ args) (NatOp.eval op)))

/-- Acceleration of an application whose head is a constant without
universe arguments. It is tried before anything else in `whnf`: the
kernel tries it before delta (DESIGN.md §9a), and this checker unfolds
the head of an application first. -/
def natStep (env : Env) (r : Fns) (Γ : Ctx) (e : Expr) : Option Expr :=
  match (Expr.spine e).1 with
  | .const c .nil => natAccel env r Γ c (Expr.spine e).2
  | _ => .none

/-- `f a₁ … aₙ` with the leading abstractions of `f` contracted against
the arguments, as long as each argument has its binder's type (typed beta,
`argOK`); a closed numeral is substituted by its value (`numArg`). -/
def betaApps (env : Env) (r : Fns) (Γ : Ctx) : List Expr → Expr → Expr
  | .cons a as, .lam A b =>
    (match numArg env r Γ A a with
     | .some n => betaApps env r Γ as (Expr.inst b (.lit n))
     | .none =>
       if argOK env r Γ a A then betaApps env r Γ as (Expr.inst b a) else Expr.apps (.lam A b) (.cons a as))
  | as, f => Expr.apps f as

/-- Unfold the head constant of an application once (delta), then contract
the beta redexes that exposes. -/
def unfoldHead (env : Env) (r : Fns) (Γ : Ctx) (e : Expr) : Option Expr :=
  match (Expr.spine e).1 with
  | .const c ls =>
    (match Env.findC env c with
     | .some ci =>
       (match ci.value with
        | .some v =>
          if Nat.beq (List.length ls) ci.lparams then .some (betaApps env r Γ (Expr.spine e).2 (Expr.instL ls v))
          else .none
        | .none => .none)
     | .none => .none)
  | _ => .none

/-- One iota or quotient step at the head of an application: the prefix that
ends with the major premise is reduced, and the other arguments stay. -/
def iotaHead (env : Env) (r : Fns) (Γ : Ctx) : Expr → Option Expr
  | .app f a =>
    (match reduceApp env r Γ f a with
     | .some e => .some e
     | .none => obind (iotaHead env r Γ f) (fun f' => .some (.app f' a)))
  | _ => .none

/-- One step that unfolds no definition (the kernel's `whnf_core`): beta,
zeta, a projection, iota or a quotient at the head of an application. -/
def coreStep (env : Env) (r : Fns) (Γ : Ctx) (e : Expr) : Option Expr :=
  match (Expr.spine e).1 with
  | .lam A b =>
    let e' := betaApps env r Γ (Expr.spine e).2 (.lam A b)
    if Expr.beq e e' then .none else .some e'
  | .proj s i x =>
    obind (projStep env r Γ s i (strCtor env (r.whnf Γ x))) (fun a => .some (betaApps env r Γ (Expr.spine e).2 a))
  | .letE _ v b => .some (Expr.apps (Expr.inst b v) (Expr.spine e).2)
  | .const _ _ => iotaHead env r Γ e
  | _ => .none

/-- Reduce the head of an application once, if it is a definition or a
projection. `whnf` then reduces the result as a whole, so that acceleration
sees an operation with all its arguments: `2 ^ 36 * 4096` is a projection of
the `Mul Nat` instance applied to two numbers, and reducing its function
part first would unfold `Nat.mul` into its recursion. -/
def headStep (env : Env) (r : Fns) (Γ : Ctx) (e : Expr) : Option Expr :=
  match (Expr.spine e).1 with
  | .const _ _ => unfoldHead env r Γ e
  | .proj _ _ _ => coreStep env r Γ e
  | _ => .none

/-- Weak head normalization: Nat acceleration, beta, zeta, zeta-delta,
delta, iota, projections, quotients (DESIGN.md §7, §9a). -/
def stepWhnf (env : Env) (r : Fns) (Γ : Ctx) : Expr → Expr
  | .bvar i => whnfBVar r Γ i
  | .app f a =>
    (match natStep env r Γ (.app f a) with
     | .some v => v
     | .none =>
       (match headStep env r Γ (.app f a) with
        | .some e => r.whnf Γ e
        | .none => whnfApp env r Γ (r.whnf Γ f) a))
  | .letE _ v b => r.whnf Γ (Expr.inst b v)
  | .const c ls => whnfConst env r Γ c ls
  | .sort l => .sort l
  | .lam A b => .lam A b
  | .pi A b => .pi A b
  | .lit n => .lit n
  | .str t => .str t
  | .proj s i e => whnfProj env r Γ s i e

/-! ### Definitional equality -/

/-- Function eta: compare `fun (x : A) => b` with `f`, which is not an
abstraction, by expanding `f` along its function type (DESIGN.md §8
step 7). -/
def etaCheck (r : Fns) (Γ : Ctx) (A b f : Expr) : Bool :=
  match r.infer Γ f with
  | .some F =>
    (match r.whnf Γ F with
     | .pi A' _ => r.isDefEq Γ (.lam A b) (.lam A' (.app (Expr.liftN 1 0 f) (.bvar 0)))
     | _ => false)
  | .none => false

/-- A literal against a weak head normal form that is not one: `0` is
`Nat.zero`, `n+1` is `Nat.succ` applied to something equal to `n`. A chain
of `Nat.succ` is peeled in a loop, one `whnf` per layer, rather than by
recursive `isDefEq` calls: comparing `500` with a unary `300 + 200` then
nests no deeper than one layer (the kernel re-checks these evaluations by
`decide`, within its recursion budget, DESIGN.md §7a). -/
def litDefEq (r : Fns) (Γ : Ctx) : Nat → Expr → Bool
  | n, .lit m => Nat.beq n m
  | 0, e => r.isDefEq Γ (.const WK.natZero .nil) e
  | n + 1, .app f x => r.isDefEq Γ f (.const WK.natSucc .nil) && litDefEq r Γ n (r.whnf Γ x)
  | _ + 1, _ => false

/-- Comparison of weak head normal forms. -/
def defEqCore (env : Env) (r : Fns) (Γ : Ctx) : Expr → Expr → Bool
  | .bvar i, .bvar j => Nat.beq i j
  | .lit n, .lit m => Nat.beq n m
  | .sort l, .sort l' => Level.equiv l l'
  | .const c ls, .const c' ls' => Nat.beq c c' && Level.equivs ls ls'
  | .app f a, .app g b => r.isDefEq Γ f g && r.isDefEq Γ a b
  | .lam A b, .lam A' b' => r.isDefEq Γ A A' && r.isDefEq (LocalDecl.mk A .none :: Γ) b b'
  | .pi A b, .pi A' b' => r.isDefEq Γ A A' && r.isDefEq (LocalDecl.mk A .none :: Γ) b b'
  | .proj s i e, .proj s' i' e' => Nat.beq s s' && Nat.beq i i' && r.isDefEq Γ e e'
  | .lam A b, f => etaCheck r Γ A b f
  | f, .lam A b => etaCheck r Γ A b f
  | .lit n, e => natStd env && litDefEq r Γ n e
  | e, .lit n => natStd env && litDefEq r Γ n e
  | .str t, .str t' => natsBeq t t'
  | .str t, e => strOn env && r.isDefEq Γ (strExpand t) e
  | e, .str t => strOn env && r.isDefEq Γ e (strExpand t)
  | _, _ => false

/-- Proof irrelevance: `a : p` with `p : Prop`, and `b`'s type is `p`
(DESIGN.md §8 step 2). -/
def proofIrrel (r : Fns) (Γ : Ctx) (a b : Expr) : Bool :=
  match r.infer Γ a with
  | .some p =>
    (match r.inferSort Γ p with
     | .some l => if Level.alwaysZero l then r.check Γ b p else false
     | .none => false)
  | .none => false

/-- Pointwise definitional equality of two lists of terms. -/
def allDefEq (r : Fns) (Γ : Ctx) : List Expr → List Expr → Bool
  | .nil, .nil => true
  | .cons a as, .cons b bs => r.isDefEq Γ a b && allDefEq r Γ as bs
  | _, _ => false

/-! ### Lazy delta -/

/-- `c` is a definition or theorem (it has a value to unfold). -/
def isDefn (env : Env) (c : Nat) : Bool :=
  match Env.findC env c with
  | .some ci => Option.isSome ci.value
  | .none => false

/-- The term is a projection under abstractions. -/
def isProjBody : Expr → Bool
  | .lam _ b => isProjBody b
  | .proj _ _ _ => true
  | _ => false

/-- `c` is a projection function (`OfNat.ofNat`, `HAdd.hAdd`). -/
def isProjFn (env : Env) (c : Nat) : Bool :=
  match Env.findC env c with
  | .some ci =>
    (match ci.value with
     | .some v => isProjBody v
     | .none => false)
  | .none => false

/-- Lazy delta (DESIGN.md §8 steps 4–5), for two applications of
definitions: Nat acceleration first; then, when the heads are the same
constant, its arguments are compared before anything is unfolded (by `sc`,
a checker with little fuel, so that a comparison that would go deep is
abandoned and both sides unfolded instead, as the kernels bound their
same-head shortcut), and otherwise a projection function is unfolded first,
then the head declared later. Projection functions are reducible for the
kernel: `BitVec.ofNat 64 (x + 4) ≡ 1074266176` must show the `BitVec.ofNat`
of the literal, and not unfold the one on the left into the recursion of
`Nat.mod`. For the others, constants are numbered
in declaration order and a definition only mentions earlier ones, so the
later head cannot appear in the unfolding of the other one: unfolding it
first is what reducibility heights achieve in the kernel. -/
def lazyDelta (env : Env) (sc r : Fns) (Γ : Ctx) (a b : Expr) : Bool :=
  obool (Expr.asConst (Expr.spine a).1) (fun h =>
    obool (Expr.asConst (Expr.spine b).1) (fun h' =>
      isDefn env h.1 && isDefn env h'.1 &&
        (match natStep env r Γ a with
         | .some v => r.isDefEq Γ v b
         | .none =>
           (match natStep env r Γ b with
            | .some v => r.isDefEq Γ a v
            | .none =>
              if Nat.beq h.1 h'.1 then
                (Level.equivs h.2 h'.2 && allDefEq sc Γ (Expr.spine a).2 (Expr.spine b).2) ||
                  obool (unfoldHead env r Γ a) (fun a' => obool (unfoldHead env r Γ b) (fun b' => r.isDefEq Γ a' b'))
              else if isProjFn env h'.1 || (!isProjFn env h.1 && Nat.ble h.1 h'.1) then obool (unfoldHead env r Γ b) (fun b' => r.isDefEq Γ a b')
              else obool (unfoldHead env r Γ a) (fun a' => r.isDefEq Γ a' b)))))

/-- Structure eta (DESIGN.md §8 step 9): `s = S.mk ps a₁ … aₙ`, `t : S ps`
and `t.i ≡ aᵢ`. -/
def etaStruct (env : Env) (r : Fns) (Γ : Ctx) (t s : Expr) : Bool :=
  obool (Expr.asConst (Expr.spine s).1) (fun h =>
    obool (Env.ctorOf env h.1) (fun ci =>
      obool (Env.structLike env ci.1) (fun sl =>
        Nat.beq sl.2.1 h.1 && Nat.beq (List.length (Expr.spine s).2) (sl.1 + sl.2.2) &&
          obool (r.infer Γ t) (fun T =>
            let W := r.whnf Γ T
            obool (Expr.asConst (Expr.spine W).1) (fun hw =>
              Nat.beq hw.1 ci.1 && Nat.beq (List.length (Expr.spine W).2) sl.1 &&
                r.isDefEq Γ (Expr.apps (.const h.1 hw.2) (Expr.spine W).2)
                  (Expr.apps (.const h.1 h.2) (ltake sl.1 (Expr.spine s).2)) &&
                allDefEq r Γ (Expr.projs ci.1 t 0 sl.2.2) (ldrop sl.1 (Expr.spine s).2))))))

/-- Unit-like types (DESIGN.md §8 step 10): two values of a structure-like
type with no fields are equal when their types are. -/
def unitLike (env : Env) (r : Fns) (Γ : Ctx) (t s : Expr) : Bool :=
  obool (r.infer Γ t) (fun T =>
    let W := r.whnf Γ T
    obool (Expr.asConst (Expr.spine W).1) (fun hw =>
      obool (Env.structLike env hw.1) (fun sl =>
        Nat.beq sl.2.2 0 && Nat.beq (List.length (Expr.spine W).2) sl.1 &&
          obool (r.infer Γ s) (fun T' => r.isDefEq Γ T' W))))

/-- The head of `e` is a definition or theorem. -/
def headDefn (env : Env) (e : Expr) : Bool :=
  match Expr.asConst (Expr.spine e).1 with
  | .some h => isDefn env h.1
  | .none => false

/-- Unfold the head of `e` once, or evaluate it if it is arithmetic. -/
def deltaStep (env : Env) (r : Fns) (Γ : Ctx) (e : Expr) : Option Expr :=
  match natStep env r Γ e with
  | .some v => .some v
  | .none => unfoldHead env r Γ e

/-- `e` is a number literal. -/
def isLit : Expr → Bool
  | .lit _ => true
  | _ => false

/-- Conversion one step at a time (DESIGN.md §8 steps 3–5): first the steps
that unfold no definition, so that `(fun y => 1 + y) x ≡ 1 + x` is seen
before either side is evaluated; then lazy delta. When only one side has a
definition to unfold, that side is: `x + 1 ≡ Nat.succ x` must not evaluate
`x`. It is not used against a literal: the other side is evaluated then. -/
def lazySteps (env : Env) (sc r : Fns) (Γ : Ctx) (a b : Expr) : Bool :=
  match coreStep env r Γ a with
  | .some a' => r.isDefEq Γ a' b
  | .none =>
    (match coreStep env r Γ b with
     | .some b' => r.isDefEq Γ a b'
     | .none =>
       if headDefn env a then
         if headDefn env b then lazyDelta env sc r Γ a b
         else obool (deltaStep env r Γ a) (fun a' => r.isDefEq Γ a' b)
       else obool (deltaStep env r Γ b) (fun b' => r.isDefEq Γ a b'))

/-- Definitional equality (DESIGN.md §8, simplified). -/
def stepDefEq (env : Env) (sc r : Fns) (Γ : Ctx) (a b : Expr) : Bool :=
  if Expr.beq a b then true
  else
    (!(isLit a || isLit b) && lazySteps env sc r Γ a b) || defEqCore env r Γ (r.whnf Γ a) (r.whnf Γ b) || proofIrrel r Γ a b ||
      etaStruct env r Γ (r.whnf Γ a) (r.whnf Γ b) || etaStruct env r Γ (r.whnf Γ b) (r.whnf Γ a) ||
      unitLike env r Γ (r.whnf Γ a) (r.whnf Γ b)

/-- One level of the checker, with `sc` for the arguments of lazy delta's
same-head shortcut and for the quick types of arguments. -/
def step (env : Env) (U : Nat) (sc r : Fns) : Fns :=
  Fns.mk (stepInfer env U r) (stepWhnf env r) (stepDefEq env sc r) (fun Γ a => quickType env sc a Γ) sc.check

/-- The checker for the same-head shortcut: `k` levels, whose own
shortcut is the level below. It is the same term at every level of `fns`,
so its results are shared between them. -/
def shortcut (env : Env) (U : Nat) : Nat → Fns
  | 0 => bot
  | k + 1 => step env U (shortcut env U k) (shortcut env U k)

/-- The checker with `n` units of fuel, whose same-head shortcut has `k`. -/
def fnsWith (env : Env) (U k : Nat) : Nat → Fns
  | 0 => bot
  | n + 1 => step env U (shortcut env U k) (fnsWith env U k n)

/-- The checker with `n` units of fuel. The same-head shortcut gets one unit
for every 50000. Soundness holds for any share (`shortcut_sound`); the share
decides what finishes. `decide` pays for every level it unfolds, so the
corpus runs with 1600000 units, and 32 levels. The extracted checker
remembers its results and runs with more: with 20 levels, `x + 4 ≡ x + 4` at
64 bits is abandoned and unfolded into a loop of `2 ^ 64` steps, and one of
pt-os's theorems needs more than 80. -/
def fns (env : Env) (U n : Nat) : Fns := fnsWith env U (Nat.div n 50000) n

/-! ## Inductive blocks (DESIGN.md §10) -/

/-- The Pi binders of a type after `whnf`, down to a sort. -/
def peel (r : Fns) : Nat → Ctx → Expr → Option (Prod (List Expr) Level)
  | 0, _, _ => .none
  | k + 1, Γ, T =>
    (match r.whnf Γ T with
     | .pi A B => obind (peel r k (LocalDecl.mk A .none :: Γ) B) (fun p => .some (.cons A p.1, p.2))
     | .sort l => .some (.nil, l)
     | _ => .none)

/-- Pointwise definitional equality of telescopes. -/
def teleCheck (r : Fns) : Ctx → List Expr → List Expr → Bool
  | _, .nil, .nil => true
  | Γ, .cons A As, .cons A' As' => r.isDefEq Γ A A' && teleCheck r (LocalDecl.mk A .none :: Γ) As As'
  | _, _, _ => false

/-- Each type of the block: it is a type, with the block's parameters and
level; returns its indices. -/
def checkTypeShapes (r : Fns) (n np : Nat) (params : List Expr) (level : Level) :
    List IndType → Option (List (Prod IndType (List Expr)))
  | .nil => .some .nil
  | .cons t ts =>
    obind (r.inferSort .nil t.type) (fun _ =>
      obind (peel r n .nil t.type) (fun p =>
        oguard (Nat.ble np (List.length p.1) && teleCheck r .nil (ltake np p.1) params &&
            Level.equiv p.2 level) (
          obind (checkTypeShapes r n np params level ts) (fun rest =>
            .some (.cons (t, ldrop np p.1) rest)))))

/-- A recursive field `Π ys, I_t params idx` (`W` in whnf, `ny` binders of
`ys` already passed, `i` fields before it). -/
def recShape (r : Fns) (L : Nat) (sh : Shape) (np i : Nat) : Nat → Ctx → Nat → Expr → Option RecField
  | 0, _, _, _ => .none
  | k + 1, Γ, ny, W =>
    (match W with
     | .pi A B =>
       oguard (!Expr.mentions sh.names A) (
         obind (recShape r L sh np i k (LocalDecl.mk A .none :: Γ) (ny + 1)
             (r.whnf (LocalDecl.mk A .none :: Γ) B)) (fun rf =>
           .some (RecField.mk (.cons A rf.ys) rf.target rf.idx)))
     | _ =>
       obind (Expr.asConst (Expr.spine W).1) (fun h =>
         obind (indexOf h.1 sh.names) (fun t =>
           obind (List.get? sh.nidx t) (fun ni =>
             oguard (levelsBeq h.2 (BlockD.lv L) && Nat.beq (List.length (Expr.spine W).2) (np + ni) &&
                 exprsBeq (ltake np (Expr.spine W).2) (Expr.vars np (i + ny)) &&
                 free sh.names (ldrop np (Expr.spine W).2)) (
               .some (RecField.mk .nil t (ldrop np (Expr.spine W).2)))))))

/-- Strict positivity: a field type, after `whnf`, does not mention the
block, or it is a recursive field. -/
def classify (r : Fns) (n L : Nat) (sh : Shape) (np : Nat) (Γ : Ctx) (i : Nat) (F : Expr) :
    Option (Option RecField) :=
  let W := r.whnf Γ F
  if Expr.mentions sh.names W then obind (recShape r L sh np i n Γ 0 W) (fun rf => .some (.some rf))
  else .some .none

/-- The fields of a constructor: sort, universe constraint, shape. -/
def checkFields (r : Fns) (n L : Nat) (sh : Shape) (np : Nat) : Ctx → Nat → List Expr → Option (List FieldD)
  | _, _, .nil => .some .nil
  | Γ, i, .cons F Fs =>
    obind (r.inferSort Γ F) (fun s =>
      oguard (Level.alwaysZero sh.level || Level.geq sh.level s) (
        obind (classify r n L sh np Γ i F) (fun rf =>
          obind (checkFields r n L sh np (LocalDecl.mk F .none :: Γ) (i + 1) Fs) (fun fds =>
            .some (.cons (FieldD.mk F s rf) fds)))))

/-- A constructor of the type `I` with `ni` indices. -/
def checkCtor (r : Fns) (n L : Nat) (params : List Expr) (sh : Shape) (I ni : Nat) (cn : Nat) (cty : Expr) :
    Option CtorD :=
  let np := List.length params
  oguard (uniformOK sh.names np (BlockD.lv L) 0 0 cty) (
    obind (r.inferSort .nil cty) (fun _ =>
      obind (Expr.splitN np cty) (fun p1 =>
        let p2 := Expr.splitAll p1.2
        obind (Expr.asConst (Expr.spine p2.2).1) (fun h =>
          oguard (Nat.beq h.1 I && levelsBeq h.2 (BlockD.lv L) &&
              Nat.beq (List.length (Expr.spine p2.2).2) (np + ni) &&
              exprsBeq (ltake np (Expr.spine p2.2).2) (Expr.vars np (List.length p2.1)) &&
              free sh.names (ldrop np (Expr.spine p2.2).2) &&
              teleCheck r .nil p1.1 params) (
            obind (checkFields r n L sh np (pushTele .nil p1.1) 0 p2.1) (fun fds =>
              .some (CtorD.mk cn cty p1.1 fds (ldrop np (Expr.spine p2.2).2))))))))

def checkCtors (r : Fns) (n L : Nat) (params : List Expr) (sh : Shape) (I ni : Nat) :
    List (Prod Nat Expr) → Option (List CtorD)
  | .nil => .some .nil
  | .cons c cs =>
    obind (checkCtor r n L params sh I ni c.1 c.2) (fun cd =>
      obind (checkCtors r n L params sh I ni cs) (fun cds => .some (.cons cd cds)))

def buildTypes (r : Fns) (n L : Nat) (params : List Expr) (sh : Shape) :
    List (Prod IndType (List Expr)) → Option (List TypeD)
  | .nil => .some .nil
  | .cons p ps =>
    obind (checkCtors r n L params sh p.1.name (List.length p.2) p.1.ctors) (fun cs =>
      obind (buildTypes r n L params sh ps) (fun rest =>
        .some (.cons (TypeD.mk p.1.name p.1.type p.1.recName p.2 cs) rest)))

/-- Defense in depth (DESIGN.md §10): the recursors' types are types, and
each iota rule's reduct has the type of its left-hand side. -/
def checkGen (n : Nat) (env' : Env) (L : Nat) (b : BlockD) : Bool :=
  allIdx (fun dj t => Option.isSome ((fns env' (BlockD.recL b L) n).inferSort .nil (BlockD.recType b L dj t)))
      0 b.types &&
    allIdx (fun q (p : Prod Nat CtorD) =>
        obool (List.get? b.types p.1) (fun t =>
          obool ((fns env' (BlockD.recL b L) n).infer
              (pushTele .nil (BlockD.prefixOf b L ++ BlockD.ruleFields b L p.2)) (BlockD.ruleLhs b L t p.2))
            (fun T => (fns env' (BlockD.recL b L) n).check
              (pushTele .nil (BlockD.prefixOf b L ++ BlockD.ruleFields b L p.2)) (BlockD.ruleBody b L q p.2) T)))
      0 (BlockD.ctors b)

/-- Check an inductive block (DESIGN.md §10): its witnesses. -/
def checkBlock (n : Nat) (env : Env) (L np : Nat) (ts : List IndType) : Option BlockD :=
  obind (headOpt ts) (fun t0 =>
    obind (peel (fns env L n) n .nil t0.type) (fun p0 =>
      oguard (Nat.ble np (List.length p0.1)) (
        obind (checkTypeShapes (fns env L n) n np (ltake np p0.1) p0.2 ts) (fun pairs =>
          obind (buildTypes (fns (BlockD.axEnv ts L env) L n) n L (ltake np p0.1)
              (Shape.mk (List.map IndType.name ts)
                (List.map (fun (p : Prod IndType (List Expr)) => List.length p.2) pairs) p0.2) pairs) (fun tds =>
            oguard (freshNames env (BlockD.allNames (BlockD.mk (ltake np p0.1) p0.2 tds)) &&
                checkGen n (BlockD.blockEnv (BlockD.mk (ltake np p0.1) p0.2 tds) L env) L
                  (BlockD.mk (ltake np p0.1) p0.2 tds)) (
              .some (BlockD.mk (ltake np p0.1) p0.2 tds)))))))

/-- Check an inductive block and build the environment it adds. -/
def checkInd (n : Nat) (env : Env) (L np : Nat) (ts : List IndType) : Option Env :=
  obind (checkBlock n env L np ts) (fun b => .some (BlockD.blockEnv b L env))

/-! ## Nested inductive blocks (DESIGN.md §10 "Nested inductives") -/

/-- Equality of block lines. -/
def ctorsBeq : List (Prod Nat Expr) → List (Prod Nat Expr) → Bool
  | .nil, .nil => true
  | .cons c cs, .cons d ds => Nat.beq c.1 d.1 && Expr.beq c.2 d.2 && ctorsBeq cs ds
  | _, _ => false

def indTypesBeq : List IndType → List IndType → Bool
  | .nil, .nil => true
  | .cons t ts, .cons u us =>
    Nat.beq t.name u.name && Expr.beq t.type u.type && ctorsBeq t.ctors u.ctors && Nat.beq t.recName u.recName &&
      indTypesBeq ts us
  | _, _ => false

/-- Every constructor type of the line, as written, is a type with the
block's types as axioms. -/
def checkLineCtors (r : Fns) : List IndType → Bool
  | .nil => true
  | .cons t ts =>
    lall (fun (c : Prod Nat Expr) => Option.isSome (r.inferSort .nil c.2)) t.ctors && checkLineCtors r ts

/-- Defense in depth after restoration (`NestedGenOK`). -/
def checkNestedGen (n : Nat) (env' : Env) (L : Nat) (R : Restorer) (ts : List IndType) (E : Elim) (b : BlockD) : Bool :=
  allIdx (fun dj t => Option.isSome ((fns env' (BlockD.recL b L) n).inferSort .nil
      (restore R (BlockD.recType b L dj t)))) 0 b.types &&
    allIdx (fun q (p : Prod Nat CtorD) =>
        obool (List.get? b.types p.1) (fun t =>
          obool ((fns env' (BlockD.recL b L) n).infer
              (pushTele .nil (List.map (restore R) (BlockD.prefixOf b L ++ BlockD.ruleFields b L p.2)))
              (restore R (BlockD.ruleLhs b L t p.2)))
            (fun T => (fns env' (BlockD.recL b L) n).check
              (pushTele .nil (List.map (restore R) (BlockD.prefixOf b L ++ BlockD.ruleFields b L p.2)))
              (restore R (BlockD.ruleBody b L q p.2)) T)))
      0 (BlockD.ctors b) &&
    checkLineCtors (fns env' L n) ts &&
    allIdx (fun _ (a : AuxD) => Option.isSome ((fns env' L n).infer .nil a.closed)) 0 E.aux

/-- Check an `IND` line under `FEAT nested-inductive`: eliminate the nested
occurrences; without any, it is an ordinary block; otherwise check the
eliminated block, translate it back and check the translation
(`NestedOK`). -/
def checkNested (n : Nat) (env : Env) (L np : Nat) (ts : List IndType) (rs : List Nat) : Option Env :=
  match elimNested env L np ts with
  | .none => .none
  | .some E =>
    (match E.aux with
     | .nil => checkInd n env L np ts
     | .cons _ _ =>
       oguard (Nat.ble (List.length E.aux) (List.length rs) &&
           lall (fun (t : IndType) =>
             lall (fun (c : Prod Nat Expr) => uniformOK (List.map IndType.name ts) np (BlockD.lv L) 0 0 c.2) t.ctors) ts &&
           checkLineCtors (fns (BlockD.axEnv ts L env) L n) ts) (
         obind (checkBlock n env L np E.types) (fun b =>
           oguard (indTypesBeq (restoreInput (restorerOf E rs (List.length b.params)) (ltake (List.length ts) E.types)) ts &&
               freshNames env (nestedNames ts rs E) &&
               noAuxLeft (auxAllNames (restorerOf E rs (List.length b.params))) (nestedConsts ts rs E b L) &&
               checkNestedGen n (nestedEnv ts rs E b L env) L (restorerOf E rs (List.length b.params)) ts E b) (
             .some (nestedEnv ts rs E b L env)))))

/-- Check `QUOT` (DESIGN.md §10a). -/
def checkQuot (n : Nat) (env : Env) : Option Env :=
  oguard (eqStd env && freshNames env (.cons WK.quot (.cons WK.quotMk (.cons WK.quotLift (.cons WK.quotInd .nil)))) &&
      allIdx (fun _ (p : Prod Nat ConstInfo) =>
          Option.isSome ((fns (BlockD.pushAll env quotConsts) p.2.lparams n).inferSort .nil p.2.type))
        0 quotConsts) (
    .some (BlockD.pushAll env quotConsts))

/-! ## Declarations -/

/-- Check one declaration with `n` units of fuel (DESIGN.md §5), and build
the environment it adds. -/
def checkDecl (n : Nat) (env : Env) : Decl → Option Env
  | .ax c U T =>
    oguard (isNone (Env.findC env c) && Option.isSome ((fns env U n).inferSort .nil T))
      (.some (.cons (c, ConstInfo.mk U T .none .ax) env))
  | .defn c U T v =>
    oguard (isNone (Env.findC env c) && Option.isSome ((fns env U n).inferSort .nil T) &&
        (fns env U n).check .nil v T)
      (.some (.cons (c, ConstInfo.mk U T (.some v) .defn) env))
  | .thm c U T v =>
    oguard (isNone (Env.findC env c) && obool ((fns env U n).inferSort .nil T) Level.alwaysZero &&
        (fns env U n).check .nil v T)
      (.some (.cons (c, ConstInfo.mk U T (.some v) .thm) env))
  | .opq c U T v =>
    oguard (isNone (Env.findC env c) && Option.isSome ((fns env U n).inferSort .nil T) &&
        (fns env U n).check .nil v T)
      (.some (.cons (c, ConstInfo.mk U T .none .opq) env))
  | .ind L np ts => checkInd n env L np ts
  | .nind L np ts rs => checkNested n env L np ts rs
  | .quot => checkQuot n env

/-- Replay a list of declarations (EXPORT.md §9): each is checked in the
environment of the ones before it. -/
def checkDecls (n : Nat) : Env → List Decl → Option Env
  | env, .nil => .some env
  | env, .cons d ds => obind (checkDecl n env d) (fun env' => checkDecls n env' ds)

/-- The checker accepts the declarations. -/
def accepts (n : Nat) (env : Env) (ds : List Decl) : Bool := Option.isSome (checkDecls n env ds)

/-- The position of the first declaration the checker does not accept
(counting from `i`), if any. -/
def firstReject (n : Nat) : Env → List Decl → Nat → Option Nat
  | _, .nil, _ => .none
  | env, .cons d ds, i =>
    (match checkDecl n env d with
     | .some env' => firstReject n env' ds (i + 1)
     | .none => .some i)

/-- The environment after a definition, theorem or opaque constant, without
checking it. -/
def assumeDecl (env : Env) : Decl → Option Env
  | .defn c U T v => .some (.cons (c, ConstInfo.mk U T (.some v) .defn) env)
  | .thm c U T v => .some (.cons (c, ConstInfo.mk U T (.some v) .thm) env)
  | .opq c U T _ => .some (.cons (c, ConstInfo.mk U T .none .opq) env)
  | _ => .none

/-- Check the declaration, or only assume it where that is possible. -/
def checkOrAssume (b : Bool) (n : Nat) (env : Env) (d : Decl) : Option Env :=
  if b then checkDecl n env d
  else
    (match assumeDecl env d with
     | .some env' => .some env'
     | .none => checkDecl n env d)

/-- Part `k` of `m` of `firstReject`: the definitions, theorems and opaque
constants whose position is not `k` modulo `m` are assumed. If no part
rejects, nor does `firstReject` (`firstRejectPart_all`), so the parts can
run on different machines. -/
def firstRejectPart (n m k : Nat) : Env → List Decl → Nat → Option Nat
  | _, .nil, _ => .none
  | env, .cons d ds, i =>
    (match checkOrAssume (Nat.beq (Nat.mod i m) k) n env d with
     | .some env' => firstRejectPart n m k env' ds (i + 1)
     | .none => .some i)

end Selfcheck
