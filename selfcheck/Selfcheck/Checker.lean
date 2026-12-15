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
  eagerly (no reducibility hints, no lazy delta);
* `isDefEq` tries alpha-equality, then compares weak head normal forms
  structurally (sorts by level equivalence, binders, application
  congruence, constants with equivalent levels), then function eta, then
  proof irrelevance.
* Universe-level equivalence is decided by a sound but incomplete test
  (`Level.leq`), not the kernel's complete procedure.
-/

import Selfcheck.Typing

namespace Selfcheck

/-! ## Universe levels -/

namespace Level

/-- `alwaysZero l` decides `l ≡ 0`: `max` is zero iff both sides are,
`imax a b` iff `b` is (DESIGN.md §3, "in Prop means provably zero"). -/
def alwaysZero : Level → Bool
  | zero => true
  | succ _ => false
  | max a b => alwaysZero a && alwaysZero b
  | imax _ b => alwaysZero b
  | param _ => false

/-- `l` is `≥ 1` under every assignment (a syntactic test). -/
def neverZero : Level → Bool
  | zero => false
  | succ _ => true
  | max a b => neverZero a || neverZero b
  | imax _ b => neverZero b
  | param _ => false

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

def equivs : List Level → List Level → Bool
  | .nil, .nil => true
  | .cons a as, .cons b bs => equiv a b && equivs as bs
  | _, _ => false

end Level

/-! ## One level of the checker -/

/-- Type inference, weak head normalization and definitional equality. -/
structure Fns where
  infer : Ctx → Expr → Option Expr
  whnf : Ctx → Expr → Expr
  isDefEq : Ctx → Expr → Expr → Bool

/-- The checker with no fuel left. -/
def bot : Fns := Fns.mk (fun _ _ => .none) (fun _ e => e) (fun _ _ _ => false)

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

end Fns

/-- Inference of an application `f a`, once `f : F`: reduce `F` to a
function type and check the argument against its domain. -/
def inferApp (r : Fns) (Γ : Ctx) (F a : Expr) : Option Expr :=
  match r.whnf Γ F with
  | .pi A B => if r.check Γ a A then .some (Expr.inst B a) else .none
  | _ => .none

/-- Inference of a constant (DESIGN.md §6, `Const`). -/
def inferConst (env : Env) (U : Nat) (c : Nat) (ls : List Level) : Option Expr :=
  match Env.find env c with
  | .some ci =>
    if Nat.beq (List.length ls) ci.lparams && Level.allWf U ls then .some (Expr.instL ls ci.type) else .none
  | .none => .none

/-- Type inference (DESIGN.md §6, checking mode). -/
def stepInfer (env : Env) (U : Nat) (r : Fns) (Γ : Ctx) : Expr → Option Expr
  | .bvar i =>
    (match nth? Γ i with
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
  | .lit _ => .none
  | .proj _ _ _ => .none

/-- Beta-reduce `f' a` if `f'` (already in weak head normal form) is an
abstraction. -/
def whnfApp (r : Fns) (Γ : Ctx) (f' a : Expr) : Expr :=
  match f' with
  | .lam _ b => r.whnf Γ (Expr.inst b a)
  | _ => .app f' a

/-- Unfold a let-bound local. -/
def whnfBVar (r : Fns) (Γ : Ctx) (i : Nat) : Expr :=
  match nth? Γ i with
  | .some d =>
    (match d.val with
     | .some v => r.whnf Γ (Expr.liftN (i + 1) 0 v)
     | .none => .bvar i)
  | .none => .bvar i

/-- Unfold a definition or theorem (delta). -/
def whnfConst (env : Env) (r : Fns) (Γ : Ctx) (c : Nat) (ls : List Level) : Expr :=
  match Env.find env c with
  | .some ci =>
    (match ci.value with
     | .some v => if Nat.beq (List.length ls) ci.lparams then r.whnf Γ (Expr.instL ls v) else .const c ls
     | .none => .const c ls)
  | .none => .const c ls

/-- Weak head normalization: beta, zeta, zeta-delta, delta (DESIGN.md §7). -/
def stepWhnf (env : Env) (r : Fns) (Γ : Ctx) : Expr → Expr
  | .bvar i => whnfBVar r Γ i
  | .app f a => whnfApp r Γ (r.whnf Γ f) a
  | .letE _ v b => r.whnf Γ (Expr.inst b v)
  | .const c ls => whnfConst env r Γ c ls
  | .sort l => .sort l
  | .lam A b => .lam A b
  | .pi A b => .pi A b
  | .lit n => .lit n
  | .proj s i e => .proj s i e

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

/-- Comparison of weak head normal forms. -/
def defEqCore (r : Fns) (Γ : Ctx) : Expr → Expr → Bool
  | .bvar i, .bvar j => Nat.beq i j
  | .lit n, .lit m => Nat.beq n m
  | .sort l, .sort l' => Level.equiv l l'
  | .const c ls, .const c' ls' => Nat.beq c c' && Level.equivs ls ls'
  | .app f a, .app g b => r.isDefEq Γ f g && r.isDefEq Γ a b
  | .lam A b, .lam A' b' => r.isDefEq Γ A A' && r.isDefEq (LocalDecl.mk A .none :: Γ) b b'
  | .pi A b, .pi A' b' => r.isDefEq Γ A A' && r.isDefEq (LocalDecl.mk A .none :: Γ) b b'
  | .lam A b, f => etaCheck r Γ A b f
  | f, .lam A b => etaCheck r Γ A b f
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

/-- Definitional equality (DESIGN.md §8, simplified). -/
def stepDefEq (r : Fns) (Γ : Ctx) (a b : Expr) : Bool :=
  if Expr.beq a b then true
  else defEqCore r Γ (r.whnf Γ a) (r.whnf Γ b) || proofIrrel r Γ a b

def step (env : Env) (U : Nat) (r : Fns) : Fns :=
  Fns.mk (stepInfer env U r) (stepWhnf env r) (stepDefEq r)

/-- The checker with `n` units of fuel. -/
def fns (env : Env) (U : Nat) : Nat → Fns
  | 0 => bot
  | n + 1 => step env U (fns env U n)

/-! ## Declarations -/

def isNone {α : Type} : Option α → Bool
  | .none => true
  | .some _ => false

/-- Check one declaration with `n` units of fuel (DESIGN.md §5). -/
def checkDecl (n : Nat) (env : Env) : Decl → Bool
  | .ax c U T => isNone (Env.find env c) && Option.isSome ((fns env U n).inferSort .nil T)
  | .defn c U T v =>
    isNone (Env.find env c) && Option.isSome ((fns env U n).inferSort .nil T) && (fns env U n).check .nil v T
  | .thm c U T v =>
    isNone (Env.find env c) &&
      (match (fns env U n).inferSort .nil T with
       | .some l => Level.alwaysZero l
       | .none => false) &&
      (fns env U n).check .nil v T
  | .opq c U T v =>
    isNone (Env.find env c) && Option.isSome ((fns env U n).inferSort .nil T) && (fns env U n).check .nil v T

/-- Replay a list of declarations (EXPORT.md §9): each is checked in the
environment of the ones before it. -/
def checkDecls (n : Nat) : Env → List Decl → Bool
  | _, .nil => true
  | env, .cons d ds => checkDecl n env d && checkDecls n (Decl.add env d) ds

/-- The position of the first declaration the checker does not accept
(counting from `i`), if any. -/
def firstReject (n : Nat) : Env → List Decl → Nat → Option Nat
  | _, .nil, _ => .none
  | env, .cons d ds, i => if checkDecl n env d then firstReject n (Decl.add env d) ds (i + 1) else .some i

/-- The checker rejects declaration `k` first. -/
def rejectsAt (n : Nat) (env : Env) (ds : List Decl) (k : Nat) : Bool :=
  match firstReject n env ds 0 with
  | .some j => Nat.beq j k
  | .none => false

/-- The environment a list of declarations builds. -/
def addDecls : Env → List Decl → Env
  | env, .nil => env
  | env, .cons d ds => addDecls (Decl.add env d) ds

end Selfcheck
