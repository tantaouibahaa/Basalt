/-!
# Definitions for uniqueness of types

* `Expr.instSeqAt d as e`: instantiate the variables `d + |as| - 1`, …,
  `d` of `e` by `as` (the first element for the outermost variable), with
  terms that live below them. Walking a constructor type (`instParams`,
  `projWalk`) is such an instantiation of a part of the type.
* `Expr.telEnd`, `Expr.telDrop`: the end of a Π-telescope, and the
  telescope with its first binders dropped.
* `IsDefEqs`: pointwise definitional equality of two lists.
* `InjWF`: the injectivity statements of the full judgment in
  well-formed contexts (Π, sorts, `sort ≢ pi`, spines of inductive
  types). They are hypotheses here: see `selfcheck/README.md`,
  "Injectivity of the full judgment".
* `Env.StructShape`: a structure is inert and its constructor's type is a
  Π-telescope that does not end in a variable, so walking it never enters
  a parameter.
-/

import Selfcheck.SubjectReduction

namespace Selfcheck

namespace Expr

/-- The end of a Π-telescope. -/
def telEnd : Expr → Expr
  | .pi _ b => telEnd b
  | e => e

/-- Whether a term is a variable. -/
def isBVar : Expr → Bool
  | .bvar _ => true
  | _ => false

/-- Drop `n` leading Π-binders (as many as there are). -/
def telDrop : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e =>
    (match e with
     | .pi _ b => telDrop n b
     | _ => e)

/-- Instantiate the variables `d + |as| - 1`, …, `d` by `as`, the first
element for the outermost variable. The terms of `as` live below the
instantiated variables (they are lifted over the `d` innermost ones). -/
def instSeqAt (d : Nat) : List Expr → Expr → Expr
  | .nil, e => e
  | .cons a as, e => instSeqAt d as (instN a (d + List.length as) e)

end Expr

/-- Pointwise definitional equality. -/
inductive IsDefEqs (env : Env) (U : Nat) (Γ : Ctx) : List Expr → List Expr → Prop where
  | nil : IsDefEqs env U Γ .nil .nil
  | cons {a b : Expr} {as bs : List Expr} :
      IsDefEq env U Γ a b → IsDefEqs env U Γ as bs → IsDefEqs env U Γ (a :: as) (b :: bs)

/-- An inductive type of the environment. -/
def IndHead (env : Env) (c : Nat) : Prop :=
  ∃ (ci : ConstInfo) (np ni : Nat) (all cs : List Nat) (r p : Bool),
    Env.find env c = .some ci ∧ ci.kind = .induct np ni all cs r p

/-- Injectivity of the full judgment in well-formed contexts: Π-types,
sorts, sorts against Π-types, spines of inductive types, and those
spines against Π-types. `DefEqU` has all five, for every inert head
(`DefEqU.pi_inj`, `DefEqU.sort_inj`, `DefEqU.sort_ne_pi`,
`DefEqU.spine_inj`, and `PConv` for the last); for `IsDefEq` they are
open. The spine fields are for inductive types only: for every inert
head they fail, since two constructors (or axioms) of a proposition are
equal by proof irrelevance (`injWF_spine_inert_false`, `Collapse.lean`). -/
structure InjWF (env : Env) (U : Nat) : Prop where
  pi : ∀ (Γ : Ctx), CtxWF env U Γ → ∀ (A B A' B' : Expr), IsDefEq env U Γ (.pi A B) (.pi A' B') →
    IsDefEq env U Γ A A' ∧ IsDefEq env U (LocalDecl.mk A .none :: Γ) B B'
  sort : ∀ (Γ : Ctx), CtxWF env U Γ → ∀ (l l' : Level), IsDefEq env U Γ (.sort l) (.sort l') →
    Level.Equiv l l'
  sortPi : ∀ (Γ : Ctx), CtxWF env U Γ → ∀ (l : Level) (A B : Expr),
    IsDefEq env U Γ (.sort l) (.pi A B) → False
  spine : ∀ (Γ : Ctx), CtxWF env U Γ → ∀ (c c' : Nat) (ls ls' : List Level) (xs ys : List Expr),
    Inert env c → Inert env c' → IndHead env c → IndHead env c' →
    IsDefEq env U Γ (Expr.apps (.const c ls) xs) (Expr.apps (.const c' ls') ys) →
    c = c' ∧ Level.Equivs ls ls' ∧ IsDefEqs env U Γ xs ys
  spinePi : ∀ (Γ : Ctx), CtxWF env U Γ → ∀ (c : Nat) (ls : List Level) (xs : List Expr) (A B : Expr),
    Inert env c → IndHead env c → IsDefEq env U Γ (Expr.apps (.const c ls) xs) (.pi A B) → False

/-- A structure is an inductive type. -/
theorem Env.structInfo_indHead {env : Env} {S : Nat} {x : Prod Nat (Prod Nat Bool)}
    (h : Env.structInfo env S = .some x) : IndHead env S := by
  unfold Env.structInfo at h
  cases hf : Env.find env S with
  | none => rw [hf] at h; cases h
  | some ci =>
    rw [hf] at h
    dsimp only at h
    cases hk : ci.kind with
    | induct np ni all cs r p => exact ⟨ci, np, ni, all, cs, r, p, hf, hk⟩
    | _ => rw [hk] at h; cases h

/-- Structures are inert, and their constructors' types are Π-telescopes
that do not end in a variable (in a replayed environment they end in
`S params`). -/
def Env.StructShape (env : Env) : Prop :=
  ∀ (S np c : Nat) (r : Bool) (ci : ConstInfo), Env.structInfo env S = .some (np, (c, r)) →
    Env.find env c = .some ci → Inert env S ∧ Expr.isBVar (Expr.telEnd ci.type) = false

/-- A structure's constructor, as replay builds it: every constructor of
`S` is the structure's constructor, it has `S`'s parameters, and its type
is `Π params, Π fields, S.{lv} params`. -/
def Env.StructCtor (env : Env) : Prop :=
  ∀ (S np c : Nat) (r : Bool) (ci : ConstInfo), Env.structInfo env S = .some (np, (c, r)) →
    Env.find env c = .some ci →
    (∀ (c2 np2 nf2 : Nat), Env.ctorOf env c2 = .some (S, (np2, nf2)) → c2 = c ∧ np2 = np) ∧
    ∃ (k nf : Nat) (doms : List Expr), ci.kind = .ctor S k np nf ∧ List.length doms = np + nf ∧
      ci.type = Expr.pis doms (Expr.apps (.const S (BlockD.lv ci.lparams)) (Expr.vars np nf))

end Selfcheck
