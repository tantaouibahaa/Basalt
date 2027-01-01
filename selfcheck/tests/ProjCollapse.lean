/-!
# Projecting data out of a proof, and why typing it stops the collapse

`IsDefEq.projIota` used to ask only that the constructor's arguments have
their declared types. For an inductive proposition with a field that is
not a proof,

```lean
inductive W : Prop where
  | mk (p : Prop) : W
```

proof irrelevance equates `W.mk A` and `W.mk B`, projection congruence
equates `proj W 0 (W.mk A)` and `proj W 0 (W.mk B)`, and the rule
contracted these to `A` and `B`. So any two propositions were equal, and
replay accepted a closed proof of `∀ p : Prop, p`. `Exists` has the same
shape. The reference checker never accepted that proof.

The rule now asks, like the typing rule of projections, that the field's
declared type is a proposition if the structure is one. This file is the
regression record: the two projections are still equal (`projs_eq`), but
they contract only if `Prop : Prop` (`props_eq_typed`), which
injectivity refutes (`attack_blocked`, from `InjWF env 0`, open for the
full judgment). The reference checker accepts the declaration
(`decls_ok`) and rejects the proof (`checker_rejects_bad`).
-/

import Selfcheck.Sound
import Selfcheck.InjReplay

namespace ProjCollapse

open Selfcheck

/-- `inductive W : Prop | mk (p : Prop) : W`: `W` is 100, `W.mk` 101, `W.rec` 102. -/
def decls : List Decl :=
  .cons (.ind 0 0 (.cons (IndType.mk 100 (.sort .zero) (.cons (101, .pi (.sort .zero) (.const 100 .nil)) .nil) 102) .nil)) .nil

def F : Nat := 1000000

theorem decls_ok : accepts F .nil decls = true := by decide

/-- The environment replay builds. -/
def env : Env := Option.getD (checkDecls F .nil decls) .nil

theorem decls_replay : Replays .nil decls env := checkDecls_valid decls_ok

def prop : Expr := .sort .zero
def W : Expr := .const 100 .nil
def mk (A : Expr) : Expr := .app (.const 101 .nil) A
/-- `∀ p : Prop, p` and `∀ p : Prop, p → p`. -/
def falseP : Expr := .pi prop (.bvar 0)
def idProp : Expr := .pi prop (.pi (.bvar 0) (.bvar 1))
/-- `fun (p : Prop) (h : p) => h`. -/
def idProof : Expr := .lam prop (.lam (.bvar 0) (.bvar 0))

theorem W_ty : HasType env 0 .nil W prop :=
  HasType.const (ci := Option.getD (Env.find env 100) (ConstInfo.mk 0 prop .none .ax)) rfl rfl rfl

theorem mk_ty {A : Expr} (h : HasType env 0 .nil A prop) : HasType env 0 .nil (mk A) W :=
  HasType.app (B := W) (HasType.const (ci := Option.getD (Env.find env 101) (ConstInfo.mk 0 prop .none .ax)) rfl rfl rfl) h

/-- The two projections are equal, by proof irrelevance and congruence. -/
theorem projs_eq {A B : Expr} (hA : HasType env 0 .nil A prop) (hB : HasType env 0 .nil B prop) :
    IsDefEq env 0 .nil (.proj 100 0 (mk A)) (.proj 100 0 (mk B)) :=
  .proj (.proofIrrel W_ty (mk_ty hA) (mk_ty hB))

/-- The projection contracts if the field's type, `Prop`, is a proposition. -/
theorem proj_mk {A : Expr} (hA : HasType env 0 .nil A prop) (hP : HasType env 0 .nil prop prop) :
    IsDefEq env 0 .nil (.proj 100 0 (mk A)) A :=
  IsDefEq.projIota (c := 101) (np := 0) (nf := 1) (ls := .nil) (args := .cons A .nil) (ts := .cons (A, prop) .nil) (l := .zero)
    rfl rfl rfl rfl
    (fun i p hp => by
      cases i with
      | zero => cases hp; exact hA
      | succ i => cases hp)
    W_ty (fun _ p hp => by cases hp; exact hP)

theorem props_eq_typed {A B : Expr} (hA : HasType env 0 .nil A prop) (hB : HasType env 0 .nil B prop)
    (hP : HasType env 0 .nil prop prop) : IsDefEq env 0 .nil A B :=
  .trans (.symm (proj_mk hA hP)) (.trans (projs_eq hA hB) (proj_mk hB hP))

/-- `Prop` is not a proposition, given injectivity. -/
theorem attack_blocked (hI : InjWF env 0) : ¬ HasType env 0 .nil prop prop := by
  intro h
  have e : IsDefEq env 0 .nil (.sort (.succ .zero)) (.sort .zero) :=
    Replays.unique decls_replay hI .nil (HasType.sort rfl) h
  have h1 := hI.sort .nil .nil _ _ e (fun _ => 0)
  cases h1

theorem checker_rejects_bad : accepts F .nil (decls ++ .cons (.thm 103 0 falseP idProof) .nil) = false := by decide

/-- The checker still projects proofs out of a proof, and data out of a
structure of level 1. -/
def okDecls : List Decl :=
  .cons (.ind 0 0 (.cons (IndType.mk 110 (.sort .zero) (.cons (111, .pi idProp (.const 110 .nil)) .nil) 112) .nil))
    (.cons (.ind 0 0 (.cons (IndType.mk 120 (.sort (.succ (.succ .zero)))
        (.cons (121, .pi (.sort (.succ .zero)) (.const 120 .nil)) .nil) 122) .nil)) .nil)

def okEnv : Env := Option.getD (checkDecls F .nil okDecls) .nil

theorem checker_projects :
    (accepts F .nil okDecls && Expr.beq ((fns okEnv 0 F).whnf .nil (.proj 110 0 (.app (.const 111 .nil) idProof))) idProof &&
      Expr.beq ((fns okEnv 0 F).whnf .nil (.proj 120 0 (.app (.const 121 .nil) prop))) prop) = true := by decide

/-- It does not project data out of a proof. -/
theorem checker_keeps : Expr.beq ((fns env 0 F).whnf .nil (.proj 100 0 (mk idProp))) idProp = false := by decide

end ProjCollapse

#print axioms ProjCollapse.attack_blocked
