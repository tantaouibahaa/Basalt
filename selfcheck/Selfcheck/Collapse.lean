/-!
# `InjWF` is false: the judgment equates every two terms

Beta and application congruence are untyped, so an equation proved
under a binder can be instantiated with *any* term, whatever its type:
`b ≡ b'` under `x : A` gives `(fun x : A => b) a ≡ (fun x : A => b') a`
by binder and application congruence, hence `b[a] ≡ b'[a]` by beta on
both sides (`IsDefEq.inst_any`). The substitution lemma
(`IsDefEq.subst1`) asks for `a : A`; this does not.

Proof irrelevance proves equations under binders: under `x : Prop`,
`y : x`, `z : x`, the variables `y` and `z` are two proofs of `x`. So
`fun (x : Prop) (y z : x) => y` and `fun x y z => z` are equal
(`kFst_kSnd`), and applying both to `Prop`, `a` and `b` (untyped
congruence) and contracting (untyped beta) gives `a ≡ b`
(`IsDefEq.total`), for every two terms, in every environment, context and
number of universe parameters. Every context the derivation passes
through is well formed, so neither a typing premise on binder congruence
nor well-formed contexts would block it.

Consequences:

* `InjWF` fails, in the empty context of every environment
  (`not_injWF`: `Prop ≡ Type`); its fields `sort`, `sortPi`, `spine` and
  `spinePi` fail, and `pi` holds vacuously (its conclusions are
  equations);
* the judgment is inconsistent: `Prop` has type `∀ p : Prop, p` in the
  empty context of every environment (`hasType_false`);
* replay accepts `theorem bad : ∀ p : Prop, p := Prop`
  (`replays_bad`), so `checkDecls_sound` says nothing about the values the
  reference checker accepts beyond the shape checks of replay. The
  reference checker itself rejects `bad`: its `whnf` does not contract
  the ill-typed redexes this derivation needs, and the kernels never
  compare such terms.

The proposed fix is typed beta (`IsDefEq.beta` with the premise
`a : A`); see `selfcheck/README.md`, "The judgment collapses".
-/

import Selfcheck.InjReplay

namespace Selfcheck

section
variable {env : Env} {U : Nat}

/-- Untyped substitution: an equation under a binder holds for every
instance of the bound variable, typed or not. -/
theorem IsDefEq.inst_any {Γ : Ctx} {A b b' : Expr} (a : Expr)
    (h : IsDefEq env U (LocalDecl.mk A .none :: Γ) b b') :
    IsDefEq env U Γ (Expr.inst b a) (Expr.inst b' a) :=
  IsDefEq.trans (IsDefEq.symm IsDefEq.beta)
    (IsDefEq.trans (IsDefEq.app (IsDefEq.lam (IsDefEq.refl A) h) (IsDefEq.refl a)) IsDefEq.beta)

/-- `fun (x : Prop) (y z : x) => y`. -/
def kFst : Expr := .lam (.sort .zero) (.lam (.bvar 0) (.lam (.bvar 1) (.bvar 1)))

/-- `fun (x : Prop) (y z : x) => z`. -/
def kSnd : Expr := .lam (.sort .zero) (.lam (.bvar 0) (.lam (.bvar 1) (.bvar 0)))

/-- The context `x : Prop, y : x, z : x` (innermost first), on top of `Γ`. -/
def ctxXYZ (Γ : Ctx) : Ctx :=
  LocalDecl.mk (.bvar 1) .none :: LocalDecl.mk (.bvar 0) .none :: LocalDecl.mk (.sort .zero) .none :: Γ

/-- The contexts the derivation of `kFst_kSnd` passes through are well
formed over a well-formed `Γ`. -/
theorem ctxXYZ_wf {Γ : Ctx} (hΓ : CtxWF env U Γ) : CtxWF env U (ctxXYZ Γ) := by
  have h0 : CtxWF env U (LocalDecl.mk (.sort .zero) .none :: Γ) :=
    CtxWF.cons hΓ (HasType.sort rfl) (fun _ h => by cases h)
  have hx1 : HasType env U (LocalDecl.mk (.sort .zero) .none :: Γ) (.bvar 0) (.sort .zero) := HasType.bvar rfl
  have h1 : CtxWF env U (LocalDecl.mk (.bvar 0) .none :: LocalDecl.mk (.sort .zero) .none :: Γ) :=
    CtxWF.cons h0 hx1 (fun _ h => by cases h)
  have hx2 : HasType env U (LocalDecl.mk (.bvar 0) .none :: LocalDecl.mk (.sort .zero) .none :: Γ)
      (.bvar 1) (.sort .zero) := HasType.bvar rfl
  exact CtxWF.cons h1 hx2 (fun _ h => by cases h)

/-- Under `x : Prop, y : x, z : x`, proof irrelevance equates `y` and
`z`; binder congruence then equates `kFst` and `kSnd`, in every
context. -/
theorem kFst_kSnd (Γ : Ctx) : IsDefEq env U Γ kFst kSnd := by
  have hp : HasType env U (ctxXYZ Γ) (.bvar 2) (.sort .zero) := HasType.bvar rfl
  have hy : HasType env U (ctxXYZ Γ) (.bvar 1) (.bvar 2) := HasType.bvar rfl
  have hz : HasType env U (ctxXYZ Γ) (.bvar 0) (.bvar 2) := HasType.bvar rfl
  exact IsDefEq.lam (IsDefEq.refl _) (IsDefEq.lam (IsDefEq.refl _)
    (IsDefEq.lam (IsDefEq.refl _) (IsDefEq.proofIrrel hp hy hz)))

theorem inst_liftN_one (a b : Expr) : Expr.inst (Expr.liftN 1 0 a) b = a :=
  (Expr.instN_lift_cancel b 0 a 0 0 (Nat.le_refl 0) (Nat.le_refl 0)).trans (pj_liftN_zero a 0)

/-- `kFst Prop a b` contracts to `a`. -/
theorem kFst_beta (Γ : Ctx) (a b : Expr) :
    IsDefEq env U Γ (Expr.apps kFst [.sort .zero, a, b]) a := by
  have s1 : IsDefEq env U Γ (.app kFst (.sort .zero))
      (.lam (.sort .zero) (.lam (.sort .zero) (.bvar 1))) := IsDefEq.beta
  have s2 : IsDefEq env U Γ (.app (.lam (.sort .zero) (.lam (.sort .zero) (.bvar 1))) a)
      (.lam (.sort .zero) (Expr.liftN 1 0 a)) := IsDefEq.beta
  have s3 : IsDefEq env U Γ (.app (.lam (.sort .zero) (Expr.liftN 1 0 a)) b)
      (Expr.inst (Expr.liftN 1 0 a) b) := IsDefEq.beta
  rw [inst_liftN_one] at s3
  exact IsDefEq.trans (IsDefEq.app (IsDefEq.app s1 (IsDefEq.refl a)) (IsDefEq.refl b))
    (IsDefEq.trans (IsDefEq.app s2 (IsDefEq.refl b)) s3)

/-- `kSnd Prop a b` contracts to `b`. -/
theorem kSnd_beta (Γ : Ctx) (a b : Expr) :
    IsDefEq env U Γ (Expr.apps kSnd [.sort .zero, a, b]) b := by
  have s1 : IsDefEq env U Γ (.app kSnd (.sort .zero))
      (.lam (.sort .zero) (.lam (.sort .zero) (.bvar 0))) := IsDefEq.beta
  have s2 : IsDefEq env U Γ (.app (.lam (.sort .zero) (.lam (.sort .zero) (.bvar 0))) a)
      (.lam (.sort .zero) (.bvar 0)) := IsDefEq.beta
  have s3 : IsDefEq env U Γ (.app (.lam (.sort .zero) (.bvar 0)) b) (Expr.liftN 0 0 b) := IsDefEq.beta
  rw [pj_liftN_zero] at s3
  exact IsDefEq.trans (IsDefEq.app (IsDefEq.app s1 (IsDefEq.refl a)) (IsDefEq.refl b))
    (IsDefEq.trans (IsDefEq.app s2 (IsDefEq.refl b)) s3)

/-- Definitional equality relates every two terms, in every environment
and context. -/
theorem IsDefEq.total (Γ : Ctx) (a b : Expr) : IsDefEq env U Γ a b :=
  IsDefEq.trans (IsDefEq.symm (kFst_beta Γ a b))
    (IsDefEq.trans
      (IsDefEq.app (IsDefEq.app (IsDefEq.app (kFst_kSnd Γ) (IsDefEq.refl _)) (IsDefEq.refl a)) (IsDefEq.refl b))
      (kSnd_beta Γ a b))

/-- Every typed term has every type. -/
theorem HasType.any_type {Γ : Ctx} {e T : Expr} (T' : Expr) (h : HasType env U Γ e T) : HasType env U Γ e T' :=
  HasType.conv h (IsDefEq.total Γ T T')

end

/-- `InjWF` fails in every environment: `Prop ≡ Type` in the empty
context, which is well formed. -/
theorem not_injWF (env : Env) (U : Nat) : ¬ InjWF env U := by
  intro hI
  have h := hI.sort .nil CtxWF.nil .zero (.succ .zero) (IsDefEq.total .nil _ _) (fun _ => 0)
  cases h

/-- The field `sortPi` fails on its own: `Prop ≡ Prop → Prop`. (The
field `pi` holds, vacuously: its conclusions are equations, and every
equation holds. `spine` and `spinePi` fail as soon as there are two inert
constants, or one.) -/
theorem not_injWF_sortPi (env : Env) (U : Nat) :
    ¬ (∀ (Γ : Ctx), CtxWF env U Γ → ∀ (l : Level) (A B : Expr), IsDefEq env U Γ (.sort l) (.pi A B) → False) :=
  fun h => h .nil CtxWF.nil .zero (.sort .zero) (.sort .zero) (IsDefEq.total .nil _ _)

/-- The judgment is inconsistent: in the empty context of every
environment, `Prop` is a proof of `∀ p : Prop, p`, which is a
proposition. -/
theorem hasType_false (env : Env) (U : Nat) :
    HasType env U .nil (.sort .zero) (.pi (.sort .zero) (.bvar 0)) ∧
    HasType env U .nil (.pi (.sort .zero) (.bvar 0)) (.sort .zero) := by
  have hs : HasType env U .nil (.sort .zero) (.sort (.succ .zero)) := HasType.sort rfl
  have hb : HasType env U [LocalDecl.mk (.sort .zero) .none] (.bvar 0) (.sort .zero) := HasType.bvar rfl
  have hp : HasType env U .nil (.pi (.sort .zero) (.bvar 0)) (.sort (.imax (.succ .zero) .zero)) :=
    HasType.pi hs hb
  exact ⟨HasType.any_type _ hs, HasType.any_type _ hp⟩

/-- Replay accepts `theorem bad : ∀ p : Prop, p := Prop` from the empty
environment. -/
theorem replays_bad :
    Replays .nil [Decl.thm 0 0 (.pi (.sort .zero) (.bvar 0)) (.sort .zero)]
      [(0, ConstInfo.mk 0 (.pi (.sort .zero) (.bvar 0)) (.some (.sort .zero)) .thm)] := by
  obtain ⟨hv, hT⟩ := hasType_false .nil 0
  exact Replays.cons (DeclOK.thm rfl hT hv) Replays.nil

end Selfcheck
