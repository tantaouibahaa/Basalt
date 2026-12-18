/-!
# The collapse of untyped beta, and why typed beta stops it

Before beta was typed, the judgment equated every two terms
(`IsDefEq.total`, PR 39), in every environment and context. Binder and
application congruence instantiate an equation proved under a binder
with *any* argument, typed or not: `b ≡ b'` under `x : A` gave
`(fun x : A => b) a ≡ (fun x : A => b') a` by congruence, hence
`b[a] ≡ b'[a]` by untyped beta on both sides. Proof irrelevance proves
equations under binders: under `x : Prop`, `y : x`, `z : x`, the
variables `y` and `z` are two proofs of `x`. So
`kFst := fun (x : Prop) (y z : x) => y` and `kSnd := fun x y z => z` are
equal (`kFst_kSnd`), and `kFst Prop a b ≡ kSnd Prop a b` contracted to
`a ≡ b`. Consequences were: `InjWF` false in every environment, `Prop` a
closed proof of `∀ p : Prop, p`, and replay accepting that as a theorem.

`IsDefEq.beta` now asks for the argument to have the binder's type. This
file is the regression record. The equations proved under binders are
unchanged (`kFst_kSnd` still holds, in well-formed contexts,
`ctxXYZ_wf`), but they can only be instantiated with typed arguments
(`IsDefEq.inst_typed`, which is the substitution lemma for one variable
without `Env.Closed`), and `kFst x a b` contracts only for `x : Prop` and
`a b : x` (`kFst_beta`, `kSnd_beta`). The attack then proves `a ≡ b` only
for two proofs of one proposition (`attack_typed`), which is proof
irrelevance itself. The statements `IsDefEq.total`, `not_injWF`,
`hasType_false` and `replays_bad` are gone: their proofs used beta on
`kFst Prop a b` with `a` and `b` arbitrary, which no longer is a step of
the judgment. Whether they are now false (that is, whether the judgment
is consistent and injective) is not proved here: see
`selfcheck/README.md`, "The judgment collapses".
-/

import Selfcheck.InjReplay

namespace Selfcheck

section
variable {env : Env} {U : Nat}

/-- An equation under a binder holds for every *typed* instance of the
bound variable (by congruence and typed beta; no closedness of the
environment is needed). -/
theorem IsDefEq.inst_typed {Γ : Ctx} {A b b' a : Expr} (ha : HasType env U Γ a A)
    (h : IsDefEq env U (LocalDecl.mk A .none :: Γ) b b') :
    IsDefEq env U Γ (Expr.inst b a) (Expr.inst b' a) :=
  IsDefEq.trans (IsDefEq.symm (IsDefEq.beta ha))
    (IsDefEq.trans (IsDefEq.app (IsDefEq.lam (IsDefEq.refl A) h) (IsDefEq.refl a)) (IsDefEq.beta ha))

/-- `fun (x : Prop) (y z : x) => y`. -/
def kFst : Expr := .lam (.sort .zero) (.lam (.bvar 0) (.lam (.bvar 1) (.bvar 1)))

/-- `fun (x : Prop) (y z : x) => z`. -/
def kSnd : Expr := .lam (.sort .zero) (.lam (.bvar 0) (.lam (.bvar 1) (.bvar 0)))

/-- The context `x : Prop, y : x, z : x` (innermost first), on top of `Γ`. -/
def ctxXYZ (Γ : Ctx) : Ctx :=
  LocalDecl.mk (.bvar 1) .none :: LocalDecl.mk (.bvar 0) .none :: LocalDecl.mk (.sort .zero) .none :: Γ

/-- The contexts the derivation of `kFst_kSnd` passes through are well
formed over a well-formed `Γ`: typed binder congruence, or well-formed
contexts as an invariant, would not have blocked the collapse. -/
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
context. This still holds. -/
theorem kFst_kSnd (Γ : Ctx) : IsDefEq env U Γ kFst kSnd := by
  have hp : HasType env U (ctxXYZ Γ) (.bvar 2) (.sort .zero) := HasType.bvar rfl
  have hy : HasType env U (ctxXYZ Γ) (.bvar 1) (.bvar 2) := HasType.bvar rfl
  have hz : HasType env U (ctxXYZ Γ) (.bvar 0) (.bvar 2) := HasType.bvar rfl
  exact IsDefEq.lam (IsDefEq.refl _) (IsDefEq.lam (IsDefEq.refl _)
    (IsDefEq.lam (IsDefEq.refl _) (IsDefEq.proofIrrel hp hy hz)))

theorem inst_liftN_one (a b : Expr) : Expr.inst (Expr.liftN 1 0 a) b = a :=
  (Expr.instN_lift_cancel b 0 a 0 0 (Nat.le_refl 0) (Nat.le_refl 0)).trans (pj_liftN_zero a 0)

/-- `kFst x a b` contracts to `a` when `x` is a proposition and `a`, `b`
are proofs of it: the three beta steps are typed. -/
theorem kFst_beta {Γ : Ctx} {x a b : Expr} (hx : HasType env U Γ x (.sort .zero)) (ha : HasType env U Γ a x)
    (hb : HasType env U Γ b x) : IsDefEq env U Γ (Expr.apps kFst [x, a, b]) a := by
  have s1 : IsDefEq env U Γ (.app kFst x)
      (.lam (Expr.liftN 0 0 x) (.lam (Expr.liftN 1 0 x) (.bvar 1))) := IsDefEq.beta hx
  rw [pj_liftN_zero] at s1
  have s2 : IsDefEq env U Γ (.app (.lam x (.lam (Expr.liftN 1 0 x) (.bvar 1))) a)
      (.lam (Expr.instN a 0 (Expr.liftN 1 0 x)) (Expr.liftN 1 0 a)) := IsDefEq.beta ha
  have q : Expr.instN a 0 (Expr.liftN 1 0 x) = x := inst_liftN_one x a
  rw [q] at s2
  have s3 : IsDefEq env U Γ (.app (.lam x (Expr.liftN 1 0 a)) b) (Expr.inst (Expr.liftN 1 0 a) b) := IsDefEq.beta hb
  rw [inst_liftN_one] at s3
  exact IsDefEq.trans (IsDefEq.app (IsDefEq.app s1 (IsDefEq.refl a)) (IsDefEq.refl b))
    (IsDefEq.trans (IsDefEq.app s2 (IsDefEq.refl b)) s3)

/-- `kSnd x a b` contracts to `b` under the same typings. -/
theorem kSnd_beta {Γ : Ctx} {x a b : Expr} (hx : HasType env U Γ x (.sort .zero)) (ha : HasType env U Γ a x)
    (hb : HasType env U Γ b x) : IsDefEq env U Γ (Expr.apps kSnd [x, a, b]) b := by
  have s1 : IsDefEq env U Γ (.app kSnd x)
      (.lam (Expr.liftN 0 0 x) (.lam (Expr.liftN 1 0 x) (.bvar 0))) := IsDefEq.beta hx
  rw [pj_liftN_zero] at s1
  have s2 : IsDefEq env U Γ (.app (.lam x (.lam (Expr.liftN 1 0 x) (.bvar 0))) a)
      (.lam (Expr.instN a 0 (Expr.liftN 1 0 x)) (.bvar 0)) := IsDefEq.beta ha
  have q : Expr.instN a 0 (Expr.liftN 1 0 x) = x := inst_liftN_one x a
  rw [q] at s2
  have s3 : IsDefEq env U Γ (.app (.lam x (.bvar 0)) b) (Expr.liftN 0 0 b) := IsDefEq.beta hb
  rw [pj_liftN_zero] at s3
  exact IsDefEq.trans (IsDefEq.app (IsDefEq.app s1 (IsDefEq.refl a)) (IsDefEq.refl b))
    (IsDefEq.trans (IsDefEq.app s2 (IsDefEq.refl b)) s3)

/-- The attack with typed beta: it equates two proofs of one
proposition, which proof irrelevance does directly. -/
theorem attack_typed {Γ : Ctx} {x a b : Expr} (hx : HasType env U Γ x (.sort .zero)) (ha : HasType env U Γ a x)
    (hb : HasType env U Γ b x) : IsDefEq env U Γ a b :=
  IsDefEq.trans (IsDefEq.symm (kFst_beta hx ha hb))
    (IsDefEq.trans
      (IsDefEq.app (IsDefEq.app (IsDefEq.app (kFst_kSnd Γ) (IsDefEq.refl _)) (IsDefEq.refl a)) (IsDefEq.refl b))
      (kSnd_beta hx ha hb))

end

/-- `spine` with every inert head, as `InjWF` first stated it, fails: the
two constructors of `P : Prop` (`orEnv`, the shape of `Or`) are equal by
proof irrelevance in the empty context, and are different constants. The
same holds for two axioms of one proposition. So `InjWF.spine` and
`InjWF.spinePi` are stated for inductive types only, which is all their
uses need (the structure's type in `HasType.unique` and
`HasType.projIota_sr`, and the end of a constructor's telescope in
`HasType.inv_spine`). -/
theorem injWF_spine_inert_false :
    ¬ (∀ (Γ : Ctx), CtxWF orEnv 0 Γ → ∀ (c c' : Nat) (ls ls' : List Level) (xs ys : List Expr),
      Inert orEnv c → Inert orEnv c' →
      IsDefEq orEnv 0 Γ (Expr.apps (.const c ls) xs) (Expr.apps (.const c' ls') ys) →
      c = c' ∧ Level.Equivs ls ls' ∧ IsDefEqs orEnv 0 Γ xs ys) := by
  intro h
  have hP : HasType orEnv 0 .nil (.const 100 []) (.sort .zero) := HasType.const (ci := orP) rfl rfl rfl
  have h1 : HasType orEnv 0 .nil (.const 101 []) (.const 100 []) := HasType.const (ci := orK1) rfl rfl rfl
  have h2 : HasType orEnv 0 .nil (.const 102 []) (.const 100 []) := HasType.const (ci := orK2) rfl rfl rfl
  have i1 : Inert orEnv 101 := orEnv_inert (fun ci hf e => by
    have e1 : Env.find orEnv 101 = .some orK1 := rfl
    rw [e1] at hf; cases hf; cases e)
  have i2 : Inert orEnv 102 := orEnv_inert (fun ci hf e => by
    have e1 : Env.find orEnv 102 = .some orK2 := rfl
    rw [e1] at hf; cases hf; cases e)
  obtain ⟨e, _⟩ := h .nil CtxWF.nil 101 102 [] [] [] [] i1 i2 (IsDefEq.proofIrrel hP h1 h2)
  cases e

end Selfcheck
