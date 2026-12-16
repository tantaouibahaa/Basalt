/-!
# The full judgment collapses: proof irrelevance with untyped beta

`IsDefEq` has untyped beta (`IsDefEq.beta`) and untyped application
congruence (`IsDefEq.app`), and proof irrelevance (`IsDefEq.proofIrrel`)
for every two proofs of a proposition, including proofs that are
functions. That is enough to make any two terms of a common type
definitionally equal, in every environment and every context:

* for `a : A`, the *probe* `fun (x : A → ∀ p : Prop, p) => x a` is a proof
  of the proposition `(A → ∀ p : Prop, p) → ∀ p : Prop, p`;
* so the probes of `a` and of `b` are equal by proof irrelevance;
* application congruence applies both to the identity `fun (y : A) => y`,
  which does not have the probe's domain type, and nothing asks it to:
  congruence and beta are untyped;
* beta takes the two applications to `a` and to `b` (`probe_eval`).

This is the shape of the failure the typed iota rule (`IsDefEq.iota`)
prevents for `Or.rec` (see `Typing.lean`): a proof, in a context that
does not type it, computes. There the proof is eliminated by a recursor;
here it is a function, eliminated by beta, which is untyped.

Consequences, all unconditional:

* `IsDefEq.collapse`: in a closed environment, any two terms of a common
  type are definitionally equal (`IsDefEq.collapse'` needs no hypothesis
  on the environment when the lifted typing is given);
* `sort_eq_pi`: `Prop ≡ Prop → Prop`, in every environment and context;
* `not_injWF`: `InjWF env U` is false for every `env` and `U`;
* `falsum_proof`, `every_prop`: `fun p h => h` is a closed proof of
  `∀ p : Prop, p`, so every proposition has a proof, in every
  environment, the empty one included;
* `falsum_replays`: replay accepts `theorem c : ∀ p : Prop, p := fun p h
  => h` from the empty environment. The reference checker rejects it, so
  `checkDecls_sound` still holds, but it no longer separates the checker
  from one that accepts false theorems.
-/

import Selfcheck.InjReplay

namespace Selfcheck

section
variable {env : Env} {U : Nat}

/-- `∀ p : Prop, p`. -/
def falsum : Expr := .pi (.sort .zero) (.bvar 0)

/-- `∀ p : Prop, p → p`. -/
def verum : Expr := .pi (.sort .zero) (.pi (.bvar 0) (.bvar 1))

/-- `fun (p : Prop) (h : p) => h`. -/
def idProof : Expr := .lam (.sort .zero) (.lam (.bvar 0) (.bvar 0))

theorem falsum_ty (Γ : Ctx) : HasType env U Γ falsum (.sort (.imax (.succ .zero) .zero)) :=
  HasType.pi (HasType.sort rfl) (HasType.bvar rfl)

theorem falsum_prop (Γ : Ctx) : HasType env U Γ falsum (.sort .zero) :=
  HasType.conv (falsum_ty Γ) (IsDefEq.sort (fun _ => rfl))

theorem verum_prop (Γ : Ctx) : HasType env U Γ verum (.sort .zero) := by
  have h1 : HasType env U (LocalDecl.mk (.sort .zero) .none :: Γ) (.pi (.bvar 0) (.bvar 1))
      (.sort (.imax .zero .zero)) :=
    HasType.pi (HasType.bvar rfl) (HasType.bvar rfl)
  have h2 : HasType env U Γ verum (.sort (.imax (.succ .zero) (.imax .zero .zero))) :=
    HasType.pi (HasType.sort rfl) h1
  exact HasType.conv h2 (IsDefEq.sort (fun _ => rfl))

theorem idProof_ty (Γ : Ctx) : HasType env U Γ idProof verum := by
  have h1 : HasType env U (LocalDecl.mk (.bvar 0) .none :: LocalDecl.mk (.sort .zero) .none :: Γ)
      (.bvar 0) (.bvar 1) := HasType.bvar rfl
  have h2 : HasType env U (LocalDecl.mk (.sort .zero) .none :: Γ) (.lam (.bvar 0) (.bvar 0))
      (.pi (.bvar 0) (.bvar 1)) :=
    HasType.lam (u := .zero) (HasType.bvar rfl) h1
  exact HasType.lam (HasType.sort rfl) h2

/-! ## The probe -/

/-- `fun (x : A → ∀ p : Prop, p) => x a`. -/
def probe (A a : Expr) : Expr := .lam (.pi A falsum) (.app (.bvar 0) (Expr.liftN 1 0 a))

/-- The probe's type, `(A → ∀ p : Prop, p) → ∀ p : Prop, p`. -/
def probeTy (A : Expr) : Expr := .pi (.pi A falsum) falsum

theorem probeTy_prop {Γ : Ctx} {A : Expr} {u : Level} (hA : HasType env U Γ A (.sort u)) :
    HasType env U Γ (probeTy A) (.sort .zero) :=
  HasType.conv (HasType.pi (HasType.pi hA (falsum_ty _)) (falsum_ty _)) (IsDefEq.sort (fun _ => rfl))

/-- The probe of `a : A` is a proof of `probeTy A`, given `a` lifted over
the probe's binder. -/
theorem probe_ty' {Γ : Ctx} {A a : Expr} {u : Level} (hA : HasType env U Γ A (.sort u))
    (ha : HasType env U (LocalDecl.mk (.pi A falsum) .none :: Γ) (Expr.liftN 1 0 a) (Expr.liftN 1 0 A)) :
    HasType env U Γ (probe A a) (probeTy A) := by
  have hX : HasType env U Γ (.pi A falsum) (.sort (.imax u (.imax (.succ .zero) .zero))) :=
    HasType.pi hA (falsum_ty _)
  have hx : HasType env U (LocalDecl.mk (.pi A falsum) .none :: Γ) (.bvar 0)
      (.pi (Expr.liftN 1 0 A) falsum) := HasType.bvar rfl
  have hb : HasType env U (LocalDecl.mk (.pi A falsum) .none :: Γ) (.app (.bvar 0) (Expr.liftN 1 0 a))
      falsum := HasType.app hx ha
  exact HasType.lam hX hb

theorem probe_ty (hc : Env.Closed env) {Γ : Ctx} {A a : Expr} {u : Level}
    (hA : HasType env U Γ A (.sort u)) (ha : HasType env U Γ a A) :
    HasType env U Γ (probe A a) (probeTy A) :=
  probe_ty' hA (HasType.weaken1 hc _ ha)

/-- The identity on `A`. -/
def idOn (A : Expr) : Expr := .lam A (.bvar 0)

/-- Applied to the identity (which does not have the probe's domain type),
the probe computes `a`, by two untyped beta steps. -/
theorem probe_eval {Γ : Ctx} (A a : Expr) : IsDefEq env U Γ (.app (probe A a) (idOn A)) a := by
  have c1 : Expr.instN (idOn A) 0 (Expr.liftN 1 0 a) = a := by
    have h := Expr.instN_lift_cancel (idOn A) 0 a 0 0 (Nat.le_refl 0) (Nat.le_refl 0)
    rw [pj_liftN_zero] at h
    exact h
  have q1 : Expr.inst (.app (.bvar 0) (Expr.liftN 1 0 a)) (idOn A) = .app (idOn A) a := by
    show Expr.app (Expr.liftN 0 0 (idOn A)) (Expr.instN (idOn A) 0 (Expr.liftN 1 0 a)) = _
    rw [c1, pj_liftN_zero]
  have e1 : IsDefEq env U Γ (.app (probe A a) (idOn A))
      (Expr.inst (.app (.bvar 0) (Expr.liftN 1 0 a)) (idOn A)) := IsDefEq.beta
  rw [q1] at e1
  have q2 : Expr.inst (.bvar 0) a = a := by
    show Expr.liftN 0 0 a = a
    exact pj_liftN_zero a 0
  have e2 : IsDefEq env U Γ (.app (idOn A) a) (Expr.inst (.bvar 0) a) := IsDefEq.beta
  rw [q2] at e2
  exact IsDefEq.trans e1 e2

/-! ## The collapse -/

/-- Any two terms of a common type are definitionally equal, given their
typings lifted over one binder. -/
theorem IsDefEq.collapse' {Γ : Ctx} {A a b : Expr} {u : Level} (hA : HasType env U Γ A (.sort u))
    (ha : HasType env U (LocalDecl.mk (.pi A falsum) .none :: Γ) (Expr.liftN 1 0 a) (Expr.liftN 1 0 A))
    (hb : HasType env U (LocalDecl.mk (.pi A falsum) .none :: Γ) (Expr.liftN 1 0 b) (Expr.liftN 1 0 A)) :
    IsDefEq env U Γ a b := by
  have e1 : IsDefEq env U Γ (probe A a) (probe A b) :=
    IsDefEq.proofIrrel (probeTy_prop hA) (probe_ty' hA ha) (probe_ty' hA hb)
  have e2 : IsDefEq env U Γ (.app (probe A a) (idOn A)) (.app (probe A b) (idOn A)) :=
    IsDefEq.app e1 (IsDefEq.refl _)
  exact IsDefEq.trans (IsDefEq.symm (probe_eval A a)) (IsDefEq.trans e2 (probe_eval A b))

/-- In a closed environment (every replayed environment is,
`Replays.closed_nil`), any two terms of a common type are definitionally
equal. -/
theorem IsDefEq.collapse (hc : Env.Closed env) {Γ : Ctx} {A a b : Expr} {u : Level}
    (hA : HasType env U Γ A (.sort u)) (ha : HasType env U Γ a A) (hb : HasType env U Γ b A) :
    IsDefEq env U Γ a b :=
  IsDefEq.collapse' hA (HasType.weaken1 hc _ ha) (HasType.weaken1 hc _ hb)

theorem Replays.collapse {ds : List Decl} (hr : Replays .nil ds env) {Γ : Ctx} {A a b : Expr} {u : Level}
    (hA : HasType env U Γ A (.sort u)) (ha : HasType env U Γ a A) (hb : HasType env U Γ b A) :
    IsDefEq env U Γ a b :=
  IsDefEq.collapse (Replays.closed_nil hr) hA ha hb

/-- `Prop ≡ Prop → Prop`, in every environment and context: both have
type `Type`. -/
theorem sort_eq_pi (Γ : Ctx) : IsDefEq env U Γ (.sort .zero) (.pi (.sort .zero) (.sort .zero)) := by
  have hb : ∀ (Δ : Ctx), HasType env U Δ (.pi (.sort .zero) (.sort .zero)) (.sort (.succ .zero)) :=
    fun Δ => HasType.conv (HasType.pi (HasType.sort rfl) (HasType.sort rfl)) (IsDefEq.sort (fun _ => rfl))
  exact IsDefEq.collapse' (A := .sort (.succ .zero)) (HasType.sort rfl) (HasType.sort rfl) (hb _)

/-- Injectivity of the full judgment is false, in every environment:
`sort ≢ pi` fails in the empty context. -/
theorem not_injWF : ¬ InjWF env U :=
  fun h => h.sortPi .nil CtxWF.nil .zero (.sort .zero) (.sort .zero) (sort_eq_pi .nil)

/-- `∀ p : Prop, p → p ≡ ∀ p : Prop, p`. -/
theorem verum_eq_falsum (Γ : Ctx) : IsDefEq env U Γ verum falsum :=
  IsDefEq.collapse' (A := .sort .zero) (HasType.sort rfl) (verum_prop _) (falsum_prop _)

/-- `fun p h => h` proves `∀ p : Prop, p`, in every environment and
context. -/
theorem falsum_proof (Γ : Ctx) : HasType env U Γ idProof falsum :=
  HasType.conv (idProof_ty Γ) (verum_eq_falsum Γ)

/-- Every proposition has a proof. -/
theorem every_prop {Γ : Ctx} {P : Expr} (hP : HasType env U Γ P (.sort .zero)) :
    HasType env U Γ (.app idProof P) P := by
  have h := HasType.app (falsum_proof Γ) hP
  have q : Expr.inst (.bvar 0) P = P := by
    show Expr.liftN 0 0 P = P
    exact pj_liftN_zero P 0
  rw [q] at h
  exact h

end

/-- Replay accepts `theorem c : ∀ p : Prop, p := fun p h => h` from the
empty environment. -/
theorem falsum_replays (c : Nat) :
    Replays .nil [Decl.thm c 0 falsum idProof] [(c, ConstInfo.mk 0 falsum (.some idProof) .thm)] :=
  Replays.cons (DeclOK.thm rfl (falsum_prop .nil) (falsum_proof .nil)) Replays.nil

end Selfcheck
