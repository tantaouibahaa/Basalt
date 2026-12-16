/-!
# Subject reduction for delta

A definition or theorem unfolds to its value with the universe parameters
instantiated (`IsDefEq.delta`). Replay checks the value against the
constant's type in the empty context (`DeclOK.defn`, `DeclOK.thm`), and
only those two declarations add values (`Env.OrthoInv.value`), so in a
replayed environment every value has its constant's type
(`Env.ValsTyped`, `Replays.valsTyped`). Universe instantiation and
weakening into the context then give subject reduction
(`HasType.delta_sr`), in every context, well-formed or not.

The one hypothesis is the one of universe instantiation, `ProjInstOK`
(`Substitution.lean`): the `proj` rule's check that a projected field is
a proposition when its structure is one is not stable under instantiating
universe parameters (README, "Metatheory").
-/

import Selfcheck.Ortho

namespace Selfcheck

/-- Every value has its constant's type, in the empty context. -/
def Env.ValsTyped (env : Env) : Prop :=
  ∀ (c : Nat) (ci : ConstInfo) (v : Expr), Env.find env c = .some ci → ci.value = .some v →
    HasType env ci.lparams .nil v ci.type

theorem Env.ValsTyped.nil : Env.ValsTyped .nil := fun _ _ _ h => by cases h

theorem Env.ValsTyped.pushAll {env : Env} {ps : List (Prod Nat ConstInfo)} (hV : Env.ValsTyped env)
    (hx : Env.Extends env (BlockD.pushAll env ps))
    (hps : ∀ (j : Nat) (p : Prod Nat ConstInfo) (v : Expr), List.get? ps j = .some p → p.2.value = .some v →
      HasType env p.2.lparams .nil v p.2.type) :
    Env.ValsTyped (BlockD.pushAll env ps) := by
  intro c ci v h hv
  cases find_pushAll_inv ps env h with
  | inl h1 => obtain ⟨j, hj⟩ := h1; exact HasType.extend hx (hps j _ v hj hv)
  | inr h2 => exact HasType.extend hx (hV c ci v h2 hv)

theorem noValues_single {env : Env} {c : Nat} {ci : ConstInfo} (h : ci.value = .none) :
    ∀ (j : Nat) (p : Prod Nat ConstInfo) (v : Expr), List.get? (.cons (c, ci) .nil) j = .some p →
      p.2.value = .some v → HasType env p.2.lparams .nil v p.2.type := by
  intro j p v hj hv
  cases j with
  | zero => cases hj; rw [h] at hv; cases hv
  | succ j => cases hj

theorem typedValue_single {env : Env} {c U : Nat} {T v0 : Expr} {k : ConstKind} (h : HasType env U .nil v0 T) :
    ∀ (j : Nat) (p : Prod Nat ConstInfo) (v : Expr), List.get? (.cons (c, ConstInfo.mk U T (.some v0) k) .nil) j = .some p →
      p.2.value = .some v → HasType env p.2.lparams .nil v p.2.type := by
  intro j p v hj hv
  cases j with
  | zero => cases hj; cases hv; exact h
  | succ j => cases hj

/-- Each declaration replay accepts keeps values typed. -/
theorem DeclOK.valsTyped {env env' : Env} {d : Decl} (h : DeclOK env d env') (hV : Env.ValsTyped env) :
    Env.ValsTyped env' := by
  have hx := DeclOK.extends h
  cases h with
  | ax _ _ => exact Env.ValsTyped.pushAll hV hx (noValues_single rfl)
  | defn _ _ hv => exact Env.ValsTyped.pushAll hV hx (typedValue_single hv)
  | thm _ _ hv => exact Env.ValsTyped.pushAll hV hx (typedValue_single hv)
  | opq _ _ _ => exact Env.ValsTyped.pushAll hV hx (noValues_single rfl)
  | ind _ =>
    exact Env.ValsTyped.pushAll hV hx (fun j p v hj hv => by rw [(blockConsts_entry hj).1] at hv; cases hv)
  | nindMutual _ _ _ =>
    exact Env.ValsTyped.pushAll hV hx (fun j p v hj hv => by rw [(blockConsts_entry hj).1] at hv; cases hv)
  | nind _ =>
    apply Env.ValsTyped.pushAll hV hx
    intro j p v hj hv
    obtain ⟨i0, p0, hp0, _, e0⟩ := restoreConsts_get _ _ _ j p hj
    have hv' : p0.2.value = .some v := by rw [e0] at hv; exact hv
    rw [(blockConsts_entry hp0).1] at hv'
    cases hv'
  | quot _ =>
    exact Env.ValsTyped.pushAll hV hx (fun j p v hj hv => by rw [(quotConsts_entry j p hj).1] at hv; cases hv)

theorem Replays.valsTyped {env env' : Env} {ds : List Decl} (h : Replays env ds env') (hV : Env.ValsTyped env) :
    Env.ValsTyped env' := by
  induction h with
  | nil => exact hV
  | cons hd _ ih => exact ih (DeclOK.valsTyped hd hV)

theorem Replays.valsTyped_nil {env' : Env} {ds : List Decl} (h : Replays .nil ds env') : Env.ValsTyped env' :=
  Replays.valsTyped h Env.ValsTyped.nil

/-- A closed derivation holds in every context. -/
theorem HasType.weaken_nil {env : Env} {U : Nat} (hc : Env.Closed env) {e T : Expr} (hT : Expr.closedN 0 T = true)
    (h : HasType env U .nil e T) (Γ : Ctx) : HasType env U Γ e T := by
  have h' := HasType.weaken_insert (Δ := .nil) (Γ := .nil) hc Γ h
  rw [Expr.liftN_closed _ e 0 0 (HasType.closed0 h) (Nat.le_refl _),
    Expr.liftN_closed _ T 0 0 hT (Nat.le_refl _), List.append_nil] at h'
  exact h'

/-- Subject reduction for delta, given the hypothesis of universe
instantiation for the constant's parameters. -/
theorem HasType.delta_sr {env : Env} {U : Nat} (hc : Env.Closed env) (hV : Env.ValsTyped env) {Γ : Ctx}
    {c : Nat} {ls : List Level} {ci : ConstInfo} {v T : Expr} (hf : Env.find env c = .some ci)
    (hv : ci.value = .some v) (hP : ProjInstOK env ci.lparams U ls) (h : HasType env U Γ (.const c ls) T) :
    HasType env U Γ (Expr.instL ls v) T := by
  obtain ⟨ci', hf', _, hwf, hd⟩ := HasType.inv_const h
  rw [hf] at hf'
  cases hf'
  have h1 := HasType.instL hwf hP (hV c ci v hf hv)
  have hT : Expr.closedN 0 (Expr.instL ls ci.type) = true := by
    rw [Expr.closedN_instL]
    exact (hc c ci hf).type
  exact HasType.conv (HasType.weaken_nil hc hT h1 Γ) hd

/-- Subject reduction for delta in an environment replayed from the empty one. -/
theorem HasType.delta_sr_replay {env : Env} {ds : List Decl} (hr : Replays .nil ds env) {U : Nat} {Γ : Ctx}
    {c : Nat} {ls : List Level} {ci : ConstInfo} {v T : Expr} (hf : Env.find env c = .some ci)
    (hv : ci.value = .some v) (hP : ProjInstOK env ci.lparams U ls) (h : HasType env U Γ (.const c ls) T) :
    HasType env U Γ (Expr.instL ls v) T :=
  HasType.delta_sr (Replays.closed_nil hr) (Replays.valsTyped_nil hr) hf hv hP h

/-! ## Injectivity of inert application spines

What constructor inversion needs on the side of conversion: an inductive
type or a constructor applied to arguments is convertible to another such
application only if the heads are the same, the levels are equivalent and
the arguments are pointwise convertible. For the convertibility of
parallel reduction, and so for `DefEqU`, this follows from Church–Rosser,
since an inert head stays the head of every reduct (`PRed.spine`). -/

/-- Pointwise convertibility. -/
inductive PConvs (env : Env) (L : LCtx) : List Expr → List Expr → Prop where
  | nil : PConvs env L .nil .nil
  | cons {a b : Expr} {as bs : List Expr} : PConv env L a b → PConvs env L as bs → PConvs env L (a :: as) (b :: bs)

section
variable {env : Env}

theorem PConvs.refl {L : LCtx} : (as : List Expr) → PConvs env L as as := by
  intro as
  induction as with
  | nil => exact PConvs.nil
  | cons a as ih => exact PConvs.cons (PConv.refl L a) ih

theorem PConvs.symm {L : LCtx} {as bs : List Expr} (h : PConvs env L as bs) : PConvs env L bs as := by
  induction h with
  | nil => exact PConvs.nil
  | cons h _ ih => exact PConvs.cons (PConv.symm h) ih

theorem PConvs.trans {L : LCtx} {as bs cs : List Expr} (h1 : PConvs env L as bs) : PConvs env L bs cs →
    PConvs env L as cs := by
  induction h1 generalizing cs with
  | nil => intro h; exact h
  | cons h _ ih =>
    intro h2
    cases h2 with
    | cons h' hs => exact PConvs.cons (PConv.trans h h') (ih hs)

theorem PConvs.of_preds {L : LCtx} {as bs : List Expr} (h : PReds env L as bs) : PConvs env L as bs := by
  induction h with
  | nil => exact PConvs.nil
  | cons h _ ih => exact PConvs.cons (PConv.red h) ih

theorem PConvs.length {L : LCtx} {as bs : List Expr} (h : PConvs env L as bs) : List.length as = List.length bs := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem PConvs.get {L : LCtx} {as bs : List Expr} (h : PConvs env L as bs) :
    ∀ (i : Nat) (a b : Expr), List.get? as i = .some a → List.get? bs i = .some b → PConv env L a b := by
  induction h with
  | nil => intro i a b h; cases h
  | cons h _ ih =>
    intro i a b ha hb
    cases i with
    | zero => cases ha; cases hb; exact h
    | succ i => exact ih i a b ha hb

/-- Reducing an inert spine leaves an inert spine with the same head. -/
theorem PRedStar.spine_inv {L : LCtx} {c : Nat} (hi : Inert env c) {ls : List Level} {args : List Expr} {X : Expr}
    (h : PRedStar env L (Expr.apps (.const c ls) args) X) :
    ∃ (ls' : List Level) (args' : List Expr), X = Expr.apps (.const c ls') args' ∧ Level.Equivs ls ls' ∧
      PConvs env L args args' := by
  induction h with
  | refl => exact ⟨ls, args, rfl, Level.equivs_refl ls, PConvs.refl args⟩
  | tail _ h ih =>
    obtain ⟨ls0, args0, e, hl, hc⟩ := ih
    rw [e] at h
    obtain ⟨ls1, args1, e1, hl1, hp⟩ := PRed.spine _ c ls0 args0 _ rfl (hi.spine _) h
    exact ⟨ls1, args1, e1, Level.equivs_trans hl hl1, PConvs.trans hc (PConvs.of_preds hp)⟩

/-- Injectivity of inert spines (inductive types, constructors) for the
convertibility of parallel reduction. -/
theorem PConv.spine_inj (hc : Env.Closed env) (ho : Env.Ortho env) {L : LCtx} {c c' : Nat}
    (hi : Inert env c) (hi' : Inert env c') {ls ls' : List Level} {xs ys : List Expr}
    (h : PConv env L (Expr.apps (.const c ls) xs) (Expr.apps (.const c' ls') ys)) :
    c = c' ∧ Level.Equivs ls ls' ∧ PConvs env L xs ys := by
  obtain ⟨d, h1, h2⟩ := PConv.church_rosser hc ho h
  obtain ⟨l1, a1, e1, hl1, hc1⟩ := PRedStar.spine_inv hi h1
  obtain ⟨l2, a2, e2, hl2, hc2⟩ := PRedStar.spine_inv hi' h2
  rw [e1] at e2
  obtain ⟨ec, el, ea⟩ := apps_const_inj e2
  rw [← el] at hl2
  rw [← ea] at hc2
  exact ⟨ec, Level.equivs_trans hl1 (Level.equivs_symm hl2), PConvs.trans hc1 (PConvs.symm hc2)⟩

/-- Injectivity of inert spines for untyped definitional equality: an
inductive type or constructor applied to arguments is `DefEqU` to another
such application only with the same head, equivalent levels and pointwise
`DefEqU` arguments. -/
theorem DefEqU.spine_inj (hc : Env.Closed env) (ho : Env.Ortho env) {L : LCtx} {c c' : Nat}
    (hi : Inert env c) (hi' : Inert env c') {ls ls' : List Level} {xs ys : List Expr}
    (h : DefEqU env L (Expr.apps (.const c ls) xs) (Expr.apps (.const c' ls') ys)) :
    c = c' ∧ Level.Equivs ls ls' ∧ List.length xs = List.length ys ∧
      ∀ (i : Nat) (x y : Expr), List.get? xs i = .some x → List.get? ys i = .some y → DefEqU env L x y := by
  obtain ⟨e, hl, hs⟩ := PConv.spine_inj hc ho hi hi' (DefEqU.pconv h)
  exact ⟨e, hl, hs.length, fun i x y hx hy => PConv.defEqU ho (hs.get i x y hx hy)⟩

end

/-! ## Unconditional consequences in replayed environments -/

theorem Replays.church_rosser {env : Env} {ds : List Decl} (hr : Replays .nil ds env) {L : LCtx} {a b : Expr}
    (h : PConv env L a b) : ∃ (d : Expr), PRedStar env L a d ∧ PRedStar env L b d :=
  PConv.church_rosser (Replays.closed_nil hr) (Replays.ortho_nil hr) h

theorem Replays.defEqU_pi_inj {env : Env} {ds : List Decl} (hr : Replays .nil ds env) {L : LCtx}
    {A B A' B' : Expr} (h : DefEqU env L (.pi A B) (.pi A' B')) :
    DefEqU env L A A' ∧ DefEqU env (.cons .none L) B B' :=
  DefEqU.pi_inj (Replays.closed_nil hr) (Replays.ortho_nil hr) h

theorem Replays.defEqU_sort_inj {env : Env} {ds : List Decl} (hr : Replays .nil ds env) {L : LCtx}
    {l l' : Level} (h : DefEqU env L (.sort l) (.sort l')) : Level.Equiv l l' :=
  DefEqU.sort_inj (Replays.closed_nil hr) (Replays.ortho_nil hr) h

/-- In a replayed environment, every inductive type and constructor is an
inert head (`Env.OrthoInv.inert`), so spine injectivity applies to them. -/
theorem Replays.inert {env : Env} {ds : List Decl} (hr : Replays .nil ds env) {c : Nat} {ci : ConstInfo}
    (hf : Env.find env c = .some ci) (hk : ConstKind.inert ci.kind = true) : Inert env c :=
  (Replays.orthoInv hr Env.OrthoInv.nil).inert hf hk

end Selfcheck
