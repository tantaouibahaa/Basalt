/-!
# Uniqueness of types, given injectivity

The consequences of injectivity of the full judgment, with injectivity as
one hypothesis (`InjWF`: Π-injectivity, sort injectivity, `sort ≢ pi`,
injectivity of inductive-type spines and `spine ≢ pi`, in well-formed
contexts),
so that what stays open is exactly that hypothesis (see
`selfcheck/README.md`, "Injectivity of the full judgment"):

* `HasType.unique`: in a well-formed context, two types of a term are
  definitionally equal. By induction on the first derivation, inverting
  the second (`HasType.gen`). Application needs Π-injectivity and
  substitution (`IsDefEq.subst1`), `pi` sort injectivity, and projection
  injectivity of the structure's spine (its levels and parameters) and
  then that the field type depends on them by congruence: walking the
  constructor's type (`instParams`, `projWalk`) instantiates one fixed
  part of it (`instParams_seq`, `projWalk_seq`, given `Env.StructShape`),
  and instantiating with definitionally equal terms and equivalent
  levels gives definitionally equal results (`IsDefEq.instSeq_congr`).
  Walking with Π-injectivity instead would not do: the field types of a
  proposition may depend on earlier fields whose projections are not
  typed (data fields of a proposition), so substitution does not apply.
* `HasType.beta_sr_inj`: beta subject reduction in well-formed contexts.
-/

import Selfcheck.Walk
import Selfcheck.Congr
import Selfcheck.Obstruction

namespace Selfcheck


theorem Expr.telEnd_telDrop : (n : Nat) → (Z : Expr) → Expr.telEnd (Expr.telDrop n Z) = Expr.telEnd Z := by
  intro n
  induction n with
  | zero => intro Z; rfl
  | succ n ih =>
    intro Z
    cases Z with
    | pi A b => exact ih b
    | bvar _ => rfl
    | sort _ => rfl
    | const _ _ => rfl
    | app _ _ => rfl
    | lam _ _ => rfl
    | letE _ _ _ => rfl
    | lit _ => rfl
    | str _ => rfl
    | proj _ _ _ => rfl

theorem IsDefEqs.refl {env : Env} {U : Nat} {Γ : Ctx} : (as : List Expr) → IsDefEqs env U Γ as as := by
  intro as
  induction as with
  | nil => exact IsDefEqs.nil
  | cons a as ih => exact IsDefEqs.cons (IsDefEq.refl a) ih

theorem IsDefEqs.append {env : Env} {U : Nat} {Γ : Ctx} {as bs : List Expr} (h : IsDefEqs env U Γ as bs)
    (cs : List Expr) : IsDefEqs env U Γ (as ++ cs) (bs ++ cs) := by
  induction h with
  | nil => exact IsDefEqs.refl cs
  | cons h1 _ ih => exact IsDefEqs.cons h1 ih

theorem Level.equiv_imax {u v u' v' : Level} (h1 : Level.Equiv u u') (h2 : Level.Equiv v v') :
    Level.Equiv (.imax u v) (.imax u' v') := by
  intro σ
  show (if Level.eval σ v = 0 then 0 else Nat.max (Level.eval σ u) (Level.eval σ v)) =
    (if Level.eval σ v' = 0 then 0 else Nat.max (Level.eval σ u') (Level.eval σ v'))
  rw [h1 σ, h2 σ]

/-! ## Uniqueness of types -/

section
variable {env : Env} {U : Nat}

/-- What uniqueness says about one derivation. -/
def UqT (env : Env) (U : Nat) (Γ : Ctx) (e T : Expr) : Prop :=
  CtxWF env U Γ → ∀ (T' : Expr), HasType env U Γ e T' → IsDefEq env U Γ T T'

theorem uq_bvar {Γ : Ctx} {i : Nat} {d : LocalDecl} (h : List.get? Γ i = .some d) :
    UqT env U Γ (.bvar i) (Expr.liftN (i + 1) 0 d.type) := by
  intro _ T' h'
  obtain ⟨d', h1, h2⟩ := HasType.inv_bvar h'
  rw [h] at h1
  cases h1
  exact h2

theorem uq_sort {Γ : Ctx} {l : Level} (_ : Level.wf U l = true) : UqT env U Γ (.sort l) (.sort (.succ l)) := by
  intro _ T' h'
  exact (HasType.inv_sort h').2

theorem uq_const {Γ : Ctx} {c : Nat} {ls : List Level} {ci : ConstInfo}
    (h1 : Env.find env c = .some ci) (_ : List.length ls = ci.lparams) (_ : Level.allWf U ls = true) :
    UqT env U Γ (.const c ls) (Expr.instL ls ci.type) := by
  intro _ T' h'
  obtain ⟨ci', g1, _, _, g4⟩ := HasType.inv_const h'
  rw [h1] at g1
  cases g1
  exact g4

theorem uq_app (hc : Env.Closed env) (hI : InjWF env U) {Γ : Ctx} {f a A B : Expr}
    (_ : HasType env U Γ f (.pi A B)) (h2 : HasType env U Γ a A)
    (ih1 : UqT env U Γ f (.pi A B)) (_ : UqT env U Γ a A) : UqT env U Γ (.app f a) (Expr.inst B a) := by
  intro hΓ T' h'
  obtain ⟨A', B', hf, _, hd⟩ := HasType.inv_app h'
  obtain ⟨_, hB⟩ := hI.pi Γ hΓ A B A' B' (ih1 hΓ _ hf)
  exact IsDefEq.trans (IsDefEq.subst1 hc hB h2) hd

theorem uq_lam {Γ : Ctx} {A b B : Expr} {u : Level}
    (h1 : HasType env U Γ A (.sort u)) (_ : HasType env U (LocalDecl.mk A .none :: Γ) b B)
    (_ : UqT env U Γ A (.sort u)) (ih2 : UqT env U (LocalDecl.mk A .none :: Γ) b B) :
    UqT env U Γ (.lam A b) (.pi A B) := by
  intro hΓ T' h'
  obtain ⟨_, B', _, hb, hd⟩ := HasType.inv_lam h'
  have hΓ' : CtxWF env U (LocalDecl.mk A .none :: Γ) := CtxWF.cons hΓ h1 (fun x hx => by cases hx)
  exact IsDefEq.trans (IsDefEq.pi (IsDefEq.refl A) (ih2 hΓ' _ hb)) hd

theorem uq_pi (hI : InjWF env U) {Γ : Ctx} {A B : Expr} {u v : Level}
    (h1 : HasType env U Γ A (.sort u)) (_ : HasType env U (LocalDecl.mk A .none :: Γ) B (.sort v))
    (ih1 : UqT env U Γ A (.sort u)) (ih2 : UqT env U (LocalDecl.mk A .none :: Γ) B (.sort v)) :
    UqT env U Γ (.pi A B) (.sort (.imax u v)) := by
  intro hΓ T' h'
  obtain ⟨u', v', hA, hB, hd⟩ := HasType.inv_pi h'
  have hΓ' : CtxWF env U (LocalDecl.mk A .none :: Γ) := CtxWF.cons hΓ h1 (fun x hx => by cases hx)
  have e1 := hI.sort Γ hΓ u u' (ih1 hΓ _ hA)
  have e2 := hI.sort _ hΓ' v v' (ih2 hΓ' _ hB)
  exact IsDefEq.trans (IsDefEq.sort (Level.equiv_imax e1 e2)) hd

theorem uq_letE (hc : Env.Closed env) {Γ : Ctx} {T v b B : Expr} {u : Level}
    (h1 : HasType env U Γ T (.sort u)) (h2 : HasType env U Γ v T)
    (_ : HasType env U (LocalDecl.mk T (.some v) :: Γ) b B)
    (_ : UqT env U Γ T (.sort u)) (_ : UqT env U Γ v T) (ih3 : UqT env U (LocalDecl.mk T (.some v) :: Γ) b B) :
    UqT env U Γ (.letE T v b) (Expr.inst B v) := by
  intro hΓ T' h'
  obtain ⟨_, B', _, _, hb, hd⟩ := HasType.inv_letE h'
  have hΓ' : CtxWF env U (LocalDecl.mk T (.some v) :: Γ) :=
    CtxWF.cons hΓ h1 (fun x hx => by cases hx; exact h2)
  exact IsDefEq.trans (IsDefEq.subst hc h2 (ih3 hΓ' _ hb) 0 Γ CtxInst.baseLet) hd

theorem uq_lit {Γ : Ctx} {m : Nat} (_ : natStd env = true) : UqT env U Γ (.lit m) (.const WK.nat .nil) := by
  intro _ T' h'
  exact (HasType.inv_lit h').2

theorem uq_proj (hc : Env.Closed env) (hI : InjWF env U) (hsh : Env.StructShape env) {Γ : Ctx} {e : Expr}
    {S i np c : Nat} {r : Bool} {ls : List Level}
    {ps : List Expr} {ci : ConstInfo} {l : Level} {t T : Expr} {needs : List Expr}
    (_ : HasType env U Γ e (Expr.apps (.const S ls) ps))
    (h2 : Env.structInfo env S = .some (np, (c, r))) (h3 : Env.find env c = .some ci)
    (h4 : List.length ps = np)
    (h5 : instParams (Expr.instL ls ci.type) ps = .some t)
    (h6 : projWalk S e 0 i t = .some (T, needs))
    (_ : HasType env U Γ (Expr.apps (.const S ls) ps) (.sort l))
    (_ : Level.alwaysZero l = true → ∀ (k : Nat) (A : Expr), List.get? needs k = .some A →
      HasType env U Γ A (.sort .zero))
    (ih1 : UqT env U Γ e (Expr.apps (.const S ls) ps))
    (_ : UqT env U Γ (Expr.apps (.const S ls) ps) (.sort l))
    (_ : ∀ (_ : Level.alwaysZero l = true) (k : Nat) (A : Expr) (_ : List.get? needs k = .some A),
      UqT env U Γ A (.sort .zero)) :
    UqT env U Γ (.proj S i e) T := by
  intro hΓ T' h'
  obtain ⟨np', c', r', ls', ps', ci', l', t', T'', needs', g1, g2, g3, g4, g5, g6, _, _, g9⟩ :=
    (HasType.gen h' : Gen env U Γ (.proj S i e) T')
  rw [h2] at g2
  cases g2
  rw [h3] at g3
  cases g3
  obtain ⟨hS, hz⟩ := hsh S np c r ci h2 h3
  have hSi := Env.structInfo_indHead h2
  obtain ⟨_, hl, hps⟩ := hI.spine Γ hΓ S S ls ls' ps ps' hS hS hSi hSi (ih1 hΓ _ g1)
  have q1 := instParams_seq (ls := ls) ps .nil ci.type t hz h5
  have q2 := instParams_seq (ls := ls') ps' .nil ci.type t' hz g5
  rw [h4] at q1
  rw [g4] at q2
  have hz' : Expr.isBVar (Expr.telEnd (Expr.telDrop np ci.type)) = false := by
    rw [Expr.telEnd_telDrop]; exact hz
  rw [q1] at h6
  rw [q2] at g6
  obtain ⟨A, B, d1, e1⟩ := projWalk_seq (ls := ls) S e i 0 (.nil ++ ps) (Expr.telDrop np ci.type) T needs hz' h6
  obtain ⟨A', B', d2, e2⟩ := projWalk_seq (ls := ls') S e i 0 (.nil ++ ps') (Expr.telDrop np ci.type) T'' needs' hz' g6
  rw [d1] at d2
  cases d2
  rw [e1, e2] at *
  have hc' := IsDefEq.instSeq_congr (U := U) hc hl (IsDefEqs.append hps (Expr.projs S e 0 i)) A .nil
  exact IsDefEq.trans hc' g9

theorem uq_str {Γ : Ctx} {s : List Nat} {T : Expr} (_ : HasType env U Γ (strExpand s) T)
    (ih : UqT env U Γ (strExpand s) T) : UqT env U Γ (.str s) T := by
  intro hΓ T' h'
  exact ih hΓ T' (HasType.inv_str h')

theorem uq_conv {Γ : Ctx} {e A B : Expr} (_ : HasType env U Γ e A) (h : IsDefEq env U Γ A B)
    (ih : UqT env U Γ e A) (_ : True) : UqT env U Γ e B := by
  intro hΓ T' h'
  exact IsDefEq.trans (IsDefEq.symm h) (ih hΓ T' h')

end

/-- Uniqueness of types up to definitional equality, in a well-formed
context, given the injectivity of the full judgment (`InjWF`). -/
theorem HasType.unique {env : Env} {U : Nat} (hc : Env.Closed env) (hI : InjWF env U) (hsh : Env.StructShape env)
    {Γ : Ctx} {e T T' : Expr} (hΓ : CtxWF env U Γ) (h : HasType env U Γ e T) (h' : HasType env U Γ e T') :
    IsDefEq env U Γ T T' :=
  @HasType.rec env U (fun Γ e T _ => UqT env U Γ e T) (fun _ _ _ _ => True)
    (@uq_bvar env U) (@uq_sort env U) (@uq_const env U) (@uq_app env U hc hI) (@uq_lam env U)
    (@uq_pi env U hI) (@uq_letE env U hc) (@uq_lit env U) (@uq_proj env U hc hI hsh) (@uq_str env U)
    (@uq_conv env U)
    (fun _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ => trivial) (fun _ => trivial)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ => trivial) trivial
    (fun _ => trivial) (fun _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun _ => trivial) (fun _ => trivial) trivial (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) Γ e T h hΓ T' h'

/-- Beta subject reduction in a well-formed context, given `InjWF`. -/
theorem HasType.beta_sr_inj {env : Env} {U : Nat} (hc : Env.Closed env) (hI : InjWF env U) {Γ : Ctx}
    (hΓ : CtxWF env U Γ) {A b a T : Expr} (h : HasType env U Γ (.app (.lam A b) a) T) :
    HasType env U Γ (Expr.inst b a) T :=
  HasType.beta_sr_wf hc (fun Γ hΓ A B A' B' e => hI.pi Γ hΓ A B A' B' e) hΓ h

end Selfcheck
