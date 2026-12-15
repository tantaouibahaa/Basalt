/-!
# Injectivity: what confluence gives, and where it stops

`DefEqU` is the untyped fragment of `IsDefEq`: every rule of `IsDefEq`
except `eta`, `proofIrrel` and `structEta`, with the typing premises of
`iota` and `projIota` dropped, plus `let` congruence (which `IsDefEq`
derives for well-typed `let`s by substitution). It reads only the
`let` values of the context, so it is stated over `LCtx`; `lctx Γ` is
the `LCtx` of a typing context.

* `DefEqU` is exactly the convertibility of parallel reduction:
  `DefEqU.pconv` and `PConv.defEqU`. So, by Church–Rosser, it is
  Π-injective, sort-injective (up to level equivalence) and separates
  sorts from Π-types: `DefEqU.pi_inj`, `DefEqU.sort_inj`,
  `DefEqU.sort_ne_pi`, in the form `PiInj` asks for.
* `IsDefEq` itself is not covered: `proofIrrel`, `eta` and `structEta`
  are not reduction rules. And `PiInj` as stated (for *every* context)
  fails together with sort injectivity: in the ill-formed context
  `x : Prop := Prop`, `Prop → x` and `Type → x` are both proofs of the
  proposition `x` (their sorts `imax 1 0` and `imax 2 0` are `0`, and
  `Prop ≡ x` by zeta-delta), so proof irrelevance equates them, and
  `PiInj` then equates `Prop` and `Type`: `piInj_sortInj_false`.
  Typing does not require well-formed contexts, so Π-injectivity can only
  hold for well-formed ones (`CtxWF`, `PiInjWF`), which is all subject
  reduction needs (`HasType.beta_sr_wf`).
-/

import Selfcheck.Confluence

namespace Selfcheck

/-- The `let` values of a typing context. -/
def lctx (Γ : Ctx) : LCtx := List.map LocalDecl.val Γ

theorem get?_lctx : (Γ : Ctx) → (i : Nat) → (d : LocalDecl) → List.get? Γ i = .some d →
    List.get? (lctx Γ) i = .some d.val := by
  intro Γ
  induction Γ with
  | nil => intro i d h; cases h
  | cons d0 Γ ih =>
    intro i d h
    cases i with
    | zero => cases h; rfl
    | succ i => exact ih i d h

/-- The untyped fragment of `IsDefEq`, with `let` congruence. -/
inductive DefEqU (env : Env) : LCtx → Expr → Expr → Prop where
  | refl {L : LCtx} (e : Expr) : DefEqU env L e e
  | symm {L : LCtx} {a b : Expr} : DefEqU env L a b → DefEqU env L b a
  | trans {L : LCtx} {a b c : Expr} : DefEqU env L a b → DefEqU env L b c → DefEqU env L a c
  | sort {L : LCtx} {l l' : Level} : Level.Equiv l l' → DefEqU env L (.sort l) (.sort l')
  | const {L : LCtx} {c : Nat} {ls ls' : List Level} : Level.Equivs ls ls' → DefEqU env L (.const c ls) (.const c ls')
  | app {L : LCtx} {f g a b : Expr} : DefEqU env L f g → DefEqU env L a b → DefEqU env L (.app f a) (.app g b)
  | lam {L : LCtx} {A A' b b' : Expr} :
      DefEqU env L A A' → DefEqU env (.cons .none L) b b' → DefEqU env L (.lam A b) (.lam A' b')
  | pi {L : LCtx} {A A' b b' : Expr} :
      DefEqU env L A A' → DefEqU env (.cons .none L) b b' → DefEqU env L (.pi A b) (.pi A' b')
  | letE {L : LCtx} {T T' v v' b b' : Expr} :
      DefEqU env L T T' → DefEqU env L v v' → DefEqU env (.cons .none L) b b' →
      DefEqU env L (.letE T v b) (.letE T' v' b')
  | beta {L : LCtx} {A b a : Expr} : DefEqU env L (.app (.lam A b) a) (Expr.inst b a)
  | zeta {L : LCtx} {T v b : Expr} : DefEqU env L (.letE T v b) (Expr.inst b v)
  | zetaDelta {L : LCtx} {i : Nat} {v : Expr} :
      List.get? L i = .some (.some v) → DefEqU env L (.bvar i) (Expr.liftN (i + 1) 0 v)
  | delta {L : LCtx} {c : Nat} {ls : List Level} {ci : ConstInfo} {v : Expr} :
      Env.find env c = .some ci → ci.value = .some v → List.length ls = ci.lparams →
      DefEqU env L (.const c ls) (Expr.instL ls v)
  | proj {L : LCtx} {s i : Nat} {e e' : Expr} : DefEqU env L e e' → DefEqU env L (.proj s i e) (.proj s i e')
  | iota {L : LCtx} {c k : Nat} {ls ls' : List Level} {ci : ConstInfo} {ri : RecInfo} {rule : RecRule}
      {args cargs : List Expr} :
      Env.find env c = .some ci → ci.kind = .recursor ri → List.length ls = ci.lparams →
      List.length args = ri.nparams + ri.nmotives + ri.nminors + ri.nindices →
      findRule ri.rules k = .some rule → List.length cargs = rule.nparams + rule.nfields →
      DefEqU env L (.app (Expr.apps (.const c ls) args) (Expr.apps (.const k ls') cargs))
        (Expr.apps (Expr.instL ls rule.rhs) (iotaArgs ri rule.nparams args cargs))
  | projIota {L : LCtx} {S i c np nf : Nat} {ls : List Level} {args : List Expr} {a : Expr} :
      Env.ctorOf env c = .some (S, (np, nf)) → List.length args = np + nf →
      List.get? args (np + i) = .some a → DefEqU env L (.proj S i (Expr.apps (.const c ls) args)) a
  | litZero {L : LCtx} : natStd env = true → DefEqU env L (.lit 0) (.const WK.natZero .nil)
  | litSucc {L : LCtx} {n : Nat} :
      natStd env = true → DefEqU env L (.lit (n + 1)) (.app (.const WK.natSucc .nil) (.lit n))
  | strLit {L : LCtx} {s : List Nat} : DefEqU env L (.str s) (strExpand s)
  | quotLift {L : LCtx} {ls ls' : List Level} {α r β f h α' r' a : Expr} :
      quotOn env = true →
      DefEqU env L (.app (Expr.apps (.const WK.quotLift ls) [α, r, β, f, h])
        (Expr.apps (.const WK.quotMk ls') [α', r', a])) (.app f a)
  | quotInd {L : LCtx} {ls ls' : List Level} {α r β h α' r' a : Expr} :
      quotOn env = true →
      DefEqU env L (.app (Expr.apps (.const WK.quotInd ls) [α, r, β, h])
        (Expr.apps (.const WK.quotMk ls') [α', r', a])) (.app h a)

section
variable {env : Env}

theorem PConv.map {L L' : LCtx} (f : Expr → Expr) (hf : ∀ (a b : Expr), PRed env L a b → PRed env L' (f a) (f b))
    {a b : Expr} (h : PConv env L a b) : PConv env L' (f a) (f b) := by
  induction h with
  | red h => exact PConv.red (hf _ _ h)
  | symm _ ih => exact PConv.symm ih
  | trans _ _ ih1 ih2 => exact PConv.trans ih1 ih2

theorem PConv.refl (L : LCtx) (a : Expr) : PConv env L a a := PConv.red (PRed.refl a L)

/-- Untyped definitional equality is convertibility of parallel reduction. -/
theorem DefEqU.pconv {L : LCtx} {a b : Expr} (h : DefEqU env L a b) : PConv env L a b := by
  induction h with
  | refl e => exact PConv.refl _ e
  | symm _ ih => exact PConv.symm ih
  | trans _ _ ih1 ih2 => exact PConv.trans ih1 ih2
  | sort h => exact PConv.red (PRed.sort h)
  | const h => exact PConv.red (PRed.const h)
  | app _ _ ih1 ih2 =>
    rename_i L f g a b _ _
    exact PConv.trans (PConv.map (fun x => Expr.app x a) (fun _ _ h => PRed.app h (PRed.refl a L)) ih1)
      (PConv.map (fun x => Expr.app g x) (fun _ _ h => PRed.app (PRed.refl g L) h) ih2)
  | lam _ _ ih1 ih2 =>
    rename_i L A A' b b' _ _
    exact PConv.trans (PConv.map (fun x => Expr.lam x b) (fun _ _ h => PRed.lam h (PRed.refl b _)) ih1)
      (PConv.map (fun x => Expr.lam A' x) (fun _ _ h => PRed.lam (PRed.refl A' L) h) ih2)
  | pi _ _ ih1 ih2 =>
    rename_i L A A' b b' _ _
    exact PConv.trans (PConv.map (fun x => Expr.pi x b) (fun _ _ h => PRed.pi h (PRed.refl b _)) ih1)
      (PConv.map (fun x => Expr.pi A' x) (fun _ _ h => PRed.pi (PRed.refl A' L) h) ih2)
  | letE _ _ _ ih1 ih2 ih3 =>
    rename_i L T T' v v' b b' _ _ _
    exact PConv.trans (PConv.map (fun x => Expr.letE x v b) (fun _ _ h => PRed.letE h (PRed.refl v L) (PRed.refl b _)) ih1)
      (PConv.trans (PConv.map (fun x => Expr.letE T' x b) (fun _ _ h => PRed.letE (PRed.refl T' L) h (PRed.refl b _)) ih2)
        (PConv.map (fun x => Expr.letE T' v' x) (fun _ _ h => PRed.letE (PRed.refl T' L) (PRed.refl v' L) h) ih3))
  | beta => exact PConv.red (PRed.beta (PRed.refl _ _) (PRed.refl _ _))
  | zeta => exact PConv.red (PRed.zeta (PRed.refl _ _) (PRed.refl _ _))
  | zetaDelta h => exact PConv.red (PRed.zetaDelta h)
  | delta h1 h2 h3 => exact PConv.red (PRed.delta h1 h2 h3 (Level.equivs_refl _))
  | proj _ ih =>
    rename_i L s i e e' _
    exact PConv.map (fun x => Expr.proj s i x) (fun _ _ h => PRed.proj h) ih
  | iota h1 h2 h3 h4 h5 h6 => exact PConv.red (PRed.iota h1 h2 h3 h4 h5 h6 (PRed.refl _ _) rfl (PRed.refl _ _) rfl)
  | projIota h1 h2 h3 => exact PConv.red (PRed.projIota h1 h2 (PRed.refl _ _) rfl h3)
  | litZero h => exact PConv.red (PRed.litZero h)
  | litSucc h => exact PConv.red (PRed.litSucc h)
  | strLit => exact PConv.red PRed.strLit
  | quotLift hq => exact PConv.red (PRed.quotLift hq (PRed.refl _ _) (PRed.refl _ _))
  | quotInd hq => exact PConv.red (PRed.quotInd hq (PRed.refl _ _) (PRed.refl _ _))

/-- Parallel reduction is untyped definitional equality. -/
theorem PRed.defEqU (ho : Env.Ortho env) {L : LCtx} {a b : Expr} (h : PRed env L a b) : DefEqU env L a b := by
  induction h with
  | bvar => exact DefEqU.refl _
  | zetaDelta h => exact DefEqU.zetaDelta h
  | sort h => exact DefEqU.sort h
  | const h => exact DefEqU.const h
  | app _ _ ih1 ih2 => exact DefEqU.app ih1 ih2
  | lam _ _ ih1 ih2 => exact DefEqU.lam ih1 ih2
  | pi _ _ ih1 ih2 => exact DefEqU.pi ih1 ih2
  | letE _ _ _ ih1 ih2 ih3 => exact DefEqU.letE ih1 ih2 ih3
  | lit => exact DefEqU.refl _
  | str => exact DefEqU.refl _
  | proj _ ih => exact DefEqU.proj ih
  | beta _ _ ih1 ih2 => exact DefEqU.trans (DefEqU.app (DefEqU.lam (DefEqU.refl _) ih1) ih2) DefEqU.beta
  | zeta _ _ ih1 ih2 => exact DefEqU.trans (DefEqU.letE (DefEqU.refl _) ih1 ih2) DefEqU.zeta
  | delta h1 h2 h3 h4 =>
    exact DefEqU.trans (DefEqU.const h4) (DefEqU.delta h1 h2 (by rw [← Level.equivs_length h4]; exact h3))
  | iota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih1 ih2 =>
    obtain ⟨_, q, _⟩ := PRed.spine_eq h4 (Env.Ortho.spine_rec ho h1 h2) h7
    exact DefEqU.trans (DefEqU.app ih1 ih2)
      (DefEqU.iota h1 h2 (by rw [← Level.equivs_length q]; exact h3) (by rw [h8]; exact h4) h5 (by rw [h10]; exact h6))
  | projIota h1 h2 h3 h4 h5 ih =>
    exact DefEqU.trans (DefEqU.proj ih) (DefEqU.projIota h1 (by rw [h4]; exact h2) h5)
  | litZero h => exact DefEqU.litZero h
  | litSucc h => exact DefEqU.litSucc h
  | strLit => exact DefEqU.strLit
  | quotLift hq _ _ ih1 ih2 => exact DefEqU.trans (DefEqU.app ih1 ih2) (DefEqU.quotLift hq)
  | quotInd hq _ _ ih1 ih2 => exact DefEqU.trans (DefEqU.app ih1 ih2) (DefEqU.quotInd hq)

theorem PConv.defEqU (ho : Env.Ortho env) {L : LCtx} {a b : Expr} (h : PConv env L a b) : DefEqU env L a b := by
  induction h with
  | red h => exact PRed.defEqU ho h
  | symm _ ih => exact DefEqU.symm ih
  | trans _ _ ih1 ih2 => exact DefEqU.trans ih1 ih2

/-- Π-injectivity of untyped definitional equality, in the form `PiInj`
asks for. -/
theorem DefEqU.pi_inj (hc : Env.Closed env) (ho : Env.Ortho env) {L : LCtx} {A B A' B' : Expr}
    (h : DefEqU env L (.pi A B) (.pi A' B')) : DefEqU env L A A' ∧ DefEqU env (.cons .none L) B B' := by
  obtain ⟨h1, h2⟩ := PConv.pi_inj hc ho (DefEqU.pconv h)
  exact ⟨PConv.defEqU ho h1, PConv.defEqU ho h2⟩

/-- Sort injectivity of untyped definitional equality. -/
theorem DefEqU.sort_inj (hc : Env.Closed env) (ho : Env.Ortho env) {L : LCtx} {l l' : Level}
    (h : DefEqU env L (.sort l) (.sort l')) : Level.Equiv l l' :=
  PConv.sort_inj hc ho (DefEqU.pconv h)

/-- Untyped definitional equality does not equate a sort with a Π-type. -/
theorem DefEqU.sort_ne_pi (hc : Env.Closed env) (ho : Env.Ortho env) {L : LCtx} {l : Level} {A B : Expr}
    (h : DefEqU env L (.sort l) (.pi A B)) : False :=
  PConv.sort_ne_pi hc ho (DefEqU.pconv h)

/-! ## `PiInj` over all contexts fails with sort injectivity -/

/-- Sort injectivity of `IsDefEq`, in every context. -/
def SortInj (env : Env) (U : Nat) : Prop :=
  ∀ (Γ : Ctx) (l l' : Level), IsDefEq env U Γ (.sort l) (.sort l') → Level.Equiv l l'

/-- In the ill-formed context `x : Prop := Prop`, `Prop → x` and
`Type → x` are proofs of `x`, so proof irrelevance equates them, and
Π-injectivity would equate `Prop` and `Type`. -/
theorem piInj_sortInj_false {U : Nat} (hpi : PiInj env U) (hs : SortInj env U) : False := by
  have hx : HasType env U [LocalDecl.mk (.sort .zero) (.some (.sort .zero))] (.bvar 0) (.sort .zero) :=
    HasType.bvar rfl
  have zd : IsDefEq env U [LocalDecl.mk (.sort .zero) (.some (.sort .zero))] (.bvar 0) (.sort .zero) :=
    IsDefEq.zetaDelta rfl
  have s0 : HasType env U [LocalDecl.mk (.sort .zero) (.some (.sort .zero))] (.sort .zero) (.sort (.succ .zero)) :=
    HasType.sort rfl
  have s1 : HasType env U [LocalDecl.mk (.sort .zero) (.some (.sort .zero))] (.sort (.succ .zero))
      (.sort (.succ (.succ .zero))) := HasType.sort rfl
  have b0 : HasType env U [LocalDecl.mk (.sort .zero) .none, LocalDecl.mk (.sort .zero) (.some (.sort .zero))]
      (.bvar 1) (.sort .zero) := HasType.bvar rfl
  have b1 : HasType env U [LocalDecl.mk (.sort (.succ .zero)) .none, LocalDecl.mk (.sort .zero) (.some (.sort .zero))]
      (.bvar 1) (.sort .zero) := HasType.bvar rfl
  have q0 : IsDefEq env U [LocalDecl.mk (.sort .zero) (.some (.sort .zero))]
      (.sort (.imax (.succ .zero) .zero)) (.sort .zero) := IsDefEq.sort (fun _ => rfl)
  have q1 : IsDefEq env U [LocalDecl.mk (.sort .zero) (.some (.sort .zero))]
      (.sort (.imax (.succ (.succ .zero)) .zero)) (.sort .zero) := IsDefEq.sort (fun _ => rfl)
  have p0 := HasType.conv (HasType.conv (HasType.pi s0 b0) q0) (IsDefEq.symm zd)
  have p1 := HasType.conv (HasType.conv (HasType.pi s1 b1) q1) (IsDefEq.symm zd)
  have e := IsDefEq.proofIrrel hx p0 p1
  obtain ⟨e1, _⟩ := hpi _ _ _ _ _ e
  have := hs _ _ _ e1 (fun _ => 0)
  cases this

/-- Well-formed contexts: every local's type is a type, and every `let`
value has its local's type. -/
inductive CtxWF (env : Env) (U : Nat) : Ctx → Prop where
  | nil : CtxWF env U .nil
  | cons {Γ : Ctx} {A : Expr} {u : Level} {v : Option Expr} :
      CtxWF env U Γ → HasType env U Γ A (.sort u) → (∀ (x : Expr), v = .some x → HasType env U Γ x A) →
      CtxWF env U (LocalDecl.mk A v :: Γ)

/-- Π-injectivity in well-formed contexts. -/
def PiInjWF (env : Env) (U : Nat) : Prop :=
  ∀ (Γ : Ctx), CtxWF env U Γ → ∀ (A B A' B' : Expr), IsDefEq env U Γ (.pi A B) (.pi A' B') →
    IsDefEq env U Γ A A' ∧ IsDefEq env U (LocalDecl.mk A .none :: Γ) B B'

/-- Subject reduction for beta in a well-formed context, given
Π-injectivity in well-formed contexts. -/
theorem HasType.beta_sr_wf {U : Nat} (hc : Env.Closed env) (hpi : PiInjWF env U) {Γ : Ctx} (hΓ : CtxWF env U Γ)
    {A b a T : Expr} (h : HasType env U Γ (.app (.lam A b) a) T) : HasType env U Γ (Expr.inst b a) T := by
  obtain ⟨A', B', hf, ha, hd⟩ := HasType.inv_app h
  obtain ⟨_, B0, _, hb, hd'⟩ := HasType.inv_lam hf
  obtain ⟨hA, hB⟩ := hpi Γ hΓ A B0 A' B' hd'
  have ha' : HasType env U Γ a A := HasType.conv ha (IsDefEq.symm hA)
  exact HasType.conv (HasType.subst1 hc hb ha') (IsDefEq.trans (IsDefEq.subst1 hc hB ha') hd)

end

end Selfcheck
