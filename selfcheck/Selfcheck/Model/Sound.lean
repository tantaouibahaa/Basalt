/-!
# The rules are true in the model, without inductive types

`interp_sound`: if the constants of an environment stand for elements of
their types (`EnvOk`), then a term of type `T` stands for an element of
`T`'s set, and definitionally equal terms stand for the same set.
`no_false`: so no term has type `∀ p : Prop, p`.

This is stage M1 of the model (ROADMAP.md): functions, universes, `let`,
definitions and proof irrelevance. `EnvOk` asks for an environment without
inductive types, `Nat` literals or `Quot`; their rules are vacuous here.
-/

import Selfcheck.Model.Interp

namespace Selfcheck.Model

universe u

/-- The environment has only axioms, definitions, theorems and opaque
constants, and `M` gives each an element of its type and the value of its
definition. -/
structure EnvOk {T : SetTheory.{u}} (M : Consts T) (env : Env) : Prop where
  noNat : natStd env = false
  noQuot : quotOn env = false
  noStruct : ∀ S, Env.structInfo env S = .none
  noRec : ∀ c ci ri, Env.find env c = .some ci → ci.kind = .recursor ri → False
  noCtor : ∀ c, Env.ctorOf env c = .none
  typ : ∀ c ci (ls : List Nat) ρ, Env.find env c = .some ci → List.length ls = ci.lparams →
    T.mem (M.const c ls) (interp M (lv ls) ci.type ρ)
  val : ∀ c ci v (ls : List Nat) ρ, Env.find env c = .some ci → ci.value = .some v → List.length ls = ci.lparams →
    M.const c ls = interp M (lv ls) v ρ
  str : ∀ s σ ρ, M.str s = interp M σ (strExpand s) ρ

/-- The values `ρ` are elements of the types in `Γ`, and those of its
`let`s. -/
def Sat {T : SetTheory.{u}} (M : Consts T) (σ : Nat → Nat) (ρ : Nat → T.V) (Γ : Ctx) : Prop :=
  ∀ i d, List.get? Γ i = .some d → T.mem (ρ i) (interp M σ (Expr.liftN (i + 1) 0 d.type) ρ) ∧
    ∀ v, d.val = .some v → ρ i = interp M σ (Expr.liftN (i + 1) 0 v) ρ

section
variable {T : SetTheory.{u}} {M : Consts T} {env : Env} {U : Nat}

theorem interp_push_lift (σ : Nat → Nat) (e : Expr) (i : Nat) (x : T.V) (ρ : Nat → T.V) :
    interp M σ (Expr.liftN (i + 1) 0 e) (push x ρ) = interp M σ (Expr.liftN i 0 e) ρ := by
  rw [interp_liftN, interp_liftN, liftV_zero, liftV_zero]
  rfl

theorem interp_lift0 (σ : Nat → Nat) (e : Expr) (ρ : Nat → T.V) : interp M σ (Expr.liftN 0 0 e) ρ = interp M σ e ρ := by
  rw [interp_liftN, liftV_zero]
  rfl

theorem sat_nil (σ : Nat → Nat) (ρ : Nat → T.V) : Sat M σ ρ .nil := by
  intro i d h
  cases i with
  | zero => cases h
  | succ i => cases h

theorem sat_push {σ : Nat → Nat} {ρ : Nat → T.V} {Γ : Ctx} (h : Sat M σ ρ Γ) {A : Expr} {o : Option Expr} {x : T.V}
    (hx : T.mem x (interp M σ A ρ)) (hv : ∀ v, o = .some v → x = interp M σ v ρ) :
    Sat M σ (push x ρ) (LocalDecl.mk A o :: Γ) := by
  intro i d hd
  cases i with
  | zero =>
    have e : LocalDecl.mk A o = d := Option.some.inj hd
    subst e
    refine ⟨?_, fun v hv' => ?_⟩
    · rw [interp_push_lift, interp_lift0]
      exact hx
    · rw [interp_push_lift, interp_lift0]
      exact hv v hv'
  | succ i =>
    obtain ⟨h1, h2⟩ := h i d hd
    refine ⟨?_, fun v hv' => ?_⟩
    · rw [interp_push_lift]
      exact h1
    · rw [interp_push_lift]
      exact h2 v hv'

/-- What `HasType` means in the model. -/
def TyS (M : Consts T) (Γ : Ctx) (e A : Expr) : Prop := ∀ σ ρ, Sat M σ ρ Γ → T.mem (interp M σ e ρ) (interp M σ A ρ)

/-- What `IsDefEq` means in the model. -/
def EqS (M : Consts T) (Γ : Ctx) (a b : Expr) : Prop := ∀ σ ρ, Sat M σ ρ Γ → interp M σ a ρ = interp M σ b ρ

theorem length_eval (σ : Nat → Nat) (ls : List Level) : List.length (List.map (Level.eval σ) ls) = List.length ls :=
  List.length_map _ _

theorem no_val {ρ : Nat → T.V} {x : T.V} {σ : Nat → Nat} : ∀ v, (.none : Option Expr) = .some v → x = interp M σ v ρ :=
  fun _ h => by cases h

/-! ## Typing -/

theorem s_bvar {Γ : Ctx} {i : Nat} {d : LocalDecl} (h : List.get? Γ i = .some d) :
    TyS M Γ (.bvar i) (Expr.liftN (i + 1) 0 d.type) := fun _ _ hs => (hs _ _ h).1

theorem s_sort {Γ : Ctx} {l : Level} (_ : Level.wf U l = true) : TyS M Γ (.sort l) (.sort (.succ l)) :=
  fun σ _ _ => T.sort_mem (Level.eval σ l)

theorem s_const (ok : EnvOk M env) {Γ : Ctx} {c : Nat} {ls : List Level} {ci : ConstInfo} (h : Env.find env c = .some ci)
    (hl : List.length ls = ci.lparams) (_ : Level.allWf U ls = true) : TyS M Γ (.const c ls) (Expr.instL ls ci.type) := by
  intro σ ρ _
  rw [interp_instL]
  exact ok.typ c ci _ ρ h ((length_eval σ ls).trans hl)

theorem s_app {Γ : Ctx} {f a A B : Expr} (_ : HasType env U Γ f (.pi A B)) (_ : HasType env U Γ a A) (hf : TyS M Γ f (.pi A B))
    (ha : TyS M Γ a A) : TyS M Γ (.app f a) (Expr.inst B a) := by
  intro σ ρ hs
  rw [interp_inst]
  exact T.app_mem (hf σ ρ hs) (ha σ ρ hs)

theorem s_lam {Γ : Ctx} {A b B : Expr} {u : Level} (_ : HasType env U Γ A (.sort u))
    (_ : HasType env U (LocalDecl.mk A .none :: Γ) b B) (_ : TyS M Γ A (.sort u)) (hb : TyS M (LocalDecl.mk A .none :: Γ) b B) :
    TyS M Γ (.lam A b) (.pi A B) :=
  fun σ _ hs => T.lam_mem_pi (fun _ hx => hb σ _ (sat_push hs hx no_val))

theorem s_pi {Γ : Ctx} {A B : Expr} {u v : Level} (_ : HasType env U Γ A (.sort u))
    (_ : HasType env U (LocalDecl.mk A .none :: Γ) B (.sort v)) (hA : TyS M Γ A (.sort u))
    (hB : TyS M (LocalDecl.mk A .none :: Γ) B (.sort v)) : TyS M Γ (.pi A B) (.sort (.imax u v)) := by
  intro σ ρ hs
  have h := T.pi_sort (hA σ ρ hs) (fun x hx => hB σ _ (sat_push hs hx no_val))
  have e : SetTheory.imax (Level.eval σ u) (Level.eval σ v) = Level.eval σ (.imax u v) := by
    show _ = if Level.eval σ v = 0 then 0 else Nat.max (Level.eval σ u) (Level.eval σ v)
    cases Level.eval σ v with
    | zero => rfl
    | succ k => rfl
  show T.mem _ (T.sort (Level.eval σ (.imax u v)))
  rw [← e]
  exact h

theorem s_letE {Γ : Ctx} {A v b B : Expr} {u : Level} (_ : HasType env U Γ A (.sort u)) (_ : HasType env U Γ v A)
    (_ : HasType env U (LocalDecl.mk A (.some v) :: Γ) b B) (_ : TyS M Γ A (.sort u)) (hv : TyS M Γ v A)
    (hb : TyS M (LocalDecl.mk A (.some v) :: Γ) b B) : TyS M Γ (.letE A v b) (Expr.inst B v) := by
  intro σ ρ hs
  rw [interp_inst]
  exact hb σ _ (sat_push hs (hv σ ρ hs) (fun w hw => by rw [Option.some.inj hw]))

theorem s_lit (ok : EnvOk M env) {Γ : Ctx} {n : Nat} (h : natStd env = true) : TyS M Γ (.lit n) (.const WK.nat .nil) := by
  rw [ok.noNat] at h
  cases h

theorem s_proj (ok : EnvOk M env) {Γ : Ctx} {e : Expr} {S i np c : Nat} {r : Bool} {ls : List Level} {ps : List Expr}
    {ci : ConstInfo} {l : Level} {t A : Expr} {needs : List Expr} (_ : HasType env U Γ e (Expr.apps (.const S ls) ps))
    (h : Env.structInfo env S = .some (np, (c, r))) (_ : Env.find env c = .some ci) (_ : List.length ps = np)
    (_ : instParams (Expr.instL ls ci.type) ps = .some t) (_ : projWalk S e 0 i t = .some (A, needs))
    (_ : HasType env U Γ (Expr.apps (.const S ls) ps) (.sort l))
    (_ : Level.alwaysZero l = true → ∀ (k : Nat) (A : Expr), List.get? needs k = .some A → HasType env U Γ A (.sort .zero))
    (_ : TyS M Γ e (Expr.apps (.const S ls) ps)) (_ : TyS M Γ (Expr.apps (.const S ls) ps) (.sort l))
    (_ : Level.alwaysZero l = true → ∀ (k : Nat) (A : Expr), List.get? needs k = .some A → TyS M Γ A (.sort .zero)) :
    TyS M Γ (.proj S i e) A := by
  rw [ok.noStruct] at h
  cases h

theorem s_str (ok : EnvOk M env) {Γ : Ctx} {s : List Nat} {A : Expr} (_ : HasType env U Γ (strExpand s) A)
    (h : TyS M Γ (strExpand s) A) : TyS M Γ (.str s) A := by
  intro σ ρ hs
  show T.mem (M.str s) _
  rw [ok.str s σ ρ]
  exact h σ ρ hs

theorem s_conv {Γ : Ctx} {e A B : Expr} (_ : HasType env U Γ e A) (_ : IsDefEq env U Γ A B) (he : TyS M Γ e A) (h : EqS M Γ A B) :
    TyS M Γ e B := fun σ ρ hs => by
  rw [← h σ ρ hs]
  exact he σ ρ hs

/-! ## Definitional equality -/

theorem s_refl {Γ : Ctx} (e : Expr) : EqS M Γ e e := fun _ _ _ => rfl

theorem s_symm {Γ : Ctx} {a b : Expr} (_ : IsDefEq env U Γ a b) (h : EqS M Γ a b) : EqS M Γ b a := fun σ ρ hs => (h σ ρ hs).symm

theorem s_trans {Γ : Ctx} {a b c : Expr} (_ : IsDefEq env U Γ a b) (_ : IsDefEq env U Γ b c) (h1 : EqS M Γ a b) (h2 : EqS M Γ b c) :
    EqS M Γ a c := fun σ ρ hs => (h1 σ ρ hs).trans (h2 σ ρ hs)

theorem s_dsort {Γ : Ctx} {l l' : Level} (h : Level.Equiv l l') : EqS M Γ (.sort l) (.sort l') := fun σ _ _ => congrArg T.sort (h σ)

theorem s_dconst {Γ : Ctx} {c : Nat} {ls ls' : List Level} (h : Level.Equivs ls ls') : EqS M Γ (.const c ls) (.const c ls') :=
  fun σ _ _ => congrArg (M.const c) (eval_equivs σ h)

theorem s_dapp {Γ : Ctx} {f g a b : Expr} (_ : IsDefEq env U Γ f g) (_ : IsDefEq env U Γ a b) (h1 : EqS M Γ f g) (h2 : EqS M Γ a b) :
    EqS M Γ (.app f a) (.app g b) := fun σ ρ hs => by
  show T.app (interp M σ f ρ) (interp M σ a ρ) = T.app (interp M σ g ρ) (interp M σ b ρ)
  rw [h1 σ ρ hs, h2 σ ρ hs]

theorem s_dlam {Γ : Ctx} {A A' b b' : Expr} (_ : IsDefEq env U Γ A A') (_ : IsDefEq env U (LocalDecl.mk A .none :: Γ) b b')
    (h1 : EqS M Γ A A') (h2 : EqS M (LocalDecl.mk A .none :: Γ) b b') : EqS M Γ (.lam A b) (.lam A' b') := fun σ ρ hs => by
  show T.lam (interp M σ A ρ) (fun x => interp M σ b (push x ρ)) = T.lam (interp M σ A' ρ) (fun x => interp M σ b' (push x ρ))
  rw [← h1 σ ρ hs]
  exact T.lam_congr (fun x hx => h2 σ _ (sat_push hs hx no_val))

theorem s_dpi {Γ : Ctx} {A A' B B' : Expr} (_ : IsDefEq env U Γ A A') (_ : IsDefEq env U (LocalDecl.mk A .none :: Γ) B B')
    (h1 : EqS M Γ A A') (h2 : EqS M (LocalDecl.mk A .none :: Γ) B B') : EqS M Γ (.pi A B) (.pi A' B') := fun σ ρ hs => by
  show T.pi (interp M σ A ρ) (fun x => interp M σ B (push x ρ)) = T.pi (interp M σ A' ρ) (fun x => interp M σ B' (push x ρ))
  rw [← h1 σ ρ hs]
  exact T.pi_congr (fun x hx => h2 σ _ (sat_push hs hx no_val))

theorem s_beta {Γ : Ctx} {A b a : Expr} (_ : HasType env U Γ a A) (h : TyS M Γ a A) :
    EqS M Γ (.app (.lam A b) a) (Expr.inst b a) := fun σ ρ hs => by
  rw [interp_inst]
  exact T.app_lam (h σ ρ hs)

theorem s_zeta {Γ : Ctx} {A v b : Expr} : EqS M Γ (.letE A v b) (Expr.inst b v) := fun σ ρ _ => (interp_inst M σ b v ρ).symm

theorem s_zetaDelta {Γ : Ctx} {i : Nat} {A v : Expr} (h : List.get? Γ i = .some (LocalDecl.mk A (.some v))) :
    EqS M Γ (.bvar i) (Expr.liftN (i + 1) 0 v) := fun _ _ hs => (hs _ _ h).2 v rfl

theorem s_delta (ok : EnvOk M env) {Γ : Ctx} {c : Nat} {ls : List Level} {ci : ConstInfo} {v : Expr} (h : Env.find env c = .some ci)
    (hv : ci.value = .some v) (hl : List.length ls = ci.lparams) : EqS M Γ (.const c ls) (Expr.instL ls v) := fun σ ρ _ => by
  rw [interp_instL]
  exact ok.val c ci v _ ρ h hv ((length_eval σ ls).trans hl)

theorem s_eta {Γ : Ctx} {f A B : Expr} (_ : HasType env U Γ f (.pi A B)) (h : TyS M Γ f (.pi A B)) :
    EqS M Γ (.lam A (.app (Expr.liftN 1 0 f) (.bvar 0))) f := fun σ ρ hs => by
  refine Eq.trans (T.lam_congr (fun x _ => ?_)) (T.lam_app (h σ ρ hs))
  show T.app (interp M σ (Expr.liftN (0 + 1) 0 f) (push x ρ)) x = _
  rw [interp_push_lift, interp_lift0]

/-- Both proofs are the empty set. -/
theorem s_proofIrrel {Γ : Ctx} {p h h' : Expr} (_ : HasType env U Γ p (.sort .zero)) (_ : HasType env U Γ h p)
    (_ : HasType env U Γ h' p) (hp : TyS M Γ p (.sort .zero)) (h1 : TyS M Γ h p) (h2 : TyS M Γ h' p) : EqS M Γ h h' :=
  fun σ ρ hs => (T.proof_eq (hp σ ρ hs) (h1 σ ρ hs)).trans (T.proof_eq (hp σ ρ hs) (h2 σ ρ hs)).symm

theorem s_dproj {Γ : Ctx} {s i : Nat} {e e' : Expr} (_ : IsDefEq env U Γ e e') (h : EqS M Γ e e') :
    EqS M Γ (.proj s i e) (.proj s i e') := fun σ ρ hs => congrArg (M.proj s i) (h σ ρ hs)

/-! ## The rules that need an inductive type or `Quot` -/

theorem s_iota (ok : EnvOk M env) {Γ : Ctx} {c k : Nat} {ls ls' : List Level} {ci : ConstInfo} {ri : RecInfo} {rule : RecRule}
    {args cargs : List Expr} {ts ts' : List (Prod Expr Expr)} (h : Env.find env c = .some ci) (hk : ci.kind = .recursor ri)
    (_ : List.length ls = ci.lparams) (_ : List.length args = ri.nparams + ri.nmotives + ri.nminors + ri.nindices)
    (_ : findRule ri.rules k = .some rule) (_ : List.length cargs = rule.nparams + rule.nfields)
    (_ : declTypes env c ls (args ++ .cons (Expr.apps (.const k ls') cargs) .nil) = .some ts)
    (_ : declTypes env k ls' cargs = .some ts')
    (_ : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → HasType env U Γ p.1 p.2)
    (_ : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → TyS M Γ p.1 p.2) :
    EqS M Γ (.app (Expr.apps (.const c ls) args) (Expr.apps (.const k ls') cargs))
      (Expr.apps (Expr.instL ls rule.rhs) (iotaArgs ri rule.nparams args cargs)) := (ok.noRec c ci ri h hk).elim

theorem s_projIota (ok : EnvOk M env) {Γ : Ctx} {S i c np nf : Nat} {ls : List Level} {args : List Expr} {a : Expr} {ts : List (Prod Expr Expr)} {l : Level}
    (h : Env.ctorOf env c = .some (S, (np, nf))) (_ : List.length args = np + nf) (_ : List.get? args (np + i) = .some a)
    (_ : declTypes env c ls args = .some ts)
    (_ : ∀ (i : Nat) (p : Prod Expr Expr), List.get? ts i = .some p → HasType env U Γ p.1 p.2)
    (_ : HasType env U Γ (Expr.apps (.const S ls) (ltake np args)) (.sort l))
    (_ : Level.alwaysZero l = true → ∀ (p : Prod Expr Expr), List.get? ts (np + i) = .some p → HasType env U Γ p.2 (.sort .zero))
    (_ : ∀ (i : Nat) (p : Prod Expr Expr), List.get? ts i = .some p → TyS M Γ p.1 p.2)
    (ihl : TyS M Γ (Expr.apps (.const S ls) (ltake np args)) (.sort l))
    (ihz : ∀ (_ : Level.alwaysZero l = true) (p : Prod Expr Expr) (_ : List.get? ts (np + i) = .some p), TyS M Γ p.2 (.sort .zero)) :
    EqS M Γ (.proj S i (Expr.apps (.const c ls) args)) a := by
  rw [ok.noCtor] at h
  cases h

theorem s_structEta (ok : EnvOk M env) {Γ : Ctx} {t : Expr} {S np c nf : Nat} {ls : List Level} {ps : List Expr}
    (_ : HasType env U Γ t (Expr.apps (.const S ls) ps)) (h : Env.structLike env S = .some (np, (c, nf))) (_ : List.length ps = np)
    (_ : TyS M Γ t (Expr.apps (.const S ls) ps)) : EqS M Γ t (Expr.apps (.const c ls) (ps ++ Expr.projs S t 0 nf)) := by
  unfold Env.structLike at h
  rw [ok.noStruct] at h
  cases h

theorem s_litZero (ok : EnvOk M env) {Γ : Ctx} (h : natStd env = true) : EqS M Γ (.lit 0) (.const WK.natZero .nil) := by
  rw [ok.noNat] at h
  cases h

theorem s_litSucc (ok : EnvOk M env) {Γ : Ctx} {n : Nat} (h : natStd env = true) :
    EqS M Γ (.lit (n + 1)) (.app (.const WK.natSucc .nil) (.lit n)) := by
  rw [ok.noNat] at h
  cases h

theorem s_strLit (ok : EnvOk M env) {Γ : Ctx} {s : List Nat} : EqS M Γ (.str s) (strExpand s) := fun σ ρ _ => ok.str s σ ρ

theorem s_quotLift (ok : EnvOk M env) {Γ : Ctx} {ls ls' : List Level} {α r β f h α' r' a : Expr} {ts ts' : List (Prod Expr Expr)} (hq : quotOn env = true)
    (_ : declTypes env WK.quotLift ls
      (.cons α (.cons r (.cons β (.cons f (.cons h
          (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons a .nil)))) .nil)))))) = .some ts)
    (_ : declTypes env WK.quotMk ls' (.cons α' (.cons r' (.cons a .nil))) = .some ts')
    (_ : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → HasType env U Γ p.1 p.2)
    (_ : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → TyS M Γ p.1 p.2) :
    EqS M Γ
      (Expr.apps (.const WK.quotLift ls)
        (.cons α (.cons r (.cons β (.cons f (.cons h
          (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons a .nil)))) .nil)))))))
      (.app f a) := by
  rw [ok.noQuot] at hq
  cases hq

theorem s_quotInd (ok : EnvOk M env) {Γ : Ctx} {ls ls' : List Level} {α r β h α' r' a : Expr} {ts ts' : List (Prod Expr Expr)} (hq : quotOn env = true)
    (_ : declTypes env WK.quotInd ls
      (.cons α (.cons r (.cons β (.cons h
          (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons a .nil)))) .nil))))) = .some ts)
    (_ : declTypes env WK.quotMk ls' (.cons α' (.cons r' (.cons a .nil))) = .some ts')
    (_ : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → HasType env U Γ p.1 p.2)
    (_ : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → TyS M Γ p.1 p.2) :
    EqS M Γ
      (Expr.apps (.const WK.quotInd ls)
        (.cons α (.cons r (.cons β (.cons h
          (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons a .nil)))) .nil))))))
      (.app h a) := by
  rw [ok.noQuot] at hq
  cases hq

/-- **Soundness**: a term stands for an element of its type's set. -/
theorem interp_sound (ok : EnvOk M env) {Γ : Ctx} {e A : Expr} (h : HasType env U Γ e A) : TyS M Γ e A :=
  @HasType.rec env U (fun Γ e A _ => TyS M Γ e A) (fun Γ a b _ => EqS M Γ a b)
    s_bvar s_sort (s_const ok) s_app s_lam s_pi s_letE (s_lit ok) (s_proj ok) (s_str ok) s_conv s_refl s_symm s_trans s_dsort s_dconst
    s_dapp s_dlam s_dpi s_beta s_zeta s_zetaDelta (s_delta ok) s_eta s_proofIrrel s_dproj (s_iota ok) (s_projIota ok)
    (s_structEta ok) (s_litZero ok) (s_litSucc ok) (s_strLit ok) (s_quotLift ok) (s_quotInd ok) Γ e A h

/-- **Soundness**: definitionally equal terms stand for the same set. -/
theorem interp_defEq (ok : EnvOk M env) {Γ : Ctx} {a b : Expr} (h : IsDefEq env U Γ a b) : EqS M Γ a b :=
  @IsDefEq.rec env U (fun Γ e A _ => TyS M Γ e A) (fun Γ a b _ => EqS M Γ a b)
    s_bvar s_sort (s_const ok) s_app s_lam s_pi s_letE (s_lit ok) (s_proj ok) (s_str ok) s_conv s_refl s_symm s_trans s_dsort s_dconst
    s_dapp s_dlam s_dpi s_beta s_zeta s_zetaDelta (s_delta ok) s_eta s_proofIrrel s_dproj (s_iota ok) (s_projIota ok)
    (s_structEta ok) (s_litZero ok) (s_litSucc ok) (s_strLit ok) (s_quotLift ok) (s_quotInd ok) Γ a b h

/-- `∀ p : Prop, p`. -/
def falseE : Expr := .pi (.sort .zero) (.bvar 0)

/-- No closed term proves `∀ p : Prop, p`: its value at the empty
proposition would be an element of the empty set. -/
theorem no_false (ok : EnvOk M env) {e : Expr} (h : HasType env U .nil e falseE) : False := by
  have h1 := interp_sound ok h (fun _ => 0) (fun _ => T.empty) (sat_nil _ _)
  exact T.mem_empty _ (T.app_mem h1 T.false_prop)

end

end Selfcheck.Model
