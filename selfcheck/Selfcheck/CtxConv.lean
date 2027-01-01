/-!
# Context conversion

A judgment in `Γ` holds in every context `Δ` whose locals are
definitionally equal to `Γ`'s, pointwise (`CtxConv`: types equal in the
tail of `Δ`, values both absent or both present and equal), in a closed
environment (`HasType.ctxConv`, `IsDefEq.ctxConv`). In particular the type
of a local can be replaced by a convertible one (`HasType.convLocal`).

Since `conv` has no premise that the new type is a type, the locals of
`Δ` need not be typed: a variable of `Δ` gets its `Δ` type and converts to
its `Γ` type, with the equation weakened from the tail of `Δ`.
-/

import Selfcheck.Weakening

namespace Selfcheck

/-- Values of two locals: both absent, or both present and equal. -/
inductive ValConv (env : Env) (U : Nat) (Δ : Ctx) : Option Expr → Option Expr → Prop where
  | none : ValConv env U Δ .none .none
  | some {v v' : Expr} : IsDefEq env U Δ v v' → ValConv env U Δ (.some v) (.some v')

/-- `Γ` and `Δ` are pointwise definitionally equal, each local in the tail
of `Δ`. -/
inductive CtxConv (env : Env) (U : Nat) : Ctx → Ctx → Prop where
  | nil : CtxConv env U .nil .nil
  | cons {Γ Δ : Ctx} {A A' : Expr} {v v' : Option Expr} :
      CtxConv env U Γ Δ → IsDefEq env U Δ A A' → ValConv env U Δ v v' →
      CtxConv env U (LocalDecl.mk A v :: Γ) (LocalDecl.mk A' v' :: Δ)

section
variable {env : Env} {U : Nat}

theorem ValConv.refl {Δ : Ctx} : (v : Option Expr) → ValConv env U Δ v v := by
  intro v
  cases v with
  | none => exact ValConv.none
  | some x => exact ValConv.some (IsDefEq.refl x)

theorem CtxConv.refl : (Γ : Ctx) → CtxConv env U Γ Γ := by
  intro Γ
  induction Γ with
  | nil => exact CtxConv.nil
  | cons d Γ ih => exact CtxConv.cons ih (IsDefEq.refl d.type) (ValConv.refl d.val)

theorem IsDefEq.weaken1 (hc : Env.Closed env) {Γ : Ctx} {a b : Expr} (d : LocalDecl) (h : IsDefEq env U Γ a b) :
    IsDefEq env U (d :: Γ) (Expr.liftN 1 0 a) (Expr.liftN 1 0 b) :=
  IsDefEq.weaken hc h 1 0 (List.cons d .nil ++ Γ) (CtxLift.base rfl)

theorem lift_succ (i : Nat) (e : Expr) : Expr.liftN 1 0 (Expr.liftN (i + 1) 0 e) = Expr.liftN (i + 1 + 1) 0 e := by
  rw [Expr.liftN_liftN 1 (i + 1) e 0 0 (Nat.le_refl 0) (Nat.zero_le _), Nat.add_comm 1 (i + 1)]

/-- The local `i` of `Δ` and of `Γ`: types and values equal in `Δ`, lifted
to `Δ`. -/
theorem CtxConv.get (hc : Env.Closed env) {Γ Δ : Ctx} (h : CtxConv env U Γ Δ) :
    ∀ (i : Nat) (d : LocalDecl), List.get? Γ i = .some d →
      ∃ (d' : LocalDecl), List.get? Δ i = .some d' ∧
        IsDefEq env U Δ (Expr.liftN (i + 1) 0 d'.type) (Expr.liftN (i + 1) 0 d.type) ∧
        (∀ (v : Expr), d.val = .some v → ∃ (v' : Expr), d'.val = .some v' ∧
          IsDefEq env U Δ (Expr.liftN (i + 1) 0 v') (Expr.liftN (i + 1) 0 v)) := by
  induction h with
  | nil => intro i d hd; cases hd
  | cons _ hA hv ih =>
    intro i d hd
    cases i with
    | zero =>
      have hd' : Option.some (LocalDecl.mk _ _) = Option.some d := hd
      cases hd'
      refine ⟨LocalDecl.mk _ _, rfl, IsDefEq.symm (IsDefEq.weaken1 hc _ hA), ?_⟩
      intro v hvv
      cases hv with
      | none => cases hvv
      | some hx =>
        cases hvv
        exact ⟨_, rfl, IsDefEq.symm (IsDefEq.weaken1 hc _ hx)⟩
    | succ i =>
      obtain ⟨d', h1, h2, h3⟩ := ih i d hd
      refine ⟨d', h1, ?_, ?_⟩
      · rw [← lift_succ, ← lift_succ]
        exact IsDefEq.weaken1 hc _ h2
      · intro v hvv
        obtain ⟨v', h4, h5⟩ := h3 v hvv
        refine ⟨v', h4, ?_⟩
        rw [← lift_succ, ← lift_succ]
        exact IsDefEq.weaken1 hc _ h5

/-! ## The statement -/

def CvT (env : Env) (U : Nat) (Γ : Ctx) (e T : Expr) : Prop :=
  ∀ (Δ : Ctx), CtxConv env U Γ Δ → HasType env U Δ e T

def CvD (env : Env) (U : Nat) (Γ : Ctx) (a b : Expr) : Prop :=
  ∀ (Δ : Ctx), CtxConv env U Γ Δ → IsDefEq env U Δ a b

theorem cv_bvar (hc : Env.Closed env) {Γ : Ctx} {i : Nat} {d : LocalDecl} (h : List.get? Γ i = .some d) :
    CvT env U Γ (.bvar i) (Expr.liftN (i + 1) 0 d.type) := by
  intro Δ hΔ
  obtain ⟨d', h1, h2, _⟩ := CtxConv.get hc hΔ i d h
  exact HasType.conv (HasType.bvar h1) h2

theorem cv_sort {Γ : Ctx} {l : Level} (h : Level.wf U l = true) : CvT env U Γ (.sort l) (.sort (.succ l)) :=
  fun _ _ => HasType.sort h
theorem cv_const {Γ : Ctx} {c : Nat} {ls : List Level} {ci : ConstInfo}
    (h1 : Env.find env c = .some ci) (h2 : List.length ls = ci.lparams) (h3 : Level.allWf U ls = true) :
    CvT env U Γ (.const c ls) (Expr.instL ls ci.type) := fun _ _ => HasType.const h1 h2 h3
theorem cv_app {Γ : Ctx} {f a A B : Expr} (_ : HasType env U Γ f (.pi A B)) (_ : HasType env U Γ a A)
    (ihf : CvT env U Γ f (.pi A B)) (iha : CvT env U Γ a A) : CvT env U Γ (.app f a) (Expr.inst B a) :=
  fun Δ hΔ => HasType.app (ihf Δ hΔ) (iha Δ hΔ)
theorem cv_lam {Γ : Ctx} {A b B : Expr} {u : Level}
    (_ : HasType env U Γ A (.sort u)) (_ : HasType env U (LocalDecl.mk A .none :: Γ) b B)
    (ihA : CvT env U Γ A (.sort u)) (ihb : CvT env U (LocalDecl.mk A .none :: Γ) b B) :
    CvT env U Γ (.lam A b) (.pi A B) :=
  fun Δ hΔ => HasType.lam (ihA Δ hΔ) (ihb _ (CtxConv.cons hΔ (IsDefEq.refl A) ValConv.none))
theorem cv_pi {Γ : Ctx} {A B : Expr} {u v : Level}
    (_ : HasType env U Γ A (.sort u)) (_ : HasType env U (LocalDecl.mk A .none :: Γ) B (.sort v))
    (ihA : CvT env U Γ A (.sort u)) (ihB : CvT env U (LocalDecl.mk A .none :: Γ) B (.sort v)) :
    CvT env U Γ (.pi A B) (.sort (.imax u v)) :=
  fun Δ hΔ => HasType.pi (ihA Δ hΔ) (ihB _ (CtxConv.cons hΔ (IsDefEq.refl A) ValConv.none))
theorem cv_letE {Γ : Ctx} {T v b B : Expr} {u : Level}
    (_ : HasType env U Γ T (.sort u)) (_ : HasType env U Γ v T)
    (_ : HasType env U (LocalDecl.mk T (.some v) :: Γ) b B)
    (ihT : CvT env U Γ T (.sort u)) (ihv : CvT env U Γ v T) (ihb : CvT env U (LocalDecl.mk T (.some v) :: Γ) b B) :
    CvT env U Γ (.letE T v b) (Expr.inst B v) :=
  fun Δ hΔ => HasType.letE (ihT Δ hΔ) (ihv Δ hΔ)
    (ihb _ (CtxConv.cons hΔ (IsDefEq.refl T) (ValConv.some (IsDefEq.refl v))))
theorem cv_lit {Γ : Ctx} {m : Nat} (h : natStd env = true) : CvT env U Γ (.lit m) (.const WK.nat .nil) :=
  fun _ _ => HasType.lit h
theorem cv_proj {Γ : Ctx} {e : Expr} {S i np c : Nat} {r : Bool} {ls : List Level}
    {ps : List Expr} {ci : ConstInfo} {l : Level} {t T : Expr} {needs : List Expr}
    (_ : HasType env U Γ e (Expr.apps (.const S ls) ps))
    (h2 : Env.structInfo env S = .some (np, (c, r))) (h3 : Env.find env c = .some ci)
    (h4 : List.length ps = np)
    (h5 : instParams (Expr.instL ls ci.type) ps = .some t)
    (h6 : projWalk S e 0 i t = .some (T, needs))
    (_ : HasType env U Γ (Expr.apps (.const S ls) ps) (.sort l))
    (_ : Level.alwaysZero l = true → ∀ (k : Nat) (A : Expr), List.get? needs k = .some A →
      HasType env U Γ A (.sort .zero))
    (ihe : CvT env U Γ e (Expr.apps (.const S ls) ps))
    (ihty : CvT env U Γ (Expr.apps (.const S ls) ps) (.sort l))
    (ihn : ∀ (_ : Level.alwaysZero l = true) (k : Nat) (A : Expr) (_ : List.get? needs k = .some A),
      CvT env U Γ A (.sort .zero)) :
    CvT env U Γ (.proj S i e) T :=
  fun Δ hΔ => HasType.proj (ihe Δ hΔ) h2 h3 h4 h5 h6 (ihty Δ hΔ) (fun hz k A hk => ihn hz k A hk Δ hΔ)
theorem cv_str {Γ : Ctx} {s : List Nat} {T : Expr} (_ : HasType env U Γ (strExpand s) T)
    (ih : CvT env U Γ (strExpand s) T) : CvT env U Γ (.str s) T := fun Δ hΔ => HasType.str (ih Δ hΔ)
theorem cv_conv {Γ : Ctx} {e A B : Expr} (_ : HasType env U Γ e A) (_ : IsDefEq env U Γ A B)
    (ih1 : CvT env U Γ e A) (ih2 : CvD env U Γ A B) : CvT env U Γ e B :=
  fun Δ hΔ => HasType.conv (ih1 Δ hΔ) (ih2 Δ hΔ)

theorem cv_refl {Γ : Ctx} (e : Expr) : CvD env U Γ e e := fun _ _ => IsDefEq.refl e
theorem cv_symm {Γ : Ctx} {a b : Expr} (_ : IsDefEq env U Γ a b) (ih : CvD env U Γ a b) : CvD env U Γ b a :=
  fun Δ hΔ => IsDefEq.symm (ih Δ hΔ)
theorem cv_trans {Γ : Ctx} {a b c : Expr} (_ : IsDefEq env U Γ a b) (_ : IsDefEq env U Γ b c)
    (ih1 : CvD env U Γ a b) (ih2 : CvD env U Γ b c) : CvD env U Γ a c :=
  fun Δ hΔ => IsDefEq.trans (ih1 Δ hΔ) (ih2 Δ hΔ)
theorem cv_dsort {Γ : Ctx} {l l' : Level} (h : Level.Equiv l l') : CvD env U Γ (.sort l) (.sort l') :=
  fun _ _ => IsDefEq.sort h
theorem cv_dconst {Γ : Ctx} {c : Nat} {ls ls' : List Level} (h : Level.Equivs ls ls') :
    CvD env U Γ (.const c ls) (.const c ls') := fun _ _ => IsDefEq.const h
theorem cv_dapp {Γ : Ctx} {f g a b : Expr} (_ : IsDefEq env U Γ f g) (_ : IsDefEq env U Γ a b)
    (ih1 : CvD env U Γ f g) (ih2 : CvD env U Γ a b) : CvD env U Γ (.app f a) (.app g b) :=
  fun Δ hΔ => IsDefEq.app (ih1 Δ hΔ) (ih2 Δ hΔ)
theorem cv_dlam {Γ : Ctx} {A A' b b' : Expr} (_ : IsDefEq env U Γ A A')
    (_ : IsDefEq env U (LocalDecl.mk A .none :: Γ) b b')
    (ih1 : CvD env U Γ A A') (ih2 : CvD env U (LocalDecl.mk A .none :: Γ) b b') :
    CvD env U Γ (.lam A b) (.lam A' b') :=
  fun Δ hΔ => IsDefEq.lam (ih1 Δ hΔ) (ih2 _ (CtxConv.cons hΔ (IsDefEq.refl A) ValConv.none))
theorem cv_dpi {Γ : Ctx} {A A' B B' : Expr} (_ : IsDefEq env U Γ A A')
    (_ : IsDefEq env U (LocalDecl.mk A .none :: Γ) B B')
    (ih1 : CvD env U Γ A A') (ih2 : CvD env U (LocalDecl.mk A .none :: Γ) B B') :
    CvD env U Γ (.pi A B) (.pi A' B') :=
  fun Δ hΔ => IsDefEq.pi (ih1 Δ hΔ) (ih2 _ (CtxConv.cons hΔ (IsDefEq.refl A) ValConv.none))
theorem cv_beta {Γ : Ctx} {A b a : Expr} (_ : HasType env U Γ a A) (ih : CvT env U Γ a A) :
    CvD env U Γ (.app (.lam A b) a) (Expr.inst b a) :=
  fun Δ hΔ => IsDefEq.beta (ih Δ hΔ)
theorem cv_zeta {Γ : Ctx} {T v b : Expr} : CvD env U Γ (.letE T v b) (Expr.inst b v) :=
  fun _ _ => IsDefEq.zeta
theorem cv_zetaDelta (hc : Env.Closed env) {Γ : Ctx} {i : Nat} {T v : Expr}
    (h : List.get? Γ i = .some (LocalDecl.mk T (.some v))) :
    CvD env U Γ (.bvar i) (Expr.liftN (i + 1) 0 v) := by
  intro Δ hΔ
  obtain ⟨d', h1, _, h3⟩ := CtxConv.get hc hΔ i _ h
  obtain ⟨v', h4, h5⟩ := h3 v rfl
  cases d' with
  | mk T' w =>
    have h4' : w = Option.some v' := h4
    rw [h4'] at h1
    exact IsDefEq.trans (IsDefEq.zetaDelta h1) h5
theorem cv_delta {Γ : Ctx} {c : Nat} {ls : List Level} {ci : ConstInfo} {v : Expr}
    (h1 : Env.find env c = .some ci) (h2 : ci.value = .some v) (h3 : List.length ls = ci.lparams) :
    CvD env U Γ (.const c ls) (Expr.instL ls v) := fun _ _ => IsDefEq.delta h1 h2 h3
theorem cv_eta {Γ : Ctx} {f A B : Expr} (_ : HasType env U Γ f (.pi A B)) (ih : CvT env U Γ f (.pi A B)) :
    CvD env U Γ (.lam A (.app (Expr.liftN 1 0 f) (.bvar 0))) f := fun Δ hΔ => IsDefEq.eta (ih Δ hΔ)
theorem cv_proofIrrel {Γ : Ctx} {p h h' : Expr}
    (_ : HasType env U Γ p (.sort .zero)) (_ : HasType env U Γ h p) (_ : HasType env U Γ h' p)
    (ihp : CvT env U Γ p (.sort .zero)) (ih1 : CvT env U Γ h p) (ih2 : CvT env U Γ h' p) :
    CvD env U Γ h h' := fun Δ hΔ => IsDefEq.proofIrrel (ihp Δ hΔ) (ih1 Δ hΔ) (ih2 Δ hΔ)
theorem cv_dproj {Γ : Ctx} {s i : Nat} {e e' : Expr} (_ : IsDefEq env U Γ e e') (ih : CvD env U Γ e e') :
    CvD env U Γ (.proj s i e) (.proj s i e') := fun Δ hΔ => IsDefEq.proj (ih Δ hΔ)
theorem cv_iota {Γ : Ctx} {c kc : Nat} {ls ls' : List Level} {ci : ConstInfo}
    {ri : RecInfo} {rule : RecRule} {args cargs : List Expr} {ts ts' : List (Prod Expr Expr)}
    (h1 : Env.find env c = .some ci) (h2 : ci.kind = .recursor ri) (h3 : List.length ls = ci.lparams)
    (h4 : List.length args = ri.nparams + ri.nmotives + ri.nminors + ri.nindices)
    (h5 : findRule ri.rules kc = .some rule) (h6 : List.length cargs = rule.nparams + rule.nfields)
    (hd : declTypes env c ls (args ++ .cons (Expr.apps (.const kc ls') cargs) .nil) = .some ts)
    (hd' : declTypes env kc ls' cargs = .some ts')
    (_ : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → HasType env U Γ p.1 p.2)
    (ih : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → CvT env U Γ p.1 p.2) :
    CvD env U Γ (.app (Expr.apps (.const c ls) args) (Expr.apps (.const kc ls') cargs))
      (Expr.apps (Expr.instL ls rule.rhs) (iotaArgs ri rule.nparams args cargs)) :=
  fun Δ hΔ => IsDefEq.iota h1 h2 h3 h4 h5 h6 hd hd' (fun i p hp => ih i p hp Δ hΔ)
theorem cv_projIota {Γ : Ctx} {S i c np nf : Nat} {ls : List Level} {args : List Expr} {a : Expr} {ts : List (Prod Expr Expr)} {l : Level}
    (h1 : Env.ctorOf env c = .some (S, (np, nf))) (h2 : List.length args = np + nf)
    (h3 : List.get? args (np + i) = .some a)
    (hd : declTypes env c ls args = .some ts)
    (_ : ∀ (i : Nat) (p : Prod Expr Expr), List.get? ts i = .some p → HasType env U Γ p.1 p.2)
    (_ : HasType env U Γ (Expr.apps (.const S ls) (ltake np args)) (.sort l))
    (_ : Level.alwaysZero l = true → ∀ (p : Prod Expr Expr), List.get? ts (np + i) = .some p → HasType env U Γ p.2 (.sort .zero))
    (ih : ∀ (i : Nat) (p : Prod Expr Expr), List.get? ts i = .some p → CvT env U Γ p.1 p.2)
    (ihl : CvT env U Γ (Expr.apps (.const S ls) (ltake np args)) (.sort l))
    (ihz : ∀ (_ : Level.alwaysZero l = true) (p : Prod Expr Expr) (_ : List.get? ts (np + i) = .some p), CvT env U Γ p.2 (.sort .zero)) :
    CvD env U Γ (.proj S i (Expr.apps (.const c ls) args)) a :=
  fun Δ hΔ => IsDefEq.projIota h1 h2 h3 hd (fun i p hp => ih i p hp Δ hΔ) (ihl Δ hΔ) (fun hz p hp => ihz hz p hp Δ hΔ)
theorem cv_structEta {Γ : Ctx} {t : Expr} {S np c nf : Nat} {ls : List Level} {ps : List Expr}
    (_ : HasType env U Γ t (Expr.apps (.const S ls) ps))
    (h2 : Env.structLike env S = .some (np, (c, nf))) (h3 : List.length ps = np)
    (ih : CvT env U Γ t (Expr.apps (.const S ls) ps)) :
    CvD env U Γ t (Expr.apps (.const c ls) (ps ++ Expr.projs S t 0 nf)) :=
  fun Δ hΔ => IsDefEq.structEta (ih Δ hΔ) h2 h3
theorem cv_litZero {Γ : Ctx} (h : natStd env = true) : CvD env U Γ (.lit 0) (.const WK.natZero .nil) :=
  fun _ _ => IsDefEq.litZero h
theorem cv_litSucc {Γ : Ctx} {m : Nat} (h : natStd env = true) :
    CvD env U Γ (.lit (m + 1)) (.app (.const WK.natSucc .nil) (.lit m)) := fun _ _ => IsDefEq.litSucc h
theorem cv_strLit {Γ : Ctx} {s : List Nat} : CvD env U Γ (.str s) (strExpand s) := fun _ _ => IsDefEq.strLit
theorem cv_quotLift {Γ : Ctx} {ls ls' : List Level} {α r β f h α' r' a : Expr} {ts ts' : List (Prod Expr Expr)} (hq : quotOn env = true)
    (hd : declTypes env WK.quotLift ls
      (.cons α (.cons r (.cons β (.cons f (.cons h
          (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons a .nil)))) .nil)))))) = .some ts)
    (hd' : declTypes env WK.quotMk ls' (.cons α' (.cons r' (.cons a .nil))) = .some ts')
    (_ : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → HasType env U Γ p.1 p.2)
    (ih : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → CvT env U Γ p.1 p.2) :
    CvD env U Γ
      (Expr.apps (.const WK.quotLift ls)
        (.cons α (.cons r (.cons β (.cons f (.cons h
          (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons a .nil)))) .nil)))))))
      (.app f a) :=
  fun Δ hΔ => IsDefEq.quotLift hq hd hd' (fun i p hp => ih i p hp Δ hΔ)
theorem cv_quotInd {Γ : Ctx} {ls ls' : List Level} {α r β h α' r' a : Expr} {ts ts' : List (Prod Expr Expr)} (hq : quotOn env = true)
    (hd : declTypes env WK.quotInd ls
      (.cons α (.cons r (.cons β (.cons h
          (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons a .nil)))) .nil))))) = .some ts)
    (hd' : declTypes env WK.quotMk ls' (.cons α' (.cons r' (.cons a .nil))) = .some ts')
    (_ : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → HasType env U Γ p.1 p.2)
    (ih : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → CvT env U Γ p.1 p.2) :
    CvD env U Γ
      (Expr.apps (.const WK.quotInd ls)
        (.cons α (.cons r (.cons β (.cons h
          (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons a .nil)))) .nil))))))
      (.app h a) :=
  fun Δ hΔ => IsDefEq.quotInd hq hd hd' (fun i p hp => ih i p hp Δ hΔ)

end

/-- Context conversion for typing. -/
theorem HasType.ctxConv {env : Env} {U : Nat} (hc : Env.Closed env) {Γ : Ctx} {e T : Expr}
    (h : HasType env U Γ e T) : CvT env U Γ e T :=
  @HasType.rec env U (fun Γ e T _ => CvT env U Γ e T) (fun Γ a b _ => CvD env U Γ a b)
    (@cv_bvar env U hc) (@cv_sort env U) (@cv_const env U) (@cv_app env U) (@cv_lam env U)
    (@cv_pi env U) (@cv_letE env U) (@cv_lit env U) (@cv_proj env U) (@cv_str env U) (@cv_conv env U)
    (@cv_refl env U) (@cv_symm env U) (@cv_trans env U) (@cv_dsort env U) (@cv_dconst env U)
    (@cv_dapp env U) (@cv_dlam env U) (@cv_dpi env U) (@cv_beta env U) (@cv_zeta env U)
    (@cv_zetaDelta env U hc) (@cv_delta env U) (@cv_eta env U) (@cv_proofIrrel env U) (@cv_dproj env U)
    (@cv_iota env U) (@cv_projIota env U) (@cv_structEta env U) (@cv_litZero env U) (@cv_litSucc env U)
    (@cv_strLit env U) (@cv_quotLift env U) (@cv_quotInd env U) Γ e T h

/-- Context conversion for definitional equality. -/
theorem IsDefEq.ctxConv {env : Env} {U : Nat} (hc : Env.Closed env) {Γ : Ctx} {a b : Expr}
    (h : IsDefEq env U Γ a b) : CvD env U Γ a b :=
  @IsDefEq.rec env U (fun Γ e T _ => CvT env U Γ e T) (fun Γ a b _ => CvD env U Γ a b)
    (@cv_bvar env U hc) (@cv_sort env U) (@cv_const env U) (@cv_app env U) (@cv_lam env U)
    (@cv_pi env U) (@cv_letE env U) (@cv_lit env U) (@cv_proj env U) (@cv_str env U) (@cv_conv env U)
    (@cv_refl env U) (@cv_symm env U) (@cv_trans env U) (@cv_dsort env U) (@cv_dconst env U)
    (@cv_dapp env U) (@cv_dlam env U) (@cv_dpi env U) (@cv_beta env U) (@cv_zeta env U)
    (@cv_zetaDelta env U hc) (@cv_delta env U) (@cv_eta env U) (@cv_proofIrrel env U) (@cv_dproj env U)
    (@cv_iota env U) (@cv_projIota env U) (@cv_structEta env U) (@cv_litZero env U) (@cv_litSucc env U)
    (@cv_strLit env U) (@cv_quotLift env U) (@cv_quotInd env U) Γ a b h

/-- The type of the innermost local can be replaced by a convertible one. -/
theorem HasType.convLocal {env : Env} {U : Nat} (hc : Env.Closed env) {Γ : Ctx} {A A' e T : Expr}
    (h : HasType env U (LocalDecl.mk A .none :: Γ) e T) (hA : IsDefEq env U Γ A A') :
    HasType env U (LocalDecl.mk A' .none :: Γ) e T :=
  HasType.ctxConv hc h _ (CtxConv.cons (CtxConv.refl Γ) hA ValConv.none)

end Selfcheck
