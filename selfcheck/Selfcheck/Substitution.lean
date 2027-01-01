/-!
# Substitution

* **Substitution** (`HasType.subst`, `IsDefEq.subst`): in a closed
  environment, if `a : A` in `Γ0`, a judgment under a local `x : A` (or
  `x : A := a`) at depth `k` holds with `x` replaced by `a`
  (`CtxInst a A Γ0 k Γ Γ'`: the `k` innermost locals of `Γ`, with `x`
  instantiated, then `Γ0`). The common case is `HasType.subst1`:
  `b : B` under `x : A` and `a : A` give `b[a] : B[a]`.
* **Universe instantiation** (`HasType.instL`, `IsDefEq.instL`): a
  judgment with `U` universe parameters holds with the parameters
  instantiated by levels well formed for `U'`, in the instantiated
  context, *given* `ProjInstOK env U U' ls` (below).

## Why universe instantiation has a hypothesis

The `proj` rule checks that the projected field (and the earlier fields
later types depend on) are propositions only when the structure instance
is a proposition, `Level.alwaysZero l` for its sort `l`, as the kernel
does. That premise is not stable under instantiating universe parameters:
`l = param 0` is not always zero, but `l[0 := zero]` is, so the
instantiated derivation needs propositions the original never checked.
In an arbitrary environment the lemma is not expected to hold (a
structure `S.{u} : Sort u` with a field of type `Nat`: its projection is
typed at `S.{u}`, but at `S.{0}` the rule asks for `Nat : Prop`). In an environment built by valid replay it should hold,
because admission requires every field of a structure in `Sort u` to have
a sort `≤ u` (`FieldsOK`). Proving that needs to relate the sort `l` of
the derivation to the declared level, that is sort injectivity
(`sort l ≡ sort l' → l ≈ l'`), which with untyped conversion needs
confluence. So the hypothesis `ProjInstOK` isolates exactly that case;
every other rule is stable.
-/

import Selfcheck.Weakening

namespace Selfcheck

/-! ## Context instantiation -/

def LocalDecl.instN (s : Expr) (k : Nat) (d : LocalDecl) : LocalDecl :=
  LocalDecl.mk (Expr.instN s k d.type) (Option.map (Expr.instN s k) d.val)

/-- `Γ'` is `Γ` with the local at depth `k` (of type `A`, a plain local or
`let`-bound to `a`, directly above `Γ0`) instantiated by `a`: the `k`
innermost locals of `Γ`, instantiated, then `Γ0`. -/
inductive CtxInst (a A : Expr) (Γ0 : Ctx) : Nat → Ctx → Ctx → Prop where
  | base : CtxInst a A Γ0 0 (LocalDecl.mk A .none :: Γ0) Γ0
  | baseLet : CtxInst a A Γ0 0 (LocalDecl.mk A (.some a) :: Γ0) Γ0
  | cons {k : Nat} {Γ Γ' : Ctx} (d : LocalDecl) :
      CtxInst a A Γ0 k Γ Γ' → CtxInst a A Γ0 (k + 1) (d :: Γ) (LocalDecl.instN a k d :: Γ')

/-- `Δ` instantiated at its depth. -/
def instCtxN (a : Expr) : Ctx → Ctx
  | .nil => .nil
  | .cons d Δ => .cons (LocalDecl.instN a (List.length Δ) d) (instCtxN a Δ)

theorem CtxInst.suffix (a A : Expr) (Γ0 : Ctx) : (Δ : Ctx) →
    CtxInst a A Γ0 (List.length Δ) (Δ ++ LocalDecl.mk A .none :: Γ0) (instCtxN a Δ ++ Γ0) := by
  intro Δ
  induction Δ with
  | nil => exact CtxInst.base
  | cons d Δ ih => exact CtxInst.cons d ih

section
variable {a A : Expr} {Γ0 : Ctx}

theorem CtxInst.get_lt {k : Nat} {Γ Γ' : Ctx} (h : CtxInst a A Γ0 k Γ Γ') :
    ∀ (i j : Nat) (d : LocalDecl), List.get? Γ i = .some d → i + j + 1 = k →
      List.get? Γ' i = .some (LocalDecl.instN a j d) := by
  induction h with
  | base => intro i j d _ hk; exact absurd hk (by omega)
  | baseLet => intro i j d _ hk; exact absurd hk (by omega)
  | cons d0 _ ih =>
    intro i j d hd hk
    cases i with
    | zero =>
      have hd' : Option.some d0 = Option.some d := hd
      cases hd'
      have hj := Nat.succ.inj hk
      rw [Nat.zero_add] at hj
      subst hj
      rfl
    | succ i => exact ih i j d hd (by omega)

theorem CtxInst.get_eq {k : Nat} {Γ Γ' : Ctx} (h : CtxInst a A Γ0 k Γ Γ') :
    ∀ (d : LocalDecl), List.get? Γ k = .some d → d.type = A ∧ (d.val = .none ∨ d.val = .some a) := by
  induction h with
  | base =>
    intro d hd
    have hd' : Option.some (LocalDecl.mk A .none) = Option.some d := hd
    cases hd'
    exact ⟨rfl, Or.inl rfl⟩
  | baseLet =>
    intro d hd
    have hd' : Option.some (LocalDecl.mk A (.some a)) = Option.some d := hd
    cases hd'
    exact ⟨rfl, Or.inr rfl⟩
  | cons d0 _ ih => intro d hd; exact ih d hd

theorem CtxInst.get_gt {k : Nat} {Γ Γ' : Ctx} (h : CtxInst a A Γ0 k Γ Γ') :
    ∀ (i : Nat) (d : LocalDecl), List.get? Γ i = .some d → k < i → List.get? Γ' (i - 1) = .some d := by
  induction h with
  | base =>
    intro i d hd hk
    cases i with
    | zero => exact absurd hk (by omega)
    | succ i => exact hd
  | baseLet =>
    intro i d hd hk
    cases i with
    | zero => exact absurd hk (by omega)
    | succ i => exact hd
  | cons d0 _ ih =>
    intro i d hd hk
    cases i with
    | zero => exact absurd hk (by omega)
    | succ i =>
      have := ih i d hd (by omega)
      rw [show i + 1 - 1 = i - 1 + 1 by omega]
      exact this

/-- The instantiated context is `Γ0` with `k` locals inserted at depth
`0`, so `a : A` in `Γ0` can be lifted into it. -/
theorem CtxInst.lift {k : Nat} {Γ Γ' : Ctx} (h : CtxInst a A Γ0 k Γ Γ') :
    ∃ (Ξ : Ctx), Γ' = Ξ ++ Γ0 ∧ List.length Ξ = k := by
  induction h with
  | base => exact ⟨.nil, rfl, rfl⟩
  | baseLet => exact ⟨.nil, rfl, rfl⟩
  | cons d0 _ ih =>
    obtain ⟨Ξ, h1, h2⟩ := ih
    rw [h1]
    exact ⟨.cons _ Ξ, rfl, by show List.length Ξ + 1 = _; rw [h2]⟩

end

/-! ## The statement -/

section
variable {env : Env} {U : Nat} {a A : Expr} {Γ0 : Ctx}

/-- The substitution property of a typing judgment. -/
def SbT (env : Env) (U : Nat) (a A : Expr) (Γ0 : Ctx) (Γ : Ctx) (e T : Expr) : Prop :=
  ∀ (k : Nat) (Γ' : Ctx), CtxInst a A Γ0 k Γ Γ' → HasType env U Γ' (Expr.instN a k e) (Expr.instN a k T)

/-- The substitution property of a definitional equality. -/
def SbD (env : Env) (U : Nat) (a A : Expr) (Γ0 : Ctx) (Γ : Ctx) (x y : Expr) : Prop :=
  ∀ (k : Nat) (Γ' : Ctx), CtxInst a A Γ0 k Γ Γ' → IsDefEq env U Γ' (Expr.instN a k x) (Expr.instN a k y)

theorem instN_bvar_type_lt (a : Expr) (k i : Nat) (T : Expr) (hi : i < k) :
    Expr.instN a k (Expr.liftN (i + 1) 0 T) = Expr.liftN (i + 1) 0 (Expr.instN a (k - i - 1) T) := by
  have := Expr.instN_liftN_comm a (i + 1) T 0 (k - i - 1) (Nat.zero_le _)
  rw [show k - i - 1 + (i + 1) = k by omega] at this
  exact this

theorem instN_bvar_type_gt (a : Expr) (k i : Nat) (T : Expr) (hi : k < i) :
    Expr.instN a k (Expr.liftN (i + 1) 0 T) = Expr.liftN (i - 1 + 1) 0 T := by
  rw [Expr.instN_lift_cancel a i T 0 k (Nat.zero_le k) (by omega), show i - 1 + 1 = i by omega]

theorem instN_bvar_type_eq (a : Expr) (k : Nat) (T : Expr) :
    Expr.instN a k (Expr.liftN (k + 1) 0 T) = Expr.liftN k 0 T :=
  Expr.instN_lift_cancel a k T 0 k (Nat.zero_le k) (by omega)

theorem sb_bvar (hc : Env.Closed env) (ha : HasType env U Γ0 a A) {Γ : Ctx} {i : Nat} {d : LocalDecl}
    (h : List.get? Γ i = .some d) : SbT env U a A Γ0 Γ (.bvar i) (Expr.liftN (i + 1) 0 d.type) := by
  intro k Γ' hs
  by_cases hi : i < k
  · rw [Expr.instN_bvar_lt hi, instN_bvar_type_lt a k i d.type hi]
    exact HasType.bvar (CtxInst.get_lt hs i (k - i - 1) d h (by omega))
  · by_cases he : i = k
    · subst he
      obtain ⟨hA, _⟩ := CtxInst.get_eq hs d h
      rw [Expr.instN_bvar_eq, instN_bvar_type_eq, hA]
      obtain ⟨Ξ, h1, h2⟩ := CtxInst.lift hs
      rw [h1]
      exact HasType.weaken hc ha i 0 (Ξ ++ Γ0) (CtxLift.base h2)
    · rw [Expr.instN_bvar_gt (by omega), instN_bvar_type_gt a k i d.type (by omega)]
      exact HasType.bvar (CtxInst.get_gt hs i d h (by omega))

theorem sb_sort {Γ : Ctx} {l : Level} (h : Level.wf U l = true) :
    SbT env U a A Γ0 Γ (.sort l) (.sort (.succ l)) :=
  fun _ _ _ => HasType.sort h

theorem sb_const (hc : Env.Closed env) {Γ : Ctx} {c : Nat} {ls : List Level} {ci : ConstInfo}
    (h1 : Env.find env c = .some ci) (h2 : List.length ls = ci.lparams) (h3 : Level.allWf U ls = true) :
    SbT env U a A Γ0 Γ (.const c ls) (Expr.instL ls ci.type) := by
  intro k Γ' _
  rw [Expr.instN_closed a _ 0 k (closed_instL_type hc h1 ls) (Nat.zero_le k)]
  exact HasType.const h1 h2 h3

theorem instN_inst (a : Expr) (k : Nat) (B x : Expr) :
    Expr.instN a k (Expr.inst B x) = Expr.inst (Expr.instN a (k + 1) B) (Expr.instN a k x) :=
  Expr.instN_instN a x B 0 k

theorem sb_app {Γ : Ctx} {f x X B : Expr}
    (_ : HasType env U Γ f (.pi X B)) (_ : HasType env U Γ x X)
    (ihf : SbT env U a A Γ0 Γ f (.pi X B)) (ihx : SbT env U a A Γ0 Γ x X) :
    SbT env U a A Γ0 Γ (.app f x) (Expr.inst B x) := by
  intro k Γ' hs
  rw [instN_inst]
  have h1 : HasType env U Γ' (Expr.instN a k f) (.pi (Expr.instN a k X) (Expr.instN a (k + 1) B)) := ihf k Γ' hs
  exact HasType.app h1 (ihx k Γ' hs)

theorem sb_lam {Γ : Ctx} {X b B : Expr} {u : Level}
    (_ : HasType env U Γ X (.sort u)) (_ : HasType env U (LocalDecl.mk X .none :: Γ) b B)
    (ihX : SbT env U a A Γ0 Γ X (.sort u)) (ihb : SbT env U a A Γ0 (LocalDecl.mk X .none :: Γ) b B) :
    SbT env U a A Γ0 Γ (.lam X b) (.pi X B) := by
  intro k Γ' hs
  have h1 : HasType env U Γ' (Expr.instN a k X) (.sort u) := ihX k Γ' hs
  have h2 : HasType env U (LocalDecl.mk (Expr.instN a k X) .none :: Γ') (Expr.instN a (k + 1) b)
      (Expr.instN a (k + 1) B) := ihb (k + 1) _ (CtxInst.cons _ hs)
  exact HasType.lam h1 h2

theorem sb_pi {Γ : Ctx} {X B : Expr} {u v : Level}
    (_ : HasType env U Γ X (.sort u)) (_ : HasType env U (LocalDecl.mk X .none :: Γ) B (.sort v))
    (ihX : SbT env U a A Γ0 Γ X (.sort u)) (ihB : SbT env U a A Γ0 (LocalDecl.mk X .none :: Γ) B (.sort v)) :
    SbT env U a A Γ0 Γ (.pi X B) (.sort (.imax u v)) := by
  intro k Γ' hs
  have h1 : HasType env U Γ' (Expr.instN a k X) (.sort u) := ihX k Γ' hs
  have h2 : HasType env U (LocalDecl.mk (Expr.instN a k X) .none :: Γ') (Expr.instN a (k + 1) B)
      (.sort v) := ihB (k + 1) _ (CtxInst.cons _ hs)
  exact HasType.pi h1 h2

theorem sb_letE {Γ : Ctx} {T v b B : Expr} {u : Level}
    (_ : HasType env U Γ T (.sort u)) (_ : HasType env U Γ v T)
    (_ : HasType env U (LocalDecl.mk T (.some v) :: Γ) b B)
    (ihT : SbT env U a A Γ0 Γ T (.sort u)) (ihv : SbT env U a A Γ0 Γ v T)
    (ihb : SbT env U a A Γ0 (LocalDecl.mk T (.some v) :: Γ) b B) :
    SbT env U a A Γ0 Γ (.letE T v b) (Expr.inst B v) := by
  intro k Γ' hs
  rw [instN_inst]
  have h1 : HasType env U Γ' (Expr.instN a k T) (.sort u) := ihT k Γ' hs
  have h3 : HasType env U (LocalDecl.mk (Expr.instN a k T) (.some (Expr.instN a k v)) :: Γ')
      (Expr.instN a (k + 1) b) (Expr.instN a (k + 1) B) := ihb (k + 1) _ (CtxInst.cons _ hs)
  exact HasType.letE h1 (ihv k Γ' hs) h3

theorem sb_lit {Γ : Ctx} {m : Nat} (h : natStd env = true) :
    SbT env U a A Γ0 Γ (.lit m) (.const WK.nat .nil) :=
  fun _ _ _ => HasType.lit h

theorem sb_proj (hc : Env.Closed env) {Γ : Ctx} {e : Expr} {S i np c : Nat} {r : Bool} {ls : List Level}
    {ps : List Expr} {ci : ConstInfo} {l : Level} {t T : Expr} {needs : List Expr}
    (_ : HasType env U Γ e (Expr.apps (.const S ls) ps))
    (hS : Env.structInfo env S = .some (np, (c, r))) (hci : Env.find env c = .some ci)
    (hlen : List.length ps = np)
    (hip : instParams (Expr.instL ls ci.type) ps = .some t)
    (hpw : projWalk S e 0 i t = .some (T, needs))
    (_ : HasType env U Γ (Expr.apps (.const S ls) ps) (.sort l))
    (_ : Level.alwaysZero l = true → ∀ (k : Nat) (A : Expr), List.get? needs k = .some A →
      HasType env U Γ A (.sort .zero))
    (ihe : SbT env U a A Γ0 Γ e (Expr.apps (.const S ls) ps))
    (ihty : SbT env U a A Γ0 Γ (Expr.apps (.const S ls) ps) (.sort l))
    (ihn : ∀ (_ : Level.alwaysZero l = true) (k : Nat) (A' : Expr) (_ : List.get? needs k = .some A'),
      SbT env U a A Γ0 Γ A' (.sort .zero)) :
    SbT env U a A Γ0 Γ (.proj S i e) T := by
  intro k Γ' hs
  have h1 : HasType env U Γ' (Expr.instN a k e) (Expr.apps (.const S ls) (List.map (Expr.instN a k) ps)) := by
    have := ihe k Γ' hs
    rw [Expr.instN_apps] at this
    exact this
  have h2 : instParams (Expr.instL ls ci.type) (List.map (Expr.instN a k) ps) = .some (Expr.instN a k t) := by
    have := instParams_subst (substOp_instN a k) ps _ t hip
    rw [Expr.instN_closed a _ 0 k (closed_instL_type hc hci ls) (Nat.zero_le k)] at this
    exact this
  have h3 := projWalk_subst (substOp_instN a k) S e i 0 t T needs hpw
  have h4 : HasType env U Γ' (Expr.apps (.const S ls) (List.map (Expr.instN a k) ps)) (.sort l) := by
    have := ihty k Γ' hs
    rw [Expr.instN_apps] at this
    exact this
  have hlen' : List.length (List.map (Expr.instN a k) ps) = np := by rw [List.length_map]; exact hlen
  exact HasType.proj h1 hS hci hlen' h2 h3 h4 (fun hz k' X' hk' => by
    obtain ⟨X, hX, hX'⟩ := get?_map_inv hk'
    rw [hX']
    exact ihn hz k' X hX k Γ' hs)

theorem sb_str {Γ : Ctx} {s : List Nat} {T : Expr}
    (_ : HasType env U Γ (strExpand s) T) (ih : SbT env U a A Γ0 Γ (strExpand s) T) :
    SbT env U a A Γ0 Γ (.str s) T := by
  intro k Γ' hs
  have := ih k Γ' hs
  rw [Expr.instN_closed a (strExpand s) 0 k (strExpand_closed s) (Nat.zero_le k)] at this
  exact HasType.str this

theorem sb_conv {Γ : Ctx} {e X Y : Expr}
    (_ : HasType env U Γ e X) (_ : IsDefEq env U Γ X Y)
    (ih1 : SbT env U a A Γ0 Γ e X) (ih2 : SbD env U a A Γ0 Γ X Y) : SbT env U a A Γ0 Γ e Y :=
  fun k Γ' hs => HasType.conv (ih1 k Γ' hs) (ih2 k Γ' hs)

theorem sb_refl {Γ : Ctx} (e : Expr) : SbD env U a A Γ0 Γ e e :=
  fun _ _ _ => IsDefEq.refl _

theorem sb_symm {Γ : Ctx} {x y : Expr} (_ : IsDefEq env U Γ x y) (ih : SbD env U a A Γ0 Γ x y) :
    SbD env U a A Γ0 Γ y x :=
  fun k Γ' hs => IsDefEq.symm (ih k Γ' hs)

theorem sb_trans {Γ : Ctx} {x y z : Expr} (_ : IsDefEq env U Γ x y) (_ : IsDefEq env U Γ y z)
    (ih1 : SbD env U a A Γ0 Γ x y) (ih2 : SbD env U a A Γ0 Γ y z) : SbD env U a A Γ0 Γ x z :=
  fun k Γ' hs => IsDefEq.trans (ih1 k Γ' hs) (ih2 k Γ' hs)

theorem sb_dsort {Γ : Ctx} {l l' : Level} (h : Level.Equiv l l') : SbD env U a A Γ0 Γ (.sort l) (.sort l') :=
  fun _ _ _ => IsDefEq.sort h

theorem sb_dconst {Γ : Ctx} {c : Nat} {ls ls' : List Level} (h : Level.Equivs ls ls') :
    SbD env U a A Γ0 Γ (.const c ls) (.const c ls') :=
  fun _ _ _ => IsDefEq.const h

theorem sb_dapp {Γ : Ctx} {f g x y : Expr} (_ : IsDefEq env U Γ f g) (_ : IsDefEq env U Γ x y)
    (ih1 : SbD env U a A Γ0 Γ f g) (ih2 : SbD env U a A Γ0 Γ x y) : SbD env U a A Γ0 Γ (.app f x) (.app g y) :=
  fun k Γ' hs => IsDefEq.app (ih1 k Γ' hs) (ih2 k Γ' hs)

theorem sb_dlam {Γ : Ctx} {X X' b b' : Expr} (_ : IsDefEq env U Γ X X')
    (_ : IsDefEq env U (LocalDecl.mk X .none :: Γ) b b')
    (ih1 : SbD env U a A Γ0 Γ X X') (ih2 : SbD env U a A Γ0 (LocalDecl.mk X .none :: Γ) b b') :
    SbD env U a A Γ0 Γ (.lam X b) (.lam X' b') := by
  intro k Γ' hs
  have h2 : IsDefEq env U (LocalDecl.mk (Expr.instN a k X) .none :: Γ') (Expr.instN a (k + 1) b)
      (Expr.instN a (k + 1) b') := ih2 (k + 1) _ (CtxInst.cons _ hs)
  exact IsDefEq.lam (ih1 k Γ' hs) h2

theorem sb_dpi {Γ : Ctx} {X X' B B' : Expr} (_ : IsDefEq env U Γ X X')
    (_ : IsDefEq env U (LocalDecl.mk X .none :: Γ) B B')
    (ih1 : SbD env U a A Γ0 Γ X X') (ih2 : SbD env U a A Γ0 (LocalDecl.mk X .none :: Γ) B B') :
    SbD env U a A Γ0 Γ (.pi X B) (.pi X' B') := by
  intro k Γ' hs
  have h2 : IsDefEq env U (LocalDecl.mk (Expr.instN a k X) .none :: Γ') (Expr.instN a (k + 1) B)
      (Expr.instN a (k + 1) B') := ih2 (k + 1) _ (CtxInst.cons _ hs)
  exact IsDefEq.pi (ih1 k Γ' hs) h2

theorem sb_beta {Γ : Ctx} {X b x : Expr} (_ : HasType env U Γ x X) (ih : SbT env U a A Γ0 Γ x X) :
    SbD env U a A Γ0 Γ (.app (.lam X b) x) (Expr.inst b x) := by
  intro k Γ' hs
  rw [instN_inst]
  exact IsDefEq.beta (ih k Γ' hs)

theorem sb_zeta {Γ : Ctx} {T v b : Expr} : SbD env U a A Γ0 Γ (.letE T v b) (Expr.inst b v) := by
  intro k Γ' _
  rw [instN_inst]
  exact IsDefEq.zeta

theorem sb_zetaDelta {Γ : Ctx} {i : Nat} {T v : Expr} (h : List.get? Γ i = .some (LocalDecl.mk T (.some v))) :
    SbD env U a A Γ0 Γ (.bvar i) (Expr.liftN (i + 1) 0 v) := by
  intro k Γ' hs
  by_cases hi : i < k
  · rw [Expr.instN_bvar_lt hi, instN_bvar_type_lt a k i v hi]
    exact IsDefEq.zetaDelta (CtxInst.get_lt hs i (k - i - 1) _ h (by omega))
  · by_cases he : i = k
    · subst he
      obtain ⟨_, hv⟩ := CtxInst.get_eq hs _ h
      cases hv with
      | inl hn => cases hn
      | inr hs' =>
        have hs'' : Option.some v = Option.some a := hs'
        cases hs''
        rw [Expr.instN_bvar_eq, instN_bvar_type_eq]
        exact IsDefEq.refl _
    · rw [Expr.instN_bvar_gt (by omega), instN_bvar_type_gt a k i v (by omega)]
      exact IsDefEq.zetaDelta (CtxInst.get_gt hs i _ h (by omega))

theorem sb_delta (hc : Env.Closed env) {Γ : Ctx} {c : Nat} {ls : List Level} {ci : ConstInfo} {v : Expr}
    (h1 : Env.find env c = .some ci) (h2 : ci.value = .some v) (h3 : List.length ls = ci.lparams) :
    SbD env U a A Γ0 Γ (.const c ls) (Expr.instL ls v) := by
  intro k Γ' _
  have hcl : Expr.closedN 0 (Expr.instL ls v) = true := by
    rw [Expr.closedN_instL]
    exact (hc c ci h1).value v h2
  rw [Expr.instN_closed a _ 0 k hcl (Nat.zero_le k)]
  exact IsDefEq.delta h1 h2 h3

theorem sb_eta {Γ : Ctx} {f X B : Expr} (_ : HasType env U Γ f (.pi X B)) (ih : SbT env U a A Γ0 Γ f (.pi X B)) :
    SbD env U a A Γ0 Γ (.lam X (.app (Expr.liftN 1 0 f) (.bvar 0))) f := by
  intro k Γ' hs
  have h1 : HasType env U Γ' (Expr.instN a k f) (.pi (Expr.instN a k X) (Expr.instN a (k + 1) B)) := ih k Γ' hs
  have e : Expr.instN a k (.lam X (.app (Expr.liftN 1 0 f) (.bvar 0))) =
      .lam (Expr.instN a k X) (.app (Expr.liftN 1 0 (Expr.instN a k f)) (.bvar 0)) := by
    show Expr.lam (Expr.instN a k X) (.app (Expr.instN a (k + 1) (Expr.liftN 1 0 f)) (Expr.instN a (k + 1) (.bvar 0))) = _
    rw [Expr.instN_bvar_lt (by omega : 0 < k + 1), Expr.instN_liftN_comm a 1 f 0 k (Nat.zero_le k)]
  rw [e]
  exact IsDefEq.eta h1

theorem sb_proofIrrel {Γ : Ctx} {p h h' : Expr}
    (_ : HasType env U Γ p (.sort .zero)) (_ : HasType env U Γ h p) (_ : HasType env U Γ h' p)
    (ihp : SbT env U a A Γ0 Γ p (.sort .zero)) (ih1 : SbT env U a A Γ0 Γ h p) (ih2 : SbT env U a A Γ0 Γ h' p) :
    SbD env U a A Γ0 Γ h h' :=
  fun k Γ' hs => IsDefEq.proofIrrel (ihp k Γ' hs) (ih1 k Γ' hs) (ih2 k Γ' hs)

theorem sb_dproj {Γ : Ctx} {s i : Nat} {e e' : Expr} (_ : IsDefEq env U Γ e e') (ih : SbD env U a A Γ0 Γ e e') :
    SbD env U a A Γ0 Γ (.proj s i e) (.proj s i e') :=
  fun k Γ' hs => IsDefEq.proj (ih k Γ' hs)

theorem instN_redex (a : Expr) (k c kc : Nat) (ls ls' : List Level) (args cargs : List Expr) :
    Expr.instN a k (.app (Expr.apps (.const c ls) args) (Expr.apps (.const kc ls') cargs)) =
      .app (Expr.apps (.const c ls) (List.map (Expr.instN a k) args))
        (Expr.apps (.const kc ls') (List.map (Expr.instN a k) cargs)) := by
  show Expr.app (Expr.instN a k (Expr.apps (.const c ls) args)) (Expr.instN a k (Expr.apps (.const kc ls') cargs)) = _
  rw [Expr.instN_apps, Expr.instN_apps]
  rfl

theorem sb_iota (hc : Env.Closed env) {Γ : Ctx} {c kc : Nat} {ls ls' : List Level} {ci : ConstInfo}
    {ri : RecInfo} {rule : RecRule} {args cargs : List Expr} {ts ts' : List (Prod Expr Expr)}
    (h1 : Env.find env c = .some ci) (h2 : ci.kind = .recursor ri) (h3 : List.length ls = ci.lparams)
    (h4 : List.length args = ri.nparams + ri.nmotives + ri.nminors + ri.nindices)
    (h5 : findRule ri.rules kc = .some rule) (h6 : List.length cargs = rule.nparams + rule.nfields)
    (hd : declTypes env c ls (args ++ .cons (Expr.apps (.const kc ls') cargs) .nil) = .some ts)
    (hd' : declTypes env kc ls' cargs = .some ts')
    (_ : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → HasType env U Γ p.1 p.2)
    (ih : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → SbT env U a A Γ0 Γ p.1 p.2) :
    SbD env U a A Γ0 Γ (.app (Expr.apps (.const c ls) args) (Expr.apps (.const kc ls') cargs))
      (Expr.apps (Expr.instL ls rule.rhs) (iotaArgs ri rule.nparams args cargs)) := by
  intro k Γ' hs
  have hcl : Expr.closedN 0 (Expr.instL ls rule.rhs) = true := by
    rw [Expr.closedN_instL]
    exact (hc c ci h1).rules ri h2 kc rule h5
  rw [instN_redex, Expr.instN_apps, Expr.instN_closed a _ 0 k hcl (Nat.zero_le k), ← iotaArgs_map]
  have h4' : List.length (List.map (Expr.instN a k) args) = ri.nparams + ri.nmotives + ri.nminors + ri.nindices := by
    rw [List.length_map]; exact h4
  have h6' : List.length (List.map (Expr.instN a k) cargs) = rule.nparams + rule.nfields := by
    rw [List.length_map]; exact h6
  have e2 : List.map (Expr.instN a k) (.cons (Expr.apps (.const kc ls') cargs) .nil) =
      .cons (Expr.apps (.const kc ls') (List.map (Expr.instN a k) cargs)) .nil := by
    show List.cons (Expr.instN a k (Expr.apps (.const kc ls') cargs)) .nil = _
    rw [Expr.instN_apps]
    rfl
  have d1 := (declTypes_subst (F := Expr.instN a) (k := k) (substOp_instN a k) (fun ci h => Expr.instN_closed a _ 0 k (closed_instL_type hc h _) (Nat.zero_le k)) hd)
  rw [List.map_append, e2] at d1
  exact IsDefEq.iota h1 h2 h3 h4' h5 h6' d1 (declTypes_subst (F := Expr.instN a) (k := k) (substOp_instN a k) (fun ci h => Expr.instN_closed a _ 0 k (closed_instL_type hc h _) (Nat.zero_le k)) hd')
    (all_onPair (P := HasType env U Γ') (fun i p hp => ih i p hp k Γ' hs))

theorem sb_projIota (hc : Env.Closed env) {Γ : Ctx} {S i c np nf : Nat} {ls : List Level} {args : List Expr} {x : Expr} {ts : List (Prod Expr Expr)} {l : Level}
    (h1 : Env.ctorOf env c = .some (S, (np, nf))) (h2 : List.length args = np + nf)
    (h3 : List.get? args (np + i) = .some x)
    (hd : declTypes env c ls args = .some ts)
    (_ : ∀ (i : Nat) (p : Prod Expr Expr), List.get? ts i = .some p → HasType env U Γ p.1 p.2)
    (_ : HasType env U Γ (Expr.apps (.const S ls) (ltake np args)) (.sort l))
    (_ : Level.alwaysZero l = true → ∀ (p : Prod Expr Expr), List.get? ts (np + i) = .some p → HasType env U Γ p.2 (.sort .zero))
    (ih : ∀ (i : Nat) (p : Prod Expr Expr), List.get? ts i = .some p → SbT env U a A Γ0 Γ p.1 p.2)
    (ihl : SbT env U a A Γ0 Γ (Expr.apps (.const S ls) (ltake np args)) (.sort l))
    (ihz : ∀ (_ : Level.alwaysZero l = true) (p : Prod Expr Expr) (_ : List.get? ts (np + i) = .some p), SbT env U a A Γ0 Γ p.2 (.sort .zero)) :
    SbD env U a A Γ0 Γ (.proj S i (Expr.apps (.const c ls) args)) x := by
  intro k Γ' hs
  have e : Expr.instN a k (.proj S i (Expr.apps (.const c ls) args)) =
      .proj S i (Expr.apps (.const c ls) (List.map (Expr.instN a k) args)) := by
    show Expr.proj S i (Expr.instN a k (Expr.apps (.const c ls) args)) = _
    rw [Expr.instN_apps]
    rfl
  rw [e]
  have h2' : List.length (List.map (Expr.instN a k) args) = np + nf := by rw [List.length_map]; exact h2
  exact IsDefEq.projIota h1 h2' (get?_map_some _ h3) (declTypes_subst (F := Expr.instN a) (k := k) (substOp_instN a k) (fun ci h => Expr.instN_closed a _ 0 k (closed_instL_type hc h _) (Nat.zero_le k)) hd)
    (all_onPair1 (P := HasType env U Γ') (fun i p hp => ih i p hp k Γ' hs))
    (by
      have := ihl k Γ' hs
      rw [Expr.instN_apps, ← ltake_map] at this
      exact this)
    (fun hz p hp => by
      obtain ⟨q, hq, hq'⟩ := get?_map_inv hp
      rw [hq']
      exact ihz hz q hq k Γ' hs)

theorem sb_structEta {Γ : Ctx} {t : Expr} {S np c nf : Nat} {ls : List Level} {ps : List Expr}
    (_ : HasType env U Γ t (Expr.apps (.const S ls) ps))
    (h2 : Env.structLike env S = .some (np, (c, nf))) (h3 : List.length ps = np)
    (ih : SbT env U a A Γ0 Γ t (Expr.apps (.const S ls) ps)) :
    SbD env U a A Γ0 Γ t (Expr.apps (.const c ls) (ps ++ Expr.projs S t 0 nf)) := by
  intro k Γ' hs
  rw [Expr.instN_apps, List.map_append, Expr.projs_map (Expr.instN a k) (fun _ _ _ => rfl)]
  have h1 := ih k Γ' hs
  rw [Expr.instN_apps] at h1
  have h3' : List.length (List.map (Expr.instN a k) ps) = np := by rw [List.length_map]; exact h3
  exact IsDefEq.structEta h1 h2 h3'

theorem sb_litZero {Γ : Ctx} (h : natStd env = true) : SbD env U a A Γ0 Γ (.lit 0) (.const WK.natZero .nil) :=
  fun _ _ _ => IsDefEq.litZero h

theorem sb_litSucc {Γ : Ctx} {m : Nat} (h : natStd env = true) :
    SbD env U a A Γ0 Γ (.lit (m + 1)) (.app (.const WK.natSucc .nil) (.lit m)) :=
  fun _ _ _ => IsDefEq.litSucc h

theorem sb_strLit {Γ : Ctx} {s : List Nat} : SbD env U a A Γ0 Γ (.str s) (strExpand s) := by
  intro k Γ' _
  rw [Expr.instN_closed a (strExpand s) 0 k (strExpand_closed s) (Nat.zero_le k)]
  exact IsDefEq.strLit

theorem sb_quotLift (hc : Env.Closed env) {Γ : Ctx} {ls ls' : List Level} {α r β f h α' r' x : Expr} {ts ts' : List (Prod Expr Expr)} (hq : quotOn env = true)
    (hd : declTypes env WK.quotLift ls
      (.cons α (.cons r (.cons β (.cons f (.cons h
          (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons x .nil)))) .nil)))))) = .some ts)
    (hd' : declTypes env WK.quotMk ls' (.cons α' (.cons r' (.cons x .nil))) = .some ts')
    (_ : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → HasType env U Γ p.1 p.2)
    (ih : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → SbT env U a A Γ0 Γ p.1 p.2) :
    SbD env U a A Γ0 Γ
      (Expr.apps (.const WK.quotLift ls)
        (.cons α (.cons r (.cons β (.cons f (.cons h
          (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons x .nil)))) .nil)))))))
      (.app f x) :=
  fun k Γ' hs => IsDefEq.quotLift hq
    (declTypes_subst (F := Expr.instN a) (k := k) (substOp_instN a k) (fun ci h => Expr.instN_closed a _ 0 k (closed_instL_type hc h _) (Nat.zero_le k)) hd)
    (declTypes_subst (F := Expr.instN a) (k := k) (substOp_instN a k) (fun ci h => Expr.instN_closed a _ 0 k (closed_instL_type hc h _) (Nat.zero_le k)) hd')
    (all_onPair (P := HasType env U Γ') (fun i p hp => ih i p hp k Γ' hs))

theorem sb_quotInd (hc : Env.Closed env) {Γ : Ctx} {ls ls' : List Level} {α r β h α' r' x : Expr} {ts ts' : List (Prod Expr Expr)} (hq : quotOn env = true)
    (hd : declTypes env WK.quotInd ls
      (.cons α (.cons r (.cons β (.cons h
          (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons x .nil)))) .nil))))) = .some ts)
    (hd' : declTypes env WK.quotMk ls' (.cons α' (.cons r' (.cons x .nil))) = .some ts')
    (_ : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → HasType env U Γ p.1 p.2)
    (ih : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → SbT env U a A Γ0 Γ p.1 p.2) :
    SbD env U a A Γ0 Γ
      (Expr.apps (.const WK.quotInd ls)
        (.cons α (.cons r (.cons β (.cons h
          (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons x .nil)))) .nil))))))
      (.app h x) :=
  fun k Γ' hs => IsDefEq.quotInd hq
    (declTypes_subst (F := Expr.instN a) (k := k) (substOp_instN a k) (fun ci h => Expr.instN_closed a _ 0 k (closed_instL_type hc h _) (Nat.zero_le k)) hd)
    (declTypes_subst (F := Expr.instN a) (k := k) (substOp_instN a k) (fun ci h => Expr.instN_closed a _ 0 k (closed_instL_type hc h _) (Nat.zero_le k)) hd')
    (all_onPair (P := HasType env U Γ') (fun i p hp => ih i p hp k Γ' hs))

end

/-- Substitution for typing: in a closed environment, with `a : A` in
`Γ0`, a typing judgment under `x : A` (or `x : A := a`) at depth `k`
holds with `x` instantiated by `a`. -/
theorem HasType.subst {env : Env} {U : Nat} (hc : Env.Closed env) {a A : Expr} {Γ0 : Ctx}
    (ha : HasType env U Γ0 a A) {Γ : Ctx} {e T : Expr} (h : HasType env U Γ e T) : SbT env U a A Γ0 Γ e T :=
  @HasType.rec env U (fun Γ e T _ => SbT env U a A Γ0 Γ e T) (fun Γ x y _ => SbD env U a A Γ0 Γ x y)
    (@sb_bvar env U a A Γ0 hc ha) (@sb_sort env U a A Γ0) (@sb_const env U a A Γ0 hc) (@sb_app env U a A Γ0)
    (@sb_lam env U a A Γ0) (@sb_pi env U a A Γ0) (@sb_letE env U a A Γ0) (@sb_lit env U a A Γ0)
    (@sb_proj env U a A Γ0 hc) (@sb_str env U a A Γ0) (@sb_conv env U a A Γ0)
    (@sb_refl env U a A Γ0) (@sb_symm env U a A Γ0) (@sb_trans env U a A Γ0) (@sb_dsort env U a A Γ0)
    (@sb_dconst env U a A Γ0) (@sb_dapp env U a A Γ0) (@sb_dlam env U a A Γ0) (@sb_dpi env U a A Γ0)
    (@sb_beta env U a A Γ0) (@sb_zeta env U a A Γ0) (@sb_zetaDelta env U a A Γ0) (@sb_delta env U a A Γ0 hc)
    (@sb_eta env U a A Γ0) (@sb_proofIrrel env U a A Γ0) (@sb_dproj env U a A Γ0) (@sb_iota env U a A Γ0 hc)
    (@sb_projIota env U a A Γ0 hc) (@sb_structEta env U a A Γ0) (@sb_litZero env U a A Γ0)
    (@sb_litSucc env U a A Γ0) (@sb_strLit env U a A Γ0) (@sb_quotLift env U a A Γ0 hc)
    (@sb_quotInd env U a A Γ0 hc) Γ e T h

/-- Substitution for definitional equality. -/
theorem IsDefEq.subst {env : Env} {U : Nat} (hc : Env.Closed env) {a A : Expr} {Γ0 : Ctx}
    (ha : HasType env U Γ0 a A) {Γ : Ctx} {x y : Expr} (h : IsDefEq env U Γ x y) : SbD env U a A Γ0 Γ x y :=
  @IsDefEq.rec env U (fun Γ e T _ => SbT env U a A Γ0 Γ e T) (fun Γ x y _ => SbD env U a A Γ0 Γ x y)
    (@sb_bvar env U a A Γ0 hc ha) (@sb_sort env U a A Γ0) (@sb_const env U a A Γ0 hc) (@sb_app env U a A Γ0)
    (@sb_lam env U a A Γ0) (@sb_pi env U a A Γ0) (@sb_letE env U a A Γ0) (@sb_lit env U a A Γ0)
    (@sb_proj env U a A Γ0 hc) (@sb_str env U a A Γ0) (@sb_conv env U a A Γ0)
    (@sb_refl env U a A Γ0) (@sb_symm env U a A Γ0) (@sb_trans env U a A Γ0) (@sb_dsort env U a A Γ0)
    (@sb_dconst env U a A Γ0) (@sb_dapp env U a A Γ0) (@sb_dlam env U a A Γ0) (@sb_dpi env U a A Γ0)
    (@sb_beta env U a A Γ0) (@sb_zeta env U a A Γ0) (@sb_zetaDelta env U a A Γ0) (@sb_delta env U a A Γ0 hc)
    (@sb_eta env U a A Γ0) (@sb_proofIrrel env U a A Γ0) (@sb_dproj env U a A Γ0) (@sb_iota env U a A Γ0 hc)
    (@sb_projIota env U a A Γ0 hc) (@sb_structEta env U a A Γ0) (@sb_litZero env U a A Γ0)
    (@sb_litSucc env U a A Γ0) (@sb_strLit env U a A Γ0) (@sb_quotLift env U a A Γ0 hc)
    (@sb_quotInd env U a A Γ0 hc) Γ x y h

/-- The common case: `b : B` under `x : A`, and `a : A`, give
`b[a] : B[a]`. -/
theorem HasType.subst1 {env : Env} {U : Nat} (hc : Env.Closed env) {Γ : Ctx} {a A b B : Expr}
    (hb : HasType env U (LocalDecl.mk A .none :: Γ) b B) (ha : HasType env U Γ a A) :
    HasType env U Γ (Expr.inst b a) (Expr.inst B a) :=
  HasType.subst hc ha hb 0 Γ CtxInst.base

theorem IsDefEq.subst1 {env : Env} {U : Nat} (hc : Env.Closed env) {Γ : Ctx} {a A x y : Expr}
    (h : IsDefEq env U (LocalDecl.mk A .none :: Γ) x y) (ha : HasType env U Γ a A) :
    IsDefEq env U Γ (Expr.inst x a) (Expr.inst y a) :=
  IsDefEq.subst hc ha h 0 Γ CtxInst.base

/-- Substitution under a context suffix: `Δ ++ (x : A) :: Γ ⊢ b : B` and
`Γ ⊢ a : A` give `Δ[a] ++ Γ ⊢ b[|Δ| := a] : B[|Δ| := a]`. -/
theorem HasType.subst_suffix {env : Env} {U : Nat} (hc : Env.Closed env) {Δ Γ : Ctx} {a A b B : Expr}
    (hb : HasType env U (Δ ++ LocalDecl.mk A .none :: Γ) b B) (ha : HasType env U Γ a A) :
    HasType env U (instCtxN a Δ ++ Γ) (Expr.instN a (List.length Δ) b) (Expr.instN a (List.length Δ) B) :=
  HasType.subst hc ha hb _ _ (CtxInst.suffix a A Γ Δ)

/-- A `let`-bound local can be replaced by its value. -/
theorem HasType.subst1_let {env : Env} {U : Nat} (hc : Env.Closed env) {Γ : Ctx} {a A b B : Expr}
    (hb : HasType env U (LocalDecl.mk A (.some a) :: Γ) b B) (ha : HasType env U Γ a A) :
    HasType env U Γ (Expr.inst b a) (Expr.inst B a) :=
  HasType.subst hc ha hb 0 Γ CtxInst.baseLet

/-! ## Universe instantiation -/

def LocalDecl.instL (ls : List Level) (d : LocalDecl) : LocalDecl :=
  LocalDecl.mk (Expr.instL ls d.type) (Option.map (Expr.instL ls) d.val)

/-- A context with its universe parameters instantiated. -/
def instCtx (ls : List Level) (Γ : Ctx) : Ctx := List.map (LocalDecl.instL ls) Γ

/-- The hypothesis of `HasType.instL` (see the module documentation):
when a projection's structure instance is not a proposition before
instantiating the universe parameters by `ls` but is one after, the field
types the `proj` rule then checks are propositions in the instantiated
context. Everything else about universe instantiation holds
unconditionally. -/
def ProjTyInstOK (env : Env) (U U' : Nat) (ls : List Level) : Prop :=
  ∀ (Γ : Ctx) (e : Expr) (S i np c : Nat) (r : Bool) (us : List Level) (ps : List Expr) (ci : ConstInfo)
    (l : Level) (t T : Expr) (needs : List Expr),
    HasType env U Γ e (Expr.apps (.const S us) ps) →
    Env.structInfo env S = .some (np, (c, r)) → Env.find env c = .some ci → List.length ps = np →
    instParams (Expr.instL us ci.type) ps = .some t → projWalk S e 0 i t = .some (T, needs) →
    HasType env U Γ (Expr.apps (.const S us) ps) (.sort l) →
    Level.alwaysZero l = false → Level.alwaysZero (Level.inst ls l) = true →
    ∀ (k : Nat) (A : Expr), List.get? needs k = .some A →
      HasType env U' (instCtx ls Γ) (Expr.instL ls A) (.sort .zero)

/-- The same for the redexes of `IsDefEq.projIota`: when the structure is
a proposition only after instantiation, so is the projected field's
declared type. -/
def ProjRedInstOK (env : Env) (U U' : Nat) (ls : List Level) : Prop :=
  ∀ (Γ : Ctx) (S i c np nf : Nat) (us : List Level) (args : List Expr) (ts : List (Prod Expr Expr)) (l : Level),
    Env.ctorOf env c = .some (S, (np, nf)) → declTypes env c us args = .some ts →
    (∀ (i : Nat) (p : Prod Expr Expr), List.get? ts i = .some p → HasType env U Γ p.1 p.2) →
    HasType env U Γ (Expr.apps (.const S us) (ltake np args)) (.sort l) →
    Level.alwaysZero l = false → Level.alwaysZero (Level.inst ls l) = true →
    ∀ (p : Prod Expr Expr), List.get? ts (np + i) = .some p →
      HasType env U' (instCtx ls Γ) (Expr.instL ls p.2) (.sort .zero)

/-- Both hypotheses on projections. -/
def ProjInstOK (env : Env) (U U' : Nat) (ls : List Level) : Prop :=
  ProjTyInstOK env U U' ls ∧ ProjRedInstOK env U U' ls

section
variable {env : Env} {U U' : Nat} {ls : List Level}

/-- The universe instantiation property of a typing judgment. -/
def IlT (env : Env) (U' : Nat) (ls : List Level) (Γ : Ctx) (e T : Expr) : Prop :=
  HasType env U' (instCtx ls Γ) (Expr.instL ls e) (Expr.instL ls T)

/-- The universe instantiation property of a definitional equality. -/
def IlD (env : Env) (U' : Nat) (ls : List Level) (Γ : Ctx) (a b : Expr) : Prop :=
  IsDefEq env U' (instCtx ls Γ) (Expr.instL ls a) (Expr.instL ls b)

theorem il_bvar {Γ : Ctx} {i : Nat} {d : LocalDecl} (h : List.get? Γ i = .some d) :
    IlT env U' ls Γ (.bvar i) (Expr.liftN (i + 1) 0 d.type) := by
  show HasType env U' (instCtx ls Γ) (.bvar i) (Expr.instL ls (Expr.liftN (i + 1) 0 d.type))
  rw [Expr.instL_liftN]
  exact HasType.bvar (get?_map_some (LocalDecl.instL ls) h)

theorem il_sort (hls : Level.allWf U' ls = true) {Γ : Ctx} {l : Level} (_ : Level.wf U l = true) :
    IlT env U' ls Γ (.sort l) (.sort (.succ l)) :=
  HasType.sort (Level.wf_inst hls l)

theorem il_const (hls : Level.allWf U' ls = true) {Γ : Ctx} {c : Nat} {us : List Level} {ci : ConstInfo}
    (h1 : Env.find env c = .some ci) (h2 : List.length us = ci.lparams) (_ : Level.allWf U us = true) :
    IlT env U' ls Γ (.const c us) (Expr.instL us ci.type) := by
  show HasType env U' (instCtx ls Γ) (.const c (List.map (Level.inst ls) us)) (Expr.instL ls (Expr.instL us ci.type))
  rw [Expr.instL_instL]
  have h2' : List.length (List.map (Level.inst ls) us) = ci.lparams := by rw [List.length_map]; exact h2
  exact HasType.const h1 h2' (Level.allWf_inst hls us)

theorem il_app {Γ : Ctx} {f a A B : Expr} (_ : HasType env U Γ f (.pi A B)) (_ : HasType env U Γ a A)
    (ihf : IlT env U' ls Γ f (.pi A B)) (iha : IlT env U' ls Γ a A) :
    IlT env U' ls Γ (.app f a) (Expr.inst B a) := by
  show HasType env U' (instCtx ls Γ) (.app (Expr.instL ls f) (Expr.instL ls a)) (Expr.instL ls (Expr.instN a 0 B))
  rw [Expr.instL_instN]
  exact HasType.app ihf iha

theorem il_lam {Γ : Ctx} {A b B : Expr} {u : Level}
    (_ : HasType env U Γ A (.sort u)) (_ : HasType env U (LocalDecl.mk A .none :: Γ) b B)
    (ihA : IlT env U' ls Γ A (.sort u)) (ihb : IlT env U' ls (LocalDecl.mk A .none :: Γ) b B) :
    IlT env U' ls Γ (.lam A b) (.pi A B) :=
  HasType.lam ihA ihb

theorem il_pi {Γ : Ctx} {A B : Expr} {u v : Level}
    (_ : HasType env U Γ A (.sort u)) (_ : HasType env U (LocalDecl.mk A .none :: Γ) B (.sort v))
    (ihA : IlT env U' ls Γ A (.sort u)) (ihB : IlT env U' ls (LocalDecl.mk A .none :: Γ) B (.sort v)) :
    IlT env U' ls Γ (.pi A B) (.sort (.imax u v)) :=
  HasType.pi ihA ihB

theorem il_letE {Γ : Ctx} {T v b B : Expr} {u : Level}
    (_ : HasType env U Γ T (.sort u)) (_ : HasType env U Γ v T)
    (_ : HasType env U (LocalDecl.mk T (.some v) :: Γ) b B)
    (ihT : IlT env U' ls Γ T (.sort u)) (ihv : IlT env U' ls Γ v T)
    (ihb : IlT env U' ls (LocalDecl.mk T (.some v) :: Γ) b B) :
    IlT env U' ls Γ (.letE T v b) (Expr.inst B v) := by
  show HasType env U' (instCtx ls Γ) (.letE (Expr.instL ls T) (Expr.instL ls v) (Expr.instL ls b))
    (Expr.instL ls (Expr.instN v 0 B))
  rw [Expr.instL_instN]
  exact HasType.letE ihT ihv ihb

theorem il_lit {Γ : Ctx} {m : Nat} (h : natStd env = true) : IlT env U' ls Γ (.lit m) (.const WK.nat .nil) :=
  HasType.lit h

theorem il_proj (hP : ProjInstOK env U U' ls) {Γ : Ctx} {e : Expr} {S i np c : Nat} {r : Bool}
    {us : List Level} {ps : List Expr} {ci : ConstInfo} {l : Level} {t T : Expr} {needs : List Expr}
    (he : HasType env U Γ e (Expr.apps (.const S us) ps))
    (hS : Env.structInfo env S = .some (np, (c, r))) (hci : Env.find env c = .some ci)
    (hlen : List.length ps = np)
    (hip : instParams (Expr.instL us ci.type) ps = .some t)
    (hpw : projWalk S e 0 i t = .some (T, needs))
    (hty : HasType env U Γ (Expr.apps (.const S us) ps) (.sort l))
    (_ : Level.alwaysZero l = true → ∀ (k : Nat) (A : Expr), List.get? needs k = .some A →
      HasType env U Γ A (.sort .zero))
    (ihe : IlT env U' ls Γ e (Expr.apps (.const S us) ps))
    (ihty : IlT env U' ls Γ (Expr.apps (.const S us) ps) (.sort l))
    (ihn : ∀ (_ : Level.alwaysZero l = true) (k : Nat) (A : Expr) (_ : List.get? needs k = .some A),
      IlT env U' ls Γ A (.sort .zero)) :
    IlT env U' ls Γ (.proj S i e) T := by
  show HasType env U' (instCtx ls Γ) (.proj S i (Expr.instL ls e)) (Expr.instL ls T)
  have h1 : HasType env U' (instCtx ls Γ) (Expr.instL ls e)
      (Expr.apps (.const S (List.map (Level.inst ls) us)) (List.map (Expr.instL ls) ps)) := by
    have := ihe
    unfold IlT at this
    rw [Expr.instL_apps] at this
    exact this
  have h2 : instParams (Expr.instL (List.map (Level.inst ls) us) ci.type) (List.map (Expr.instL ls) ps) =
      .some (Expr.instL ls t) := by
    have h0 : instParams (Expr.instL ls (Expr.instL us ci.type)) (List.map (Expr.instL ls) ps) =
        .some (Expr.instL ls t) := instParams_subst (substOp_instL ls 0) ps _ t hip
    rw [Expr.instL_instL] at h0
    exact h0
  have h3 : projWalk S (Expr.instL ls e) 0 i (Expr.instL ls t) = .some (Expr.instL ls T, List.map (Expr.instL ls) needs) :=
    projWalk_subst (substOp_instL ls 0) S e i 0 t T needs hpw
  have h4 : HasType env U' (instCtx ls Γ) (Expr.apps (.const S (List.map (Level.inst ls) us))
      (List.map (Expr.instL ls) ps)) (.sort (Level.inst ls l)) := by
    have := ihty
    unfold IlT at this
    rw [Expr.instL_apps] at this
    exact this
  have hlen' : List.length (List.map (Expr.instL ls) ps) = np := by rw [List.length_map]; exact hlen
  exact HasType.proj h1 hS hci hlen' h2 h3 h4 (fun hz k' A' hk' => by
    obtain ⟨A, hA, hA'⟩ := get?_map_inv hk'
    rw [hA']
    cases hl : Level.alwaysZero l with
    | true => exact ihn hl k' A hA
    | false => exact hP.1 Γ e S i np c r us ps ci l t T needs he hS hci hlen hip hpw hty hl hz k' A hA)

theorem il_str {Γ : Ctx} {s : List Nat} {T : Expr}
    (_ : HasType env U Γ (strExpand s) T) (ih : IlT env U' ls Γ (strExpand s) T) : IlT env U' ls Γ (.str s) T := by
  have := ih
  unfold IlT at this
  rw [strExpand_instL] at this
  exact HasType.str this

theorem il_conv {Γ : Ctx} {e A B : Expr} (_ : HasType env U Γ e A) (_ : IsDefEq env U Γ A B)
    (ih1 : IlT env U' ls Γ e A) (ih2 : IlD env U' ls Γ A B) : IlT env U' ls Γ e B :=
  HasType.conv ih1 ih2

theorem il_refl {Γ : Ctx} (e : Expr) : IlD env U' ls Γ e e := IsDefEq.refl _
theorem il_symm {Γ : Ctx} {a b : Expr} (_ : IsDefEq env U Γ a b) (ih : IlD env U' ls Γ a b) : IlD env U' ls Γ b a :=
  IsDefEq.symm ih
theorem il_trans {Γ : Ctx} {a b c : Expr} (_ : IsDefEq env U Γ a b) (_ : IsDefEq env U Γ b c)
    (ih1 : IlD env U' ls Γ a b) (ih2 : IlD env U' ls Γ b c) : IlD env U' ls Γ a c := IsDefEq.trans ih1 ih2
theorem il_dsort {Γ : Ctx} {l l' : Level} (h : Level.Equiv l l') : IlD env U' ls Γ (.sort l) (.sort l') :=
  IsDefEq.sort (Level.equiv_inst ls h)
theorem il_dconst {Γ : Ctx} {c : Nat} {us us' : List Level} (h : Level.Equivs us us') :
    IlD env U' ls Γ (.const c us) (.const c us') := IsDefEq.const (Level.equivs_inst ls h)
theorem il_dapp {Γ : Ctx} {f g a b : Expr} (_ : IsDefEq env U Γ f g) (_ : IsDefEq env U Γ a b)
    (ih1 : IlD env U' ls Γ f g) (ih2 : IlD env U' ls Γ a b) : IlD env U' ls Γ (.app f a) (.app g b) :=
  IsDefEq.app ih1 ih2
theorem il_dlam {Γ : Ctx} {A A' b b' : Expr} (_ : IsDefEq env U Γ A A')
    (_ : IsDefEq env U (LocalDecl.mk A .none :: Γ) b b')
    (ih1 : IlD env U' ls Γ A A') (ih2 : IlD env U' ls (LocalDecl.mk A .none :: Γ) b b') :
    IlD env U' ls Γ (.lam A b) (.lam A' b') := IsDefEq.lam ih1 ih2
theorem il_dpi {Γ : Ctx} {A A' B B' : Expr} (_ : IsDefEq env U Γ A A')
    (_ : IsDefEq env U (LocalDecl.mk A .none :: Γ) B B')
    (ih1 : IlD env U' ls Γ A A') (ih2 : IlD env U' ls (LocalDecl.mk A .none :: Γ) B B') :
    IlD env U' ls Γ (.pi A B) (.pi A' B') := IsDefEq.pi ih1 ih2
theorem il_beta {Γ : Ctx} {A b a : Expr} (_ : HasType env U Γ a A) (ih : IlT env U' ls Γ a A) :
    IlD env U' ls Γ (.app (.lam A b) a) (Expr.inst b a) := by
  show IsDefEq env U' (instCtx ls Γ) (.app (.lam (Expr.instL ls A) (Expr.instL ls b)) (Expr.instL ls a))
    (Expr.instL ls (Expr.instN a 0 b))
  rw [Expr.instL_instN]
  exact IsDefEq.beta ih
theorem il_zeta {Γ : Ctx} {T v b : Expr} : IlD env U' ls Γ (.letE T v b) (Expr.inst b v) := by
  show IsDefEq env U' (instCtx ls Γ) (.letE (Expr.instL ls T) (Expr.instL ls v) (Expr.instL ls b))
    (Expr.instL ls (Expr.instN v 0 b))
  rw [Expr.instL_instN]
  exact IsDefEq.zeta
theorem il_zetaDelta {Γ : Ctx} {i : Nat} {T v : Expr} (h : List.get? Γ i = .some (LocalDecl.mk T (.some v))) :
    IlD env U' ls Γ (.bvar i) (Expr.liftN (i + 1) 0 v) := by
  show IsDefEq env U' (instCtx ls Γ) (.bvar i) (Expr.instL ls (Expr.liftN (i + 1) 0 v))
  rw [Expr.instL_liftN]
  exact IsDefEq.zetaDelta (get?_map_some (LocalDecl.instL ls) h)
theorem il_delta {Γ : Ctx} {c : Nat} {us : List Level} {ci : ConstInfo} {v : Expr}
    (h1 : Env.find env c = .some ci) (h2 : ci.value = .some v) (h3 : List.length us = ci.lparams) :
    IlD env U' ls Γ (.const c us) (Expr.instL us v) := by
  show IsDefEq env U' (instCtx ls Γ) (.const c (List.map (Level.inst ls) us)) (Expr.instL ls (Expr.instL us v))
  rw [Expr.instL_instL]
  have h3' : List.length (List.map (Level.inst ls) us) = ci.lparams := by rw [List.length_map]; exact h3
  exact IsDefEq.delta h1 h2 h3'
theorem il_eta {Γ : Ctx} {f A B : Expr} (_ : HasType env U Γ f (.pi A B)) (ih : IlT env U' ls Γ f (.pi A B)) :
    IlD env U' ls Γ (.lam A (.app (Expr.liftN 1 0 f) (.bvar 0))) f := by
  show IsDefEq env U' (instCtx ls Γ) (.lam (Expr.instL ls A) (.app (Expr.instL ls (Expr.liftN 1 0 f)) (.bvar 0)))
    (Expr.instL ls f)
  rw [Expr.instL_liftN]
  exact IsDefEq.eta ih
theorem il_proofIrrel {Γ : Ctx} {p h h' : Expr}
    (_ : HasType env U Γ p (.sort .zero)) (_ : HasType env U Γ h p) (_ : HasType env U Γ h' p)
    (ihp : IlT env U' ls Γ p (.sort .zero)) (ih1 : IlT env U' ls Γ h p) (ih2 : IlT env U' ls Γ h' p) :
    IlD env U' ls Γ h h' := IsDefEq.proofIrrel ihp ih1 ih2
theorem il_dproj {Γ : Ctx} {s i : Nat} {e e' : Expr} (_ : IsDefEq env U Γ e e') (ih : IlD env U' ls Γ e e') :
    IlD env U' ls Γ (.proj s i e) (.proj s i e') := IsDefEq.proj ih

theorem instL_redex (ls : List Level) (c kc : Nat) (us us' : List Level) (args cargs : List Expr) :
    Expr.instL ls (.app (Expr.apps (.const c us) args) (Expr.apps (.const kc us') cargs)) =
      .app (Expr.apps (.const c (List.map (Level.inst ls) us)) (List.map (Expr.instL ls) args))
        (Expr.apps (.const kc (List.map (Level.inst ls) us')) (List.map (Expr.instL ls) cargs)) := by
  show Expr.app (Expr.instL ls (Expr.apps (.const c us) args)) (Expr.instL ls (Expr.apps (.const kc us') cargs)) = _
  rw [Expr.instL_apps, Expr.instL_apps]
  rfl

theorem il_iota {Γ : Ctx} {c kc : Nat} {us us' : List Level} {ci : ConstInfo}
    {ri : RecInfo} {rule : RecRule} {args cargs : List Expr} {ts ts' : List (Prod Expr Expr)}
    (h1 : Env.find env c = .some ci) (h2 : ci.kind = .recursor ri) (h3 : List.length us = ci.lparams)
    (h4 : List.length args = ri.nparams + ri.nmotives + ri.nminors + ri.nindices)
    (h5 : findRule ri.rules kc = .some rule) (h6 : List.length cargs = rule.nparams + rule.nfields)
    (hd : declTypes env c us (args ++ .cons (Expr.apps (.const kc us') cargs) .nil) = .some ts)
    (hd' : declTypes env kc us' cargs = .some ts')
    (_ : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → HasType env U Γ p.1 p.2)
    (ih : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → IlT env U' ls Γ p.1 p.2) :
    IlD env U' ls Γ (.app (Expr.apps (.const c us) args) (Expr.apps (.const kc us') cargs))
      (Expr.apps (Expr.instL us rule.rhs) (iotaArgs ri rule.nparams args cargs)) := by
  unfold IlD
  rw [instL_redex, Expr.instL_apps, Expr.instL_instL, ← iotaArgs_map]
  have h3' : List.length (List.map (Level.inst ls) us) = ci.lparams := by rw [List.length_map]; exact h3
  have h4' : List.length (List.map (Expr.instL ls) args) = ri.nparams + ri.nmotives + ri.nminors + ri.nindices := by
    rw [List.length_map]; exact h4
  have h6' : List.length (List.map (Expr.instL ls) cargs) = rule.nparams + rule.nfields := by
    rw [List.length_map]; exact h6
  have e2 : List.map (Expr.instL ls) (.cons (Expr.apps (.const kc us') cargs) .nil) =
      .cons (Expr.apps (.const kc (List.map (Level.inst ls) us')) (List.map (Expr.instL ls) cargs)) .nil := by
    show List.cons (Expr.instL ls (Expr.apps (.const kc us') cargs)) .nil = _
    rw [Expr.instL_apps]
    rfl
  have d1 := (declTypes_instL ls hd)
  rw [List.map_append, e2] at d1
  exact IsDefEq.iota h1 h2 h3' h4' h5 h6' d1 (declTypes_instL ls hd')
    (all_onPair (fun i p hp => ih i p hp))

theorem il_projIota (hP : ProjInstOK env U U' ls) {Γ : Ctx} {S i c np nf : Nat} {us : List Level} {args : List Expr} {a : Expr} {ts : List (Prod Expr Expr)} {l : Level}
    (h1 : Env.ctorOf env c = .some (S, (np, nf))) (h2 : List.length args = np + nf)
    (h3 : List.get? args (np + i) = .some a)
    (hd : declTypes env c us args = .some ts)
    (hall : ∀ (i : Nat) (p : Prod Expr Expr), List.get? ts i = .some p → HasType env U Γ p.1 p.2)
    (hlt : HasType env U Γ (Expr.apps (.const S us) (ltake np args)) (.sort l))
    (_ : Level.alwaysZero l = true → ∀ (p : Prod Expr Expr), List.get? ts (np + i) = .some p → HasType env U Γ p.2 (.sort .zero))
    (ih : ∀ (i : Nat) (p : Prod Expr Expr), List.get? ts i = .some p → IlT env U' ls Γ p.1 p.2)
    (ihl : IlT env U' ls Γ (Expr.apps (.const S us) (ltake np args)) (.sort l))
    (ihz : ∀ (_ : Level.alwaysZero l = true) (p : Prod Expr Expr) (_ : List.get? ts (np + i) = .some p), IlT env U' ls Γ p.2 (.sort .zero)) :
    IlD env U' ls Γ (.proj S i (Expr.apps (.const c us) args)) a := by
  have e : Expr.instL ls (.proj S i (Expr.apps (.const c us) args)) =
      .proj S i (Expr.apps (.const c (List.map (Level.inst ls) us)) (List.map (Expr.instL ls) args)) := by
    show Expr.proj S i (Expr.instL ls (Expr.apps (.const c us) args)) = _
    rw [Expr.instL_apps]
    rfl
  unfold IlD
  rw [e]
  have h2' : List.length (List.map (Expr.instL ls) args) = np + nf := by rw [List.length_map]; exact h2
  exact IsDefEq.projIota h1 h2' (get?_map_some _ h3) (declTypes_instL ls hd) (all_onPair1 (P := HasType env U' (instCtx ls Γ)) (fun i p hp => ih i p hp))
    (l := Level.inst ls l)
    (by
      have := ihl
      unfold IlT at this
      rw [Expr.instL_apps, ← ltake_map] at this
      exact this)
    (fun hz p hp => by
      obtain ⟨q, hq, hq'⟩ := get?_map_inv hp
      rw [hq']
      cases hl : Level.alwaysZero l with
      | true => exact ihz hl q hq
      | false => exact hP.2 Γ S i c np nf us args ts l h1 hd hall hlt hl hz q hq)

theorem il_structEta {Γ : Ctx} {t : Expr} {S np c nf : Nat} {us : List Level} {ps : List Expr}
    (_ : HasType env U Γ t (Expr.apps (.const S us) ps))
    (h2 : Env.structLike env S = .some (np, (c, nf))) (h3 : List.length ps = np)
    (ih : IlT env U' ls Γ t (Expr.apps (.const S us) ps)) :
    IlD env U' ls Γ t (Expr.apps (.const c us) (ps ++ Expr.projs S t 0 nf)) := by
  unfold IlD
  rw [Expr.instL_apps, List.map_append, Expr.projs_map (Expr.instL ls) (fun _ _ _ => rfl)]
  have h1 := ih
  unfold IlT at h1
  rw [Expr.instL_apps] at h1
  have h3' : List.length (List.map (Expr.instL ls) ps) = np := by rw [List.length_map]; exact h3
  exact IsDefEq.structEta h1 h2 h3'

theorem il_litZero {Γ : Ctx} (h : natStd env = true) : IlD env U' ls Γ (.lit 0) (.const WK.natZero .nil) :=
  IsDefEq.litZero h
theorem il_litSucc {Γ : Ctx} {m : Nat} (h : natStd env = true) :
    IlD env U' ls Γ (.lit (m + 1)) (.app (.const WK.natSucc .nil) (.lit m)) := IsDefEq.litSucc h
theorem il_strLit {Γ : Ctx} {s : List Nat} : IlD env U' ls Γ (.str s) (strExpand s) := by
  unfold IlD
  rw [strExpand_instL]
  exact IsDefEq.strLit
theorem il_quotLift {Γ : Ctx} {us us' : List Level} {α r β f h α' r' a : Expr} {ts ts' : List (Prod Expr Expr)} (hq : quotOn env = true)
    (hd : declTypes env WK.quotLift us
      (.cons α (.cons r (.cons β (.cons f (.cons h
          (.cons (Expr.apps (.const WK.quotMk us') (.cons α' (.cons r' (.cons a .nil)))) .nil)))))) = .some ts)
    (hd' : declTypes env WK.quotMk us' (.cons α' (.cons r' (.cons a .nil))) = .some ts')
    (_ : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → HasType env U Γ p.1 p.2)
    (ih : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → IlT env U' ls Γ p.1 p.2) :
    IlD env U' ls Γ
      (Expr.apps (.const WK.quotLift us)
        (.cons α (.cons r (.cons β (.cons f (.cons h
          (.cons (Expr.apps (.const WK.quotMk us') (.cons α' (.cons r' (.cons a .nil)))) .nil)))))))
      (.app f a) :=
  IsDefEq.quotLift hq (declTypes_instL ls hd) (declTypes_instL ls hd') (all_onPair (fun i p hp => ih i p hp))
theorem il_quotInd {Γ : Ctx} {us us' : List Level} {α r β h α' r' a : Expr} {ts ts' : List (Prod Expr Expr)} (hq : quotOn env = true)
    (hd : declTypes env WK.quotInd us
      (.cons α (.cons r (.cons β (.cons h
          (.cons (Expr.apps (.const WK.quotMk us') (.cons α' (.cons r' (.cons a .nil)))) .nil))))) = .some ts)
    (hd' : declTypes env WK.quotMk us' (.cons α' (.cons r' (.cons a .nil))) = .some ts')
    (_ : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → HasType env U Γ p.1 p.2)
    (ih : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → IlT env U' ls Γ p.1 p.2) :
    IlD env U' ls Γ
      (Expr.apps (.const WK.quotInd us)
        (.cons α (.cons r (.cons β (.cons h
          (.cons (Expr.apps (.const WK.quotMk us') (.cons α' (.cons r' (.cons a .nil)))) .nil))))))
      (.app h a) :=
  IsDefEq.quotInd hq (declTypes_instL ls hd) (declTypes_instL ls hd') (all_onPair (fun i p hp => ih i p hp))

end

/-- Universe instantiation for typing: a judgment with `U` universe
parameters holds with them instantiated by levels well formed for `U'`,
given `ProjInstOK` (the `proj` rule's proposition check, see the module
documentation). -/
theorem HasType.instL {env : Env} {U U' : Nat} {ls : List Level} (hls : Level.allWf U' ls = true)
    (hP : ProjInstOK env U U' ls) {Γ : Ctx} {e T : Expr} (h : HasType env U Γ e T) :
    HasType env U' (instCtx ls Γ) (Expr.instL ls e) (Expr.instL ls T) :=
  @HasType.rec env U (fun Γ e T _ => IlT env U' ls Γ e T) (fun Γ a b _ => IlD env U' ls Γ a b)
    (@il_bvar env U' ls) (@il_sort env U U' ls hls) (@il_const env U U' ls hls) (@il_app env U U' ls)
    (@il_lam env U U' ls) (@il_pi env U U' ls) (@il_letE env U U' ls) (@il_lit env U' ls)
    (@il_proj env U U' ls hP) (@il_str env U U' ls) (@il_conv env U U' ls)
    (@il_refl env U' ls) (@il_symm env U U' ls) (@il_trans env U U' ls) (@il_dsort env U' ls)
    (@il_dconst env U' ls) (@il_dapp env U U' ls) (@il_dlam env U U' ls) (@il_dpi env U U' ls)
    (@il_beta env U U' ls) (@il_zeta env U' ls) (@il_zetaDelta env U' ls) (@il_delta env U' ls)
    (@il_eta env U U' ls) (@il_proofIrrel env U U' ls) (@il_dproj env U U' ls) (@il_iota env U U' ls)
    (@il_projIota env U U' ls hP) (@il_structEta env U U' ls) (@il_litZero env U' ls) (@il_litSucc env U' ls)
    (@il_strLit env U' ls) (@il_quotLift env U U' ls) (@il_quotInd env U U' ls) Γ e T h

/-- Universe instantiation for definitional equality. -/
theorem IsDefEq.instL {env : Env} {U U' : Nat} {ls : List Level} (hls : Level.allWf U' ls = true)
    (hP : ProjInstOK env U U' ls) {Γ : Ctx} {a b : Expr} (h : IsDefEq env U Γ a b) :
    IsDefEq env U' (instCtx ls Γ) (Expr.instL ls a) (Expr.instL ls b) :=
  @IsDefEq.rec env U (fun Γ e T _ => IlT env U' ls Γ e T) (fun Γ a b _ => IlD env U' ls Γ a b)
    (@il_bvar env U' ls) (@il_sort env U U' ls hls) (@il_const env U U' ls hls) (@il_app env U U' ls)
    (@il_lam env U U' ls) (@il_pi env U U' ls) (@il_letE env U U' ls) (@il_lit env U' ls)
    (@il_proj env U U' ls hP) (@il_str env U U' ls) (@il_conv env U U' ls)
    (@il_refl env U' ls) (@il_symm env U U' ls) (@il_trans env U U' ls) (@il_dsort env U' ls)
    (@il_dconst env U' ls) (@il_dapp env U U' ls) (@il_dlam env U U' ls) (@il_dpi env U U' ls)
    (@il_beta env U U' ls) (@il_zeta env U' ls) (@il_zetaDelta env U' ls) (@il_delta env U' ls)
    (@il_eta env U U' ls) (@il_proofIrrel env U U' ls) (@il_dproj env U U' ls) (@il_iota env U U' ls)
    (@il_projIota env U U' ls hP) (@il_structEta env U U' ls) (@il_litZero env U' ls) (@il_litSucc env U' ls)
    (@il_strLit env U' ls) (@il_quotLift env U U' ls) (@il_quotInd env U U' ls) Γ a b h

end Selfcheck
