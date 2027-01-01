/-!
# Weakening

Two weakening lemmas for the judgment of `Typing.lean`:

* **Context weakening** (`HasType.weaken`, `IsDefEq.weaken`): a judgment
  in `Γ` still holds, lifted, in any context that inserts `n` locals at
  depth `k` (`CtxLift n k Γ Γ'`: the `k` innermost locals of `Γ` lifted
  over the new ones, then any `n` locals, then the rest of `Γ`).
* **Environment weakening** (`HasType.extend`, `IsDefEq.extend`): a
  judgment in `env` still holds in any environment that finds every
  constant `env` finds, with the same information (`Env.Extends`).

Context weakening needs the environment to be closed (`Env.Closed`): the
types, values and iota right-hand sides of constants have no loose bound
variable. Without it the lemma is false: a constant whose type is
`bvar 0` has that type in `[A]`, but not `bvar 1` in `[B, A]`. Every
constant a valid replay adds is closed in that sense (the declarations'
types and values are typed in the empty context), but this file does not
prove that (see `selfcheck/README.md`).

Both judgments are mutually inductive and Basalt's `induction` tactic
does not handle mutual families, so each lemma is one theorem per rule
(`wk_*`), assembled with the recursors `HasType.rec`/`IsDefEq.rec`.
-/

import Selfcheck.Subst

namespace Selfcheck

/-! ## Lists -/

theorem get?_append_length {α : Type} : (xs ys : List α) → (i : Nat) →
    List.get? (xs ++ ys) (i + List.length xs) = List.get? ys i := by
  intro xs
  induction xs with
  | nil => intro ys i; rfl
  | cons x xs ih => intro ys i; exact ih ys i

theorem get?_map_inv {α β : Type} {f : α → β} {l : List α} {k : Nat} {y : β}
    (h : List.get? (List.map f l) k = .some y) : ∃ x, List.get? l k = .some x ∧ y = f x := by
  rw [List.get?_map] at h
  cases hx : List.get? l k with
  | none => rw [hx] at h; cases h
  | some x =>
    rw [hx] at h
    have h' : Option.some (f x) = Option.some y := h
    cases h'
    exact ⟨x, rfl, rfl⟩

/-! ## Closed environments -/

/-- A constant has no loose bound variable in its type, its value, or the
right-hand sides of its iota rules. -/
structure ConstClosed (ci : ConstInfo) : Prop where
  type : Expr.closedN 0 ci.type = true
  value : ∀ (v : Expr), ci.value = .some v → Expr.closedN 0 v = true
  rules : ∀ (ri : RecInfo), ci.kind = .recursor ri →
    ∀ (k : Nat) (rule : RecRule), findRule ri.rules k = .some rule → Expr.closedN 0 rule.rhs = true

/-- Every constant of the environment is closed. -/
def Env.Closed (env : Env) : Prop :=
  ∀ (c : Nat) (ci : ConstInfo), Env.find env c = .some ci → ConstClosed ci

/-! ## Context lifting -/

def LocalDecl.liftN (n k : Nat) (d : LocalDecl) : LocalDecl :=
  LocalDecl.mk (Expr.liftN n k d.type) (Option.map (Expr.liftN n k) d.val)

/-- `Γ'` is `Γ` with `n` locals inserted at depth `k`: the `k` innermost
locals of `Γ`, lifted over the new ones, then any `n` locals, then the
rest of `Γ`. -/
inductive CtxLift (n : Nat) : Nat → Ctx → Ctx → Prop where
  | base {Γ Ξ : Ctx} : List.length Ξ = n → CtxLift n 0 Γ (Ξ ++ Γ)
  | cons {k : Nat} {Γ Γ' : Ctx} (d : LocalDecl) :
      CtxLift n k Γ Γ' → CtxLift n (k + 1) (d :: Γ) (LocalDecl.liftN n k d :: Γ')

/-- `Δ ++ Γ` lifted: each local of `Δ` lifted at its depth. -/
def liftCtx (n : Nat) : Ctx → Ctx
  | .nil => .nil
  | .cons d Δ => .cons (LocalDecl.liftN n (List.length Δ) d) (liftCtx n Δ)

theorem length_liftCtx (n : Nat) : (Δ : Ctx) → List.length (liftCtx n Δ) = List.length Δ := by
  intro Δ
  induction Δ with
  | nil => rfl
  | cons d Δ ih => show List.length (liftCtx n Δ) + 1 = List.length Δ + 1; rw [ih]

/-- Inserting `Ξ` under `Δ` is a `CtxLift`. -/
theorem CtxLift.insert (Ξ Γ : Ctx) : (Δ : Ctx) →
    CtxLift (List.length Ξ) (List.length Δ) (Δ ++ Γ) (liftCtx (List.length Ξ) Δ ++ (Ξ ++ Γ)) := by
  intro Δ
  induction Δ with
  | nil => exact CtxLift.base rfl
  | cons d Δ ih => exact CtxLift.cons d ih

theorem CtxLift.get_lt {n k : Nat} {Γ Γ' : Ctx} (h : CtxLift n k Γ Γ') :
    ∀ (i j : Nat) (d : LocalDecl), List.get? Γ i = .some d → i + j + 1 = k →
      List.get? Γ' i = .some (LocalDecl.liftN n j d) := by
  induction h with
  | base _ => intro i j d _ hk; exact absurd hk (by omega)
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

theorem CtxLift.get_ge {n k : Nat} {Γ Γ' : Ctx} (h : CtxLift n k Γ Γ') :
    ∀ (i : Nat) (d : LocalDecl), List.get? Γ i = .some d → k ≤ i → List.get? Γ' (i + n) = .some d := by
  induction h with
  | base hl =>
    intro i d hd _
    rw [← hl, get?_append_length]
    exact hd
  | cons d0 _ ih =>
    intro i d hd hk
    cases i with
    | zero => exact absurd hk (by omega)
    | succ i =>
      rw [Nat.add_right_comm i 1 n]
      exact ih i d hd (by omega)

/-! ## The statement -/

section
variable {env : Env} {U : Nat}

/-- The weakening property of a typing judgment. -/
def WkT (env : Env) (U : Nat) (Γ : Ctx) (e T : Expr) : Prop :=
  ∀ (n k : Nat) (Γ' : Ctx), CtxLift n k Γ Γ' → HasType env U Γ' (Expr.liftN n k e) (Expr.liftN n k T)

/-- The weakening property of a definitional equality. -/
def WkD (env : Env) (U : Nat) (Γ : Ctx) (a b : Expr) : Prop :=
  ∀ (n k : Nat) (Γ' : Ctx), CtxLift n k Γ Γ' → IsDefEq env U Γ' (Expr.liftN n k a) (Expr.liftN n k b)

theorem liftN_bvar_type (n k i : Nat) (T : Expr) (hi : i < k) :
    Expr.liftN n k (Expr.liftN (i + 1) 0 T) = Expr.liftN (i + 1) 0 (Expr.liftN n (k - i - 1) T) := by
  have := Expr.liftN_liftN_comm n (i + 1) T 0 (k - i - 1) (Nat.zero_le _)
  rw [show k - i - 1 + (i + 1) = k by omega] at this
  exact this

theorem liftN_bvar_type' (n k i : Nat) (T : Expr) (hi : k ≤ i) :
    Expr.liftN n k (Expr.liftN (i + 1) 0 T) = Expr.liftN (i + n + 1) 0 T := by
  rw [Expr.liftN_liftN n (i + 1) T 0 k (Nat.zero_le k) (by omega), show n + (i + 1) = i + n + 1 by omega]

/-! ## The typing rules -/

theorem wk_bvar {Γ : Ctx} {i : Nat} {d : LocalDecl} (h : List.get? Γ i = .some d) :
    WkT env U Γ (.bvar i) (Expr.liftN (i + 1) 0 d.type) := by
  intro n k Γ' hl
  by_cases hi : i < k
  · rw [Expr.liftN_bvar_lt hi, liftN_bvar_type n k i d.type hi]
    exact HasType.bvar (CtxLift.get_lt hl i (k - i - 1) d h (by omega))
  · rw [Expr.liftN_bvar_ge (by omega), liftN_bvar_type' n k i d.type (by omega)]
    exact HasType.bvar (CtxLift.get_ge hl i d h (by omega))

theorem wk_sort {Γ : Ctx} {l : Level} (h : Level.wf U l = true) :
    WkT env U Γ (.sort l) (.sort (.succ l)) :=
  fun _ _ _ _ => HasType.sort h

theorem closed_instL_type (hc : Env.Closed env) {c : Nat} {ci : ConstInfo} (h : Env.find env c = .some ci)
    (ls : List Level) : Expr.closedN 0 (Expr.instL ls ci.type) = true := by
  rw [Expr.closedN_instL]
  exact (hc c ci h).type

theorem wk_const (hc : Env.Closed env) {Γ : Ctx} {c : Nat} {ls : List Level} {ci : ConstInfo}
    (h1 : Env.find env c = .some ci) (h2 : List.length ls = ci.lparams) (h3 : Level.allWf U ls = true) :
    WkT env U Γ (.const c ls) (Expr.instL ls ci.type) := by
  intro n k Γ' _
  rw [Expr.liftN_closed n _ 0 k (closed_instL_type hc h1 ls) (Nat.zero_le k)]
  exact HasType.const h1 h2 h3

theorem wk_app {Γ : Ctx} {f a A B : Expr}
    (_ : HasType env U Γ f (.pi A B)) (_ : HasType env U Γ a A)
    (ihf : WkT env U Γ f (.pi A B)) (iha : WkT env U Γ a A) :
    WkT env U Γ (.app f a) (Expr.inst B a) := by
  intro n k Γ' hl
  have e : Expr.liftN n k (Expr.inst B a) = Expr.inst (Expr.liftN n (k + 1) B) (Expr.liftN n k a) :=
    Expr.liftN_instN n a B 0 k
  rw [e]
  have h1 : HasType env U Γ' (Expr.liftN n k f) (.pi (Expr.liftN n k A) (Expr.liftN n (k + 1) B)) := ihf n k Γ' hl
  exact HasType.app h1 (iha n k Γ' hl)

theorem wk_lam {Γ : Ctx} {A b B : Expr} {u : Level}
    (_ : HasType env U Γ A (.sort u)) (_ : HasType env U (LocalDecl.mk A .none :: Γ) b B)
    (ihA : WkT env U Γ A (.sort u)) (ihb : WkT env U (LocalDecl.mk A .none :: Γ) b B) :
    WkT env U Γ (.lam A b) (.pi A B) := by
  intro n k Γ' hl
  have h1 : HasType env U Γ' (Expr.liftN n k A) (.sort u) := ihA n k Γ' hl
  have h2 : HasType env U (LocalDecl.mk (Expr.liftN n k A) .none :: Γ') (Expr.liftN n (k + 1) b)
      (Expr.liftN n (k + 1) B) := ihb n (k + 1) _ (CtxLift.cons _ hl)
  exact HasType.lam h1 h2

theorem wk_pi {Γ : Ctx} {A B : Expr} {u v : Level}
    (_ : HasType env U Γ A (.sort u)) (_ : HasType env U (LocalDecl.mk A .none :: Γ) B (.sort v))
    (ihA : WkT env U Γ A (.sort u)) (ihB : WkT env U (LocalDecl.mk A .none :: Γ) B (.sort v)) :
    WkT env U Γ (.pi A B) (.sort (.imax u v)) := by
  intro n k Γ' hl
  have h1 : HasType env U Γ' (Expr.liftN n k A) (.sort u) := ihA n k Γ' hl
  have h2 : HasType env U (LocalDecl.mk (Expr.liftN n k A) .none :: Γ') (Expr.liftN n (k + 1) B)
      (.sort v) := ihB n (k + 1) _ (CtxLift.cons _ hl)
  exact HasType.pi h1 h2

theorem wk_letE {Γ : Ctx} {T v b B : Expr} {u : Level}
    (_ : HasType env U Γ T (.sort u)) (_ : HasType env U Γ v T)
    (_ : HasType env U (LocalDecl.mk T (.some v) :: Γ) b B)
    (ihT : WkT env U Γ T (.sort u)) (ihv : WkT env U Γ v T)
    (ihb : WkT env U (LocalDecl.mk T (.some v) :: Γ) b B) :
    WkT env U Γ (.letE T v b) (Expr.inst B v) := by
  intro n k Γ' hl
  have e : Expr.liftN n k (Expr.inst B v) = Expr.inst (Expr.liftN n (k + 1) B) (Expr.liftN n k v) :=
    Expr.liftN_instN n v B 0 k
  rw [e]
  have h1 : HasType env U Γ' (Expr.liftN n k T) (.sort u) := ihT n k Γ' hl
  have h3 : HasType env U (LocalDecl.mk (Expr.liftN n k T) (.some (Expr.liftN n k v)) :: Γ')
      (Expr.liftN n (k + 1) b) (Expr.liftN n (k + 1) B) := ihb n (k + 1) _ (CtxLift.cons _ hl)
  exact HasType.letE h1 (ihv n k Γ' hl) h3

theorem wk_lit {Γ : Ctx} {m : Nat} (h : natStd env = true) :
    WkT env U Γ (.lit m) (.const WK.nat .nil) :=
  fun _ _ _ _ => HasType.lit h

theorem wk_proj (hc : Env.Closed env) {Γ : Ctx} {e : Expr} {S i np c : Nat} {r : Bool} {ls : List Level}
    {ps : List Expr} {ci : ConstInfo} {l : Level} {t T : Expr} {needs : List Expr}
    (_ : HasType env U Γ e (Expr.apps (.const S ls) ps))
    (hS : Env.structInfo env S = .some (np, (c, r))) (hci : Env.find env c = .some ci)
    (hlen : List.length ps = np)
    (hip : instParams (Expr.instL ls ci.type) ps = .some t)
    (hpw : projWalk S e 0 i t = .some (T, needs))
    (_ : HasType env U Γ (Expr.apps (.const S ls) ps) (.sort l))
    (_ : Level.alwaysZero l = true → ∀ (k : Nat) (A : Expr), List.get? needs k = .some A →
      HasType env U Γ A (.sort .zero))
    (ihe : WkT env U Γ e (Expr.apps (.const S ls) ps))
    (ihty : WkT env U Γ (Expr.apps (.const S ls) ps) (.sort l))
    (ihn : ∀ (_ : Level.alwaysZero l = true) (k : Nat) (A : Expr) (_ : List.get? needs k = .some A),
      WkT env U Γ A (.sort .zero)) :
    WkT env U Γ (.proj S i e) T := by
  intro n k Γ' hl
  have h1 : HasType env U Γ' (Expr.liftN n k e) (Expr.apps (.const S ls) (List.map (Expr.liftN n k) ps)) := by
    have := ihe n k Γ' hl
    rw [Expr.liftN_apps] at this
    exact this
  have h2 : instParams (Expr.instL ls ci.type) (List.map (Expr.liftN n k) ps) = .some (Expr.liftN n k t) := by
    have := instParams_subst (substOp_liftN n k) ps _ t hip
    rw [Expr.liftN_closed n _ 0 k (closed_instL_type hc hci ls) (Nat.zero_le k)] at this
    exact this
  have h3 := projWalk_subst (substOp_liftN n k) S e i 0 t T needs hpw
  have h4 : HasType env U Γ' (Expr.apps (.const S ls) (List.map (Expr.liftN n k) ps)) (.sort l) := by
    have := ihty n k Γ' hl
    rw [Expr.liftN_apps] at this
    exact this
  have hlen' : List.length (List.map (Expr.liftN n k) ps) = np := by rw [List.length_map]; exact hlen
  exact HasType.proj h1 hS hci hlen' h2 h3 h4 (fun hz k' A' hk' => by
    obtain ⟨A, hA, hA'⟩ := get?_map_inv hk'
    rw [hA']
    exact ihn hz k' A hA n k Γ' hl)

theorem wk_str {Γ : Ctx} {s : List Nat} {T : Expr}
    (_ : HasType env U Γ (strExpand s) T) (ih : WkT env U Γ (strExpand s) T) :
    WkT env U Γ (.str s) T := by
  intro n k Γ' hl
  have := ih n k Γ' hl
  rw [Expr.liftN_closed n (strExpand s) 0 k (strExpand_closed s) (Nat.zero_le k)] at this
  exact HasType.str this

theorem wk_conv {Γ : Ctx} {e A B : Expr}
    (_ : HasType env U Γ e A) (_ : IsDefEq env U Γ A B)
    (ih1 : WkT env U Γ e A) (ih2 : WkD env U Γ A B) : WkT env U Γ e B :=
  fun n k Γ' hl => HasType.conv (ih1 n k Γ' hl) (ih2 n k Γ' hl)

/-! ## The conversion rules -/

theorem wk_refl {Γ : Ctx} (e : Expr) : WkD env U Γ e e :=
  fun _ _ _ _ => IsDefEq.refl _

theorem wk_symm {Γ : Ctx} {a b : Expr} (_ : IsDefEq env U Γ a b) (ih : WkD env U Γ a b) : WkD env U Γ b a :=
  fun n k Γ' hl => IsDefEq.symm (ih n k Γ' hl)

theorem wk_trans {Γ : Ctx} {a b c : Expr} (_ : IsDefEq env U Γ a b) (_ : IsDefEq env U Γ b c)
    (ih1 : WkD env U Γ a b) (ih2 : WkD env U Γ b c) : WkD env U Γ a c :=
  fun n k Γ' hl => IsDefEq.trans (ih1 n k Γ' hl) (ih2 n k Γ' hl)

theorem wk_dsort {Γ : Ctx} {l l' : Level} (h : Level.Equiv l l') : WkD env U Γ (.sort l) (.sort l') :=
  fun _ _ _ _ => IsDefEq.sort h

theorem wk_dconst {Γ : Ctx} {c : Nat} {ls ls' : List Level} (h : Level.Equivs ls ls') :
    WkD env U Γ (.const c ls) (.const c ls') :=
  fun _ _ _ _ => IsDefEq.const h

theorem wk_dapp {Γ : Ctx} {f g a b : Expr} (_ : IsDefEq env U Γ f g) (_ : IsDefEq env U Γ a b)
    (ih1 : WkD env U Γ f g) (ih2 : WkD env U Γ a b) : WkD env U Γ (.app f a) (.app g b) :=
  fun n k Γ' hl => IsDefEq.app (ih1 n k Γ' hl) (ih2 n k Γ' hl)

theorem wk_dlam {Γ : Ctx} {A A' b b' : Expr} (_ : IsDefEq env U Γ A A')
    (_ : IsDefEq env U (LocalDecl.mk A .none :: Γ) b b')
    (ih1 : WkD env U Γ A A') (ih2 : WkD env U (LocalDecl.mk A .none :: Γ) b b') :
    WkD env U Γ (.lam A b) (.lam A' b') := by
  intro n k Γ' hl
  have h2 : IsDefEq env U (LocalDecl.mk (Expr.liftN n k A) .none :: Γ') (Expr.liftN n (k + 1) b)
      (Expr.liftN n (k + 1) b') := ih2 n (k + 1) _ (CtxLift.cons _ hl)
  exact IsDefEq.lam (ih1 n k Γ' hl) h2

theorem wk_dpi {Γ : Ctx} {A A' B B' : Expr} (_ : IsDefEq env U Γ A A')
    (_ : IsDefEq env U (LocalDecl.mk A .none :: Γ) B B')
    (ih1 : WkD env U Γ A A') (ih2 : WkD env U (LocalDecl.mk A .none :: Γ) B B') :
    WkD env U Γ (.pi A B) (.pi A' B') := by
  intro n k Γ' hl
  have h2 : IsDefEq env U (LocalDecl.mk (Expr.liftN n k A) .none :: Γ') (Expr.liftN n (k + 1) B)
      (Expr.liftN n (k + 1) B') := ih2 n (k + 1) _ (CtxLift.cons _ hl)
  exact IsDefEq.pi (ih1 n k Γ' hl) h2

theorem wk_beta {Γ : Ctx} {A b a : Expr} (_ : HasType env U Γ a A) (ih : WkT env U Γ a A) :
    WkD env U Γ (.app (.lam A b) a) (Expr.inst b a) := by
  intro n k Γ' hl
  have e : Expr.liftN n k (Expr.inst b a) = Expr.inst (Expr.liftN n (k + 1) b) (Expr.liftN n k a) :=
    Expr.liftN_instN n a b 0 k
  rw [e]
  exact IsDefEq.beta (ih n k Γ' hl)

theorem wk_zeta {Γ : Ctx} {T v b : Expr} : WkD env U Γ (.letE T v b) (Expr.inst b v) := by
  intro n k Γ' _
  have e : Expr.liftN n k (Expr.inst b v) = Expr.inst (Expr.liftN n (k + 1) b) (Expr.liftN n k v) :=
    Expr.liftN_instN n v b 0 k
  rw [e]
  exact IsDefEq.zeta

theorem wk_zetaDelta {Γ : Ctx} {i : Nat} {T v : Expr} (h : List.get? Γ i = .some (LocalDecl.mk T (.some v))) :
    WkD env U Γ (.bvar i) (Expr.liftN (i + 1) 0 v) := by
  intro n k Γ' hl
  by_cases hi : i < k
  · rw [Expr.liftN_bvar_lt hi, liftN_bvar_type n k i v hi]
    exact IsDefEq.zetaDelta (CtxLift.get_lt hl i (k - i - 1) _ h (by omega))
  · rw [Expr.liftN_bvar_ge (by omega), liftN_bvar_type' n k i v (by omega)]
    exact IsDefEq.zetaDelta (CtxLift.get_ge hl i _ h (by omega))

theorem wk_delta (hc : Env.Closed env) {Γ : Ctx} {c : Nat} {ls : List Level} {ci : ConstInfo} {v : Expr}
    (h1 : Env.find env c = .some ci) (h2 : ci.value = .some v) (h3 : List.length ls = ci.lparams) :
    WkD env U Γ (.const c ls) (Expr.instL ls v) := by
  intro n k Γ' _
  have hcl : Expr.closedN 0 (Expr.instL ls v) = true := by
    rw [Expr.closedN_instL]
    exact (hc c ci h1).value v h2
  rw [Expr.liftN_closed n _ 0 k hcl (Nat.zero_le k)]
  exact IsDefEq.delta h1 h2 h3

theorem wk_eta {Γ : Ctx} {f A B : Expr} (_ : HasType env U Γ f (.pi A B)) (ih : WkT env U Γ f (.pi A B)) :
    WkD env U Γ (.lam A (.app (Expr.liftN 1 0 f) (.bvar 0))) f := by
  intro n k Γ' hl
  have h1 : HasType env U Γ' (Expr.liftN n k f) (.pi (Expr.liftN n k A) (Expr.liftN n (k + 1) B)) := ih n k Γ' hl
  have e : Expr.liftN n k (.lam A (.app (Expr.liftN 1 0 f) (.bvar 0))) =
      .lam (Expr.liftN n k A) (.app (Expr.liftN 1 0 (Expr.liftN n k f)) (.bvar 0)) := by
    show Expr.lam (Expr.liftN n k A) (.app (Expr.liftN n (k + 1) (Expr.liftN 1 0 f)) (Expr.liftN n (k + 1) (.bvar 0))) = _
    rw [Expr.liftN_bvar_lt (by omega : 0 < k + 1), Expr.liftN_liftN_comm n 1 f 0 k (Nat.zero_le k)]
  rw [e]
  exact IsDefEq.eta h1

theorem wk_proofIrrel {Γ : Ctx} {p h h' : Expr}
    (_ : HasType env U Γ p (.sort .zero)) (_ : HasType env U Γ h p) (_ : HasType env U Γ h' p)
    (ihp : WkT env U Γ p (.sort .zero)) (ih1 : WkT env U Γ h p) (ih2 : WkT env U Γ h' p) :
    WkD env U Γ h h' :=
  fun n k Γ' hl => IsDefEq.proofIrrel (ihp n k Γ' hl) (ih1 n k Γ' hl) (ih2 n k Γ' hl)

theorem wk_dproj {Γ : Ctx} {s i : Nat} {e e' : Expr} (_ : IsDefEq env U Γ e e') (ih : WkD env U Γ e e') :
    WkD env U Γ (.proj s i e) (.proj s i e') :=
  fun n k Γ' hl => IsDefEq.proj (ih n k Γ' hl)

theorem liftN_redex (n k c kc : Nat) (ls ls' : List Level) (args cargs : List Expr) :
    Expr.liftN n k (.app (Expr.apps (.const c ls) args) (Expr.apps (.const kc ls') cargs)) =
      .app (Expr.apps (.const c ls) (List.map (Expr.liftN n k) args))
        (Expr.apps (.const kc ls') (List.map (Expr.liftN n k) cargs)) := by
  show Expr.app (Expr.liftN n k (Expr.apps (.const c ls) args)) (Expr.liftN n k (Expr.apps (.const kc ls') cargs)) = _
  rw [Expr.liftN_apps, Expr.liftN_apps]
  rfl

theorem wk_iota (hc : Env.Closed env) {Γ : Ctx} {c kc : Nat} {ls ls' : List Level} {ci : ConstInfo}
    {ri : RecInfo} {rule : RecRule} {args cargs : List Expr} {ts ts' : List (Prod Expr Expr)}
    (h1 : Env.find env c = .some ci) (h2 : ci.kind = .recursor ri) (h3 : List.length ls = ci.lparams)
    (h4 : List.length args = ri.nparams + ri.nmotives + ri.nminors + ri.nindices)
    (h5 : findRule ri.rules kc = .some rule) (h6 : List.length cargs = rule.nparams + rule.nfields)
    (hd : declTypes env c ls (args ++ .cons (Expr.apps (.const kc ls') cargs) .nil) = .some ts)
    (hd' : declTypes env kc ls' cargs = .some ts')
    (_ : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → HasType env U Γ p.1 p.2)
    (ih : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → WkT env U Γ p.1 p.2) :
    WkD env U Γ (.app (Expr.apps (.const c ls) args) (Expr.apps (.const kc ls') cargs))
      (Expr.apps (Expr.instL ls rule.rhs) (iotaArgs ri rule.nparams args cargs)) := by
  intro n k Γ' hl
  have hcl : Expr.closedN 0 (Expr.instL ls rule.rhs) = true := by
    rw [Expr.closedN_instL]
    exact (hc c ci h1).rules ri h2 kc rule h5
  rw [liftN_redex, Expr.liftN_apps, Expr.liftN_closed n _ 0 k hcl (Nat.zero_le k), ← iotaArgs_map]
  have h4' : List.length (List.map (Expr.liftN n k) args) = ri.nparams + ri.nmotives + ri.nminors + ri.nindices := by
    rw [List.length_map]; exact h4
  have h6' : List.length (List.map (Expr.liftN n k) cargs) = rule.nparams + rule.nfields := by
    rw [List.length_map]; exact h6
  have e2 : List.map (Expr.liftN n k) (.cons (Expr.apps (.const kc ls') cargs) .nil) =
      .cons (Expr.apps (.const kc ls') (List.map (Expr.liftN n k) cargs)) .nil := by
    show List.cons (Expr.liftN n k (Expr.apps (.const kc ls') cargs)) .nil = _
    rw [Expr.liftN_apps]
    rfl
  have d1 := (declTypes_subst (F := Expr.liftN n) (k := k) (substOp_liftN n k) (fun ci h => Expr.liftN_closed n _ 0 k (closed_instL_type hc h _) (Nat.zero_le k)) hd)
  rw [List.map_append, e2] at d1
  exact IsDefEq.iota h1 h2 h3 h4' h5 h6' d1 (declTypes_subst (F := Expr.liftN n) (k := k) (substOp_liftN n k) (fun ci h => Expr.liftN_closed n _ 0 k (closed_instL_type hc h _) (Nat.zero_le k)) hd')
    (all_onPair (P := HasType env U Γ') (fun i p hp => ih i p hp n k Γ' hl))

theorem wk_projIota (hc : Env.Closed env) {Γ : Ctx} {S i c np nf : Nat} {ls : List Level} {args : List Expr} {a : Expr} {ts : List (Prod Expr Expr)} {l : Level}
    (h1 : Env.ctorOf env c = .some (S, (np, nf))) (h2 : List.length args = np + nf)
    (h3 : List.get? args (np + i) = .some a)
    (hd : declTypes env c ls args = .some ts)
    (_ : ∀ (i : Nat) (p : Prod Expr Expr), List.get? ts i = .some p → HasType env U Γ p.1 p.2)
    (_ : HasType env U Γ (Expr.apps (.const S ls) (ltake np args)) (.sort l))
    (_ : Level.alwaysZero l = true → ∀ (p : Prod Expr Expr), List.get? ts (np + i) = .some p → HasType env U Γ p.2 (.sort .zero))
    (ih : ∀ (i : Nat) (p : Prod Expr Expr), List.get? ts i = .some p → WkT env U Γ p.1 p.2)
    (ihl : WkT env U Γ (Expr.apps (.const S ls) (ltake np args)) (.sort l))
    (ihz : ∀ (_ : Level.alwaysZero l = true) (p : Prod Expr Expr) (_ : List.get? ts (np + i) = .some p), WkT env U Γ p.2 (.sort .zero)) :
    WkD env U Γ (.proj S i (Expr.apps (.const c ls) args)) a := by
  intro n k Γ' hl
  have e : Expr.liftN n k (.proj S i (Expr.apps (.const c ls) args)) =
      .proj S i (Expr.apps (.const c ls) (List.map (Expr.liftN n k) args)) := by
    show Expr.proj S i (Expr.liftN n k (Expr.apps (.const c ls) args)) = _
    rw [Expr.liftN_apps]
    rfl
  rw [e]
  have h2' : List.length (List.map (Expr.liftN n k) args) = np + nf := by rw [List.length_map]; exact h2
  exact IsDefEq.projIota h1 h2' (get?_map_some _ h3) (declTypes_subst (F := Expr.liftN n) (k := k) (substOp_liftN n k) (fun ci h => Expr.liftN_closed n _ 0 k (closed_instL_type hc h _) (Nat.zero_le k)) hd)
    (all_onPair1 (P := HasType env U Γ') (fun i p hp => ih i p hp n k Γ' hl))
    (by
      have := ihl n k Γ' hl
      rw [Expr.liftN_apps, ← ltake_map] at this
      exact this)
    (fun hz p hp => by
      obtain ⟨q, hq, hq'⟩ := get?_map_inv hp
      rw [hq']
      exact ihz hz q hq n k Γ' hl)

theorem wk_structEta {Γ : Ctx} {t : Expr} {S np c nf : Nat} {ls : List Level} {ps : List Expr}
    (_ : HasType env U Γ t (Expr.apps (.const S ls) ps))
    (h2 : Env.structLike env S = .some (np, (c, nf))) (h3 : List.length ps = np)
    (ih : WkT env U Γ t (Expr.apps (.const S ls) ps)) :
    WkD env U Γ t (Expr.apps (.const c ls) (ps ++ Expr.projs S t 0 nf)) := by
  intro n k Γ' hl
  rw [Expr.liftN_apps, List.map_append, Expr.projs_map (Expr.liftN n k) (fun _ _ _ => rfl)]
  have h1 := ih n k Γ' hl
  rw [Expr.liftN_apps] at h1
  have h3' : List.length (List.map (Expr.liftN n k) ps) = np := by rw [List.length_map]; exact h3
  exact IsDefEq.structEta h1 h2 h3'

theorem wk_litZero {Γ : Ctx} (h : natStd env = true) : WkD env U Γ (.lit 0) (.const WK.natZero .nil) :=
  fun _ _ _ _ => IsDefEq.litZero h

theorem wk_litSucc {Γ : Ctx} {m : Nat} (h : natStd env = true) :
    WkD env U Γ (.lit (m + 1)) (.app (.const WK.natSucc .nil) (.lit m)) :=
  fun _ _ _ _ => IsDefEq.litSucc h

theorem wk_strLit {Γ : Ctx} {s : List Nat} : WkD env U Γ (.str s) (strExpand s) := by
  intro n k Γ' _
  rw [Expr.liftN_closed n (strExpand s) 0 k (strExpand_closed s) (Nat.zero_le k)]
  exact IsDefEq.strLit

theorem wk_quotLift (hc : Env.Closed env) {Γ : Ctx} {ls ls' : List Level} {α r β f h α' r' a : Expr} {ts ts' : List (Prod Expr Expr)} (hq : quotOn env = true)
    (hd : declTypes env WK.quotLift ls
      (.cons α (.cons r (.cons β (.cons f (.cons h
          (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons a .nil)))) .nil)))))) = .some ts)
    (hd' : declTypes env WK.quotMk ls' (.cons α' (.cons r' (.cons a .nil))) = .some ts')
    (_ : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → HasType env U Γ p.1 p.2)
    (ih : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → WkT env U Γ p.1 p.2) :
    WkD env U Γ
      (Expr.apps (.const WK.quotLift ls)
        (.cons α (.cons r (.cons β (.cons f (.cons h
          (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons a .nil)))) .nil)))))))
      (.app f a) :=
  fun n k Γ' hl => IsDefEq.quotLift hq
    (declTypes_subst (F := Expr.liftN n) (k := k) (substOp_liftN n k) (fun ci h => Expr.liftN_closed n _ 0 k (closed_instL_type hc h _) (Nat.zero_le k)) hd)
    (declTypes_subst (F := Expr.liftN n) (k := k) (substOp_liftN n k) (fun ci h => Expr.liftN_closed n _ 0 k (closed_instL_type hc h _) (Nat.zero_le k)) hd')
    (all_onPair (P := HasType env U Γ') (fun i p hp => ih i p hp n k Γ' hl))

theorem wk_quotInd (hc : Env.Closed env) {Γ : Ctx} {ls ls' : List Level} {α r β h α' r' a : Expr} {ts ts' : List (Prod Expr Expr)} (hq : quotOn env = true)
    (hd : declTypes env WK.quotInd ls
      (.cons α (.cons r (.cons β (.cons h
          (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons a .nil)))) .nil))))) = .some ts)
    (hd' : declTypes env WK.quotMk ls' (.cons α' (.cons r' (.cons a .nil))) = .some ts')
    (_ : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → HasType env U Γ p.1 p.2)
    (ih : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → WkT env U Γ p.1 p.2) :
    WkD env U Γ
      (Expr.apps (.const WK.quotInd ls)
        (.cons α (.cons r (.cons β (.cons h
          (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons a .nil)))) .nil))))))
      (.app h a) :=
  fun n k Γ' hl => IsDefEq.quotInd hq
    (declTypes_subst (F := Expr.liftN n) (k := k) (substOp_liftN n k) (fun ci h => Expr.liftN_closed n _ 0 k (closed_instL_type hc h _) (Nat.zero_le k)) hd)
    (declTypes_subst (F := Expr.liftN n) (k := k) (substOp_liftN n k) (fun ci h => Expr.liftN_closed n _ 0 k (closed_instL_type hc h _) (Nat.zero_le k)) hd')
    (all_onPair (P := HasType env U Γ') (fun i p hp => ih i p hp n k Γ' hl))

end

/-! ## Weakening -/

/-- Context weakening for typing: in a closed environment, a typing
judgment holds, lifted, in any context that inserts locals. -/
theorem HasType.weaken {env : Env} {U : Nat} (hc : Env.Closed env) {Γ : Ctx} {e T : Expr}
    (h : HasType env U Γ e T) : WkT env U Γ e T :=
  @HasType.rec env U (fun Γ e T _ => WkT env U Γ e T) (fun Γ a b _ => WkD env U Γ a b)
    (@wk_bvar env U) (@wk_sort env U) (@wk_const env U hc) (@wk_app env U) (@wk_lam env U)
    (@wk_pi env U) (@wk_letE env U) (@wk_lit env U) (@wk_proj env U hc) (@wk_str env U)
    (@wk_conv env U)
    (@wk_refl env U) (@wk_symm env U) (@wk_trans env U) (@wk_dsort env U) (@wk_dconst env U)
    (@wk_dapp env U) (@wk_dlam env U) (@wk_dpi env U) (@wk_beta env U) (@wk_zeta env U)
    (@wk_zetaDelta env U) (@wk_delta env U hc) (@wk_eta env U) (@wk_proofIrrel env U) (@wk_dproj env U)
    (@wk_iota env U hc) (@wk_projIota env U hc) (@wk_structEta env U) (@wk_litZero env U) (@wk_litSucc env U)
    (@wk_strLit env U) (@wk_quotLift env U hc) (@wk_quotInd env U hc) Γ e T h

/-- Context weakening for definitional equality. -/
theorem IsDefEq.weaken {env : Env} {U : Nat} (hc : Env.Closed env) {Γ : Ctx} {a b : Expr}
    (h : IsDefEq env U Γ a b) : WkD env U Γ a b :=
  @IsDefEq.rec env U (fun Γ e T _ => WkT env U Γ e T) (fun Γ a b _ => WkD env U Γ a b)
    (@wk_bvar env U) (@wk_sort env U) (@wk_const env U hc) (@wk_app env U) (@wk_lam env U)
    (@wk_pi env U) (@wk_letE env U) (@wk_lit env U) (@wk_proj env U hc) (@wk_str env U)
    (@wk_conv env U)
    (@wk_refl env U) (@wk_symm env U) (@wk_trans env U) (@wk_dsort env U) (@wk_dconst env U)
    (@wk_dapp env U) (@wk_dlam env U) (@wk_dpi env U) (@wk_beta env U) (@wk_zeta env U)
    (@wk_zetaDelta env U) (@wk_delta env U hc) (@wk_eta env U) (@wk_proofIrrel env U) (@wk_dproj env U)
    (@wk_iota env U hc) (@wk_projIota env U hc) (@wk_structEta env U) (@wk_litZero env U) (@wk_litSucc env U)
    (@wk_strLit env U) (@wk_quotLift env U hc) (@wk_quotInd env U hc) Γ a b h

/-- Weakening under a context suffix: `Δ ++ Γ ⊢ e : T` gives
`Δ↑ ++ Ξ ++ Γ ⊢ e↑ : T↑`, lifting by `|Ξ|` the variables that point into
`Γ`. -/
theorem HasType.weaken_insert {env : Env} {U : Nat} (hc : Env.Closed env) {Δ Γ : Ctx} {e T : Expr}
    (Ξ : Ctx) (h : HasType env U (Δ ++ Γ) e T) :
    HasType env U (liftCtx (List.length Ξ) Δ ++ (Ξ ++ Γ))
      (Expr.liftN (List.length Ξ) (List.length Δ) e) (Expr.liftN (List.length Ξ) (List.length Δ) T) :=
  HasType.weaken hc h _ _ _ (CtxLift.insert Ξ Γ Δ)

theorem IsDefEq.weaken_insert {env : Env} {U : Nat} (hc : Env.Closed env) {Δ Γ : Ctx} {a b : Expr}
    (Ξ : Ctx) (h : IsDefEq env U (Δ ++ Γ) a b) :
    IsDefEq env U (liftCtx (List.length Ξ) Δ ++ (Ξ ++ Γ))
      (Expr.liftN (List.length Ξ) (List.length Δ) a) (Expr.liftN (List.length Ξ) (List.length Δ) b) :=
  IsDefEq.weaken hc h _ _ _ (CtxLift.insert Ξ Γ Δ)

/-- Weakening by one local, the common case. -/
theorem HasType.weaken1 {env : Env} {U : Nat} (hc : Env.Closed env) {Γ : Ctx} {e T : Expr}
    (d : LocalDecl) (h : HasType env U Γ e T) :
    HasType env U (d :: Γ) (Expr.liftN 1 0 e) (Expr.liftN 1 0 T) :=
  HasType.weaken hc h 1 0 (List.cons d .nil ++ Γ) (CtxLift.base rfl)

/-! ## Environment extension -/

/-- `env'` finds every constant `env` finds, with the same information. -/
def Env.Extends (env env' : Env) : Prop :=
  ∀ (c : Nat) (ci : ConstInfo), Env.find env c = .some ci → Env.find env' c = .some ci

theorem Env.Extends.refl (env : Env) : Env.Extends env env := fun _ _ h => h

theorem Env.Extends.trans {env env' env'' : Env} (h1 : Env.Extends env env') (h2 : Env.Extends env' env'') :
    Env.Extends env env'' := fun c ci h => h2 c ci (h1 c ci h)

section
variable {env env' : Env} (hx : Env.Extends env env')

theorem ext_natStd (hn : natStd env = true) : natStd env' = true := by
  cases h1 : Env.find env WK.nat with
  | none => unfold natStd at hn; rw [h1] at hn; cases hn
  | some a =>
    cases h2 : Env.find env WK.natZero with
    | none => unfold natStd at hn; rw [h1, h2] at hn; cases hn
    | some b =>
      cases h3 : Env.find env WK.natSucc with
      | none => unfold natStd at hn; rw [h1, h2, h3] at hn; cases hn
      | some d =>
        unfold natStd at hn
        unfold natStd
        rw [h1, h2, h3] at hn
        rw [hx _ _ h1, hx _ _ h2, hx _ _ h3]
        exact hn

theorem ext_quotOn (hq : quotOn env = true) : quotOn env' = true := by
  cases h1 : Env.find env WK.quotMk with
  | none => unfold quotOn at hq; rw [h1] at hq; cases hq
  | some a =>
    unfold quotOn at hq
    unfold quotOn
    rw [h1] at hq
    rw [hx _ _ h1]
    exact hq

theorem ext_ctorOf {c : Nat} {x : Prod Nat (Prod Nat Nat)} (h : Env.ctorOf env c = .some x) :
    Env.ctorOf env' c = .some x := by
  cases h1 : Env.find env c with
  | none => unfold Env.ctorOf at h; rw [h1] at h; cases h
  | some a =>
    unfold Env.ctorOf at h
    unfold Env.ctorOf
    rw [h1] at h
    rw [hx _ _ h1]
    exact h

theorem ext_structInfo {S : Nat} {x : Prod Nat (Prod Nat Bool)} (h : Env.structInfo env S = .some x) :
    Env.structInfo env' S = .some x := by
  cases h1 : Env.find env S with
  | none => unfold Env.structInfo at h; rw [h1] at h; cases h
  | some a =>
    unfold Env.structInfo at h
    unfold Env.structInfo
    rw [h1] at h
    rw [hx _ _ h1]
    exact h

theorem ext_structLike {S : Nat} {x : Prod Nat (Prod Nat Nat)} (h : Env.structLike env S = .some x) :
    Env.structLike env' S = .some x := by
  cases h1 : Env.structInfo env S with
  | none => unfold Env.structLike at h; rw [h1] at h; cases h
  | some a =>
    obtain ⟨np, c, r⟩ := a
    have h1' := ext_structInfo hx h1
    unfold Env.structLike at h
    unfold Env.structLike
    rw [h1] at h
    rw [h1']
    cases r with
    | true => exact h
    | false =>
      have h' : (match Env.ctorOf env c with
        | Option.some (_, (_, nf)) => Option.some (np, (c, nf))
        | Option.none => Option.none) = Option.some x := h
      show (match Env.ctorOf env' c with
        | Option.some (_, (_, nf)) => Option.some (np, (c, nf))
        | Option.none => Option.none) = Option.some x
      cases h2 : Env.ctorOf env c with
      | none => rw [h2] at h'; cases h'
      | some b =>
        rw [h2] at h'
        rw [ext_ctorOf hx h2]
        exact h'

end

section
variable {env env' : Env} {U : Nat}

/-- What extension preserves: the same judgment in `env'`. -/
def ExtT (env' : Env) (U : Nat) (Γ : Ctx) (e T : Expr) : Prop := HasType env' U Γ e T
def ExtD (env' : Env) (U : Nat) (Γ : Ctx) (a b : Expr) : Prop := IsDefEq env' U Γ a b

theorem ext_bvar {Γ : Ctx} {i : Nat} {d : LocalDecl} (h : List.get? Γ i = .some d) :
    ExtT env' U Γ (.bvar i) (Expr.liftN (i + 1) 0 d.type) := HasType.bvar h
theorem ext_sort {Γ : Ctx} {l : Level} (h : Level.wf U l = true) : ExtT env' U Γ (.sort l) (.sort (.succ l)) :=
  HasType.sort h
theorem ext_const (hx : Env.Extends env env') {Γ : Ctx} {c : Nat} {ls : List Level} {ci : ConstInfo}
    (h1 : Env.find env c = .some ci) (h2 : List.length ls = ci.lparams) (h3 : Level.allWf U ls = true) :
    ExtT env' U Γ (.const c ls) (Expr.instL ls ci.type) := HasType.const (hx c ci h1) h2 h3
theorem ext_app {Γ : Ctx} {f a A B : Expr} (_ : HasType env U Γ f (.pi A B)) (_ : HasType env U Γ a A)
    (ihf : ExtT env' U Γ f (.pi A B)) (iha : ExtT env' U Γ a A) : ExtT env' U Γ (.app f a) (Expr.inst B a) :=
  HasType.app ihf iha
theorem ext_lam {Γ : Ctx} {A b B : Expr} {u : Level}
    (_ : HasType env U Γ A (.sort u)) (_ : HasType env U (LocalDecl.mk A .none :: Γ) b B)
    (ihA : ExtT env' U Γ A (.sort u)) (ihb : ExtT env' U (LocalDecl.mk A .none :: Γ) b B) :
    ExtT env' U Γ (.lam A b) (.pi A B) := HasType.lam ihA ihb
theorem ext_pi {Γ : Ctx} {A B : Expr} {u v : Level}
    (_ : HasType env U Γ A (.sort u)) (_ : HasType env U (LocalDecl.mk A .none :: Γ) B (.sort v))
    (ihA : ExtT env' U Γ A (.sort u)) (ihB : ExtT env' U (LocalDecl.mk A .none :: Γ) B (.sort v)) :
    ExtT env' U Γ (.pi A B) (.sort (.imax u v)) := HasType.pi ihA ihB
theorem ext_letE {Γ : Ctx} {T v b B : Expr} {u : Level}
    (_ : HasType env U Γ T (.sort u)) (_ : HasType env U Γ v T)
    (_ : HasType env U (LocalDecl.mk T (.some v) :: Γ) b B)
    (ihT : ExtT env' U Γ T (.sort u)) (ihv : ExtT env' U Γ v T)
    (ihb : ExtT env' U (LocalDecl.mk T (.some v) :: Γ) b B) :
    ExtT env' U Γ (.letE T v b) (Expr.inst B v) := HasType.letE ihT ihv ihb
theorem ext_lit (hx : Env.Extends env env') {Γ : Ctx} {m : Nat} (h : natStd env = true) :
    ExtT env' U Γ (.lit m) (.const WK.nat .nil) := HasType.lit (ext_natStd hx h)
theorem ext_proj (hx : Env.Extends env env') {Γ : Ctx} {e : Expr} {S i np c : Nat} {r : Bool} {ls : List Level}
    {ps : List Expr} {ci : ConstInfo} {l : Level} {t T : Expr} {needs : List Expr}
    (_ : HasType env U Γ e (Expr.apps (.const S ls) ps))
    (hS : Env.structInfo env S = .some (np, (c, r))) (hci : Env.find env c = .some ci)
    (hlen : List.length ps = np)
    (hip : instParams (Expr.instL ls ci.type) ps = .some t)
    (hpw : projWalk S e 0 i t = .some (T, needs))
    (_ : HasType env U Γ (Expr.apps (.const S ls) ps) (.sort l))
    (_ : Level.alwaysZero l = true → ∀ (k : Nat) (A : Expr), List.get? needs k = .some A →
      HasType env U Γ A (.sort .zero))
    (ihe : ExtT env' U Γ e (Expr.apps (.const S ls) ps))
    (ihty : ExtT env' U Γ (Expr.apps (.const S ls) ps) (.sort l))
    (ihn : ∀ (_ : Level.alwaysZero l = true) (k : Nat) (A : Expr) (_ : List.get? needs k = .some A),
      ExtT env' U Γ A (.sort .zero)) :
    ExtT env' U Γ (.proj S i e) T :=
  HasType.proj ihe (ext_structInfo hx hS) (hx c ci hci) hlen hip hpw ihty ihn
theorem ext_str {Γ : Ctx} {s : List Nat} {T : Expr}
    (_ : HasType env U Γ (strExpand s) T) (ih : ExtT env' U Γ (strExpand s) T) : ExtT env' U Γ (.str s) T :=
  HasType.str ih
theorem ext_conv {Γ : Ctx} {e A B : Expr} (_ : HasType env U Γ e A) (_ : IsDefEq env U Γ A B)
    (ih1 : ExtT env' U Γ e A) (ih2 : ExtD env' U Γ A B) : ExtT env' U Γ e B := HasType.conv ih1 ih2

theorem ext_refl {Γ : Ctx} (e : Expr) : ExtD env' U Γ e e := IsDefEq.refl e
theorem ext_symm {Γ : Ctx} {a b : Expr} (_ : IsDefEq env U Γ a b) (ih : ExtD env' U Γ a b) : ExtD env' U Γ b a :=
  IsDefEq.symm ih
theorem ext_trans {Γ : Ctx} {a b c : Expr} (_ : IsDefEq env U Γ a b) (_ : IsDefEq env U Γ b c)
    (ih1 : ExtD env' U Γ a b) (ih2 : ExtD env' U Γ b c) : ExtD env' U Γ a c := IsDefEq.trans ih1 ih2
theorem ext_dsort {Γ : Ctx} {l l' : Level} (h : Level.Equiv l l') : ExtD env' U Γ (.sort l) (.sort l') :=
  IsDefEq.sort h
theorem ext_dconst {Γ : Ctx} {c : Nat} {ls ls' : List Level} (h : Level.Equivs ls ls') :
    ExtD env' U Γ (.const c ls) (.const c ls') := IsDefEq.const h
theorem ext_dapp {Γ : Ctx} {f g a b : Expr} (_ : IsDefEq env U Γ f g) (_ : IsDefEq env U Γ a b)
    (ih1 : ExtD env' U Γ f g) (ih2 : ExtD env' U Γ a b) : ExtD env' U Γ (.app f a) (.app g b) :=
  IsDefEq.app ih1 ih2
theorem ext_dlam {Γ : Ctx} {A A' b b' : Expr} (_ : IsDefEq env U Γ A A')
    (_ : IsDefEq env U (LocalDecl.mk A .none :: Γ) b b')
    (ih1 : ExtD env' U Γ A A') (ih2 : ExtD env' U (LocalDecl.mk A .none :: Γ) b b') :
    ExtD env' U Γ (.lam A b) (.lam A' b') := IsDefEq.lam ih1 ih2
theorem ext_dpi {Γ : Ctx} {A A' B B' : Expr} (_ : IsDefEq env U Γ A A')
    (_ : IsDefEq env U (LocalDecl.mk A .none :: Γ) B B')
    (ih1 : ExtD env' U Γ A A') (ih2 : ExtD env' U (LocalDecl.mk A .none :: Γ) B B') :
    ExtD env' U Γ (.pi A B) (.pi A' B') := IsDefEq.pi ih1 ih2
theorem ext_beta {Γ : Ctx} {A b a : Expr} (_ : HasType env U Γ a A) (ih : ExtT env' U Γ a A) :
    ExtD env' U Γ (.app (.lam A b) a) (Expr.inst b a) := IsDefEq.beta ih
theorem ext_zeta {Γ : Ctx} {T v b : Expr} : ExtD env' U Γ (.letE T v b) (Expr.inst b v) := IsDefEq.zeta
theorem ext_zetaDelta {Γ : Ctx} {i : Nat} {T v : Expr} (h : List.get? Γ i = .some (LocalDecl.mk T (.some v))) :
    ExtD env' U Γ (.bvar i) (Expr.liftN (i + 1) 0 v) := IsDefEq.zetaDelta h
theorem ext_delta (hx : Env.Extends env env') {Γ : Ctx} {c : Nat} {ls : List Level} {ci : ConstInfo} {v : Expr}
    (h1 : Env.find env c = .some ci) (h2 : ci.value = .some v) (h3 : List.length ls = ci.lparams) :
    ExtD env' U Γ (.const c ls) (Expr.instL ls v) := IsDefEq.delta (hx c ci h1) h2 h3
theorem ext_eta {Γ : Ctx} {f A B : Expr} (_ : HasType env U Γ f (.pi A B)) (ih : ExtT env' U Γ f (.pi A B)) :
    ExtD env' U Γ (.lam A (.app (Expr.liftN 1 0 f) (.bvar 0))) f := IsDefEq.eta ih
theorem ext_proofIrrel {Γ : Ctx} {p h h' : Expr}
    (_ : HasType env U Γ p (.sort .zero)) (_ : HasType env U Γ h p) (_ : HasType env U Γ h' p)
    (ihp : ExtT env' U Γ p (.sort .zero)) (ih1 : ExtT env' U Γ h p) (ih2 : ExtT env' U Γ h' p) :
    ExtD env' U Γ h h' := IsDefEq.proofIrrel ihp ih1 ih2
theorem ext_dproj {Γ : Ctx} {s i : Nat} {e e' : Expr} (_ : IsDefEq env U Γ e e') (ih : ExtD env' U Γ e e') :
    ExtD env' U Γ (.proj s i e) (.proj s i e') := IsDefEq.proj ih
theorem ext_declTypes (hx : Env.Extends env env') {c : Nat} {ls : List Level} {as : List Expr} {ts : List (Prod Expr Expr)}
    (h : declTypes env c ls as = .some ts) : declTypes env' c ls as = .some ts := by
  obtain ⟨ci, hf, hl, ha⟩ := declTypes_some h
  exact declTypes_intro (hx c ci hf) hl ha
theorem ext_iota (hx : Env.Extends env env') {Γ : Ctx} {c kc : Nat} {ls ls' : List Level} {ci : ConstInfo}
    {ri : RecInfo} {rule : RecRule} {args cargs : List Expr} {ts ts' : List (Prod Expr Expr)}
    (h1 : Env.find env c = .some ci) (h2 : ci.kind = .recursor ri) (h3 : List.length ls = ci.lparams)
    (h4 : List.length args = ri.nparams + ri.nmotives + ri.nminors + ri.nindices)
    (h5 : findRule ri.rules kc = .some rule) (h6 : List.length cargs = rule.nparams + rule.nfields)
    (hd : declTypes env c ls (args ++ .cons (Expr.apps (.const kc ls') cargs) .nil) = .some ts)
    (hd' : declTypes env kc ls' cargs = .some ts')
    (_ : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → HasType env U Γ p.1 p.2)
    (ih : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → ExtT env' U Γ p.1 p.2) :
    ExtD env' U Γ (.app (Expr.apps (.const c ls) args) (Expr.apps (.const kc ls') cargs))
      (Expr.apps (Expr.instL ls rule.rhs) (iotaArgs ri rule.nparams args cargs)) :=
  IsDefEq.iota (hx c ci h1) h2 h3 h4 h5 h6 (ext_declTypes hx hd) (ext_declTypes hx hd') ih
theorem ext_projIota (hx : Env.Extends env env') {Γ : Ctx} {S i c np nf : Nat} {ls : List Level}
    {args : List Expr} {a : Expr} {ts : List (Prod Expr Expr)} {l : Level}
    (h1 : Env.ctorOf env c = .some (S, (np, nf))) (h2 : List.length args = np + nf)
    (h3 : List.get? args (np + i) = .some a)
    (hd : declTypes env c ls args = .some ts)
    (_ : ∀ (i : Nat) (p : Prod Expr Expr), List.get? ts i = .some p → HasType env U Γ p.1 p.2)
    (_ : HasType env U Γ (Expr.apps (.const S ls) (ltake np args)) (.sort l))
    (_ : Level.alwaysZero l = true → ∀ (p : Prod Expr Expr), List.get? ts (np + i) = .some p → HasType env U Γ p.2 (.sort .zero))
    (ih : ∀ (i : Nat) (p : Prod Expr Expr), List.get? ts i = .some p → ExtT env' U Γ p.1 p.2)
    (ihl : ExtT env' U Γ (Expr.apps (.const S ls) (ltake np args)) (.sort l))
    (ihz : ∀ (_ : Level.alwaysZero l = true) (p : Prod Expr Expr) (_ : List.get? ts (np + i) = .some p), ExtT env' U Γ p.2 (.sort .zero)) :
    ExtD env' U Γ (.proj S i (Expr.apps (.const c ls) args)) a :=
  IsDefEq.projIota (ext_ctorOf hx h1) h2 h3 (ext_declTypes hx hd) ih ihl ihz
theorem ext_structEta (hx : Env.Extends env env') {Γ : Ctx} {t : Expr} {S np c nf : Nat} {ls : List Level}
    {ps : List Expr}
    (_ : HasType env U Γ t (Expr.apps (.const S ls) ps))
    (h2 : Env.structLike env S = .some (np, (c, nf))) (h3 : List.length ps = np)
    (ih : ExtT env' U Γ t (Expr.apps (.const S ls) ps)) :
    ExtD env' U Γ t (Expr.apps (.const c ls) (ps ++ Expr.projs S t 0 nf)) :=
  IsDefEq.structEta ih (ext_structLike hx h2) h3
theorem ext_litZero (hx : Env.Extends env env') {Γ : Ctx} (h : natStd env = true) :
    ExtD env' U Γ (.lit 0) (.const WK.natZero .nil) := IsDefEq.litZero (ext_natStd hx h)
theorem ext_litSucc (hx : Env.Extends env env') {Γ : Ctx} {m : Nat} (h : natStd env = true) :
    ExtD env' U Γ (.lit (m + 1)) (.app (.const WK.natSucc .nil) (.lit m)) := IsDefEq.litSucc (ext_natStd hx h)
theorem ext_strLit {Γ : Ctx} {s : List Nat} : ExtD env' U Γ (.str s) (strExpand s) := IsDefEq.strLit
theorem ext_quotLift (hx : Env.Extends env env') {Γ : Ctx} {ls ls' : List Level} {α r β f h α' r' a : Expr} {ts ts' : List (Prod Expr Expr)}
    (hq : quotOn env = true)
    (hd : declTypes env WK.quotLift ls
      (.cons α (.cons r (.cons β (.cons f (.cons h
          (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons a .nil)))) .nil)))))) = .some ts)
    (hd' : declTypes env WK.quotMk ls' (.cons α' (.cons r' (.cons a .nil))) = .some ts')
    (_ : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → HasType env U Γ p.1 p.2)
    (ih : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → ExtT env' U Γ p.1 p.2) :
    ExtD env' U Γ
      (Expr.apps (.const WK.quotLift ls)
        (.cons α (.cons r (.cons β (.cons f (.cons h
          (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons a .nil)))) .nil)))))))
      (.app f a) :=
  IsDefEq.quotLift (ext_quotOn hx hq) (ext_declTypes hx hd) (ext_declTypes hx hd') ih
theorem ext_quotInd (hx : Env.Extends env env') {Γ : Ctx} {ls ls' : List Level} {α r β h α' r' a : Expr} {ts ts' : List (Prod Expr Expr)}
    (hq : quotOn env = true)
    (hd : declTypes env WK.quotInd ls
      (.cons α (.cons r (.cons β (.cons h
          (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons a .nil)))) .nil))))) = .some ts)
    (hd' : declTypes env WK.quotMk ls' (.cons α' (.cons r' (.cons a .nil))) = .some ts')
    (_ : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → HasType env U Γ p.1 p.2)
    (ih : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → ExtT env' U Γ p.1 p.2) :
    ExtD env' U Γ
      (Expr.apps (.const WK.quotInd ls)
        (.cons α (.cons r (.cons β (.cons h
          (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons a .nil)))) .nil))))))
      (.app h a) :=
  IsDefEq.quotInd (ext_quotOn hx hq) (ext_declTypes hx hd) (ext_declTypes hx hd') ih

end

/-- Environment weakening for typing: a judgment in `env` holds in every
environment that extends it. -/
theorem HasType.extend {env env' : Env} {U : Nat} (hx : Env.Extends env env') {Γ : Ctx} {e T : Expr}
    (h : HasType env U Γ e T) : HasType env' U Γ e T :=
  @HasType.rec env U (fun Γ e T _ => ExtT env' U Γ e T) (fun Γ a b _ => ExtD env' U Γ a b)
    (@ext_bvar env' U) (@ext_sort env' U) (@ext_const env env' U hx) (@ext_app env env' U)
    (@ext_lam env env' U) (@ext_pi env env' U) (@ext_letE env env' U) (@ext_lit env env' U hx)
    (@ext_proj env env' U hx) (@ext_str env env' U) (@ext_conv env env' U)
    (@ext_refl env' U) (@ext_symm env env' U) (@ext_trans env env' U) (@ext_dsort env' U)
    (@ext_dconst env' U) (@ext_dapp env env' U) (@ext_dlam env env' U) (@ext_dpi env env' U)
    (@ext_beta env env' U) (@ext_zeta env' U) (@ext_zetaDelta env' U) (@ext_delta env env' U hx)
    (@ext_eta env env' U) (@ext_proofIrrel env env' U) (@ext_dproj env env' U) (@ext_iota env env' U hx)
    (@ext_projIota env env' U hx) (@ext_structEta env env' U hx) (@ext_litZero env env' U hx)
    (@ext_litSucc env env' U hx) (@ext_strLit env' U) (@ext_quotLift env env' U hx)
    (@ext_quotInd env env' U hx) Γ e T h

/-- Environment weakening for definitional equality. -/
theorem IsDefEq.extend {env env' : Env} {U : Nat} (hx : Env.Extends env env') {Γ : Ctx} {a b : Expr}
    (h : IsDefEq env U Γ a b) : IsDefEq env' U Γ a b :=
  @IsDefEq.rec env U (fun Γ e T _ => ExtT env' U Γ e T) (fun Γ a b _ => ExtD env' U Γ a b)
    (@ext_bvar env' U) (@ext_sort env' U) (@ext_const env env' U hx) (@ext_app env env' U)
    (@ext_lam env env' U) (@ext_pi env env' U) (@ext_letE env env' U) (@ext_lit env env' U hx)
    (@ext_proj env env' U hx) (@ext_str env env' U) (@ext_conv env env' U)
    (@ext_refl env' U) (@ext_symm env env' U) (@ext_trans env env' U) (@ext_dsort env' U)
    (@ext_dconst env' U) (@ext_dapp env env' U) (@ext_dlam env env' U) (@ext_dpi env env' U)
    (@ext_beta env env' U) (@ext_zeta env' U) (@ext_zetaDelta env' U) (@ext_delta env env' U hx)
    (@ext_eta env env' U) (@ext_proofIrrel env env' U) (@ext_dproj env env' U) (@ext_iota env env' U hx)
    (@ext_projIota env env' U hx) (@ext_structEta env env' U hx) (@ext_litZero env env' U hx)
    (@ext_litSucc env env' U hx) (@ext_strLit env' U) (@ext_quotLift env env' U hx)
    (@ext_quotInd env env' U hx) Γ a b h

end Selfcheck
