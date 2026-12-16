/-!
# Instantiation with definitionally equal terms and levels

`IsDefEq.instSeq_congr`: instantiating the same term with pointwise
definitionally equal terms (`Expr.instSeqAt`) and equivalent levels
(`Expr.instL`) gives definitionally equal terms, under any context
suffix. It needs no typing: every step is a congruence rule, `zeta`, or
the given equalities weakened.

`IsDefEq` has no congruence rule for `let`, so the `let` case unfolds both
sides by `zeta` and continues with the body instantiated by the value,
which is not a subterm. The induction is therefore on a size `Expr.esz`
that weighs a `let`-bound variable by the size of its value, so that
`b[v]` is smaller than `let x := v; b` (`Expr.esz_inst_lt`).
-/

import Selfcheck.InstSeq

namespace Selfcheck

namespace Expr

/-! ## A size that `zeta` decreases -/

/-- Push a weight for a new innermost variable. -/
def wcons (w : Nat) (ρ : Nat → Nat) : Nat → Nat
  | 0 => w
  | i + 1 => ρ i

/-- The size of a term when variable `i` weighs `ρ i`; a `let`-bound
variable weighs the size of its value. -/
def wsz : (Nat → Nat) → Expr → Nat
  | ρ, .bvar i => ρ i
  | _, .sort _ => 1
  | _, .const _ _ => 1
  | ρ, .app f a => wsz ρ f + wsz ρ a + 1
  | ρ, .lam A b => wsz ρ A + wsz (wcons 1 ρ) b + 1
  | ρ, .pi A b => wsz ρ A + wsz (wcons 1 ρ) b + 1
  | ρ, .letE T v b => wsz ρ T + wsz ρ v + wsz (wcons (wsz ρ v) ρ) b + 1
  | _, .lit _ => 1
  | _, .str _ => 1
  | ρ, .proj _ _ e => wsz ρ e + 1

/-- The size, with every free variable weighing 1. -/
def esz (e : Expr) : Nat := wsz (fun _ => 1) e

theorem wcons_congr (w : Nat) {ρ σ : Nat → Nat} (h : ∀ (i : Nat), ρ i = σ i) :
    ∀ (i : Nat), wcons w ρ i = wcons w σ i := by
  intro i
  cases i with
  | zero => rfl
  | succ i => exact h i

theorem wsz_congr : (e : Expr) → (ρ σ : Nat → Nat) → (∀ (i : Nat), ρ i = σ i) → wsz ρ e = wsz σ e := by
  intro e
  induction e with
  | bvar i => intro ρ σ h; exact h i
  | sort l => intro ρ σ _; rfl
  | const c us => intro ρ σ _; rfl
  | app f a ihf iha =>
    intro ρ σ h
    show wsz ρ f + wsz ρ a + 1 = wsz σ f + wsz σ a + 1
    rw [ihf ρ σ h, iha ρ σ h]
  | lam A b ihA ihb =>
    intro ρ σ h
    show wsz ρ A + wsz (wcons 1 ρ) b + 1 = wsz σ A + wsz (wcons 1 σ) b + 1
    rw [ihA ρ σ h, ihb _ _ (wcons_congr 1 h)]
  | pi A b ihA ihb =>
    intro ρ σ h
    show wsz ρ A + wsz (wcons 1 ρ) b + 1 = wsz σ A + wsz (wcons 1 σ) b + 1
    rw [ihA ρ σ h, ihb _ _ (wcons_congr 1 h)]
  | letE T v b ihT ihv ihb =>
    intro ρ σ h
    show wsz ρ T + wsz ρ v + wsz (wcons (wsz ρ v) ρ) b + 1 = wsz σ T + wsz σ v + wsz (wcons (wsz σ v) σ) b + 1
    rw [ihT ρ σ h, ihv ρ σ h, ihb _ _ (wcons_congr (wsz σ v) h)]
  | lit m => intro ρ σ _; rfl
  | str t => intro ρ σ _; rfl
  | proj s i e ih =>
    intro ρ σ h
    show wsz ρ e + 1 = wsz σ e + 1
    rw [ih ρ σ h]

theorem wcons_lt (w k : Nat) {ρ σ : Nat → Nat} (h : ∀ (i : Nat), i < k → σ i = ρ i) :
    ∀ (i : Nat), i < k + 1 → wcons w σ i = wcons w ρ i := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact h i (by omega)

theorem wcons_ge (w n k : Nat) {ρ σ : Nat → Nat} (h : ∀ (i : Nat), k ≤ i → σ i = ρ (i + n)) :
    ∀ (i : Nat), k + 1 ≤ i → wcons w σ i = wcons w ρ (i + n) := by
  intro i hi
  cases i with
  | zero => exact absurd hi (by omega)
  | succ i =>
    show σ i = wcons w ρ (i + 1 + n)
    rw [show i + 1 + n = (i + n) + 1 by omega]
    exact h i (by omega)

/-- Lifting moves the weights. -/
theorem wsz_liftN (n : Nat) : (e : Expr) → (k : Nat) → (ρ σ : Nat → Nat) →
    (∀ (i : Nat), i < k → σ i = ρ i) → (∀ (i : Nat), k ≤ i → σ i = ρ (i + n)) →
    wsz ρ (liftN n k e) = wsz σ e := by
  intro e
  induction e with
  | bvar i =>
    intro k ρ σ h1 h2
    by_cases h : i < k
    · rw [liftN_bvar_lt h]; exact Eq.symm (h1 i h)
    · rw [liftN_bvar_ge (by omega)]; exact Eq.symm (h2 i (by omega))
  | sort l => intro k ρ σ _ _; rfl
  | const c us => intro k ρ σ _ _; rfl
  | app f a ihf iha =>
    intro k ρ σ h1 h2
    show wsz ρ (liftN n k f) + wsz ρ (liftN n k a) + 1 = wsz σ f + wsz σ a + 1
    rw [ihf k ρ σ h1 h2, iha k ρ σ h1 h2]
  | lam A b ihA ihb =>
    intro k ρ σ h1 h2
    show wsz ρ (liftN n k A) + wsz (wcons 1 ρ) (liftN n (k + 1) b) + 1 = wsz σ A + wsz (wcons 1 σ) b + 1
    rw [ihA k ρ σ h1 h2, ihb (k + 1) _ _ (wcons_lt 1 k h1) (wcons_ge 1 n k h2)]
  | pi A b ihA ihb =>
    intro k ρ σ h1 h2
    show wsz ρ (liftN n k A) + wsz (wcons 1 ρ) (liftN n (k + 1) b) + 1 = wsz σ A + wsz (wcons 1 σ) b + 1
    rw [ihA k ρ σ h1 h2, ihb (k + 1) _ _ (wcons_lt 1 k h1) (wcons_ge 1 n k h2)]
  | letE T v b ihT ihv ihb =>
    intro k ρ σ h1 h2
    show wsz ρ (liftN n k T) + wsz ρ (liftN n k v) + wsz (wcons (wsz ρ (liftN n k v)) ρ) (liftN n (k + 1) b) + 1 =
      wsz σ T + wsz σ v + wsz (wcons (wsz σ v) σ) b + 1
    rw [ihT k ρ σ h1 h2, ihv k ρ σ h1 h2, ihb (k + 1) _ _ (wcons_lt _ k h1) (wcons_ge _ n k h2)]
  | lit m => intro k ρ σ _ _; rfl
  | str t => intro k ρ σ _ _; rfl
  | proj s i e ih =>
    intro k ρ σ h1 h2
    show wsz ρ (liftN n k e) + 1 = wsz σ e + 1
    rw [ih k ρ σ h1 h2]

theorem wcons_gt (w k : Nat) {ρ σ : Nat → Nat} (h : ∀ (i : Nat), k < i → σ i = ρ (i - 1)) :
    ∀ (i : Nat), k + 1 < i → wcons w σ i = wcons w ρ (i - 1) := by
  intro i hi
  cases i with
  | zero => exact absurd hi (by omega)
  | succ i =>
    cases i with
    | zero => exact absurd hi (by omega)
    | succ j =>
      show σ (j + 1) = wcons w ρ (j + 1 + 1 - 1)
      rw [show j + 1 + 1 - 1 = j + 1 by omega, h (j + 1) (by omega), show j + 1 - 1 = j by omega]
      rfl

/-- Instantiation gives the instantiated variable the weight of the term. -/
theorem wsz_instN (s : Expr) : (e : Expr) → (k : Nat) → (ρ σ : Nat → Nat) →
    (∀ (i : Nat), i < k → σ i = ρ i) → σ k = wsz (fun (j : Nat) => ρ (j + k)) s →
    (∀ (i : Nat), k < i → σ i = ρ (i - 1)) →
    wsz ρ (instN s k e) = wsz σ e := by
  intro e
  induction e with
  | bvar i =>
    intro k ρ σ h1 h2 h3
    by_cases h : i < k
    · rw [instN_bvar_lt h]; exact Eq.symm (h1 i h)
    · by_cases he : i = k
      · rw [he, instN_bvar_eq]
        show wsz ρ (liftN k 0 s) = σ k
        rw [h2]
        exact wsz_liftN k s 0 ρ (fun (j : Nat) => ρ (j + k)) (fun i hi => absurd hi (by omega)) (fun i _ => rfl)
      · rw [instN_bvar_gt (by omega)]; exact Eq.symm (h3 i (by omega))
  | sort l => intro k ρ σ _ _ _; rfl
  | const c us => intro k ρ σ _ _ _; rfl
  | app f a ihf iha =>
    intro k ρ σ h1 h2 h3
    show wsz ρ (instN s k f) + wsz ρ (instN s k a) + 1 = wsz σ f + wsz σ a + 1
    rw [ihf k ρ σ h1 h2 h3, iha k ρ σ h1 h2 h3]
  | lam A b ihA ihb =>
    intro k ρ σ h1 h2 h3
    have h2' : wcons 1 σ (k + 1) = wsz (fun (j : Nat) => wcons 1 ρ (j + (k + 1))) s := by
      show σ k = _
      rw [h2]
      exact wsz_congr s _ _ (fun j => rfl)
    show wsz ρ (instN s k A) + wsz (wcons 1 ρ) (instN s (k + 1) b) + 1 = wsz σ A + wsz (wcons 1 σ) b + 1
    rw [ihA k ρ σ h1 h2 h3, ihb (k + 1) _ _ (wcons_lt 1 k h1) h2' (wcons_gt 1 k h3)]
  | pi A b ihA ihb =>
    intro k ρ σ h1 h2 h3
    have h2' : wcons 1 σ (k + 1) = wsz (fun (j : Nat) => wcons 1 ρ (j + (k + 1))) s := by
      show σ k = _
      rw [h2]
      exact wsz_congr s _ _ (fun j => rfl)
    show wsz ρ (instN s k A) + wsz (wcons 1 ρ) (instN s (k + 1) b) + 1 = wsz σ A + wsz (wcons 1 σ) b + 1
    rw [ihA k ρ σ h1 h2 h3, ihb (k + 1) _ _ (wcons_lt 1 k h1) h2' (wcons_gt 1 k h3)]
  | letE T v b ihT ihv ihb =>
    intro k ρ σ h1 h2 h3
    have ev := ihv k ρ σ h1 h2 h3
    have h2' : wcons (wsz σ v) σ (k + 1) = wsz (fun (j : Nat) => wcons (wsz σ v) ρ (j + (k + 1))) s := by
      show σ k = _
      rw [h2]
      exact wsz_congr s _ _ (fun j => rfl)
    show wsz ρ (instN s k T) + wsz ρ (instN s k v) + wsz (wcons (wsz ρ (instN s k v)) ρ) (instN s (k + 1) b) + 1 =
      wsz σ T + wsz σ v + wsz (wcons (wsz σ v) σ) b + 1
    rw [ihT k ρ σ h1 h2 h3, ev, ihb (k + 1) _ _ (wcons_lt _ k h1) h2' (wcons_gt _ k h3)]
  | lit m => intro k ρ σ _ _ _; rfl
  | str t => intro k ρ σ _ _ _; rfl
  | proj p i e ih =>
    intro k ρ σ h1 h2 h3
    show wsz ρ (instN s k e) + 1 = wsz σ e + 1
    rw [ih k ρ σ h1 h2 h3]

/-- `zeta` decreases the size. -/
theorem esz_inst_lt (T v b : Expr) : esz (inst b v) < esz (letE T v b) := by
  have e : esz (inst b v) = wsz (wcons (esz v) (fun _ => 1)) b :=
    wsz_instN v b 0 (fun _ => 1) (wcons (esz v) (fun _ => 1)) (fun i hi => absurd hi (by omega))
      (wsz_congr v _ _ (fun j => rfl))
      (fun i hi => by
        cases i with
        | zero => exact absurd hi (by omega)
        | succ i => rfl)
  have e2 : esz (letE T v b) = esz T + esz v + wsz (wcons (esz v) (fun _ => 1)) b + 1 := rfl
  rw [e, e2]
  omega

theorem esz_binder (b : Expr) : wsz (wcons 1 (fun _ => 1)) b = esz b :=
  wsz_congr b _ _ (fun i => by cases i <;> rfl)

/-! ## `instSeqAt` and the term formers -/

theorem instSeqAt_fixed (d : Nat) : (as : List Expr) → (e : Expr) → (∀ (x : Expr) (k : Nat), instN x k e = e) →
    instSeqAt d as e = e := by
  intro as
  induction as with
  | nil => intro e _; rfl
  | cons x xs ih =>
    intro e h
    show instSeqAt d xs (instN x (d + List.length xs) e) = e
    rw [h]
    exact ih e h

theorem instSeqAt_app (d : Nat) : (as : List Expr) → (f a : Expr) →
    instSeqAt d as (app f a) = app (instSeqAt d as f) (instSeqAt d as a) := by
  intro as
  induction as with
  | nil => intro f a; rfl
  | cons x xs ih => intro f a; exact ih _ _

theorem instSeqAt_proj (d : Nat) (s i : Nat) : (as : List Expr) → (e : Expr) →
    instSeqAt d as (proj s i e) = proj s i (instSeqAt d as e) := by
  intro as
  induction as with
  | nil => intro e; rfl
  | cons x xs ih => intro e; exact ih _

theorem instSeqAt_lam (d : Nat) : (as : List Expr) → (A b : Expr) →
    instSeqAt d as (lam A b) = lam (instSeqAt d as A) (instSeqAt (d + 1) as b) := by
  intro as
  induction as generalizing d with
  | nil => intro A b; rfl
  | cons x xs ih =>
    intro A b
    show instSeqAt d xs (lam (instN x (d + List.length xs) A) (instN x (d + List.length xs + 1) b)) =
      lam (instSeqAt d xs (instN x (d + List.length xs) A)) (instSeqAt (d + 1) xs (instN x (d + 1 + List.length xs) b))
    rw [ih d, show d + List.length xs + 1 = d + 1 + List.length xs by omega]

theorem instSeqAt_pi (d : Nat) : (as : List Expr) → (A b : Expr) →
    instSeqAt d as (pi A b) = pi (instSeqAt d as A) (instSeqAt (d + 1) as b) := by
  intro as
  induction as generalizing d with
  | nil => intro A b; rfl
  | cons x xs ih =>
    intro A b
    show instSeqAt d xs (pi (instN x (d + List.length xs) A) (instN x (d + List.length xs + 1) b)) =
      pi (instSeqAt d xs (instN x (d + List.length xs) A)) (instSeqAt (d + 1) xs (instN x (d + 1 + List.length xs) b))
    rw [ih d, show d + List.length xs + 1 = d + 1 + List.length xs by omega]

theorem instSeqAt_letE (d : Nat) : (as : List Expr) → (T v b : Expr) →
    instSeqAt d as (letE T v b) = letE (instSeqAt d as T) (instSeqAt d as v) (instSeqAt (d + 1) as b) := by
  intro as
  induction as generalizing d with
  | nil => intro T v b; rfl
  | cons x xs ih =>
    intro T v b
    show instSeqAt d xs (letE (instN x (d + List.length xs) T) (instN x (d + List.length xs) v)
        (instN x (d + List.length xs + 1) b)) =
      letE (instSeqAt d xs (instN x (d + List.length xs) T)) (instSeqAt d xs (instN x (d + List.length xs) v))
        (instSeqAt (d + 1) xs (instN x (d + 1 + List.length xs) b))
    rw [ih d, show d + List.length xs + 1 = d + 1 + List.length xs by omega]

/-- Instantiating a `let` body by its value commutes with `instSeqAt`. -/
theorem instSeqAt_inst (d : Nat) : (as : List Expr) → (v B : Expr) →
    instN (instSeqAt d as v) 0 (instSeqAt (d + 1) as B) = instSeqAt d as (instN v 0 B) := by
  intro as
  induction as with
  | nil => intro v B; rfl
  | cons x xs ih =>
    intro v B
    show instN (instSeqAt d xs (instN x (d + List.length xs) v)) 0 (instSeqAt (d + 1) xs (instN x (d + 1 + List.length xs) B)) =
      instSeqAt d xs (instN x (d + List.length xs) (instN v 0 B))
    have q := instN_instN x v B 0 (d + List.length xs)
    rw [Nat.add_zero, Nat.add_zero] at q
    rw [ih, q, show d + List.length xs + 1 = d + 1 + List.length xs by omega]

/-- A term lifted over the instantiated variables is only lowered. -/
theorem instSeqAt_lift (d : Nat) (a : Expr) : (as : List Expr) →
    instSeqAt d as (liftN (d + List.length as) 0 a) = liftN d 0 a := by
  intro as
  induction as with
  | nil => rfl
  | cons x xs ih =>
    show instSeqAt d xs (instN x (d + List.length xs) (liftN (d + List.length xs + 1) 0 a)) = liftN d 0 a
    rw [instN_lift_cancel x (d + List.length xs) a 0 (d + List.length xs) (Nat.zero_le _) (by omega)]
    exact ih

end Expr

/-! ## Congruence -/

theorem IsDefEqs.length {env : Env} {U : Nat} {Γ : Ctx} {as bs : List Expr} (h : IsDefEqs env U Γ as bs) :
    List.length as = List.length bs := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

/-- A variable instantiated by pointwise equal terms. -/
theorem IsDefEq.instSeq_bvar {env : Env} {U : Nat} (hc : Env.Closed env) {Γ : Ctx} {as as' : List Expr}
    (ha : IsDefEqs env U Γ as as') : (Δ : Ctx) → (i : Nat) →
    IsDefEq env U (Δ ++ Γ) (Expr.instSeqAt (List.length Δ) as (.bvar i)) (Expr.instSeqAt (List.length Δ) as' (.bvar i)) := by
  induction ha with
  | nil => intro Δ i; exact IsDefEq.refl _
  | cons hab hs ih =>
    intro Δ i
    rename_i a b xs ys
    have hl := IsDefEqs.length hs
    show IsDefEq env U (Δ ++ Γ) (Expr.instSeqAt (List.length Δ) xs (Expr.instN a (List.length Δ + List.length xs) (.bvar i)))
      (Expr.instSeqAt (List.length Δ) ys (Expr.instN b (List.length Δ + List.length ys) (.bvar i)))
    rw [← hl]
    by_cases h : i < List.length Δ + List.length xs
    · rw [Expr.instN_bvar_lt h, Expr.instN_bvar_lt h]; exact ih Δ i
    · by_cases he : i = List.length Δ + List.length xs
      · rw [he, Expr.instN_bvar_eq, Expr.instN_bvar_eq, Expr.instSeqAt_lift, hl, Expr.instSeqAt_lift]
        exact IsDefEq.weaken hc hab (List.length Δ) 0 (Δ ++ Γ) (CtxLift.base rfl)
      · rw [Expr.instN_bvar_gt (by omega), Expr.instN_bvar_gt (by omega)]; exact ih Δ (i - 1)

/-- Instantiating a term with pointwise definitionally equal terms and
equivalent levels gives definitionally equal terms, under any context
suffix `Δ`. -/
theorem IsDefEq.instSeq_congr {env : Env} {U : Nat} (hc : Env.Closed env) {Γ : Ctx} {ls ls' : List Level}
    (hl : Level.Equivs ls ls') {as as' : List Expr} (ha : IsDefEqs env U Γ as as') :
    ∀ (X : Expr) (Δ : Ctx), IsDefEq env U (Δ ++ Γ)
      (Expr.instSeqAt (List.length Δ) as (Expr.instL ls X)) (Expr.instSeqAt (List.length Δ) as' (Expr.instL ls' X)) := by
  have main : ∀ (n : Nat) (X : Expr), Expr.esz X < n → ∀ (Δ : Ctx), IsDefEq env U (Δ ++ Γ)
      (Expr.instSeqAt (List.length Δ) as (Expr.instL ls X)) (Expr.instSeqAt (List.length Δ) as' (Expr.instL ls' X)) := by
    intro n
    induction n with
    | zero => intro X hX; exact absurd hX (by omega)
    | succ n ih =>
      intro X hX Δ
      cases X with
      | bvar i => exact IsDefEq.instSeq_bvar hc ha Δ i
      | sort l =>
        show IsDefEq env U (Δ ++ Γ) (Expr.instSeqAt _ as (.sort (Level.inst ls l))) (Expr.instSeqAt _ as' (.sort (Level.inst ls' l)))
        rw [Expr.instSeqAt_fixed _ as (.sort (Level.inst ls l)) (fun _ _ => rfl),
          Expr.instSeqAt_fixed _ as' (.sort (Level.inst ls' l)) (fun _ _ => rfl)]
        exact IsDefEq.sort (Level.inst_equivs hl l)
      | const c us =>
        show IsDefEq env U (Δ ++ Γ) (Expr.instSeqAt _ as (.const c (List.map (Level.inst ls) us)))
          (Expr.instSeqAt _ as' (.const c (List.map (Level.inst ls') us)))
        rw [Expr.instSeqAt_fixed _ as (.const c (List.map (Level.inst ls) us)) (fun _ _ => rfl),
          Expr.instSeqAt_fixed _ as' (.const c (List.map (Level.inst ls') us)) (fun _ _ => rfl)]
        exact IsDefEq.const (Level.map_inst_equivs hl us)
      | app f a =>
        have e : Expr.esz (.app f a) = Expr.esz f + Expr.esz a + 1 := rfl
        show IsDefEq env U (Δ ++ Γ) (Expr.instSeqAt _ as (.app (Expr.instL ls f) (Expr.instL ls a)))
          (Expr.instSeqAt _ as' (.app (Expr.instL ls' f) (Expr.instL ls' a)))
        rw [Expr.instSeqAt_app, Expr.instSeqAt_app]
        exact IsDefEq.app (ih f (by omega) Δ) (ih a (by omega) Δ)
      | lam A b =>
        have e : Expr.esz (.lam A b) = Expr.esz A + Expr.wsz (Expr.wcons 1 (fun _ => 1)) b + 1 := rfl
        rw [Expr.esz_binder] at e
        show IsDefEq env U (Δ ++ Γ) (Expr.instSeqAt _ as (.lam (Expr.instL ls A) (Expr.instL ls b)))
          (Expr.instSeqAt _ as' (.lam (Expr.instL ls' A) (Expr.instL ls' b)))
        rw [Expr.instSeqAt_lam, Expr.instSeqAt_lam]
        exact IsDefEq.lam (ih A (by omega) Δ) (ih b (by omega) (LocalDecl.mk _ .none :: Δ))
      | pi A b =>
        have e : Expr.esz (.pi A b) = Expr.esz A + Expr.wsz (Expr.wcons 1 (fun _ => 1)) b + 1 := rfl
        rw [Expr.esz_binder] at e
        show IsDefEq env U (Δ ++ Γ) (Expr.instSeqAt _ as (.pi (Expr.instL ls A) (Expr.instL ls b)))
          (Expr.instSeqAt _ as' (.pi (Expr.instL ls' A) (Expr.instL ls' b)))
        rw [Expr.instSeqAt_pi, Expr.instSeqAt_pi]
        exact IsDefEq.pi (ih A (by omega) Δ) (ih b (by omega) (LocalDecl.mk _ .none :: Δ))
      | letE T v b =>
        have hlt := Expr.esz_inst_lt T v b
        have r := ih (Expr.inst b v) (by omega) Δ
        rw [show Expr.inst b v = Expr.instN v 0 b from rfl, Expr.instL_instN, Expr.instL_instN,
          ← Expr.instSeqAt_inst, ← Expr.instSeqAt_inst] at r
        show IsDefEq env U (Δ ++ Γ) (Expr.instSeqAt _ as (.letE (Expr.instL ls T) (Expr.instL ls v) (Expr.instL ls b)))
          (Expr.instSeqAt _ as' (.letE (Expr.instL ls' T) (Expr.instL ls' v) (Expr.instL ls' b)))
        rw [Expr.instSeqAt_letE, Expr.instSeqAt_letE]
        exact IsDefEq.trans IsDefEq.zeta (IsDefEq.trans r (IsDefEq.symm IsDefEq.zeta))
      | lit m =>
        show IsDefEq env U (Δ ++ Γ) (Expr.instSeqAt _ as (.lit m)) (Expr.instSeqAt _ as' (.lit m))
        rw [Expr.instSeqAt_fixed _ as (.lit m) (fun _ _ => rfl), Expr.instSeqAt_fixed _ as' (.lit m) (fun _ _ => rfl)]
        exact IsDefEq.refl _
      | str s =>
        show IsDefEq env U (Δ ++ Γ) (Expr.instSeqAt _ as (.str s)) (Expr.instSeqAt _ as' (.str s))
        rw [Expr.instSeqAt_fixed _ as (.str s) (fun _ _ => rfl), Expr.instSeqAt_fixed _ as' (.str s) (fun _ _ => rfl)]
        exact IsDefEq.refl _
      | proj s i e =>
        have e1 : Expr.esz (.proj s i e) = Expr.esz e + 1 := rfl
        show IsDefEq env U (Δ ++ Γ) (Expr.instSeqAt _ as (.proj s i (Expr.instL ls e)))
          (Expr.instSeqAt _ as' (.proj s i (Expr.instL ls' e)))
        rw [Expr.instSeqAt_proj, Expr.instSeqAt_proj]
        exact IsDefEq.proj (ih e (by omega) Δ)
  intro X Δ
  exact main (Expr.esz X + 1) X (by omega) Δ

end Selfcheck
