/-!
# Soundness of the reference checker

`checkDecls_sound`: if the reference checker accepts a list of
declarations, then replaying them is valid in the type theory of
`Selfcheck.Typing`: every declaration's type is a type and every value has
its declared type (`Replays`).

The proof goes one level of the checker at a time. `Sound env U r` says
that the procedures `r` only produce derivable judgments: every type `r`
infers is a type of the term, `r.whnf` returns a definitionally equal
term, and `r.isDefEq` answers `true` only for definitionally equal terms.
`bot` is sound, and `step` preserves soundness (`step_sound`), so the
checker is sound at every fuel (`fns_sound`). No property of the typing
judgment itself is used (no substitution lemma, subject reduction or
confluence): every step of the checker is an instance of a rule.
-/

import Selfcheck.Checker

namespace Selfcheck

/-! ## Booleans and numbers -/

theorem band_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a
  · cases h
  · exact ⟨rfl, h⟩

theorem bor_true {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl

theorem le_nmax_left (a b : Nat) : a ≤ nmax a b := by
  unfold nmax
  by_cases h : a ≤ b
  · rw [if_pos h] <;> exact h
  · rw [if_neg h] <;> omega

theorem le_nmax_right (a b : Nat) : b ≤ nmax a b := by
  unfold nmax
  by_cases h : a ≤ b
  · rw [if_pos h] <;> omega
  · rw [if_neg h] <;> omega

theorem nmax_le {a b c : Nat} (h1 : a ≤ c) (h2 : b ≤ c) : nmax a b ≤ c := by
  unfold nmax
  by_cases h : a ≤ b
  · rw [if_pos h]; exact h2
  · rw [if_neg h]; exact h1

theorem nmax_zero_zero : nmax 0 0 = 0 := rfl

/-! ## Universe levels -/

namespace Level

theorem beq_eq : (a b : Level) → beq a b = true → a = b := by
  intro a
  induction a with
  | zero => intro b h; cases b <;> first | rfl | cases h
  | succ a ih =>
    intro b h
    cases b with
    | succ b => rw [ih b h]
    | _ => cases h
  | max a a' ih ih' =>
    intro b h
    cases b with
    | max b b' =>
      obtain ⟨h1, h2⟩ := band_true h
      rw [ih b h1, ih' b' h2]
    | _ => cases h
  | imax a a' ih ih' =>
    intro b h
    cases b with
    | imax b b' =>
      obtain ⟨h1, h2⟩ := band_true h
      rw [ih b h1, ih' b' h2]
    | _ => cases h
  | param i =>
    intro b h
    cases b with
    | param j => rw [Nat.eq_of_beq_eq_true i j h]
    | _ => cases h

theorem alwaysZero_sound : (l : Level) → alwaysZero l = true → ∀ σ, eval σ l = 0 := by
  intro l
  induction l with
  | zero => intro _ σ; rfl
  | succ l ih => intro h; cases h
  | max a b iha ihb =>
    intro h σ
    obtain ⟨h1, h2⟩ := band_true h
    show nmax (eval σ a) (eval σ b) = 0
    rw [iha h1 σ, ihb h2 σ]
    rfl
  | imax a b iha ihb =>
    intro h σ
    show (if eval σ b = 0 then 0 else nmax (eval σ a) (eval σ b)) = 0
    rw [if_pos (ihb h σ)]
  | param i => intro h; cases h

theorem neverZero_sound : (l : Level) → neverZero l = true → ∀ σ, eval σ l ≠ 0 := by
  intro l
  induction l with
  | zero => intro h; cases h
  | succ l ih => intro _ σ; show eval σ l + 1 ≠ 0; omega
  | max a b iha ihb =>
    intro h σ
    show nmax (eval σ a) (eval σ b) ≠ 0
    cases bor_true h with
    | inl h1 => have := iha h1 σ; have := le_nmax_left (eval σ a) (eval σ b); omega
    | inr h2 => have := ihb h2 σ; have := le_nmax_right (eval σ a) (eval σ b); omega
  | imax a b iha ihb =>
    intro h σ
    show (if eval σ b = 0 then 0 else nmax (eval σ a) (eval σ b)) ≠ 0
    have hb := ihb h σ
    rw [if_neg hb]
    have := le_nmax_right (eval σ a) (eval σ b)
    omega
  | param i => intro h; cases h

theorem eval_imax_le (σ : Nat → Nat) (a b : Level) : eval σ (imax a b) ≤ nmax (eval σ a) (eval σ b) := by
  show (if eval σ b = 0 then 0 else nmax (eval σ a) (eval σ b)) ≤ nmax (eval σ a) (eval σ b)
  by_cases h : eval σ b = 0
  · rw [if_pos h] <;> omega
  · rw [if_neg h] <;> omega

theorem le_eval_imax (σ : Nat → Nat) (a b : Level) : eval σ b ≤ eval σ (imax a b) := by
  show eval σ b ≤ (if eval σ b = 0 then 0 else nmax (eval σ a) (eval σ b))
  by_cases h : eval σ b = 0
  · rw [if_pos h] <;> omega
  · rw [if_neg h] <;> exact le_nmax_right _ _

theorem nmax_succ (a b : Nat) : nmax (a + 1) (b + 1) = nmax a b + 1 := by
  unfold nmax
  by_cases h : a ≤ b
  · rw [if_pos h, if_pos (show a + 1 ≤ b + 1 by omega)]
  · rw [if_neg h, if_neg (show ¬(a + 1 ≤ b + 1) by omega)]

theorem succMax_eval (σ : Nat → Nat) : (l : Level) → eval σ (succMax l) = eval σ l + 1 := by
  intro l
  induction l with
  | max a b iha ihb =>
    show nmax (eval σ (succMax a)) (eval σ (succMax b)) = nmax (eval σ a) (eval σ b) + 1
    rw [iha, ihb, nmax_succ]
  | _ => rfl

theorem simp_eval (σ : Nat → Nat) : (l : Level) → eval σ (simp l) = eval σ l := by
  intro l
  induction l with
  | zero => rfl
  | succ l ih => show eval σ (succMax (simp l)) = eval σ l + 1; rw [succMax_eval, ih]
  | max a b iha ihb =>
    show nmax (eval σ (simp a)) (eval σ (simp b)) = nmax (eval σ a) (eval σ b)
    rw [iha, ihb]
  | imax a b iha ihb =>
    show eval σ (if neverZero b then max (simp a) (simp b)
      else if alwaysZero b then zero else imax (simp a) (simp b)) =
      (if eval σ b = 0 then 0 else nmax (eval σ a) (eval σ b))
    by_cases hn : neverZero b = true
    · rw [if_pos hn, if_neg (neverZero_sound b hn σ)]
      show nmax (eval σ (simp a)) (eval σ (simp b)) = _
      rw [iha, ihb]
    · rw [if_neg hn]
      by_cases hz : alwaysZero b = true
      · rw [if_pos hz, if_pos (alwaysZero_sound b hz σ)]
        rfl
      · rw [if_neg hz]
        show (if eval σ (simp b) = 0 then 0 else nmax (eval σ (simp a)) (eval σ (simp b))) = _
        rw [iha, ihb]
  | param i => rfl

theorem geqF_sound : (n : Nat) → (l₁ l₂ : Level) → geqF n l₁ l₂ = true → ∀ σ, eval σ l₂ ≤ eval σ l₁ := by
  intro n
  induction n with
  | zero => intro l₁ l₂ h; cases h
  | succ n ih =>
    intro l₁ l₂ h σ
    unfold geqF at h
    by_cases hb : beq l₁ l₂ = true
    · rw [beq_eq l₁ l₂ hb] <;> omega
    · rw [if_neg hb] at h
      cases l₂ with
      | zero => show 0 ≤ _; omega
      | max a b =>
        obtain ⟨h1, h2⟩ := band_true h
        exact nmax_le (ih l₁ a h1 σ) (ih l₁ b h2 σ)
      | imax a b =>
        obtain ⟨h1, h2⟩ := band_true h
        exact Nat.le_trans (eval_imax_le σ a b) (nmax_le (ih l₁ a h1 σ) (ih l₁ b h2 σ))
      | succ b =>
        cases l₁ with
        | succ a =>
          cases bor_true h with
          | inl h1 => have := ih a b h1 σ; show eval σ b + 1 ≤ eval σ a + 1; omega
          | inr h2 => have := ih a (succ b) h2 σ; show eval σ (succ b) ≤ eval σ a + 1; omega
        | max a a' =>
          cases bor_true h with
          | inl h1 => exact Nat.le_trans (ih a _ h1 σ) (le_nmax_left _ _)
          | inr h2 => exact Nat.le_trans (ih a' _ h2 σ) (le_nmax_right _ _)
        | imax a a' => exact Nat.le_trans (ih a' _ h σ) (le_eval_imax σ a a')
        | zero => cases h
        | param _ => cases h
      | param i =>
        cases l₁ with
        | succ a =>
          cases bor_true h with
          | inl h1 => cases h1
          | inr h2 => have := ih a (param i) h2 σ; show eval σ (param i) ≤ eval σ a + 1; omega
        | max a a' =>
          cases bor_true h with
          | inl h1 => exact Nat.le_trans (ih a _ h1 σ) (le_nmax_left _ _)
          | inr h2 => exact Nat.le_trans (ih a' _ h2 σ) (le_nmax_right _ _)
        | imax a a' => exact Nat.le_trans (ih a' _ h σ) (le_eval_imax σ a a')
        | zero => cases h
        | param _ => cases h

theorem equiv_sound {l₁ l₂ : Level} (h : equiv l₁ l₂ = true) : Equiv l₁ l₂ := by
  intro σ
  cases bor_true h with
  | inl h1 => rw [beq_eq l₁ l₂ h1]
  | inr h2 =>
    obtain ⟨h3, h4⟩ := band_true h2
    have e1 := geqF_sound 1000 (simp l₁) (simp l₂) h3 σ
    have e2 := geqF_sound 1000 (simp l₂) (simp l₁) h4 σ
    rw [simp_eval, simp_eval] at e1 e2
    omega

theorem equivs_sound : (as bs : List Level) → equivs as bs = true → Equivs as bs := by
  intro as
  induction as with
  | nil =>
    intro bs h
    cases bs with
    | nil => exact Equivs.nil
    | cons _ _ => cases h
  | cons a as ih =>
    intro bs h
    cases bs with
    | nil => cases h
    | cons b bs =>
      obtain ⟨h1, h2⟩ := band_true h
      exact Equivs.cons (equiv_sound h1) (ih bs h2)

theorem equiv_zero {l : Level} (h : alwaysZero l = true) : Equiv l zero :=
  fun σ => alwaysZero_sound l h σ

end Level

theorem levelsBeq_eq : (as bs : List Level) → levelsBeq as bs = true → as = bs := by
  intro as
  induction as with
  | nil =>
    intro bs h
    cases bs with
    | nil => rfl
    | cons _ _ => cases h
  | cons a as ih =>
    intro bs h
    cases bs with
    | nil => cases h
    | cons b bs =>
      obtain ⟨h1, h2⟩ := band_true h
      rw [Level.beq_eq a b h1, ih bs h2]

/-! ## Terms -/

theorem Expr.beq_eq : (a b : Expr) → Expr.beq a b = true → a = b := by
  intro a
  induction a with
  | bvar i =>
    intro b h
    cases b with
    | bvar j => rw [Nat.eq_of_beq_eq_true i j h]
    | _ => cases h
  | sort l =>
    intro b h
    cases b with
    | sort l' => rw [Level.beq_eq l l' h]
    | _ => cases h
  | const c ls =>
    intro b h
    cases b with
    | const c' ls' =>
      obtain ⟨h1, h2⟩ := band_true h
      rw [Nat.eq_of_beq_eq_true c c' h1, levelsBeq_eq ls ls' h2]
    | _ => cases h
  | app f a ihf iha =>
    intro b h
    cases b with
    | app g b =>
      obtain ⟨h1, h2⟩ := band_true h
      rw [ihf g h1, iha b h2]
    | _ => cases h
  | lam A t ihA iht =>
    intro b h
    cases b with
    | lam B u =>
      obtain ⟨h1, h2⟩ := band_true h
      rw [ihA B h1, iht u h2]
    | _ => cases h
  | pi A t ihA iht =>
    intro b h
    cases b with
    | pi B u =>
      obtain ⟨h1, h2⟩ := band_true h
      rw [ihA B h1, iht u h2]
    | _ => cases h
  | letE T v t ihT ihv iht =>
    intro b h
    cases b with
    | letE T' v' u =>
      obtain ⟨h12, h3⟩ := band_true h
      obtain ⟨h1, h2⟩ := band_true h12
      rw [ihT T' h1, ihv v' h2, iht u h3]
    | _ => cases h
  | lit n =>
    intro b h
    cases b with
    | lit m => rw [Nat.eq_of_beq_eq_true n m h]
    | _ => cases h
  | proj s i e ih =>
    intro b h
    cases b with
    | proj s' i' e' =>
      obtain ⟨h12, h3⟩ := band_true h
      obtain ⟨h1, h2⟩ := band_true h12
      rw [Nat.eq_of_beq_eq_true s s' h1, Nat.eq_of_beq_eq_true i i' h2, ih e' h3]
    | _ => cases h

/-! ## Soundness of one level -/

/-- The procedures `r` only produce derivable judgments. -/
structure Sound (env : Env) (U : Nat) (r : Fns) : Prop where
  infer : ∀ {Γ : Ctx} {e T : Expr}, r.infer Γ e = .some T → HasType env U Γ e T
  whnf : ∀ (Γ : Ctx) (e : Expr), IsDefEq env U Γ e (r.whnf Γ e)
  isDefEq : ∀ {Γ : Ctx} {a b : Expr}, r.isDefEq Γ a b = true → IsDefEq env U Γ a b

theorem bot_sound (env : Env) (U : Nat) : Sound env U bot :=
  Sound.mk (fun h => by cases h) (fun _ e => IsDefEq.refl e) (fun h => by cases h)

section
variable {env : Env} {U : Nat} {r : Fns}

theorem Sound.check (hr : Sound env U r) {Γ : Ctx} {e T : Expr} (h : r.check Γ e T = true) :
    HasType env U Γ e T := by
  unfold Fns.check at h
  cases hi : r.infer Γ e with
  | none => rw [hi] at h; cases h
  | some T' =>
    rw [hi] at h
    try dsimp only at h
    exact HasType.conv (hr.infer hi) (hr.isDefEq h)

theorem Sound.inferSort (hr : Sound env U r) {Γ : Ctx} {A : Expr} {u : Level} (h : r.inferSort Γ A = .some u) :
    HasType env U Γ A (.sort u) := by
  unfold Fns.inferSort at h
  cases hi : r.infer Γ A with
  | none => rw [hi] at h; cases h
  | some S =>
    rw [hi] at h
    try dsimp only at h
    have hS := hr.infer hi
    have hw := hr.whnf Γ S
    cases hs : r.whnf Γ S with
    | sort u' =>
      rw [hs] at h hw
      cases h
      exact HasType.conv hS hw
    | _ => rw [hs] at h; cases h

/-! ### Inference -/

theorem inferApp_sound (hr : Sound env U r) {Γ : Ctx} {f F a T : Expr} (hf : HasType env U Γ f F)
    (h : inferApp r Γ F a = .some T) : HasType env U Γ (.app f a) T := by
  unfold inferApp at h
  have hw := hr.whnf Γ F
  cases hs : r.whnf Γ F with
  | pi A B =>
    rw [hs] at h hw
    try dsimp only at h
    by_cases hc : r.check Γ a A = true
    · rw [if_pos hc] at h
      cases h
      exact HasType.app (HasType.conv hf hw) (hr.check hc)
    · rw [if_neg hc] at h
      cases h
  | _ => rw [hs] at h; cases h

theorem inferConst_sound {Γ : Ctx} {c : Nat} {ls : List Level} {T : Expr}
    (h : inferConst env U c ls = .some T) : HasType env U Γ (.const c ls) T := by
  unfold inferConst at h
  cases hf : Env.find env c with
  | none => rw [hf] at h; cases h
  | some ci =>
    rw [hf] at h
    try dsimp only at h
    by_cases hc : (Nat.beq (List.length ls) ci.lparams && Level.allWf U ls) = true
    · rw [if_pos hc] at h
      cases h
      obtain ⟨h1, h2⟩ := band_true hc
      exact HasType.const hf (Nat.eq_of_beq_eq_true _ _ h1) h2
    · rw [if_neg hc] at h
      cases h

theorem stepInfer_sound (hr : Sound env U r) {Γ : Ctx} {e T : Expr} (h : stepInfer env U r Γ e = .some T) :
    HasType env U Γ e T := by
  cases e with
  | bvar i =>
    unfold stepInfer at h
    try dsimp only at h
    cases hn : nth? Γ i with
    | none => rw [hn] at h; cases h
    | some d =>
      rw [hn] at h
      try dsimp only at h
      cases h
      exact HasType.bvar hn
  | sort l =>
    unfold stepInfer at h
    try dsimp only at h
    by_cases hw : Level.wf U l = true
    · rw [if_pos hw] at h
      cases h
      exact HasType.sort hw
    · rw [if_neg hw] at h
      cases h
  | const c ls =>
    unfold stepInfer at h
    try dsimp only at h
    exact inferConst_sound h
  | app f a =>
    unfold stepInfer at h
    try dsimp only at h
    cases hi : r.infer Γ f with
    | none => rw [hi] at h; cases h
    | some F =>
      rw [hi] at h
      try dsimp only at h
      exact inferApp_sound hr (hr.infer hi) h
  | lam A b =>
    unfold stepInfer at h
    try dsimp only at h
    cases hs : r.inferSort Γ A with
    | none => rw [hs] at h; cases h
    | some u =>
      rw [hs] at h
      try dsimp only at h
      cases hb : r.infer (LocalDecl.mk A .none :: Γ) b with
      | none => rw [hb] at h; cases h
      | some B =>
        rw [hb] at h
        try dsimp only at h
        cases h
        exact HasType.lam (hr.inferSort hs) (hr.infer hb)
  | pi A B =>
    unfold stepInfer at h
    try dsimp only at h
    cases hs : r.inferSort Γ A with
    | none => rw [hs] at h; cases h
    | some u =>
      rw [hs] at h
      try dsimp only at h
      cases hb : r.inferSort (LocalDecl.mk A .none :: Γ) B with
      | none => rw [hb] at h; cases h
      | some v =>
        rw [hb] at h
        try dsimp only at h
        cases h
        exact HasType.pi (hr.inferSort hs) (hr.inferSort hb)
  | letE T' v b =>
    unfold stepInfer at h
    try dsimp only at h
    cases hs : r.inferSort Γ T' with
    | none => rw [hs] at h; cases h
    | some u =>
      rw [hs] at h
      try dsimp only at h
      by_cases hc : r.check Γ v T' = true
      · rw [if_pos hc] at h
        cases hb : r.infer (LocalDecl.mk T' (.some v) :: Γ) b with
        | none => rw [hb] at h; cases h
        | some B =>
          rw [hb] at h
          try dsimp only at h
          cases h
          exact HasType.letE (hr.inferSort hs) (hr.check hc) (hr.infer hb)
      · rw [if_neg hc] at h
        cases h
  | lit n => unfold stepInfer at h; cases h
  | proj s i e => unfold stepInfer at h; cases h

/-! ### Weak head normalization -/

theorem whnfApp_sound (hr : Sound env U r) (Γ : Ctx) (f' a : Expr) :
    IsDefEq env U Γ (.app f' a) (whnfApp r Γ f' a) := by
  cases f' with
  | lam A b => exact IsDefEq.trans IsDefEq.beta (hr.whnf Γ (Expr.inst b a))
  | _ => exact IsDefEq.refl _

theorem whnfBVar_sound (hr : Sound env U r) (Γ : Ctx) (i : Nat) :
    IsDefEq env U Γ (.bvar i) (whnfBVar r Γ i) := by
  unfold whnfBVar
  cases hn : nth? Γ i with
  | none => exact IsDefEq.refl _
  | some d =>
    cases d with
    | mk T ov =>
      cases ov with
      | none => exact IsDefEq.refl _
      | some v => exact IsDefEq.trans (IsDefEq.zetaDelta hn) (hr.whnf Γ _)

theorem whnfConst_sound (hr : Sound env U r) (Γ : Ctx) (c : Nat) (ls : List Level) :
    IsDefEq env U Γ (.const c ls) (whnfConst env r Γ c ls) := by
  unfold whnfConst
  cases hf : Env.find env c with
  | none => exact IsDefEq.refl _
  | some ci =>
    dsimp only
    cases hv : ci.value with
    | none => exact IsDefEq.refl _
    | some v =>
      dsimp only
      by_cases hl : Nat.beq (List.length ls) ci.lparams = true
      · rw [if_pos hl]
        exact IsDefEq.trans (IsDefEq.delta hf hv (Nat.eq_of_beq_eq_true _ _ hl)) (hr.whnf Γ _)
      · rw [if_neg hl]
        exact IsDefEq.refl _

theorem stepWhnf_sound (hr : Sound env U r) (Γ : Ctx) (e : Expr) :
    IsDefEq env U Γ e (stepWhnf env r Γ e) := by
  cases e with
  | bvar i => exact whnfBVar_sound hr Γ i
  | app f a =>
    exact IsDefEq.trans (IsDefEq.app (hr.whnf Γ f) (IsDefEq.refl a)) (whnfApp_sound hr Γ (r.whnf Γ f) a)
  | letE T v b => exact IsDefEq.trans IsDefEq.zeta (hr.whnf Γ (Expr.inst b v))
  | const c ls => exact whnfConst_sound hr Γ c ls
  | sort l => exact IsDefEq.refl _
  | lam A b => exact IsDefEq.refl _
  | pi A b => exact IsDefEq.refl _
  | lit n => exact IsDefEq.refl _
  | proj s i e => exact IsDefEq.refl _

/-! ### Definitional equality -/

theorem etaCheck_sound (hr : Sound env U r) {Γ : Ctx} {A b f : Expr} (h : etaCheck r Γ A b f = true) :
    IsDefEq env U Γ (.lam A b) f := by
  unfold etaCheck at h
  cases hi : r.infer Γ f with
  | none => rw [hi] at h; cases h
  | some F =>
    rw [hi] at h
    try dsimp only at h
    have hw := hr.whnf Γ F
    cases hs : r.whnf Γ F with
    | pi A' B' =>
      rw [hs] at h hw
      try dsimp only at h
      exact IsDefEq.trans (hr.isDefEq h) (IsDefEq.eta (HasType.conv (hr.infer hi) hw))
    | _ => rw [hs] at h; cases h

theorem defEq_bvar {Γ : Ctx} {i j : Nat} (h : Nat.beq i j = true) : IsDefEq env U Γ (.bvar i) (.bvar j) := by
  rw [Nat.eq_of_beq_eq_true i j h]
  exact IsDefEq.refl _

theorem defEq_lit {Γ : Ctx} {i j : Nat} (h : Nat.beq i j = true) : IsDefEq env U Γ (.lit i) (.lit j) := by
  rw [Nat.eq_of_beq_eq_true i j h]
  exact IsDefEq.refl _

theorem defEq_sort {Γ : Ctx} {l l' : Level} (h : Level.equiv l l' = true) :
    IsDefEq env U Γ (.sort l) (.sort l') :=
  IsDefEq.sort (Level.equiv_sound h)

theorem defEq_const {Γ : Ctx} {c c' : Nat} {ls ls' : List Level}
    (h : (Nat.beq c c' && Level.equivs ls ls') = true) : IsDefEq env U Γ (.const c ls) (.const c' ls') := by
  obtain ⟨h1, h2⟩ := band_true h
  rw [← Nat.eq_of_beq_eq_true c c' h1]
  exact IsDefEq.const (Level.equivs_sound ls ls' h2)

theorem defEq_app (hr : Sound env U r) {Γ : Ctx} {f g a b : Expr}
    (h : (r.isDefEq Γ f g && r.isDefEq Γ a b) = true) : IsDefEq env U Γ (.app f a) (.app g b) := by
  obtain ⟨h1, h2⟩ := band_true h
  exact IsDefEq.app (hr.isDefEq h1) (hr.isDefEq h2)

theorem defEq_lam (hr : Sound env U r) {Γ : Ctx} {A A' b b' : Expr}
    (h : (r.isDefEq Γ A A' && r.isDefEq (LocalDecl.mk A .none :: Γ) b b') = true) :
    IsDefEq env U Γ (.lam A b) (.lam A' b') := by
  obtain ⟨h1, h2⟩ := band_true h
  exact IsDefEq.lam (hr.isDefEq h1) (hr.isDefEq h2)

theorem defEq_pi (hr : Sound env U r) {Γ : Ctx} {A A' b b' : Expr}
    (h : (r.isDefEq Γ A A' && r.isDefEq (LocalDecl.mk A .none :: Γ) b b') = true) :
    IsDefEq env U Γ (.pi A b) (.pi A' b') := by
  obtain ⟨h1, h2⟩ := band_true h
  exact IsDefEq.pi (hr.isDefEq h1) (hr.isDefEq h2)

theorem defEq_etaR (hr : Sound env U r) {Γ : Ctx} {A b f : Expr} (h : etaCheck r Γ A b f = true) :
    IsDefEq env U Γ f (.lam A b) :=
  IsDefEq.symm (etaCheck_sound hr h)

theorem defEqCore_sound (hr : Sound env U r) {Γ : Ctx} (a b : Expr) (h : defEqCore r Γ a b = true) :
    IsDefEq env U Γ a b := by
  cases a <;> cases b <;> unfold defEqCore at h <;> (try dsimp only at h) <;>
    first
    | cases h
    | exact defEq_bvar h
    | exact defEq_lit h
    | exact defEq_sort h
    | exact defEq_const h
    | exact defEq_app hr h
    | exact defEq_lam hr h
    | exact defEq_pi hr h
    | exact etaCheck_sound hr h
    | exact defEq_etaR hr h

theorem proofIrrel_sound (hr : Sound env U r) {Γ : Ctx} {a b : Expr} (h : proofIrrel r Γ a b = true) :
    IsDefEq env U Γ a b := by
  unfold proofIrrel at h
  cases hi : r.infer Γ a with
  | none => rw [hi] at h; cases h
  | some p =>
    rw [hi] at h
    try dsimp only at h
    cases hs : r.inferSort Γ p with
    | none => rw [hs] at h; cases h
    | some l =>
      rw [hs] at h
      try dsimp only at h
      by_cases hz : Level.alwaysZero l = true
      · rw [if_pos hz] at h
        have hp : HasType env U Γ p (.sort .zero) :=
          HasType.conv (hr.inferSort hs) (IsDefEq.sort (Level.equiv_zero hz))
        exact IsDefEq.proofIrrel hp (hr.infer hi) (hr.check h)
      · rw [if_neg hz] at h
        cases h

theorem stepDefEq_sound (hr : Sound env U r) {Γ : Ctx} {a b : Expr} (h : stepDefEq r Γ a b = true) :
    IsDefEq env U Γ a b := by
  unfold stepDefEq at h
  by_cases hb : Expr.beq a b = true
  · rw [Expr.beq_eq a b hb]
    exact IsDefEq.refl b
  · rw [if_neg hb] at h
    cases bor_true h with
    | inl h1 =>
      exact IsDefEq.trans (hr.whnf Γ a)
        (IsDefEq.trans (defEqCore_sound hr _ _ h1) (IsDefEq.symm (hr.whnf Γ b)))
    | inr h2 => exact proofIrrel_sound hr h2

theorem step_sound (hr : Sound env U r) : Sound env U (step env U r) :=
  Sound.mk (fun h => stepInfer_sound hr h) (fun Γ e => stepWhnf_sound hr Γ e) (fun h => stepDefEq_sound hr h)

end

/-- The checker is sound at every fuel. -/
theorem fns_sound (env : Env) (U : Nat) : (n : Nat) → Sound env U (fns env U n) := by
  intro n
  induction n with
  | zero => exact bot_sound env U
  | succ n ih => exact step_sound ih

/-! ## Declarations -/

theorem isNone_eq {α : Type} {o : Option α} (h : isNone o = true) : o = .none := by
  cases o with
  | none => rfl
  | some _ => cases h

theorem isSome_eq {α : Type} {o : Option α} (h : Option.isSome o = true) : ∃ a, o = .some a := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl⟩

theorem checkDecl_sound {n : Nat} {env : Env} {d : Decl} (h : checkDecl n env d = true) : DeclOK env d := by
  cases d with
  | ax c U T =>
    unfold checkDecl at h
    obtain ⟨h1, h2⟩ := band_true h
    obtain ⟨u, hu⟩ := isSome_eq h2
    exact DeclOK.ax (isNone_eq h1) ((fns_sound env U n).inferSort hu)
  | defn c U T v =>
    unfold checkDecl at h
    obtain ⟨h12, h3⟩ := band_true h
    obtain ⟨h1, h2⟩ := band_true h12
    obtain ⟨u, hu⟩ := isSome_eq h2
    exact DeclOK.defn (isNone_eq h1) ((fns_sound env U n).inferSort hu) ((fns_sound env U n).check h3)
  | thm c U T v =>
    unfold checkDecl at h
    obtain ⟨h12, h3⟩ := band_true h
    obtain ⟨h1, h2⟩ := band_true h12
    cases hs : (fns env U n).inferSort .nil T with
    | none => rw [hs] at h2; cases h2
    | some l =>
      rw [hs] at h2
      try dsimp only at h2
      have hT : HasType env U .nil T (.sort .zero) :=
        HasType.conv ((fns_sound env U n).inferSort hs) (IsDefEq.sort (Level.equiv_zero h2))
      exact DeclOK.thm (isNone_eq h1) hT ((fns_sound env U n).check h3)
  | opq c U T v =>
    unfold checkDecl at h
    obtain ⟨h12, h3⟩ := band_true h
    obtain ⟨h1, h2⟩ := band_true h12
    obtain ⟨u, hu⟩ := isSome_eq h2
    exact DeclOK.opq (isNone_eq h1) ((fns_sound env U n).inferSort hu) ((fns_sound env U n).check h3)

/-- **Soundness of the reference checker.** If it accepts a list of
declarations, replaying them from `env` is valid in the type theory, and
builds `addDecls env ds`. -/
theorem checkDecls_sound (n : Nat) : (env : Env) → (ds : List Decl) → checkDecls n env ds = true →
    Replays env ds (addDecls env ds) := by
  intro env ds
  induction ds generalizing env with
  | nil => intro _; exact Replays.nil
  | cons d ds ih =>
    intro h
    obtain ⟨h1, h2⟩ := band_true h
    exact Replays.cons (checkDecl_sound h1) (ih (Decl.add env d) h2)

end Selfcheck
