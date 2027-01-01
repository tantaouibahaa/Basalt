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

import Selfcheck.NatSound

namespace Selfcheck

/-! ## Universe levels -/

namespace Level

theorem alwaysZero_sound : (l : Level) → alwaysZero l = true → ∀ σ, eval σ l = 0 := by
  intro l
  induction l with
  | zero => intro _ σ; rfl
  | succ l ih => intro h; cases h
  | max a b iha ihb =>
    intro h σ
    obtain ⟨h1, h2⟩ := band_true h
    show Nat.max (eval σ a) (eval σ b) = 0
    rw [iha h1 σ, ihb h2 σ]
    rfl
  | imax a b iha ihb =>
    intro h σ
    show (if eval σ b = 0 then 0 else Nat.max (eval σ a) (eval σ b)) = 0
    rw [if_pos (ihb h σ)]
  | param i => intro h; cases h

theorem neverZero_sound : (l : Level) → neverZero l = true → ∀ σ, eval σ l ≠ 0 := by
  intro l
  induction l with
  | zero => intro h; cases h
  | succ l ih => intro _ σ; show eval σ l + 1 ≠ 0; omega
  | max a b iha ihb =>
    intro h σ
    show Nat.max (eval σ a) (eval σ b) ≠ 0
    cases bor_true h with
    | inl h1 => have := iha h1 σ; have := Nat.le_max_left (eval σ a) (eval σ b); omega
    | inr h2 => have := ihb h2 σ; have := Nat.le_max_right (eval σ a) (eval σ b); omega
  | imax a b iha ihb =>
    intro h σ
    show (if eval σ b = 0 then 0 else Nat.max (eval σ a) (eval σ b)) ≠ 0
    have hb := ihb h σ
    rw [if_neg hb]
    have := Nat.le_max_right (eval σ a) (eval σ b)
    omega
  | param i => intro h; cases h

theorem eval_imax_le (σ : Nat → Nat) (a b : Level) : eval σ (imax a b) ≤ Nat.max (eval σ a) (eval σ b) := by
  show (if eval σ b = 0 then 0 else Nat.max (eval σ a) (eval σ b)) ≤ Nat.max (eval σ a) (eval σ b)
  by_cases h : eval σ b = 0
  · rw [if_pos h] <;> omega
  · rw [if_neg h] <;> omega

theorem le_eval_imax (σ : Nat → Nat) (a b : Level) : eval σ b ≤ eval σ (imax a b) := by
  show eval σ b ≤ (if eval σ b = 0 then 0 else Nat.max (eval σ a) (eval σ b))
  by_cases h : eval σ b = 0
  · rw [if_pos h] <;> omega
  · rw [if_neg h] <;> exact Nat.le_max_right _ _

theorem max_succ (a b : Nat) : Nat.max (a + 1) (b + 1) = Nat.max a b + 1 := by
  unfold Nat.max
  by_cases h : a ≤ b
  · rw [if_pos h, if_pos (show a + 1 ≤ b + 1 by omega)]
  · rw [if_neg h, if_neg (show ¬(a + 1 ≤ b + 1) by omega)]

theorem succMax_eval (σ : Nat → Nat) : (l : Level) → eval σ (succMax l) = eval σ l + 1 := by
  intro l
  induction l with
  | max a b iha ihb =>
    show Nat.max (eval σ (succMax a)) (eval σ (succMax b)) = Nat.max (eval σ a) (eval σ b) + 1
    rw [iha, ihb, max_succ]
  | _ => rfl

theorem simp_eval (σ : Nat → Nat) : (l : Level) → eval σ (simp l) = eval σ l := by
  intro l
  induction l with
  | zero => rfl
  | succ l ih => show eval σ (succMax (simp l)) = eval σ l + 1; rw [succMax_eval, ih]
  | max a b iha ihb =>
    show Nat.max (eval σ (simp a)) (eval σ (simp b)) = Nat.max (eval σ a) (eval σ b)
    rw [iha, ihb]
  | imax a b iha ihb =>
    show eval σ (if neverZero b then max (simp a) (simp b)
      else if alwaysZero b then zero else imax (simp a) (simp b)) =
      (if eval σ b = 0 then 0 else Nat.max (eval σ a) (eval σ b))
    by_cases hn : neverZero b = true
    · rw [if_pos hn, if_neg (neverZero_sound b hn σ)]
      show Nat.max (eval σ (simp a)) (eval σ (simp b)) = _
      rw [iha, ihb]
    · rw [if_neg hn]
      by_cases hz : alwaysZero b = true
      · rw [if_pos hz, if_pos (alwaysZero_sound b hz σ)]
        rfl
      · rw [if_neg hz]
        show (if eval σ (simp b) = 0 then 0 else Nat.max (eval σ (simp a)) (eval σ (simp b))) = _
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
        exact Nat.max_le (ih l₁ a h1 σ) (ih l₁ b h2 σ)
      | imax a b =>
        obtain ⟨h1, h2⟩ := band_true h
        exact Nat.le_trans (eval_imax_le σ a b) (Nat.max_le (ih l₁ a h1 σ) (ih l₁ b h2 σ))
      | succ b =>
        cases l₁ with
        | succ a =>
          cases bor_true h with
          | inl h1 => have := ih a b h1 σ; show eval σ b + 1 ≤ eval σ a + 1; omega
          | inr h2 => have := ih a (succ b) h2 σ; show eval σ (succ b) ≤ eval σ a + 1; omega
        | max a a' =>
          cases bor_true h with
          | inl h1 => exact Nat.le_trans (ih a _ h1 σ) (Nat.le_max_left _ _)
          | inr h2 => exact Nat.le_trans (ih a' _ h2 σ) (Nat.le_max_right _ _)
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
          | inl h1 => exact Nat.le_trans (ih a _ h1 σ) (Nat.le_max_left _ _)
          | inr h2 => exact Nat.le_trans (ih a' _ h2 σ) (Nat.le_max_right _ _)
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

/-! ## Soundness of one level -/

/-- The procedures `r` only produce derivable judgments. -/
structure Sound (env : Env) (U : Nat) (r : Fns) : Prop where
  infer : ∀ {Γ : Ctx} {e T : Expr}, r.infer Γ e = .some T → HasType env U Γ e T
  whnf : ∀ (Γ : Ctx) (e : Expr), IsDefEq env U Γ e (r.whnf Γ e)
  isDefEq : ∀ {Γ : Ctx} {a b : Expr}, r.isDefEq Γ a b = true → IsDefEq env U Γ a b
  argType : ∀ {Γ : Ctx} {a T : Expr}, r.argType Γ a = .some T → HasType env U Γ a T
  redexArg : ∀ {Γ : Ctx} {a T : Expr}, r.redexArg Γ a T = true → HasType env U Γ a T

theorem bot_sound (env : Env) (U : Nat) : Sound env U bot :=
  Sound.mk (fun h => by cases h) (fun _ e => IsDefEq.refl e) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)

section
variable {env : Env} {U : Nat} {r sc : Fns}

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

theorem Sound.isProp (hr : Sound env U r) {Γ : Ctx} {A : Expr} (h : r.isProp Γ A = true) :
    HasType env U Γ A (.sort .zero) := by
  unfold Fns.isProp at h
  obtain ⟨l, hl, hz⟩ := obool_true h
  exact HasType.conv (hr.inferSort hl) (IsDefEq.sort (Level.equiv_zero hz))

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
  rw [Env.findC_eq] at h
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

theorem projType_sound (hr : Sound env U r) {Γ : Ctx} {S i : Nat} {e E T : Expr} (hE : HasType env U Γ e E)
    (h : projType env r Γ S i e E = .some T) : HasType env U Γ (.proj S i e) T := by
  unfold projType at h
  obtain ⟨hd, hhd, h⟩ := obind_some h
  obtain ⟨g1, h⟩ := oguard_some h
  obtain ⟨si, hsi, h⟩ := obind_some h
  obtain ⟨g2, h⟩ := oguard_some h
  obtain ⟨ci, hci, h⟩ := obind_some h
  rw [Env.findC_eq] at hci
  obtain ⟨t, ht, h⟩ := obind_some h
  obtain ⟨Tn, hTn, h⟩ := obind_some h
  obtain ⟨l, hl, h⟩ := obind_some h
  obtain ⟨g3, h⟩ := oguard_some h
  cases h
  have hW := Expr.spine_const hhd
  have hS : hd.1 = S := Nat.eq_of_beq_eq_true _ _ g1
  have he : HasType env U Γ e (Expr.apps (.const S hd.2) (Expr.spine (r.whnf Γ E)).2) := by
    have := HasType.conv hE (hr.whnf Γ E)
    rw [hW, hS] at this
    exact this
  have hl' : HasType env U Γ (Expr.apps (.const S hd.2) (Expr.spine (r.whnf Γ E)).2) (.sort l) := by
    have := hr.inferSort hl
    rw [hW, hS] at this
    exact this
  cases si with
  | mk np p =>
    cases p with
    | mk c rr =>
      cases Tn with
      | mk T needs =>
        refine HasType.proj he hsi hci (Nat.eq_of_beq_eq_true _ _ g2) ht hTn hl' ?_
        intro hz k A hk
        cases bor_true g3 with
        | inl h1 => rw [bnot_true h1] at hz; cases hz
        | inr h2 => exact hr.isProp (lall_nth needs h2 k A hk)

theorem inferProj_sound (hr : Sound env U r) {Γ : Ctx} {S i : Nat} {e T : Expr}
    (h : inferProj env r Γ S i e = .some T) : HasType env U Γ (.proj S i e) T := by
  unfold inferProj at h
  obtain ⟨E, hE, h⟩ := obind_some h
  exact projType_sound hr (hr.infer hE) h

/-- Arguments that pass `argsOK` have their declared types. -/
theorem argsOK_sound (hr : Sound env U r) {Γ : Ctx} {c : Nat} {ls : List Level} {as : List Expr}
    (h : argsOK env r Γ c ls as = true) :
    ∃ ts, declTypes env c ls as = .some ts ∧ ∀ (i : Nat) (p : Prod Expr Expr), List.get? ts i = .some p → HasType env U Γ p.1 p.2 := by
  unfold argsOK at h
  cases hd : declTypes env c ls as with
  | none => rw [hd] at h; cases h
  | some ts =>
    rw [hd] at h
    refine ⟨ts, rfl, fun i p hp => ?_⟩
    cases bor_true (lall_nth ts h i p hp) with
    | inr h3 => exact hr.check h3
    | inl h12 =>
      cases bor_true h12 with
      | inr h2 => exact hr.redexArg h2
      | inl h1 =>
        cases ht : r.argType Γ p.1 with
        | none => rw [ht] at h1; cases h1
        | some T =>
          rw [ht] at h1
          refine HasType.conv (hr.argType ht) ?_
          cases bor_true h1 with
          | inl e => exact Expr.beq_eq _ _ e ▸ IsDefEq.refl _
          | inr e => exact hr.isDefEq e

theorem stepInfer_sound (hr : Sound env U r) {Γ : Ctx} {e T : Expr} (h : stepInfer env U r Γ e = .some T) :
    HasType env U Γ e T := by
  cases e with
  | bvar i =>
    unfold stepInfer at h
    try dsimp only at h
    cases hn : List.get? Γ i with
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
  | lit n =>
    unfold stepInfer at h
    try dsimp only at h
    by_cases hn : natStd env = true
    · rw [if_pos hn] at h
      cases h
      exact HasType.lit hn
    · rw [if_neg hn] at h
      cases h
  | str t =>
    unfold stepInfer at h
    try dsimp only at h
    by_cases hs : (strOn env && lall validChar t && r.check Γ (strExpand t) (.const WK.string .nil)) = true
    · rw [if_pos hs] at h
      cases h
      exact HasType.str (hr.check (band_true hs).2)
    · rw [if_neg hs] at h
      cases h
  | proj s i e =>
    unfold stepInfer at h
    try dsimp only at h
    exact inferProj_sound hr h

/-! ### Weak head normalization -/

theorem args3_some (l : List Expr) (x : Expr) (h : args3 l = .some x) :
    ∃ a b, l = .cons a (.cons b (.cons x .nil)) := by
  cases l with
  | nil => cases h
  | cons a l =>
    cases l with
    | nil => cases h
    | cons b l =>
      cases l with
      | nil => cases h
      | cons y l =>
        cases l with
        | nil => cases h; exact ⟨a, b, rfl⟩
        | cons _ _ => cases h

theorem args5_some (l : List Expr) (p : Prod Expr Expr) (h : args5 l = .some p) :
    ∃ a b c, l = .cons a (.cons b (.cons c (.cons p.1 (.cons p.2 .nil)))) := by
  cases l with
  | nil => cases h
  | cons a l =>
    cases l with
    | nil => cases h
    | cons b l =>
      cases l with
      | nil => cases h
      | cons c l =>
        cases l with
        | nil => cases h
        | cons f l =>
          cases l with
          | nil => cases h
          | cons q l =>
            cases l with
            | nil => cases h; exact ⟨a, b, c, rfl⟩
            | cons _ _ => cases h

theorem args6_some (l : List Expr) (p : Prod Expr Expr) (h : args6 l = .some p) :
    ∃ a b c d, l = .cons a (.cons b (.cons c (.cons p.1 (.cons d (.cons p.2 .nil))))) := by
  cases l with
  | nil => cases h
  | cons a l =>
    cases l with
    | nil => cases h
    | cons b l =>
      cases l with
      | nil => cases h
      | cons c l =>
        cases l with
        | nil => cases h
        | cons f l =>
          cases l with
          | nil => cases h
          | cons d l =>
            cases l with
            | nil => cases h
            | cons q l =>
              cases l with
              | nil => cases h; exact ⟨a, b, c, d, rfl⟩
              | cons _ _ => cases h

theorem litCtor_sound {Γ : Ctx} (hn : natStd env = true) (n : Nat) :
    IsDefEq env U Γ (.lit n) (litCtor n) := by
  cases n with
  | zero => exact IsDefEq.litZero hn
  | succ n => exact IsDefEq.litSucc hn

theorem kCtor_sound (hr : Sound env U r) {Γ : Ctx} {ri : RecInfo} {m e : Expr} (h : kCtor env r Γ ri m = .some e) :
    IsDefEq env U Γ m e := by
  unfold kCtor at h
  obtain ⟨T, hT, h⟩ := obind_some h
  obtain ⟨hd, hhd, h⟩ := obind_some h
  obtain ⟨_, h⟩ := oguard_some h
  obtain ⟨c, _, h⟩ := obind_some h
  obtain ⟨T', hT', h⟩ := obind_some h
  obtain ⟨g, h⟩ := oguard_some h
  cases h
  obtain ⟨g1, g2⟩ := band_true g
  exact IsDefEq.proofIrrel (hr.isProp g2) (HasType.conv (hr.infer hT) (hr.whnf Γ T))
    (HasType.conv (hr.infer hT') (hr.isDefEq g1))

theorem etaMajor_sound (hr : Sound env U r) {Γ : Ctx} {ri : RecInfo} {m e : Expr}
    (h : etaMajor env r Γ ri m = .some e) : IsDefEq env U Γ m e := by
  unfold etaMajor at h
  obtain ⟨sl, hsl, h⟩ := obind_some h
  obtain ⟨T, hT, h⟩ := obind_some h
  obtain ⟨hd, hhd, h⟩ := obind_some h
  obtain ⟨g, h⟩ := oguard_some h
  cases h
  obtain ⟨g12, _⟩ := band_true g
  obtain ⟨g1, g2⟩ := band_true g12
  have hW := Expr.spine_const hhd
  have hS : hd.1 = ri.induct := Nat.eq_of_beq_eq_true _ _ g1
  have hm : HasType env U Γ m (Expr.apps (.const ri.induct hd.2) (Expr.spine (r.whnf Γ T)).2) := by
    have := HasType.conv (hr.infer hT) (hr.whnf Γ T)
    rw [hW, hS] at this
    exact this
  cases sl with
  | mk np p =>
    cases p with
    | mk c nf => exact IsDefEq.structEta hm hsl (Nat.eq_of_beq_eq_true _ _ g2)

theorem toCtor'_sound (hr : Sound env U r) {Γ : Ctx} (ri : RecInfo) (m : Expr) :
    IsDefEq env U Γ m (toCtor' env r Γ ri m) := by
  unfold toCtor'
  by_cases h1 : isCtorApp env m = true
  · rw [if_pos h1]; exact IsDefEq.refl m
  · rw [if_neg h1]
    by_cases h2 : ri.k = true
    · rw [if_pos h2]
      cases hk : kCtor env r Γ ri m with
      | none => exact IsDefEq.refl m
      | some e => exact kCtor_sound hr hk
    · rw [if_neg h2]
      cases hk : etaMajor env r Γ ri m with
      | none => exact IsDefEq.refl m
      | some e => exact etaMajor_sound hr hk

theorem toCtor_sound (hr : Sound env U r) {Γ : Ctx} (ri : RecInfo) (m : Expr) :
    IsDefEq env U Γ m (toCtor env r Γ ri m) := by
  cases m with
  | lit n =>
    unfold toCtor
    try dsimp only
    by_cases hn : natStd env = true
    · rw [if_pos hn]; exact litCtor_sound hn n
    · rw [if_neg hn]; exact IsDefEq.refl _
  | str t =>
    unfold toCtor
    try dsimp only
    by_cases hn : strOn env = true
    · rw [if_pos hn]; exact IsDefEq.strLit
    · rw [if_neg hn]; exact IsDefEq.refl _
  | _ => exact toCtor'_sound hr ri _

theorem iotaStep_sound (hr : Sound env U r) {Γ : Ctx} {c : Nat} {ls : List Level} {pre : List Expr} {a e : Expr}
    (h : iotaStep env r Γ c ls pre a = .some e) :
    IsDefEq env U Γ (.app (Expr.apps (.const c ls) pre) a) e := by
  unfold iotaStep at h
  rw [Env.findC_eq] at h
  obtain ⟨ci, hci, h⟩ := obind_some h
  obtain ⟨ri, hri, h⟩ := obind_some h
  have hk : ci.kind = .recursor ri := by
    revert hri
    cases ci.kind with
    | recursor ri' => intro hri; cases hri; rfl
    | _ => intro hri; cases hri
  obtain ⟨g, h⟩ := oguard_some h
  obtain ⟨g1, g2⟩ := band_true g
  obtain ⟨hd, hhd, h⟩ := obind_some h
  obtain ⟨rule, hrule, h⟩ := obind_some h
  obtain ⟨g', h⟩ := oguard_some h
  cases h
  obtain ⟨g34, g5⟩ := band_true g'
  obtain ⟨g3, g4⟩ := band_true g34
  have hm := Expr.spine_const hhd
  have ha : IsDefEq env U Γ a (Expr.apps (.const hd.1 hd.2) (Expr.spine (toCtor env r Γ ri (r.whnf Γ a))).2) := by
    have := IsDefEq.trans (hr.whnf Γ a) (toCtor_sound hr (Γ := Γ) ri (r.whnf Γ a))
    rw [hm] at this
    exact this
  obtain ⟨ts, hts, h1⟩ := argsOK_sound hr g4
  obtain ⟨ts', hts', h2⟩ := argsOK_sound hr g5
  rw [hm] at hts
  exact IsDefEq.trans (IsDefEq.app (IsDefEq.refl _) ha)
    (IsDefEq.iota hci hk (Nat.eq_of_beq_eq_true _ _ g1) (Nat.eq_of_beq_eq_true _ _ g2) hrule
      (Nat.eq_of_beq_eq_true _ _ g3) hts hts' (all_append h1 h2))

theorem quotMkArg_spec (hr : Sound env U r) {Γ : Ctx} {q x : Expr} (h : quotMkArg env r Γ q = .some x) :
    ∃ ls' α' r', r.whnf Γ q = (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons x .nil)))) ∧
      ∃ ts, declTypes env WK.quotMk ls' (.cons α' (.cons r' (.cons x .nil))) = .some ts ∧
        ∀ (i : Nat) (p : Prod Expr Expr), List.get? ts i = .some p → HasType env U Γ p.1 p.2 := by
  unfold quotMkArg at h
  obtain ⟨hd, hhd, h⟩ := obind_some h
  obtain ⟨g, h⟩ := oguard_some h
  obtain ⟨g1, g2⟩ := band_true g
  obtain ⟨α', r', hl⟩ := args3_some _ x h
  have hm := Expr.spine_const hhd
  have ha := argsOK_sound hr g2
  rw [hl, Nat.eq_of_beq_eq_true _ _ g1] at hm ha
  exact ⟨hd.2, α', r', hm, ha⟩

theorem apps_last {Γ : Ctx} (f : Expr) (xs : List Expr) {q q' : Expr} (h : IsDefEq env U Γ q q') :
    IsDefEq env U Γ (Expr.apps f (xs ++ .cons q .nil)) (Expr.apps f (xs ++ .cons q' .nil)) := by
  rw [Expr.apps_append, Expr.apps_append]
  exact IsDefEq.app (IsDefEq.refl _) h

theorem quotStep_sound (hr : Sound env U r) {Γ : Ctx} {c : Nat} {ls : List Level} {args : List Expr} {e : Expr}
    (h : quotStep env r Γ c ls args = .some e) : IsDefEq env U Γ (Expr.apps (.const c ls) args) e := by
  unfold quotStep at h
  obtain ⟨hq, h⟩ := oguard_some h
  by_cases h1 : Nat.beq c WK.quotLift = true
  · rw [if_pos h1] at h
    obtain ⟨p, hp, h⟩ := obind_some h
    obtain ⟨x, hx, h⟩ := obind_some h
    obtain ⟨g, h⟩ := oguard_some h
    cases h
    obtain ⟨a1, a2, a3, a4, hl⟩ := args6_some args p hp
    obtain ⟨ls', α', r', hqm, ts', hts', hall'⟩ := quotMkArg_spec hr hx
    obtain ⟨ts, hts, hall⟩ := argsOK_sound hr g
    rw [hl, Nat.eq_of_beq_eq_true _ _ h1, hqm] at hts
    have hq' := hr.whnf Γ p.2
    rw [hqm] at hq'
    rw [hl, Nat.eq_of_beq_eq_true _ _ h1]
    exact IsDefEq.trans (apps_last (.const WK.quotLift ls) (.cons a1 (.cons a2 (.cons a3 (.cons p.1 (.cons a4 .nil))))) hq')
      (IsDefEq.quotLift hq hts hts' (all_append hall hall'))
  · rw [if_neg h1] at h
    by_cases h2 : Nat.beq c WK.quotInd = true
    · rw [if_pos h2] at h
      obtain ⟨p, hp, h⟩ := obind_some h
      obtain ⟨x, hx, h⟩ := obind_some h
      obtain ⟨g, h⟩ := oguard_some h
      cases h
      obtain ⟨a1, a2, a3, hl⟩ := args5_some args p hp
      obtain ⟨ls', α', r', hqm, ts', hts', hall'⟩ := quotMkArg_spec hr hx
      obtain ⟨ts, hts, hall⟩ := argsOK_sound hr g
      rw [hl, Nat.eq_of_beq_eq_true _ _ h2, hqm] at hts
      have hq' := hr.whnf Γ p.2
      rw [hqm] at hq'
      rw [hl, Nat.eq_of_beq_eq_true _ _ h2]
      exact IsDefEq.trans (apps_last (.const WK.quotInd ls) (.cons a1 (.cons a2 (.cons a3 (.cons p.1 .nil)))) hq')
        (IsDefEq.quotInd hq hts hts' (all_append hall hall'))
    · rw [if_neg h2] at h
      cases h

theorem reduceApp_sound (hr : Sound env U r) {Γ : Ctx} {f' a e : Expr} (h : reduceApp env r Γ f' a = .some e) :
    IsDefEq env U Γ (.app f' a) e := by
  unfold reduceApp at h
  obtain ⟨hd, hhd, h⟩ := obind_some h
  have hf := Expr.spine_const hhd
  cases hi : iotaStep env r Γ hd.1 hd.2 (Expr.spine f').2 a with
  | some e' =>
    rw [hi] at h
    cases h
    rw [hf]
    exact iotaStep_sound hr hi
  | none =>
    rw [hi] at h
    have := quotStep_sound hr h
    rw [Expr.apps_append] at this
    rw [hf]
    exact this

theorem whnfRed_sound (hr : Sound env U r) (Γ : Ctx) (f' a : Expr) :
    IsDefEq env U Γ (.app f' a) (whnfRed env r Γ f' a) := by
  unfold whnfRed
  cases hi : reduceApp env r Γ f' a with
  | none => exact IsDefEq.refl _
  | some e => exact IsDefEq.trans (reduceApp_sound hr hi) (hr.whnf Γ e)

theorem sortOf_sound (hr : Sound env U r) {Γ : Ctx} {A S : Expr} {u : Level} (hS : HasType env U Γ A S)
    (h : sortOf r Γ S = .some u) : HasType env U Γ A (.sort u) := by
  have key : ∀ (W : Expr), r.whnf Γ S = W →
      (match W with
       | .sort v => Option.some v
       | _ => Option.none) = Option.some u → HasType env U Γ A (.sort u) := by
    intro W hW hm
    cases W with
    | sort v =>
      cases hm
      have hw := hr.whnf Γ S
      rw [hW] at hw
      exact HasType.conv hS hw
    | _ => cases hm
  cases S with
  | sort v =>
    unfold sortOf at h
    cases h
    exact hS
  | _ =>
    unfold sortOf at h
    exact key _ rfl h

theorem piOf_sound (hr : Sound env U r) {Γ : Ctx} {f F : Expr} {p : Prod Expr Expr} (hF : HasType env U Γ f F)
    (h : piOf r Γ F = .some p) : HasType env U Γ f (.pi p.1 p.2) := by
  have key : ∀ (W : Expr), r.whnf Γ F = W →
      (match W with
       | .pi A B => Option.some (Prod.mk A B)
       | _ => Option.none) = Option.some p → HasType env U Γ f (.pi p.1 p.2) := by
    intro W hW hm
    cases W with
    | pi A B =>
      cases hm
      have hw := hr.whnf Γ F
      rw [hW] at hw
      exact HasType.conv hF hw
    | _ => cases hm
  cases F with
  | pi A B =>
    unfold piOf at h
    cases h
    exact hF
  | _ =>
    unfold piOf at h
    exact key _ rfl h

theorem quickType_app (f a : Expr) (Γ : Ctx) : quickType env r (.app f a) Γ =
    (match quickType env r f Γ with
     | .some F =>
       (match piOf r Γ F with
        | .some p =>
          (match quickType env r a Γ with
           | .some A' => if Expr.beq A' p.1 || r.isDefEq Γ A' p.1 then .some (Expr.inst p.2 a) else .none
           | .none => .none)
        | .none => .none)
     | .none => .none) := rfl

theorem quickType_lam (A b : Expr) (Γ : Ctx) : quickType env r (.lam A b) Γ =
    (match quickType env r A Γ with
     | .some S =>
       (match sortOf r Γ S with
        | .some _ =>
          (match quickType env r b (LocalDecl.mk A .none :: Γ) with
           | .some B => .some (.pi A B)
           | .none => .none)
        | .none => .none)
     | .none => .none) := rfl

theorem quickType_pi (A B : Expr) (Γ : Ctx) : quickType env r (.pi A B) Γ =
    (match quickType env r A Γ with
     | .some S =>
       (match sortOf r Γ S with
        | .some u =>
          (match quickType env r B (LocalDecl.mk A .none :: Γ) with
           | .some S' =>
             (match sortOf r (LocalDecl.mk A .none :: Γ) S' with
              | .some v => .some (.sort (.imax u v))
              | .none => .none)
           | .none => .none)
        | .none => .none)
     | .none => .none) := rfl

theorem quickType_proj {S i : Nat} {e : Expr} {Γ : Ctx} : quickType env r (.proj S i e) Γ =
    (match quickType env r e Γ with
     | .some E => projType env r Γ S i e E
     | .none => .none) := rfl

theorem quickType_sound (hr : Sound env U r) : (e : Expr) → {Γ : Ctx} → {T : Expr} →
    quickType env r e Γ = .some T → HasType env U Γ e T := by
  intro e
  induction e with
  | lit n =>
    intro Γ T h
    unfold quickType at h
    try dsimp only at h
    by_cases hn : natStd env = true
    · rw [if_pos hn] at h
      cases h
      exact HasType.lit hn
    · rw [if_neg hn] at h
      cases h
  | bvar i =>
    intro Γ T h
    unfold quickType at h
    try dsimp only at h
    cases hg : List.get? Γ i with
    | none => rw [hg] at h; cases h
    | some d =>
      rw [hg] at h
      cases h
      exact HasType.bvar hg
  | const c ls =>
    intro Γ T h
    cases ls with
    | cons l ls' =>
      unfold quickType at h
      try dsimp only at h
      exact hr.infer h
    | nil =>
      unfold quickType at h
      rw [Env.findC_eq] at h
      try dsimp only at h
      try dsimp only at h
      cases hf : Env.find env c with
      | none => rw [hf] at h; cases h
      | some ci =>
        rw [hf] at h
        try dsimp only at h
        by_cases hl : Nat.beq ci.lparams 0 = true
        · rw [if_pos hl] at h
          cases h
          exact HasType.const hf (Nat.eq_of_beq_eq_true _ _ hl).symm rfl
        · rw [if_neg hl] at h
          cases h
  | sort l =>
    intro Γ T h
    unfold quickType at h
    try dsimp only at h
    exact hr.infer h
  | proj S i e ih =>
    intro Γ T h
    rw [quickType_proj] at h
    cases he : quickType env r e Γ with
    | none => rw [he] at h; cases h
    | some E =>
      rw [he] at h
      exact projType_sound hr (ih he) h
  | app f a ihf iha =>
    intro Γ T h
    rw [quickType_app] at h
    cases hf : quickType env r f Γ with
    | none => rw [hf] at h; cases h
    | some F =>
      rw [hf] at h
      try dsimp only at h
      cases hp : piOf r Γ F with
      | none => rw [hp] at h; cases h
      | some p =>
        rw [hp] at h
        try dsimp only at h
        cases ha : quickType env r a Γ with
        | none => rw [ha] at h; cases h
        | some A' =>
          rw [ha] at h
          try dsimp only at h
          have h1 := iha ha
          have h2 := piOf_sound hr (ihf hf) hp
          by_cases hb : (Expr.beq A' p.1 || r.isDefEq Γ A' p.1) = true
          · rw [if_pos hb] at h
            cases h
            cases bor_true hb with
            | inl he =>
              rw [Expr.beq_eq _ _ he] at h1
              exact HasType.app h2 h1
            | inr hd => exact HasType.app h2 (HasType.conv h1 (hr.isDefEq hd))
          · rw [if_neg hb] at h
            cases h
  | lam A b ihA ihb =>
    intro Γ T h
    rw [quickType_lam] at h
    cases hA : quickType env r A Γ with
    | none => rw [hA] at h; cases h
    | some S =>
      rw [hA] at h
      try dsimp only at h
      cases hs : sortOf r Γ S with
      | none => rw [hs] at h; cases h
      | some u =>
        rw [hs] at h
        try dsimp only at h
        cases hb : quickType env r b (LocalDecl.mk A .none :: Γ) with
        | none => rw [hb] at h; cases h
        | some B =>
          rw [hb] at h
          cases h
          exact HasType.lam (sortOf_sound hr (ihA hA) hs) (ihb hb)
  | pi A B ihA ihB =>
    intro Γ T h
    rw [quickType_pi] at h
    cases hA : quickType env r A Γ with
    | none => rw [hA] at h; cases h
    | some S =>
      rw [hA] at h
      try dsimp only at h
      cases hs : sortOf r Γ S with
      | none => rw [hs] at h; cases h
      | some u =>
        rw [hs] at h
        try dsimp only at h
        cases hB : quickType env r B (LocalDecl.mk A .none :: Γ) with
        | none => rw [hB] at h; cases h
        | some S' =>
          rw [hB] at h
          try dsimp only at h
          cases hs' : sortOf r (LocalDecl.mk A .none :: Γ) S' with
          | none => rw [hs'] at h; cases h
          | some v =>
            rw [hs'] at h
            cases h
            exact HasType.pi (sortOf_sound hr (ihA hA) hs) (sortOf_sound hr (ihB hB) hs')
  | _ => intro Γ T h; cases h

theorem argOK_sound (hr : Sound env U r) {Γ : Ctx} {a A : Expr} (h : argOK env r Γ a A = true) :
    HasType env U Γ a A := by
  unfold argOK at h
  cases bor_true h with
  | inl hq =>
    cases hk : r.argType Γ a with
    | none => rw [hk] at hq; cases hq
    | some T =>
      rw [hk] at hq
      try dsimp only at hq
      have ht := hr.argType hk
      cases bor_true hq with
      | inl he =>
        rw [Expr.beq_eq _ _ he] at ht
        exact ht
      | inr hd => exact HasType.conv ht (hr.isDefEq hd)
  | inr hc => exact hr.check hc

theorem numVal_sound {Γ : Ctx} (hN : natStd env = true) : (e : Expr) → {n : Nat} → numVal e = .some n →
    IsDefEq env U Γ e (.lit n) := by
  intro e
  induction e with
  | lit m => intro n h; cases h; exact IsDefEq.refl _
  | const c ls =>
    intro n h
    cases ls with
    | nil =>
      unfold numVal at h
      by_cases hc : Nat.beq c WK.natZero = true
      · rw [if_pos hc] at h
        cases h
        rw [Nat.eq_of_beq_eq_true _ _ hc]
        exact IsDefEq.symm (IsDefEq.litZero hN)
      · rw [if_neg hc] at h
        cases h
    | cons _ _ => cases h
  | app f x _ ihx =>
    intro n h
    cases f with
    | const c ls =>
      cases ls with
      | nil =>
        unfold numVal at h
        by_cases hc : Nat.beq c WK.natSucc = true
        · rw [if_pos hc] at h
          obtain ⟨m, hm, h⟩ := obind_some h
          cases h
          rw [Nat.eq_of_beq_eq_true _ _ hc]
          exact IsDefEq.trans (defeq_arg _ (ihx hm)) (IsDefEq.symm (IsDefEq.litSucc hN))
        · rw [if_neg hc] at h
          cases h
      | cons _ _ => cases h
    | _ => cases h
  | _ => intro n h; cases h

theorem numArg_sound (hr : Sound env U r) {Γ : Ctx} {A a : Expr} {n : Nat} (h : numArg env r Γ A a = .some n) :
    A = .const WK.nat .nil ∧ HasType env U Γ (.lit n) A ∧ IsDefEq env U Γ a (.lit n) := by
  cases A with
  | const c ls =>
    cases ls with
    | nil =>
      unfold numArg at h
      try dsimp only at h
      by_cases hc : ((Nat.beq c WK.nat && closedE 0 a) && natStd env) = true
      · rw [if_pos hc] at h
        obtain ⟨h1c, hN⟩ := band_true hc
        obtain ⟨h1, _⟩ := band_true h1c
        rw [Nat.eq_of_beq_eq_true _ _ h1]
        exact ⟨rfl, HasType.lit hN, IsDefEq.trans (hr.whnf Γ a) (numVal_sound hN _ h)⟩
      · rw [if_neg hc] at h
        cases h
    | cons _ _ => cases h
  | _ => cases h

theorem whnfApp_sound (hr : Sound env U r) (Γ : Ctx) (f' a : Expr) :
    IsDefEq env U Γ (.app f' a) (whnfApp env r Γ f' a) := by
  cases f' with
  | lam A b =>
    show IsDefEq env U Γ (.app (.lam A b) a)
      (match numArg env r Γ A a with
       | .some n => r.whnf Γ (Expr.inst b (.lit n))
       | .none => if argOK env r Γ a A then r.whnf Γ (Expr.inst b a) else .app (.lam A b) a)
    cases hn : numArg env r Γ A a with
    | some n =>
      obtain ⟨_, ht, hd⟩ := numArg_sound hr hn
      exact IsDefEq.trans (IsDefEq.app (IsDefEq.refl (.lam A b)) hd)
        (IsDefEq.trans (IsDefEq.beta ht) (hr.whnf Γ (Expr.inst b (.lit n))))
    | none =>
      try dsimp only
      cases hk : argOK env r Γ a A with
      | true => exact IsDefEq.trans (IsDefEq.beta (argOK_sound hr hk)) (hr.whnf Γ (Expr.inst b a))
      | false => exact IsDefEq.refl _
  | _ => exact whnfRed_sound hr Γ _ a

theorem projFieldOK_sound (hr : Sound env U r) {Γ : Ctx} {S c np i : Nat} {ls : List Level} {as : List Expr}
    {ts : List (Prod Expr Expr)} (hts : declTypes env c ls as = .some ts) (h : projFieldOK env r Γ S c np i ls as = true) :
    ∃ l, HasType env U Γ (Expr.apps (.const S ls) (ltake np as)) (.sort l) ∧
      (Level.alwaysZero l = true → ∀ (p : Prod Expr Expr), List.get? ts (np + i) = .some p → HasType env U Γ p.2 (.sort .zero)) := by
  unfold projFieldOK at h
  cases hl : r.inferSort Γ (Expr.apps (.const S ls) (ltake np as)) with
  | none => rw [hl] at h; cases h
  | some l =>
    rw [hl] at h
    refine ⟨l, hr.inferSort hl, fun hz p hp => ?_⟩
    cases bor_true h with
    | inl h1 => rw [bnot_true h1] at hz; cases hz
    | inr h2 =>
      rw [hts] at h2
      have h3 : obool (List.get? ts (np + i)) (fun (p : Prod Expr Expr) => r.isProp Γ p.2) = true := h2
      rw [hp] at h3
      exact hr.isProp h3

theorem projStep_sound (hr : Sound env U r) {Γ : Ctx} {s i : Nat} {w a : Expr}
    (h : projStep env r Γ s i w = .some a) : IsDefEq env U Γ (.proj s i w) a := by
  unfold projStep at h
  obtain ⟨hd, hhd, h⟩ := obind_some h
  obtain ⟨ci, hci, h⟩ := obind_some h
  obtain ⟨g, h⟩ := oguard_some h
  obtain ⟨b, hb, h⟩ := obind_some h
  obtain ⟨g', h⟩ := oguard_some h
  cases h
  obtain ⟨g1, g2⟩ := band_true g
  have hw := Expr.spine_const hhd
  have hS : ci.1 = s := Nat.eq_of_beq_eq_true _ _ g1
  cases ci with
  | mk S p =>
    cases p with
    | mk np nf =>
      have hS' : S = s := hS
      rw [hS'] at hci
      obtain ⟨g3, g4⟩ := band_true g'
      obtain ⟨ts, hts, hall⟩ := argsOK_sound hr g3
      obtain ⟨l, hl, hz⟩ := projFieldOK_sound hr hts g4
      have key := IsDefEq.projIota (env := env) (U := U) (Γ := Γ) (i := i) (ls := hd.2) hci
        (Nat.eq_of_beq_eq_true _ _ g2) hb hts hall hl hz
      rw [← hw] at key
      exact key

theorem strCtor_sound {Γ : Ctx} (e : Expr) : IsDefEq env U Γ e (strCtor env e) := by
  cases e with
  | str t =>
    unfold strCtor
    by_cases hn : strOn env = true
    · rw [if_pos hn]; exact IsDefEq.strLit
    · rw [if_neg hn]; exact IsDefEq.refl _
  | _ => exact IsDefEq.refl _

theorem whnfProj_sound (hr : Sound env U r) (Γ : Ctx) (s i : Nat) (e : Expr) :
    IsDefEq env U Γ (.proj s i e) (whnfProj env r Γ s i e) := by
  unfold whnfProj
  cases hp : projStep env r Γ s i (strCtor env (r.whnf Γ e)) with
  | none => exact IsDefEq.refl _
  | some a =>
    exact IsDefEq.trans (IsDefEq.proj (IsDefEq.trans (hr.whnf Γ e) (strCtor_sound _)))
      (IsDefEq.trans (projStep_sound hr hp) (hr.whnf Γ a))

theorem whnfBVar_sound (hr : Sound env U r) (Γ : Ctx) (i : Nat) :
    IsDefEq env U Γ (.bvar i) (whnfBVar r Γ i) := by
  unfold whnfBVar
  cases hn : List.get? Γ i with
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
  rw [Env.findC_eq]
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

theorem numerals_apps (hr : Sound env U r) {Γ : Ctx} (hN : natStd env = true) :
    (args : List Expr) → (f : Expr) → {ns : List Nat} → numerals r Γ args = .some ns →
    IsDefEq env U Γ (Expr.apps f args) (Expr.apps f (List.map Expr.lit ns)) := by
  intro args
  induction args with
  | nil => intro f ns h; cases h; exact IsDefEq.refl _
  | cons a as ih =>
    intro f ns h
    unfold numerals at h
    obtain ⟨n, hn, h⟩ := obind_some h
    obtain ⟨ns', hns, h⟩ := obind_some h
    cases h
    exact IsDefEq.trans (defeq_apps_fn as (defeq_arg f (IsDefEq.trans (hr.whnf Γ a) (numVal_sound hN _ hn))))
      (ih _ hns)

theorem NatOp.find_spec (c : Nat) : (l : List NatOp) → {op : NatOp} → NatOp.find c l = .some op →
    NatOp.const op = c := by
  intro l
  induction l with
  | nil => intro op h; cases h
  | cons o os ih =>
    intro op h
    unfold NatOp.find at h
    by_cases hc : Nat.beq (NatOp.const o) c = true
    · rw [if_pos hc] at h
      cases h
      exact Nat.eq_of_beq_eq_true _ _ hc
    · rw [if_neg hc] at h
      exact ih h

theorem NatOp.ofConst_spec {c : Nat} {op : NatOp} (h : NatOp.ofConst c = .some op) : NatOp.const op = c := by
  unfold NatOp.ofConst at h
  by_cases hc : (Nat.ble c 13 || Nat.ble 30 c) = true
  · rw [if_pos hc] at h
    cases h
  · rw [if_neg hc] at h
    exact NatOp.find_spec c _ h

theorem natAccel_sound (hr : Sound env U r) {Γ : Ctx} {c : Nat} {args : List Expr} {v : Expr}
    (h : natAccel env r Γ c args = .some v) : IsDefEq env U Γ (Expr.apps (.const c .nil) args) v := by
  unfold natAccel at h
  by_cases hs : Nat.beq c WK.natSucc = true
  · rw [if_pos hs] at h
    obtain ⟨hN, h⟩ := oguard_some h
    cases args with
    | nil => cases h
    | cons x xs =>
      cases xs with
      | nil =>
        try dsimp only at h
        obtain ⟨_, h⟩ := oguard_some h
        obtain ⟨n, hn, h⟩ := obind_some h
        cases h
        rw [Nat.eq_of_beq_eq_true _ _ hs]
        exact IsDefEq.trans (defeq_arg _ (IsDefEq.trans (hr.whnf Γ x) (numVal_sound hN _ hn)))
          (IsDefEq.symm (IsDefEq.litSucc hN))
      | cons _ _ => cases h
  · rw [if_neg hs] at h
    obtain ⟨op, hop, h⟩ := obind_some h
    obtain ⟨hacc, h⟩ := oguard_some h
    have hacc := (band_true hacc).2
    obtain ⟨ns, hns, he⟩ := obind_some h
    have hN := (refOK_spec (accel_ref hacc 0 (d := op) (by cases op <;> rfl))).1
    rw [← NatOp.ofConst_spec hop]
    exact IsDefEq.trans (numerals_apps hr hN args _ hns) (NatOp.eval_sound hacc he)

theorem natStep_sound (hr : Sound env U r) {Γ : Ctx} {e v : Expr} (h : natStep env r Γ e = .some v) :
    IsDefEq env U Γ e v := by
  unfold natStep at h
  have he := Expr.spine_eq e
  cases hh : (Expr.spine e).1 with
  | const c ls =>
    cases ls with
    | nil =>
      rw [hh] at h he
      try dsimp only at h
      have := natAccel_sound hr h
      rw [he] at this
      exact this
    | cons _ _ => rw [hh] at h; cases h
  | _ => rw [hh] at h; cases h

theorem apps_congr_refl {Γ : Ctx} : (xs : List Expr) → {f g : Expr} → IsDefEq env U Γ f g →
    IsDefEq env U Γ (Expr.apps f xs) (Expr.apps g xs) := by
  intro xs
  induction xs with
  | nil => intro f g h; exact h
  | cons x xs ih => intro f g h; exact ih (IsDefEq.app h (IsDefEq.refl x))

theorem betaApps_sound (hr : Sound env U r) {Γ : Ctx} : (as : List Expr) → (f : Expr) →
    IsDefEq env U Γ (Expr.apps f as) (betaApps env r Γ as f) := by
  intro as
  induction as with
  | nil =>
    intro f
    cases f <;> exact IsDefEq.refl _
  | cons a as ih =>
    intro f
    cases f with
    | lam A b =>
      show IsDefEq env U Γ (Expr.apps (.app (.lam A b) a) as)
        (match numArg env r Γ A a with
         | .some n => betaApps env r Γ as (Expr.inst b (.lit n))
         | .none =>
           if argOK env r Γ a A then betaApps env r Γ as (Expr.inst b a) else Expr.apps (.lam A b) (.cons a as))
      cases hn : numArg env r Γ A a with
      | some n =>
        obtain ⟨_, ht, hd⟩ := numArg_sound hr hn
        exact IsDefEq.trans
          (apps_congr_refl as (IsDefEq.trans (IsDefEq.app (IsDefEq.refl (.lam A b)) hd) (IsDefEq.beta ht)))
          (ih (Expr.inst b (.lit n)))
      | none =>
        try dsimp only
        cases hk : argOK env r Γ a A with
        | true => exact IsDefEq.trans (apps_congr_refl as (IsDefEq.beta (argOK_sound hr hk))) (ih (Expr.inst b a))
        | false => exact IsDefEq.refl _
    | _ => exact IsDefEq.refl _

theorem unfoldHead_sound (hr : Sound env U r) {Γ : Ctx} {e e' : Expr} (h : unfoldHead env r Γ e = .some e') :
    IsDefEq env U Γ e e' := by
  unfold unfoldHead at h
  have he := Expr.spine_eq e
  cases hs : (Expr.spine e).1 with
  | const c ls =>
    rw [hs] at h he
    try dsimp only at h
    rw [Env.findC_eq] at h
    cases hf : Env.find env c with
    | none => rw [hf] at h; cases h
    | some ci =>
      rw [hf] at h
      try dsimp only at h
      cases hv : ci.value with
      | none => rw [hv] at h; cases h
      | some v =>
        rw [hv] at h
        try dsimp only at h
        by_cases hl : Nat.beq (List.length ls) ci.lparams = true
        · rw [if_pos hl] at h
          cases h
          have d := IsDefEq.trans
            (apps_congr_refl (Expr.spine e).2 (IsDefEq.delta (Γ := Γ) (U := U) hf hv (Nat.eq_of_beq_eq_true _ _ hl)))
            (betaApps_sound hr (Expr.spine e).2 (Expr.instL ls v))
          rw [he] at d
          exact d
        · rw [if_neg hl] at h
          cases h
  | _ => rw [hs] at h; cases h

theorem iotaHead_sound (hr : Sound env U r) {Γ : Ctx} : (e : Expr) → {e' : Expr} →
    iotaHead env r Γ e = .some e' → IsDefEq env U Γ e e' := by
  intro e
  induction e with
  | app f a ihf _ =>
    intro e' h
    unfold iotaHead at h
    cases hi : reduceApp env r Γ f a with
    | some x =>
      rw [hi] at h
      cases h
      exact reduceApp_sound hr hi
    | none =>
      rw [hi] at h
      try dsimp only at h
      obtain ⟨f', hf, h⟩ := obind_some h
      cases h
      exact IsDefEq.app (ihf hf) (IsDefEq.refl a)
  | _ => intro e' h; cases h

theorem coreStep_sound (hr : Sound env U r) {Γ : Ctx} {e e' : Expr} (h : coreStep env r Γ e = .some e') :
    IsDefEq env U Γ e e' := by
  unfold coreStep at h
  have he := Expr.spine_eq e
  cases hs : (Expr.spine e).1 with
  | lam A b =>
    rw [hs] at h he
    try dsimp only at h
    cases hb : Expr.beq e (betaApps env r Γ (Expr.spine e).2 (.lam A b)) with
    | true => rw [hb] at h; cases h
    | false =>
      rw [hb] at h
      cases h
      have d := betaApps_sound hr (Γ := Γ) (Expr.spine e).2 (.lam A b)
      rw [he] at d
      exact d
  | proj s i x =>
    rw [hs] at h he
    try dsimp only at h
    obtain ⟨a, ha, h⟩ := obind_some h
    cases h
    have d := IsDefEq.trans
      (apps_congr_refl (Expr.spine e).2
        (IsDefEq.trans (IsDefEq.proj (IsDefEq.trans (hr.whnf Γ x) (strCtor_sound _))) (projStep_sound hr ha)))
      (betaApps_sound hr (Expr.spine e).2 a)
    rw [he] at d
    exact d
  | letE T v b =>
    rw [hs] at h he
    try dsimp only at h
    cases h
    have d := apps_congr_refl (Expr.spine e).2
      (show IsDefEq env U Γ (.letE T v b) (Expr.inst b v) from IsDefEq.zeta)
    rw [he] at d
    exact d
  | const c ls => rw [hs] at h; exact iotaHead_sound hr e h
  | _ => rw [hs] at h; cases h

theorem headStep_sound (hr : Sound env U r) {Γ : Ctx} {e e' : Expr} (h : headStep env r Γ e = .some e') :
    IsDefEq env U Γ e e' := by
  unfold headStep at h
  cases hs : (Expr.spine e).1 with
  | const c ls => rw [hs] at h; exact unfoldHead_sound hr h
  | proj s i x => rw [hs] at h; exact coreStep_sound hr h
  | _ => rw [hs] at h; cases h

theorem stepWhnf_sound (hr : Sound env U r) (Γ : Ctx) (e : Expr) :
    IsDefEq env U Γ e (stepWhnf env r Γ e) := by
  cases e with
  | bvar i => exact whnfBVar_sound hr Γ i
  | app f a =>
    unfold stepWhnf
    cases hn : natStep env r Γ (.app f a) with
    | some v => exact natStep_sound hr hn
    | none =>
      dsimp only
      cases hh : headStep env r Γ (.app f a) with
      | some e => exact IsDefEq.trans (headStep_sound hr hh) (hr.whnf Γ e)
      | none =>
        exact IsDefEq.trans (IsDefEq.app (hr.whnf Γ f) (IsDefEq.refl a)) (whnfApp_sound hr Γ (r.whnf Γ f) a)
  | letE T v b => exact IsDefEq.trans IsDefEq.zeta (hr.whnf Γ (Expr.inst b v))
  | const c ls => exact whnfConst_sound hr Γ c ls
  | sort l => exact IsDefEq.refl _
  | lam A b => exact IsDefEq.refl _
  | pi A b => exact IsDefEq.refl _
  | lit n => exact IsDefEq.refl _
  | str t => exact IsDefEq.refl _
  | proj s i e => exact whnfProj_sound hr Γ s i e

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

theorem defEq_proj (hr : Sound env U r) {Γ : Ctx} {s s' i i' : Nat} {e e' : Expr}
    (h : (Nat.beq s s' && Nat.beq i i' && r.isDefEq Γ e e') = true) :
    IsDefEq env U Γ (.proj s i e) (.proj s' i' e') := by
  obtain ⟨h12, h3⟩ := band_true h
  obtain ⟨h1, h2⟩ := band_true h12
  rw [← Nat.eq_of_beq_eq_true _ _ h1, ← Nat.eq_of_beq_eq_true _ _ h2]
  exact IsDefEq.proj (hr.isDefEq h3)

theorem litDefEq_sound (hr : Sound env U r) {Γ : Ctx} (hN : natStd env = true) :
    (n : Nat) → (e : Expr) → litDefEq r Γ n e = true → IsDefEq env U Γ (.lit n) e := by
  intro n
  induction n with
  | zero =>
    intro e h
    cases e with
    | lit m =>
      unfold litDefEq at h
      rw [Nat.eq_of_beq_eq_true _ _ h]
      exact IsDefEq.refl _
    | _ =>
      unfold litDefEq at h
      exact IsDefEq.trans (IsDefEq.litZero hN) (hr.isDefEq h)
  | succ n ih =>
    intro e h
    cases e with
    | lit m =>
      unfold litDefEq at h
      rw [Nat.eq_of_beq_eq_true _ _ h]
      exact IsDefEq.refl _
    | app f x =>
      unfold litDefEq at h
      obtain ⟨h1, h2⟩ := band_true h
      exact IsDefEq.trans (IsDefEq.litSucc hN)
        (IsDefEq.app (IsDefEq.symm (hr.isDefEq h1)) (IsDefEq.trans (ih _ h2) (IsDefEq.symm (hr.whnf Γ x))))
    | _ => unfold litDefEq at h; cases h

theorem defEq_litL (hr : Sound env U r) {Γ : Ctx} {n : Nat} {e : Expr}
    (h : (natStd env && litDefEq r Γ n e) = true) : IsDefEq env U Γ (.lit n) e := by
  obtain ⟨h1, h2⟩ := band_true h
  exact litDefEq_sound hr h1 n e h2

theorem defEq_litR (hr : Sound env U r) {Γ : Ctx} {n : Nat} {e : Expr}
    (h : (natStd env && litDefEq r Γ n e) = true) : IsDefEq env U Γ e (.lit n) :=
  IsDefEq.symm (defEq_litL hr h)

theorem defEq_str {Γ : Ctx} {t t' : List Nat} (h : natsBeq t t' = true) :
    IsDefEq env U Γ (.str t) (.str t') := by
  rw [natsBeq_eq t t' h]
  exact IsDefEq.refl _

theorem defEq_strL (hr : Sound env U r) {Γ : Ctx} {t : List Nat} {e : Expr}
    (h : (strOn env && r.isDefEq Γ (strExpand t) e) = true) : IsDefEq env U Γ (.str t) e :=
  IsDefEq.trans IsDefEq.strLit (hr.isDefEq (band_true h).2)

theorem defEq_strR (hr : Sound env U r) {Γ : Ctx} {t : List Nat} {e : Expr}
    (h : (strOn env && r.isDefEq Γ e (strExpand t)) = true) : IsDefEq env U Γ e (.str t) :=
  IsDefEq.trans (hr.isDefEq (band_true h).2) (IsDefEq.symm IsDefEq.strLit)

theorem defEqCore_sound (hr : Sound env U r) {Γ : Ctx} (a b : Expr) (h : defEqCore env r Γ a b = true) :
    IsDefEq env U Γ a b := by
  cases a <;> cases b <;> unfold defEqCore at h <;> (try dsimp only at h) <;>
    first
    | cases h
    | exact defEq_proj hr h
    | exact defEq_litL hr h
    | exact defEq_litR hr h
    | exact defEq_str h
    | exact defEq_strL hr h
    | exact defEq_strR hr h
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

theorem apps_congr {Γ : Ctx} : (xs ys : List Expr) → {f g : Expr} → IsDefEq env U Γ f g →
    allDefEq r Γ xs ys = true → Sound env U r → IsDefEq env U Γ (Expr.apps f xs) (Expr.apps g ys) := by
  intro xs
  induction xs with
  | nil =>
    intro ys f g hfg h _
    cases ys with
    | nil => exact hfg
    | cons _ _ => cases h
  | cons x xs ih =>
    intro ys f g hfg h hr
    cases ys with
    | nil => cases h
    | cons y ys =>
      obtain ⟨h1, h2⟩ := band_true h
      exact ih ys (IsDefEq.app hfg (hr.isDefEq h1)) h2 hr

/-! ### Lazy delta -/

theorem lazyDelta_sound (hsc : Sound env U sc) (hr : Sound env U r) {Γ : Ctx} {a b : Expr} (h : lazyDelta env sc r Γ a b = true) :
    IsDefEq env U Γ a b := by
  unfold lazyDelta at h
  obtain ⟨ha, hha, h⟩ := obool_true h
  obtain ⟨hb, hhb, h⟩ := obool_true h
  obtain ⟨_, h⟩ := band_true h
  cases hn : natStep env r Γ a with
  | some v =>
    rw [hn] at h
    try dsimp only at h
    exact IsDefEq.trans (natStep_sound hr hn) (hr.isDefEq h)
  | none =>
    rw [hn] at h
    try dsimp only at h
    cases hn' : natStep env r Γ b with
    | some v =>
      rw [hn'] at h
      try dsimp only at h
      exact IsDefEq.trans (hr.isDefEq h) (IsDefEq.symm (natStep_sound hr hn'))
    | none =>
      rw [hn'] at h
      try dsimp only at h
      by_cases hc : Nat.beq ha.1 hb.1 = true
      · rw [if_pos hc] at h
        cases bor_true h with
        | inl hs =>
          obtain ⟨hl, hargs⟩ := band_true hs
          have d := apps_congr _ _ (IsDefEq.const (Γ := Γ) (U := U) (env := env) (c := ha.1) (ls := ha.2) (ls' := hb.2) (Level.equivs_sound _ _ hl)) hargs hsc
          have e1 := Expr.spine_const hha
          have e2 := Expr.spine_const hhb
          rw [← Nat.eq_of_beq_eq_true _ _ hc] at e2
          rw [← e1, ← e2] at d
          exact d
        | inr hu =>
          obtain ⟨a', ha', hu⟩ := obool_true hu
          obtain ⟨b', hb', hu⟩ := obool_true hu
          exact IsDefEq.trans (unfoldHead_sound hr ha')
            (IsDefEq.trans (hr.isDefEq hu) (IsDefEq.symm (unfoldHead_sound hr hb')))
      · rw [if_neg hc] at h
        by_cases hle : (isProjFn env hb.1 || (!isProjFn env ha.1 && Nat.ble ha.1 hb.1)) = true
        · rw [if_pos hle] at h
          obtain ⟨b', hb', hu⟩ := obool_true h
          exact IsDefEq.trans (hr.isDefEq hu) (IsDefEq.symm (unfoldHead_sound hr hb'))
        · rw [if_neg hle] at h
          obtain ⟨a', ha', hu⟩ := obool_true h
          exact IsDefEq.trans (unfoldHead_sound hr ha') (hr.isDefEq hu)

theorem deltaStep_sound (hr : Sound env U r) {Γ : Ctx} {e e' : Expr} (h : deltaStep env r Γ e = .some e') :
    IsDefEq env U Γ e e' := by
  unfold deltaStep at h
  cases hn : natStep env r Γ e with
  | some v => rw [hn] at h; cases h; exact natStep_sound hr hn
  | none => rw [hn] at h; exact unfoldHead_sound hr h

theorem lazySteps_sound (hsc : Sound env U sc) (hr : Sound env U r) {Γ : Ctx} {a b : Expr}
    (h : lazySteps env sc r Γ a b = true) : IsDefEq env U Γ a b := by
  unfold lazySteps at h
  cases ha : coreStep env r Γ a with
  | some a' => rw [ha] at h; exact IsDefEq.trans (coreStep_sound hr ha) (hr.isDefEq h)
  | none =>
    rw [ha] at h
    try dsimp only at h
    cases hb : coreStep env r Γ b with
    | some b' => rw [hb] at h; exact IsDefEq.trans (hr.isDefEq h) (IsDefEq.symm (coreStep_sound hr hb))
    | none =>
      rw [hb] at h
      try dsimp only at h
      cases h1 : headDefn env a with
      | true =>
        rw [h1] at h
        cases h2 : headDefn env b with
        | true => rw [h2] at h; exact lazyDelta_sound hsc hr h
        | false =>
          rw [h2] at h
          obtain ⟨a', ha', hu⟩ := obool_true h
          exact IsDefEq.trans (deltaStep_sound hr ha') (hr.isDefEq hu)
      | false =>
        rw [h1] at h
        obtain ⟨b', hb', hu⟩ := obool_true h
        exact IsDefEq.trans (hr.isDefEq hu) (IsDefEq.symm (deltaStep_sound hr hb'))

theorem etaStruct_sound (hr : Sound env U r) {Γ : Ctx} {t s : Expr} (h : etaStruct env r Γ t s = true) :
    IsDefEq env U Γ t s := by
  unfold etaStruct at h
  obtain ⟨hd, hhd, h⟩ := obool_true h
  obtain ⟨ci, hci, h⟩ := obool_true h
  obtain ⟨sl, hsl, h⟩ := obool_true h
  obtain ⟨g12, h⟩ := band_true h
  obtain ⟨g1, g2⟩ := band_true g12
  obtain ⟨T, hT, h⟩ := obool_true h
  obtain ⟨hw, hhw, h⟩ := obool_true h
  obtain ⟨g345, g6⟩ := band_true h
  obtain ⟨g34, g5⟩ := band_true g345
  obtain ⟨g3, g4⟩ := band_true g34
  have hs := Expr.spine_const hhd
  have hW := Expr.spine_const hhw
  have hS : hw.1 = ci.1 := Nat.eq_of_beq_eq_true _ _ g3
  have ht : HasType env U Γ t (Expr.apps (.const ci.1 hw.2) (Expr.spine (r.whnf Γ T)).2) := by
    have := HasType.conv (hr.infer hT) (hr.whnf Γ T)
    rw [hW, hS] at this
    exact this
  cases sl with
  | mk np p =>
    cases p with
    | mk c nf =>
      have hc : c = hd.1 := Nat.eq_of_beq_eq_true _ _ g1
      rw [hc] at hsl
      have e1 := IsDefEq.structEta ht hsl (Nat.eq_of_beq_eq_true _ _ g4)
      have e2 := apps_congr _ _ (hr.isDefEq g5) g6 hr
      rw [← Expr.apps_append, ← Expr.apps_append, ltake_ldrop, ← hs] at e2
      exact IsDefEq.trans e1 e2

theorem unitLike_sound (hr : Sound env U r) {Γ : Ctx} {t s : Expr} (h : unitLike env r Γ t s = true) :
    IsDefEq env U Γ t s := by
  unfold unitLike at h
  obtain ⟨T, hT, h⟩ := obool_true h
  obtain ⟨hw, hhw, h⟩ := obool_true h
  obtain ⟨sl, hsl, h⟩ := obool_true h
  obtain ⟨g12, h⟩ := band_true h
  obtain ⟨g1, g2⟩ := band_true g12
  obtain ⟨T', hT', h⟩ := obool_true h
  have hW := Expr.spine_const hhw
  have ht : HasType env U Γ t (Expr.apps (.const hw.1 hw.2) (Expr.spine (r.whnf Γ T)).2) := by
    have := HasType.conv (hr.infer hT) (hr.whnf Γ T)
    rw [hW] at this
    exact this
  have hs : HasType env U Γ s (Expr.apps (.const hw.1 hw.2) (Expr.spine (r.whnf Γ T)).2) := by
    have := HasType.conv (hr.infer hT') (hr.isDefEq h)
    rw [hW] at this
    exact this
  cases sl with
  | mk np p =>
    cases p with
    | mk c nf =>
      have hn : nf = 0 := Nat.eq_of_beq_eq_true _ _ g1
      rw [hn] at hsl
      have e1 := IsDefEq.structEta ht hsl (Nat.eq_of_beq_eq_true _ _ g2)
      have e2 := IsDefEq.structEta hs hsl (Nat.eq_of_beq_eq_true _ _ g2)
      exact IsDefEq.trans e1 (IsDefEq.symm e2)

theorem stepDefEq_sound (hsc : Sound env U sc) (hr : Sound env U r) {Γ : Ctx} {a b : Expr} (h : stepDefEq env sc r Γ a b = true) :
    IsDefEq env U Γ a b := by
  by_cases hb : Expr.beq a b = true
  · rw [Expr.beq_eq a b hb]
    exact IsDefEq.refl b
  · have h : ((!(isLit a || isLit b) && lazySteps env sc r Γ a b) || defEqCore env r Γ (r.whnf Γ a) (r.whnf Γ b) || proofIrrel r Γ a b ||
        etaStruct env r Γ (r.whnf Γ a) (r.whnf Γ b) || etaStruct env r Γ (r.whnf Γ b) (r.whnf Γ a) ||
        unitLike env r Γ (r.whnf Γ a) (r.whnf Γ b)) = true := by
      unfold stepDefEq at h
      rw [if_neg hb] at h
      exact h
    have wa := hr.whnf Γ a
    have wb := hr.whnf Γ b
    cases bor_true h with
    | inl h1 =>
      cases bor_true h1 with
      | inl h2 =>
        cases bor_true h2 with
        | inl h3 =>
          cases bor_true h3 with
          | inl h5 =>
            cases bor_true h5 with
            | inl h6 => exact lazySteps_sound hsc hr (band_true h6).2
            | inr h6 => exact IsDefEq.trans wa (IsDefEq.trans (defEqCore_sound hr _ _ h6) (IsDefEq.symm wb))
          | inr h5 => exact proofIrrel_sound hr h5
        | inr h4 => exact IsDefEq.trans wa (IsDefEq.trans (etaStruct_sound hr h4) (IsDefEq.symm wb))
      | inr h3 => exact IsDefEq.trans wa (IsDefEq.trans (IsDefEq.symm (etaStruct_sound hr h3)) (IsDefEq.symm wb))
    | inr h1 => exact IsDefEq.trans wa (IsDefEq.trans (unitLike_sound hr h1) (IsDefEq.symm wb))

theorem step_sound (hsc : Sound env U sc) (hr : Sound env U r) : Sound env U (step env U sc r) :=
  Sound.mk (fun h => stepInfer_sound hr h) (fun Γ e => stepWhnf_sound hr Γ e) (fun h => stepDefEq_sound hsc hr h)
    (fun h => quickType_sound hsc _ h) (fun h => hsc.check h)

end

/-- The shortcut checker is sound at every fuel. -/
theorem shortcut_sound (env : Env) (U : Nat) : (k : Nat) → Sound env U (shortcut env U k) := by
  intro k
  induction k with
  | zero => exact bot_sound env U
  | succ k ih => exact step_sound ih ih

/-- The checker is sound at every fuel, whatever the shortcut's. -/
theorem fnsWith_sound (env : Env) (U k : Nat) : (n : Nat) → Sound env U (fnsWith env U k n) := by
  intro n
  induction n with
  | zero => exact bot_sound env U
  | succ n ih => exact step_sound (shortcut_sound env U k) ih

theorem fns_sound (env : Env) (U n : Nat) : Sound env U (fns env U n) :=
  fnsWith_sound env U (Nat.div n 50000) n

end Selfcheck
