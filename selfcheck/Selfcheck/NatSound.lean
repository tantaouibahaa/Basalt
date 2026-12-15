/-!
# Nat acceleration is derivable

DESIGN.md §9a evaluates sixteen operations on numerals instead of
unfolding them. This file proves, for the reference checker, that this is
not a new rule: when the gate `accelOn env op` holds (the environment's
definition of the operation is the reference body, and so on), the value
`NatOp.eval` computes is definitionally equal, by the rules of
`Selfcheck.Typing` alone, to the operation applied to the literals
(`NatOp.eval_sound`). The derivation unfolds the definition (`delta`),
substitutes the arguments (`beta`), and runs the `Nat.rec` / `Bool.rec`
loops of the reference body (`iota`, `litZero`, `litSucc`), by induction
on the loop counter; each step uses the derivations for the operations the
body calls.

The values are Basalt's own functions (`Nat.add`, …, `Nat.shiftRight` of
the Prelude), which are defined by the very same `Nat.rec` loops, so each
induction step closes by computation (`rfl`), with no arithmetic: the
proof shows that the formal derivation follows the Prelude's definition
step by step.
-/

import Selfcheck.Lemmas

namespace Selfcheck

/-! ## Lifting and instantiation -/

namespace Expr

theorem liftN_zero : (e : Expr) → (c : Nat) → liftN 0 c e = e := by
  intro e
  induction e with
  | bvar i =>
    intro c
    show (if i < c then bvar i else bvar (i + 0)) = bvar i
    by_cases h : i < c
    · rw [if_pos h]
    · rw [if_neg h]
      rfl
  | sort l => intro c; rfl
  | const n ls => intro c; rfl
  | app f a ihf iha => intro c; show app (liftN 0 c f) (liftN 0 c a) = app f a; rw [ihf c, iha c]
  | lam A b ihA ihb => intro c; show lam (liftN 0 c A) (liftN 0 (c + 1) b) = lam A b; rw [ihA c, ihb (c + 1)]
  | pi A b ihA ihb => intro c; show pi (liftN 0 c A) (liftN 0 (c + 1) b) = pi A b; rw [ihA c, ihb (c + 1)]
  | letE T v b ihT ihv ihb =>
    intro c
    show letE (liftN 0 c T) (liftN 0 c v) (liftN 0 (c + 1) b) = letE T v b
    rw [ihT c, ihv c, ihb (c + 1)]
  | lit n => intro c; rfl
  | str t => intro c; rfl
  | proj s i e ih => intro c; show proj s i (liftN 0 c e) = proj s i e; rw [ih c]

/-- Instantiating a variable that lifting skipped over. -/
theorem instN_liftN (s : Expr) : (e : Expr) → (c k j : Nat) → c ≤ k → k ≤ c + j →
    instN s k (liftN (j + 1) c e) = liftN j c e := by
  intro e
  induction e with
  | bvar i =>
    intro c k j h1 h2
    by_cases h : i < c
    · show instN s k (if i < c then bvar i else bvar (i + (j + 1))) = (if i < c then bvar i else bvar (i + j))
      rw [if_pos h, if_pos h]
      show (if i < k then bvar i else if i = k then liftN k 0 s else bvar (i - 1)) = bvar i
      rw [if_pos (show i < k by omega)]
    · show instN s k (if i < c then bvar i else bvar (i + (j + 1))) = (if i < c then bvar i else bvar (i + j))
      rw [if_neg h, if_neg h]
      show (if i + (j + 1) < k then bvar (i + (j + 1))
        else if i + (j + 1) = k then liftN k 0 s else bvar (i + (j + 1) - 1)) = bvar (i + j)
      rw [if_neg (show ¬ (i + (j + 1) < k) by omega), if_neg (show ¬ (i + (j + 1) = k) by omega)]
      rw [show i + (j + 1) - 1 = i + j by omega]
  | sort l => intro c k j _ _; rfl
  | const n ls => intro c k j _ _; rfl
  | app f a ihf iha =>
    intro c k j h1 h2
    show app (instN s k (liftN (j + 1) c f)) (instN s k (liftN (j + 1) c a)) = app (liftN j c f) (liftN j c a)
    rw [ihf c k j h1 h2, iha c k j h1 h2]
  | lam A b ihA ihb =>
    intro c k j h1 h2
    show lam (instN s k (liftN (j + 1) c A)) (instN s (k + 1) (liftN (j + 1) (c + 1) b)) =
      lam (liftN j c A) (liftN j (c + 1) b)
    rw [ihA c k j h1 h2, ihb (c + 1) (k + 1) j (by omega) (by omega)]
  | pi A b ihA ihb =>
    intro c k j h1 h2
    show pi (instN s k (liftN (j + 1) c A)) (instN s (k + 1) (liftN (j + 1) (c + 1) b)) =
      pi (liftN j c A) (liftN j (c + 1) b)
    rw [ihA c k j h1 h2, ihb (c + 1) (k + 1) j (by omega) (by omega)]
  | letE T v b ihT ihv ihb =>
    intro c k j h1 h2
    show letE (instN s k (liftN (j + 1) c T)) (instN s k (liftN (j + 1) c v))
        (instN s (k + 1) (liftN (j + 1) (c + 1) b)) =
      letE (liftN j c T) (liftN j c v) (liftN j (c + 1) b)
    rw [ihT c k j h1 h2, ihv c k j h1 h2, ihb (c + 1) (k + 1) j (by omega) (by omega)]
  | lit n => intro c k j _ _; rfl
  | str t => intro c k j _ _; rfl
  | proj p i e ih =>
    intro c k j h1 h2
    show proj p i (instN s k (liftN (j + 1) c e)) = proj p i (liftN j c e)
    rw [ih c k j h1 h2]

/-- `(lift e)[0 := s] = e`. -/
theorem inst_lift (s e : Expr) : instN s 0 (liftN 1 0 e) = e := by
  rw [instN_liftN s e 0 0 0 (Nat.le_refl 0) (Nat.le_refl 0), liftN_zero]

end Expr

/-! ## Derived rules -/

section
variable {env : Env} {U : Nat} {Γ : Ctx}

theorem defeq_fn {f g : Expr} (a : Expr) (h : IsDefEq env U Γ f g) : IsDefEq env U Γ (.app f a) (.app g a) :=
  IsDefEq.app h (IsDefEq.refl a)

theorem defeq_arg (f : Expr) {a b : Expr} (h : IsDefEq env U Γ a b) : IsDefEq env U Γ (.app f a) (.app f b) :=
  IsDefEq.app (IsDefEq.refl f) h

theorem defeq_apps_fn {f g : Expr} : (xs : List Expr) → IsDefEq env U Γ f g →
    IsDefEq env U Γ (Expr.apps f xs) (Expr.apps g xs) := by
  intro xs
  induction xs generalizing f g with
  | nil => intro h; exact h
  | cons x xs ih => intro h; exact ih (defeq_fn x h)

theorem defeq_bin (c : Nat) {x x' y y' : Expr} (hx : IsDefEq env U Γ x x') (hy : IsDefEq env U Γ y y') :
    IsDefEq env U Γ (NatRef.bin c x y) (NatRef.bin c x' y') :=
  IsDefEq.app (defeq_arg _ hx) hy

/-- Two beta steps. -/
theorem beta2 (A B b x y : Expr) :
    IsDefEq env U Γ (.app (.app (.lam A (.lam B b)) x) y) (Expr.inst (Expr.instN x 1 b) y) :=
  IsDefEq.trans (defeq_fn y IsDefEq.beta) IsDefEq.beta

/-- Three beta steps. -/
theorem beta3 (A B C b x y z : Expr) :
    IsDefEq env U Γ (.app (.app (.app (.lam A (.lam B (.lam C b))) x) y) z)
      (Expr.inst (Expr.instN y 1 (Expr.instN x 2 b)) z) :=
  IsDefEq.trans (defeq_fn z (defeq_fn y IsDefEq.beta)) (beta2 _ _ _ y z)

/-- Four beta steps. -/
theorem beta4 (A B C D b w x y z : Expr) :
    IsDefEq env U Γ (.app (.app (.app (.app (.lam A (.lam B (.lam C (.lam D b)))) w) x) y) z)
      (Expr.inst (Expr.instN y 1 (Expr.instN x 2 (Expr.instN w 3 b))) z) :=
  IsDefEq.trans (defeq_fn z (defeq_fn y (defeq_fn x IsDefEq.beta))) (beta3 _ _ _ _ x y z)

end

/-! ## The recursors of `Nat` and `Bool` -/

theorem lamsBody3 {e b : Expr} (h : lamsBody 3 e = .some b) : ∃ A B C, e = .lam A (.lam B (.lam C b)) := by
  cases e with
  | lam A e =>
    cases e with
    | lam B e =>
      cases e with
      | lam C e => cases h; exact ⟨A, B, C, rfl⟩
      | _ => cases h
    | _ => cases h
  | _ => cases h

theorem lamsBody4 {e b : Expr} (h : lamsBody 4 e = .some b) : ∃ A B C D, e = .lam A (.lam B (.lam C (.lam D b))) := by
  cases e with
  | lam A e =>
    obtain ⟨B, C, D, he⟩ := lamsBody3 (e := e) h
    rw [he]
    exact ⟨A, B, C, D, rfl⟩
  | _ => cases h

theorem ruleIs_spec {r : RecRule} {c nf nl : Nat} {body : Expr} (h : ruleIs r c nf nl body = true) :
    r.ctor = c ∧ r.nparams = 0 ∧ r.nfields = nf ∧ lamsBody nl r.rhs = .some body := by
  unfold ruleIs at h
  obtain ⟨h12, h3⟩ := band_true h
  obtain ⟨h1p, h2⟩ := band_true h12
  obtain ⟨h1, hp⟩ := band_true h1p
  refine ⟨Nat.eq_of_beq_eq_true _ _ h1, Nat.eq_of_beq_eq_true _ _ hp, Nat.eq_of_beq_eq_true _ _ h2, ?_⟩
  cases hl : lamsBody nl r.rhs with
  | none => rw [hl] at h3; cases h3
  | some b =>
    rw [hl] at h3
    try dsimp only at h3
    rw [Expr.beq_eq b body h3]

/-- What `recIs` says. -/
structure RecStd (env : Env) (rc : Nat) (rules : List RecRule) (ci : ConstInfo) (ri : RecInfo) : Prop where
  find : Env.find env rc = .some ci
  lparams : ci.lparams = 1
  kind : ci.kind = .recursor ri
  np : ri.nparams = 0
  nm : ri.nmotives = 1
  nmin : ri.nminors = 2
  ni : ri.nindices = 0
  prop : ri.prop = false
  rules : ri.rules = rules

theorem recIs_spec {env : Env} {rc : Nat} {p : List RecRule → Bool} (h : recIs env rc p = true) :
    ∃ rules ci ri, RecStd env rc rules ci ri ∧ p rules = true := by
  unfold recIs at h
  cases hf : Env.find env rc with
  | none => rw [hf] at h; cases h
  | some ci =>
    rw [hf] at h
    try dsimp only at h
    obtain ⟨h1, h⟩ := band_true h
    cases hk : ci.kind with
    | recursor ri =>
      rw [hk] at h
      try dsimp only at h
      obtain ⟨h, hp⟩ := band_true h
      obtain ⟨h, hpr⟩ := band_true h
      obtain ⟨h, hni⟩ := band_true h
      obtain ⟨h, hnmin⟩ := band_true h
      obtain ⟨hnp, hnm⟩ := band_true h
      exact ⟨ri.rules, ci, ri, RecStd.mk hf (Nat.eq_of_beq_eq_true _ _ h1) hk (Nat.eq_of_beq_eq_true _ _ hnp)
        (Nat.eq_of_beq_eq_true _ _ hnm) (Nat.eq_of_beq_eq_true _ _ hnmin) (Nat.eq_of_beq_eq_true _ _ hni)
        (bnot_true hpr) rfl, hp⟩
    | _ => rw [hk] at h; cases h

section
variable {env : Env} {U : Nat} {Γ : Ctx}

/-- Iota for a recursor of `RecStd` shape. -/
theorem iota_std {rc : Nat} {rules : List RecRule} {ci : ConstInfo} {ri : RecInfo} (hs : RecStd env rc rules ci ri) {k : Nat} {rule : RecRule}
    (hk : findRule rules k = .some rule) (M z s : Expr) {cargs : List Expr} (hnp : rule.nparams = 0)
    (hc : List.length cargs = rule.nfields) :
    IsDefEq env U Γ (.app (Expr.apps (.const rc (.cons NatRef.one .nil)) (.cons M (.cons z (.cons s .nil))))
        (Expr.apps (.const k .nil) cargs))
      (Expr.apps (Expr.instL (.cons NatRef.one .nil) rule.rhs) (.cons M (.cons z (.cons s cargs)))) := by
  have hr : findRule ri.rules k = .some rule := by rw [hs.rules]; exact hk
  have hargs : iotaArgs ri rule.nparams (.cons M (.cons z (.cons s .nil))) cargs = .cons M (.cons z (.cons s cargs)) := by
    unfold iotaArgs
    rw [hs.np, hs.nm, hs.nmin, hnp]
    rfl
  have := IsDefEq.iota (env := env) (U := U) (Γ := Γ) (ls := .cons NatRef.one .nil) (ls' := .nil)
    (args := .cons M (.cons z (.cons s .nil))) (cargs := cargs) (T := .sort .zero) hs.find hs.kind
    (by rw [hs.lparams]; rfl) (by rw [hs.np, hs.nm, hs.nmin, hs.ni]; rfl) hr
    (by rw [hnp, hc, Nat.zero_add]) (fun hp => by rw [hs.prop] at hp; cases hp)
  rw [hargs] at this
  exact this

theorem natRec_std (h : natRecStd env = true) :
    ∃ r0 r1 ci ri, RecStd env WK.natRec (.cons r0 (.cons r1 .nil)) ci ri ∧
      ruleIs r0 WK.natZero 0 3 (.bvar 1) = true ∧ ruleIs r1 WK.natSucc 1 4 NatRef.natSuccRuleBody = true := by
  obtain ⟨rules, ci, ri, hs, hp⟩ := recIs_spec h
  cases rules with
  | nil => cases hp
  | cons r0 rs =>
    cases rs with
    | nil => cases hp
    | cons r1 rs =>
      cases rs with
      | nil =>
        obtain ⟨h0, h1⟩ := band_true hp
        exact ⟨r0, r1, ci, ri, hs, h0, h1⟩
      | cons _ _ => cases hp

theorem boolRec_std (h : boolRecStd env = true) :
    ∃ r0 r1 ci ri, RecStd env WK.boolRec (.cons r0 (.cons r1 .nil)) ci ri ∧
      ruleIs r0 WK.boolFalse 0 3 (.bvar 1) = true ∧ ruleIs r1 WK.boolTrue 0 3 (.bvar 0) = true := by
  obtain ⟨rules, ci, ri, hs, hp⟩ := recIs_spec h
  cases rules with
  | nil => cases hp
  | cons r0 rs =>
    cases rs with
    | nil => cases hp
    | cons r1 rs =>
      cases rs with
      | nil =>
        obtain ⟨h0, h1⟩ := band_true hp
        exact ⟨r0, r1, ci, ri, hs, h0, h1⟩
      | cons _ _ => cases hp

/-- `Nat.rec.{1} M z s major`. -/
def recM (M z s major : Expr) : Expr :=
  Expr.apps NatRef.recC (.cons M (.cons z (.cons s (.cons major .nil))))

/-- A rule `fun _ _ _ => #1` or `fun _ _ _ => #0` applied to three
arguments. -/
theorem rule3 {rule : RecRule} {b : Expr} (h : lamsBody 3 rule.rhs = .some b) (x y z : Expr) :
    IsDefEq env U Γ (Expr.apps (Expr.instL (.cons NatRef.one .nil) rule.rhs) (.cons x (.cons y (.cons z .nil))))
      (Expr.inst (Expr.instN y 1 (Expr.instN x 2 (Expr.instL (.cons NatRef.one .nil) b))) z) := by
  obtain ⟨A, B, C, he⟩ := lamsBody3 h
  rw [he]
  exact beta3 _ _ _ _ x y z

theorem natRec_zero (hN : natStd env = true) (hR : natRecStd env = true) (M z s : Expr) :
    IsDefEq env U Γ (recM M z s (.lit 0)) z := by
  obtain ⟨r0, r1, ci, ri, hs, h0, _⟩ := natRec_std hR
  obtain ⟨hc, hnp, hnf, hb⟩ := ruleIs_spec h0
  have hk : findRule (.cons r0 (.cons r1 .nil)) WK.natZero = .some r0 := by
    unfold findRule
    rw [hc]
    rfl
  have e1 : IsDefEq env U Γ (recM M z s (.lit 0)) (recM M z s NatRef.zero) :=
    defeq_arg _ (IsDefEq.litZero hN)
  have e2 := iota_std (U := U) (Γ := Γ) hs hk M z s (cargs := .nil) hnp (by rw [hnf]; rfl)
  have e3 := rule3 (env := env) (U := U) (Γ := Γ) hb M z s
  have e4 : Expr.inst (Expr.instN z 1 (Expr.instN M 2 (Expr.instL (.cons NatRef.one .nil) (.bvar 1)))) s = z :=
    Expr.inst_lift s z
  rw [e4] at e3
  exact IsDefEq.trans e1 (IsDefEq.trans e2 e3)

theorem natRec_succ (hN : natStd env = true) (hR : natRecStd env = true) (M z s : Expr) (n : Nat) :
    IsDefEq env U Γ (recM M z s (.lit (n + 1))) (.app (.app s (.lit n)) (recM M z s (.lit n))) := by
  obtain ⟨r0, r1, ci, ri, hs, h0, h1⟩ := natRec_std hR
  obtain ⟨hc0, _, _, _⟩ := ruleIs_spec h0
  obtain ⟨hc, hnp, hnf, hb⟩ := ruleIs_spec h1
  have hk : findRule (.cons r0 (.cons r1 .nil)) WK.natSucc = .some r1 := by
    show (if Nat.beq r0.ctor WK.natSucc = true then Option.some r0
      else (if Nat.beq r1.ctor WK.natSucc = true then Option.some r1 else Option.none)) = Option.some r1
    rw [hc0, hc]
    rfl
  have e1 : IsDefEq env U Γ (recM M z s (.lit (n + 1))) (recM M z s (NatRef.succ (.lit n))) :=
    defeq_arg _ (IsDefEq.litSucc hN)
  have e2 := iota_std (U := U) (Γ := Γ) hs hk M z s (cargs := .cons (.lit n) .nil) hnp (by rw [hnf]; rfl)
  obtain ⟨A, B, C, D, he⟩ := lamsBody4 hb
  rw [he] at e2
  have e3 := beta4 (env := env) (U := U) (Γ := Γ) (Expr.instL (.cons NatRef.one .nil) A)
    (Expr.instL (.cons NatRef.one .nil) B) (Expr.instL (.cons NatRef.one .nil) C)
    (Expr.instL (.cons NatRef.one .nil) D) (Expr.instL (.cons NatRef.one .nil) NatRef.natSuccRuleBody) M z s (.lit n)
  have e4 : Expr.inst (Expr.instN s 1 (Expr.instN z 2 (Expr.instN M 3
      (Expr.instL (.cons NatRef.one .nil) NatRef.natSuccRuleBody)))) (.lit n) =
      .app (.app s (.lit n)) (recM M z s (.lit n)) := by
    show Expr.app (Expr.app (Expr.instN (.lit n) 0 (Expr.liftN 1 0 s)) (.lit n))
        (Expr.apps NatRef.recC (.cons (Expr.instN (.lit n) 0 (Expr.instN s 1 (Expr.instN z 2 (Expr.liftN 3 0 M))))
          (.cons (Expr.instN (.lit n) 0 (Expr.instN s 1 (Expr.liftN 2 0 z)))
            (.cons (Expr.instN (.lit n) 0 (Expr.liftN 1 0 s)) (.cons (.lit n) .nil))))) = _
    rw [Expr.instN_liftN z M 0 2 2 (by omega) (by omega), Expr.instN_liftN s M 0 1 1 (by omega) (by omega),
      Expr.instN_liftN s z 0 1 1 (by omega) (by omega), Expr.inst_lift, Expr.inst_lift, Expr.inst_lift]
    rfl
  rw [e4] at e3
  exact IsDefEq.trans e1 (IsDefEq.trans e2 e3)

/-- `if b then t else f`, evaluated. -/
def bsel (b : Bool) (t f : Expr) : Expr :=
  match b with
  | true => t
  | false => f

theorem boolRec_lit (hR : boolRecStd env = true) (M f t : Expr) (b : Bool) :
    IsDefEq env U Γ (Expr.apps NatRef.boolRecC (.cons M (.cons f (.cons t (.cons (NatRef.boolLit b) .nil)))))
      (bsel b t f) := by
  obtain ⟨r0, r1, ci, ri, hs, h0, h1⟩ := boolRec_std hR
  obtain ⟨hc0, hnp0, hnf0, hb0⟩ := ruleIs_spec h0
  obtain ⟨hc1, hnp1, hnf1, hb1⟩ := ruleIs_spec h1
  cases b with
  | false =>
    have hk : findRule (.cons r0 (.cons r1 .nil)) WK.boolFalse = .some r0 := by
      show (if Nat.beq r0.ctor WK.boolFalse = true then Option.some r0
        else (if Nat.beq r1.ctor WK.boolFalse = true then Option.some r1 else Option.none)) = Option.some r0
      rw [hc0]
      rfl
    have e2 := iota_std (U := U) (Γ := Γ) hs hk M f t (cargs := .nil) hnp0 (by rw [hnf0]; rfl)
    have e3 := rule3 (env := env) (U := U) (Γ := Γ) hb0 M f t
    have e4 : Expr.inst (Expr.instN f 1 (Expr.instN M 2 (Expr.instL (.cons NatRef.one .nil) (.bvar 1)))) t = f :=
      Expr.inst_lift t f
    rw [e4] at e3
    exact IsDefEq.trans e2 e3
  | true =>
    have hk : findRule (.cons r0 (.cons r1 .nil)) WK.boolTrue = .some r1 := by
      show (if Nat.beq r0.ctor WK.boolTrue = true then Option.some r0
        else (if Nat.beq r1.ctor WK.boolTrue = true then Option.some r1 else Option.none)) = Option.some r1
      rw [hc0, hc1]
      rfl
    have e2 := iota_std (U := U) (Γ := Γ) hs hk M f t (cargs := .nil) hnp1 (by rw [hnf1]; rfl)
    have e3 := rule3 (env := env) (U := U) (Γ := Γ) hb1 M f t
    have e4 : Expr.inst (Expr.instN f 1 (Expr.instN M 2 (Expr.instL (.cons NatRef.one .nil) (.bvar 0)))) t = t :=
      Expr.liftN_zero t 0
    rw [e4] at e3
    exact IsDefEq.trans e2 e3

/-- `if c then a else b` with `c` a Boolean literal. -/
theorem ite_lit (hR : boolRecStd env = true) {c : Expr} {v : Bool} (hc : IsDefEq env U Γ c (NatRef.boolLit v))
    (a b : Expr) : IsDefEq env U Γ (NatRef.ite c a b) (bsel v a b) :=
  IsDefEq.trans (defeq_arg _ hc) (boolRec_lit hR _ b a v)

/-! ## Literals -/

theorem zero_lit (hN : natStd env = true) : IsDefEq env U Γ NatRef.zero (.lit 0) :=
  IsDefEq.symm (IsDefEq.litZero hN)

theorem succ_lit (hN : natStd env = true) {x : Expr} {n : Nat} (h : IsDefEq env U Γ x (.lit n)) :
    IsDefEq env U Γ (NatRef.succ x) (.lit (n + 1)) :=
  IsDefEq.trans (defeq_arg _ h) (IsDefEq.symm (IsDefEq.litSucc hN))

theorem two_lit (hN : natStd env = true) : IsDefEq env U Γ NatRef.two (.lit 2) :=
  succ_lit hN (succ_lit hN (zero_lit hN))

/-! ## Unfolding an operation -/

/-- The environment defines the operation by its reference body. -/
def Unfolds (env : Env) (op : NatOp) : Prop :=
  ∃ ci, Env.find env (NatOp.const op) = .some ci ∧ ci.value = .some (NatOp.ref op) ∧ ci.lparams = 0

theorem delta_op {op : NatOp} (h : Unfolds env op) :
    IsDefEq env U Γ (.const (NatOp.const op) .nil) (Expr.instL .nil (NatOp.ref op)) := by
  obtain ⟨ci, hf, hv, hl⟩ := h
  exact IsDefEq.delta hf hv (by rw [hl]; rfl)

/-- A binary operation applied to `x` and `y`, unfolded and beta-reduced. -/
theorem unfold2 {op : NatOp} (h : Unfolds env op) {A B b : Expr}
    (hr : Expr.instL .nil (NatOp.ref op) = .lam A (.lam B b)) (x y : Expr) :
    IsDefEq env U Γ (NatRef.bin (NatOp.const op) x y) (Expr.inst (Expr.instN x 1 b) y) := by
  have e1 := defeq_fn y (defeq_fn x (delta_op (U := U) (Γ := Γ) h))
  rw [hr] at e1
  exact IsDefEq.trans e1 (beta2 A B b x y)

/-! ## The sixteen operations

Each lemma states the operation on arguments that are definitionally
literals. The loops are proved by induction on their counter, generalizing
the other arguments of a loop that carries a function. -/

/-- `fun _ => Nat`, `fun _ => Nat → Bool`, … -/
def mNat : Expr := .lam NatRef.nat NatRef.nat
def mNB : Expr := .lam NatRef.nat NatRef.nb
def mNN : Expr := .lam NatRef.nat NatRef.nn
def mNNN : Expr := .lam NatRef.nat NatRef.nnn

def addS : Expr := .lam NatRef.nat (.lam NatRef.nat (NatRef.succ (.bvar 0)))

theorem add_loop (hN : natStd env = true) (hR : natRecStd env = true) (a : Nat) :
    (k : Nat) → IsDefEq env U Γ (recM mNat (.lit a) addS (.lit k)) (.lit (Nat.add a k)) := by
  intro k
  induction k with
  | zero => exact natRec_zero hN hR _ _ _
  | succ k ih =>
    exact IsDefEq.trans (natRec_succ hN hR _ _ _ k)
      (IsDefEq.trans (beta2 _ _ _ _ _) (succ_lit hN ih))

theorem add_sound (hN : natStd env = true) (hR : natRecStd env = true) (h : Unfolds env .add)
    {x y : Expr} {a b : Nat} (hx : IsDefEq env U Γ x (.lit a)) (hy : IsDefEq env U Γ y (.lit b)) :
    IsDefEq env U Γ (NatRef.bin WK.natAdd x y) (.lit (Nat.add a b)) :=
  IsDefEq.trans (defeq_bin _ hx hy) (IsDefEq.trans (unfold2 h rfl _ _) (add_loop hN hR a b))

theorem pred_sound (hN : natStd env = true) (hR : natRecStd env = true) (h : Unfolds env .pred)
    {x : Expr} {a : Nat} (hx : IsDefEq env U Γ x (.lit a)) :
    IsDefEq env U Γ (.app (.const WK.natPred .nil) x) (.lit (Nat.pred a)) := by
  have e1 : IsDefEq env U Γ (.app (.const WK.natPred .nil) x)
      (recM mNat NatRef.zero (.lam NatRef.nat (.lam NatRef.nat (.bvar 1))) (.lit a)) :=
    IsDefEq.trans (defeq_arg _ hx) (IsDefEq.trans (defeq_fn _ (delta_op (op := .pred) h)) IsDefEq.beta)
  cases a with
  | zero => exact IsDefEq.trans e1 (IsDefEq.trans (natRec_zero hN hR _ _ _) (zero_lit hN))
  | succ k => exact IsDefEq.trans e1 (IsDefEq.trans (natRec_succ hN hR _ _ _ k) (beta2 _ _ _ _ _))

def subS : Expr := .lam NatRef.nat (.lam NatRef.nat (.app (.const WK.natPred .nil) (.bvar 0)))

theorem sub_sound (hN : natStd env = true) (hR : natRecStd env = true) (h : Unfolds env .sub)
    (hp : Unfolds env .pred) {x y : Expr} {a b : Nat} (hx : IsDefEq env U Γ x (.lit a))
    (hy : IsDefEq env U Γ y (.lit b)) :
    IsDefEq env U Γ (NatRef.bin WK.natSub x y) (.lit (Nat.sub a b)) := by
  have loop : (k : Nat) → IsDefEq env U Γ (recM mNat (.lit a) subS (.lit k)) (.lit (Nat.sub a k)) := by
    intro k
    induction k with
    | zero => exact natRec_zero hN hR _ _ _
    | succ k ih =>
      exact IsDefEq.trans (natRec_succ hN hR _ _ _ k)
        (IsDefEq.trans (beta2 _ _ _ _ _) (pred_sound hN hR hp ih))
  exact IsDefEq.trans (defeq_bin _ hx hy) (IsDefEq.trans (unfold2 h rfl _ _) (loop b))

def mulS (a : Nat) : Expr := .lam NatRef.nat (.lam NatRef.nat (NatRef.bin WK.natAdd (.bvar 0) (.lit a)))

theorem mul_sound (hN : natStd env = true) (hR : natRecStd env = true) (h : Unfolds env .mul)
    (ha : Unfolds env .add) {x y : Expr} {a b : Nat} (hx : IsDefEq env U Γ x (.lit a))
    (hy : IsDefEq env U Γ y (.lit b)) :
    IsDefEq env U Γ (NatRef.bin WK.natMul x y) (.lit (Nat.mul a b)) := by
  have loop : (k : Nat) → IsDefEq env U Γ (recM mNat NatRef.zero (mulS a) (.lit k)) (.lit (Nat.mul a k)) := by
    intro k
    induction k with
    | zero => exact IsDefEq.trans (natRec_zero hN hR _ _ _) (zero_lit hN)
    | succ k ih =>
      exact IsDefEq.trans (natRec_succ hN hR _ _ _ k)
        (IsDefEq.trans (beta2 _ _ _ _ _) (add_sound hN hR ha ih (IsDefEq.refl _)))
  exact IsDefEq.trans (defeq_bin _ hx hy) (IsDefEq.trans (unfold2 h rfl _ _) (loop b))

def powS (a : Nat) : Expr := .lam NatRef.nat (.lam NatRef.nat (NatRef.bin WK.natMul (.bvar 0) (.lit a)))

theorem pow_sound (hN : natStd env = true) (hR : natRecStd env = true) (h : Unfolds env .pow)
    (hm : Unfolds env .mul) (ha : Unfolds env .add) {x y : Expr} {a b : Nat} (hx : IsDefEq env U Γ x (.lit a))
    (hy : IsDefEq env U Γ y (.lit b)) :
    IsDefEq env U Γ (NatRef.bin WK.natPow x y) (.lit (Nat.pow a b)) := by
  have loop : (k : Nat) → IsDefEq env U Γ (recM mNat (NatRef.succ NatRef.zero) (powS a) (.lit k))
      (.lit (Nat.pow a k)) := by
    intro k
    induction k with
    | zero => exact IsDefEq.trans (natRec_zero hN hR _ _ _) (succ_lit hN (zero_lit hN))
    | succ k ih =>
      exact IsDefEq.trans (natRec_succ hN hR _ _ _ k)
        (IsDefEq.trans (beta2 _ _ _ _ _) (mul_sound hN hR hm ha ih (IsDefEq.refl _)))
  exact IsDefEq.trans (defeq_bin _ hx hy) (IsDefEq.trans (unfold2 h rfl _ _) (loop b))


theorem beq_sound (hN : natStd env = true) (hR : natRecStd env = true) (h : Unfolds env .beq)
    {x y : Expr} {a b : Nat} (hx : IsDefEq env U Γ x (.lit a)) (hy : IsDefEq env U Γ y (.lit b)) :
    IsDefEq env U Γ (NatRef.bin WK.natBeq x y) (NatRef.boolLit (Nat.beq a b)) := by
  have loop : (k m : Nat) → IsDefEq env U Γ (.app (recM mNB NatRef.beqZ NatRef.cmpStep (.lit k)) (.lit m))
      (NatRef.boolLit (Nat.beq k m)) := by
    intro k
    induction k with
    | zero =>
      intro m
      have e1 : IsDefEq env U Γ (.app (recM mNB NatRef.beqZ NatRef.cmpStep (.lit 0)) (.lit m))
          (recM (.lam NatRef.nat NatRef.bool) NatRef.tt (.lam NatRef.nat (.lam NatRef.bool NatRef.ff)) (.lit m)) :=
        IsDefEq.trans (defeq_fn _ (natRec_zero hN hR _ _ _)) IsDefEq.beta
      cases m with
      | zero => exact IsDefEq.trans e1 (natRec_zero hN hR _ _ _)
      | succ m => exact IsDefEq.trans e1 (IsDefEq.trans (natRec_succ hN hR _ _ _ m) (beta2 _ _ _ _ _))
    | succ k ih =>
      intro m
      have e1 : IsDefEq env U Γ (.app (recM mNB NatRef.beqZ NatRef.cmpStep (.lit (k + 1))) (.lit m))
          (recM (.lam NatRef.nat NatRef.bool) NatRef.ff
            (.lam NatRef.nat (.lam NatRef.bool (.app (recM mNB NatRef.beqZ NatRef.cmpStep (.lit k)) (.bvar 1))))
            (.lit m)) :=
        IsDefEq.trans (defeq_fn _ (natRec_succ hN hR _ _ _ k)) (beta3 _ _ _ _ _ _ _)
      cases m with
      | zero => exact IsDefEq.trans e1 (natRec_zero hN hR _ _ _)
      | succ m =>
        exact IsDefEq.trans e1 (IsDefEq.trans (natRec_succ hN hR _ _ _ m) (IsDefEq.trans (beta2 _ _ _ _ _) (ih m)))
  exact IsDefEq.trans (defeq_bin _ hx hy) (IsDefEq.trans (unfold2 h rfl _ _) (loop a b))

theorem ble_sound (hN : natStd env = true) (hR : natRecStd env = true) (h : Unfolds env .ble)
    {x y : Expr} {a b : Nat} (hx : IsDefEq env U Γ x (.lit a)) (hy : IsDefEq env U Γ y (.lit b)) :
    IsDefEq env U Γ (NatRef.bin WK.natBle x y) (NatRef.boolLit (Nat.ble a b)) := by
  have loop : (k m : Nat) → IsDefEq env U Γ (.app (recM mNB NatRef.bleZ NatRef.cmpStep (.lit k)) (.lit m))
      (NatRef.boolLit (Nat.ble k m)) := by
    intro k
    induction k with
    | zero =>
      intro m
      exact IsDefEq.trans (defeq_fn _ (natRec_zero hN hR _ _ _)) IsDefEq.beta
    | succ k ih =>
      intro m
      have e1 : IsDefEq env U Γ (.app (recM mNB NatRef.bleZ NatRef.cmpStep (.lit (k + 1))) (.lit m))
          (recM (.lam NatRef.nat NatRef.bool) NatRef.ff
            (.lam NatRef.nat (.lam NatRef.bool (.app (recM mNB NatRef.bleZ NatRef.cmpStep (.lit k)) (.bvar 1))))
            (.lit m)) :=
        IsDefEq.trans (defeq_fn _ (natRec_succ hN hR _ _ _ k)) (beta3 _ _ _ _ _ _ _)
      cases m with
      | zero => exact IsDefEq.trans e1 (natRec_zero hN hR _ _ _)
      | succ m =>
        exact IsDefEq.trans e1 (IsDefEq.trans (natRec_succ hN hR _ _ _ m) (IsDefEq.trans (beta2 _ _ _ _ _) (ih m)))
  exact IsDefEq.trans (defeq_bin _ hx hy) (IsDefEq.trans (unfold2 h rfl _ _) (loop a b))

def modS (b : Nat) : Expr :=
  .lam NatRef.nat (.lam NatRef.nat
    (NatRef.ite (NatRef.bin WK.natBle (.lit b) (.bvar 0)) (NatRef.bin WK.natSub (.bvar 0) (.lit b)) (.bvar 0)))

/-- The loop of `Nat.mod a b` after `k` steps (the Prelude's definition). -/
def modLoop (a b k : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) a
    (fun (_ : Nat) (r : Nat) => Bool.rec (motive := fun _ => Nat) r (Nat.sub r b) (Nat.ble b r)) k

theorem mod_sound (hN : natStd env = true) (hR : natRecStd env = true) (hB : boolRecStd env = true)
    (h : Unfolds env .mod) (hl : Unfolds env .ble) (hs : Unfolds env .sub) (hp : Unfolds env .pred)
    {x y : Expr} {a b : Nat} (hx : IsDefEq env U Γ x (.lit a)) (hy : IsDefEq env U Γ y (.lit b)) :
    IsDefEq env U Γ (NatRef.bin WK.natMod x y) (.lit (Nat.mod a b)) := by
  have loop : (k : Nat) → IsDefEq env U Γ (recM mNat (.lit a) (modS b) (.lit k)) (.lit (modLoop a b k)) := by
    intro k
    induction k with
    | zero => exact natRec_zero hN hR _ _ _
    | succ k ih =>
      have e1 : IsDefEq env U Γ (recM mNat (.lit a) (modS b) (.lit (k + 1)))
          (NatRef.ite (NatRef.bin WK.natBle (.lit b) (recM mNat (.lit a) (modS b) (.lit k)))
            (NatRef.bin WK.natSub (recM mNat (.lit a) (modS b) (.lit k)) (.lit b))
            (recM mNat (.lit a) (modS b) (.lit k))) :=
        IsDefEq.trans (natRec_succ hN hR _ _ _ k) (beta2 _ _ _ _ _)
      have hc := ble_sound (U := U) (Γ := Γ) hN hR hl (IsDefEq.refl (.lit b)) ih
      show IsDefEq env U Γ (recM mNat (.lit a) (modS b) (.lit (k + 1)))
        (.lit (Bool.rec (motive := fun _ => Nat) (modLoop a b k) (Nat.sub (modLoop a b k) b)
          (Nat.ble b (modLoop a b k))))
      cases hv : Nat.ble b (modLoop a b k) with
      | true =>
        rw [hv] at hc
        exact IsDefEq.trans e1 (IsDefEq.trans (ite_lit hB hc _ _) (sub_sound hN hR hs hp ih (IsDefEq.refl _)))
      | false =>
        rw [hv] at hc
        exact IsDefEq.trans e1 (IsDefEq.trans (ite_lit hB hc _ _) ih)
  exact IsDefEq.trans (defeq_bin _ hx hy) (IsDefEq.trans (unfold2 h rfl _ _) (loop a))

def divS (a b : Nat) : Expr :=
  .lam NatRef.nat (.lam NatRef.nat
    (NatRef.ite (NatRef.bin WK.natBle (NatRef.bin WK.natMul (NatRef.succ (.bvar 0)) (.lit b)) (.lit a))
      (NatRef.succ (.bvar 0)) (.bvar 0)))

/-- The loop of `Nat.div a b` after `k` steps (the Prelude's definition). -/
def divLoop (a b k : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) Nat.zero
    (fun (_ : Nat) (q : Nat) =>
      Bool.rec (motive := fun _ => Nat) q (Nat.succ q) (Nat.ble (Nat.mul (Nat.succ q) b) a)) k

theorem div_sound (hN : natStd env = true) (hR : natRecStd env = true) (hB : boolRecStd env = true)
    (h : Unfolds env .div) (hbe : Unfolds env .beq) (hl : Unfolds env .ble) (hm : Unfolds env .mul)
    (ha : Unfolds env .add)
    {x y : Expr} {a b : Nat} (hx : IsDefEq env U Γ x (.lit a)) (hy : IsDefEq env U Γ y (.lit b)) :
    IsDefEq env U Γ (NatRef.bin WK.natDiv x y) (.lit (Nat.div a b)) := by
  have loop : (k : Nat) → IsDefEq env U Γ (recM mNat NatRef.zero (divS a b) (.lit k)) (.lit (divLoop a b k)) := by
    intro k
    induction k with
    | zero => exact IsDefEq.trans (natRec_zero hN hR _ _ _) (zero_lit hN)
    | succ k ih =>
      have e1 : IsDefEq env U Γ (recM mNat NatRef.zero (divS a b) (.lit (k + 1)))
          (NatRef.ite
            (NatRef.bin WK.natBle
              (NatRef.bin WK.natMul (NatRef.succ (recM mNat NatRef.zero (divS a b) (.lit k))) (.lit b)) (.lit a))
            (NatRef.succ (recM mNat NatRef.zero (divS a b) (.lit k)))
            (recM mNat NatRef.zero (divS a b) (.lit k))) :=
        IsDefEq.trans (natRec_succ hN hR _ _ _ k) (beta2 _ _ _ _ _)
      have hsq : IsDefEq env U Γ (NatRef.succ (recM mNat NatRef.zero (divS a b) (.lit k)))
          (.lit (Nat.succ (divLoop a b k))) := succ_lit hN ih
      have hc : IsDefEq env U Γ
          (NatRef.bin WK.natBle
            (NatRef.bin WK.natMul (NatRef.succ (recM mNat NatRef.zero (divS a b) (.lit k))) (.lit b)) (.lit a))
          (NatRef.boolLit (Nat.ble (Nat.mul (Nat.succ (divLoop a b k)) b) a)) :=
        ble_sound hN hR hl (mul_sound hN hR hm ha hsq (IsDefEq.refl _)) (IsDefEq.refl _)
      show IsDefEq env U Γ (recM mNat NatRef.zero (divS a b) (.lit (k + 1)))
        (.lit (Bool.rec (motive := fun _ => Nat) (divLoop a b k) (Nat.succ (divLoop a b k))
          (Nat.ble (Nat.mul (Nat.succ (divLoop a b k)) b) a)))
      cases hv : Nat.ble (Nat.mul (Nat.succ (divLoop a b k)) b) a with
      | true =>
        rw [hv] at hc
        exact IsDefEq.trans e1 (IsDefEq.trans (ite_lit hB hc _ _) hsq)
      | false =>
        rw [hv] at hc
        exact IsDefEq.trans e1 (IsDefEq.trans (ite_lit hB hc _ _) ih)
  have e1 : IsDefEq env U Γ (NatRef.bin WK.natDiv x y)
      (NatRef.ite (NatRef.bin WK.natBeq (.lit b) NatRef.zero) NatRef.zero
        (recM mNat NatRef.zero (divS a b) (.lit a))) :=
    IsDefEq.trans (defeq_bin _ hx hy) (unfold2 h rfl _ _)
  have hc : IsDefEq env U Γ (NatRef.bin WK.natBeq (.lit b) NatRef.zero) (NatRef.boolLit (Nat.beq b Nat.zero)) :=
    beq_sound hN hR hbe (IsDefEq.refl _) (zero_lit hN)
  show IsDefEq env U Γ (NatRef.bin WK.natDiv x y)
    (.lit (Bool.rec (motive := fun _ => Nat) (divLoop a b a) Nat.zero (Nat.beq b Nat.zero)))
  cases hv : Nat.beq b Nat.zero with
  | true =>
    rw [hv] at hc
    exact IsDefEq.trans e1 (IsDefEq.trans (ite_lit hB hc _ _) (zero_lit hN))
  | false =>
    rw [hv] at hc
    exact IsDefEq.trans e1 (IsDefEq.trans (ite_lit hB hc _ _) (loop a))


/-- Every operation `div` uses. -/
structure DivDeps (env : Env) : Prop where
  nat : natStd env = true
  nrec : natRecStd env = true
  brec : boolRecStd env = true
  div : Unfolds env .div
  beq : Unfolds env .beq
  ble : Unfolds env .ble
  mul : Unfolds env .mul
  add : Unfolds env .add

/-- Every operation `mod` uses. -/
structure ModDeps (env : Env) : Prop where
  nat : natStd env = true
  nrec : natRecStd env = true
  brec : boolRecStd env = true
  mod : Unfolds env .mod
  ble : Unfolds env .ble
  sub : Unfolds env .sub
  pred : Unfolds env .pred

theorem div_sound' (d : DivDeps env) {x y : Expr} {a b : Nat} (hx : IsDefEq env U Γ x (.lit a))
    (hy : IsDefEq env U Γ y (.lit b)) : IsDefEq env U Γ (NatRef.bin WK.natDiv x y) (.lit (Nat.div a b)) :=
  div_sound d.nat d.nrec d.brec d.div d.beq d.ble d.mul d.add hx hy

theorem mod_sound' (d : ModDeps env) {x y : Expr} {a b : Nat} (hx : IsDefEq env U Γ x (.lit a))
    (hy : IsDefEq env U Γ y (.lit b)) : IsDefEq env U Γ (NatRef.bin WK.natMod x y) (.lit (Nat.mod a b)) :=
  mod_sound d.nat d.nrec d.brec d.mod d.ble d.sub d.pred hx hy

/-- The loop of `Nat.gcd` after `k` steps (the Prelude's definition). -/
def gcdLoop (k : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun (_ : Nat) (y : Nat) => y)
    (fun (_ : Nat) (g : Nat → Nat → Nat) (x : Nat) (y : Nat) =>
      Bool.rec (motive := fun _ => Nat) (g (Nat.mod y x) x) y (Nat.beq x Nat.zero)) k

theorem gcd_sound (dm : ModDeps env) (h : Unfolds env .gcd) (hbe : Unfolds env .beq)
    {x y : Expr} {a b : Nat} (hx : IsDefEq env U Γ x (.lit a)) (hy : IsDefEq env U Γ y (.lit b)) :
    IsDefEq env U Γ (NatRef.bin WK.natGcd x y) (.lit (Nat.gcd a b)) := by
  have hN := dm.nat
  have hR := dm.nrec
  have loop : (k x y : Nat) → IsDefEq env U Γ
      (Expr.apps (recM mNNN NatRef.gcdZ NatRef.gcdStep (.lit k)) (.cons (.lit x) (.cons (.lit y) .nil)))
      (.lit (gcdLoop k x y)) := by
    intro k
    induction k with
    | zero =>
      intro x y
      exact IsDefEq.trans (defeq_apps_fn _ (natRec_zero hN hR _ _ _)) (beta2 _ _ _ _ _)
    | succ k ih =>
      intro x y
      have e1 : IsDefEq env U Γ
          (Expr.apps (recM mNNN NatRef.gcdZ NatRef.gcdStep (.lit (k + 1))) (.cons (.lit x) (.cons (.lit y) .nil)))
          (NatRef.ite (NatRef.bin WK.natBeq (.lit x) NatRef.zero) (.lit y)
            (Expr.apps (recM mNNN NatRef.gcdZ NatRef.gcdStep (.lit k))
              (.cons (NatRef.bin WK.natMod (.lit y) (.lit x)) (.cons (.lit x) .nil)))) :=
        IsDefEq.trans (defeq_apps_fn _ (natRec_succ hN hR _ _ _ k)) (beta4 _ _ _ _ _ _ _ _ _)
      have hc : IsDefEq env U Γ (NatRef.bin WK.natBeq (.lit x) NatRef.zero) (NatRef.boolLit (Nat.beq x Nat.zero)) :=
        beq_sound hN hR hbe (IsDefEq.refl _) (zero_lit hN)
      show IsDefEq env U Γ
        (Expr.apps (recM mNNN NatRef.gcdZ NatRef.gcdStep (.lit (k + 1))) (.cons (.lit x) (.cons (.lit y) .nil)))
        (.lit (Bool.rec (motive := fun _ => Nat) (gcdLoop k (Nat.mod y x) x) y (Nat.beq x Nat.zero)))
      cases hv : Nat.beq x Nat.zero with
      | true =>
        rw [hv] at hc
        exact IsDefEq.trans e1 (ite_lit dm.brec hc _ _)
      | false =>
        rw [hv] at hc
        have e2 : IsDefEq env U Γ
            (Expr.apps (recM mNNN NatRef.gcdZ NatRef.gcdStep (.lit k))
              (.cons (NatRef.bin WK.natMod (.lit y) (.lit x)) (.cons (.lit x) .nil)))
            (.lit (gcdLoop k (Nat.mod y x) x)) :=
          IsDefEq.trans (defeq_fn _ (defeq_arg _ (mod_sound' dm (IsDefEq.refl _) (IsDefEq.refl _)))) (ih _ _)
        exact IsDefEq.trans e1 (IsDefEq.trans (ite_lit dm.brec hc _ _) e2)
  exact IsDefEq.trans (defeq_bin _ hx hy) (IsDefEq.trans (unfold2 h rfl _ _) (loop a a b))

/-- The loop of `Nat.log2` after `k` steps (the Prelude's definition). -/
def log2Loop (k : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun (_ : Nat) => Nat.zero)
    (fun (_ : Nat) (l : Nat → Nat) (x : Nat) =>
      Bool.rec (motive := fun _ => Nat) Nat.zero (Nat.succ (l (Nat.div x (Nat.succ (Nat.succ Nat.zero)))))
        (Nat.ble (Nat.succ (Nat.succ Nat.zero)) x)) k

theorem log2_sound (dd : DivDeps env) (h : Unfolds env .log2)
    {x : Expr} {a : Nat} (hx : IsDefEq env U Γ x (.lit a)) :
    IsDefEq env U Γ (.app (.const WK.natLog2 .nil) x) (.lit (Nat.log2 a)) := by
  have hN := dd.nat
  have hR := dd.nrec
  have loop : (k x : Nat) → IsDefEq env U Γ (.app (recM mNN NatRef.log2Z NatRef.log2Step (.lit k)) (.lit x))
      (.lit (log2Loop k x)) := by
    intro k
    induction k with
    | zero =>
      intro x
      exact IsDefEq.trans (defeq_fn _ (natRec_zero hN hR _ _ _)) (IsDefEq.trans IsDefEq.beta (zero_lit hN))
    | succ k ih =>
      intro x
      have e1 : IsDefEq env U Γ (.app (recM mNN NatRef.log2Z NatRef.log2Step (.lit (k + 1))) (.lit x))
          (NatRef.ite (NatRef.bin WK.natBle NatRef.two (.lit x))
            (NatRef.succ (.app (recM mNN NatRef.log2Z NatRef.log2Step (.lit k))
              (NatRef.bin WK.natDiv (.lit x) NatRef.two)))
            NatRef.zero) :=
        IsDefEq.trans (defeq_fn _ (natRec_succ hN hR _ _ _ k)) (beta3 _ _ _ _ _ _ _)
      have hc : IsDefEq env U Γ (NatRef.bin WK.natBle NatRef.two (.lit x))
          (NatRef.boolLit (Nat.ble (Nat.succ (Nat.succ Nat.zero)) x)) :=
        ble_sound hN hR dd.ble (two_lit hN) (IsDefEq.refl _)
      show IsDefEq env U Γ (.app (recM mNN NatRef.log2Z NatRef.log2Step (.lit (k + 1))) (.lit x))
        (.lit (Bool.rec (motive := fun _ => Nat) Nat.zero
          (Nat.succ (log2Loop k (Nat.div x (Nat.succ (Nat.succ Nat.zero)))))
          (Nat.ble (Nat.succ (Nat.succ Nat.zero)) x)))
      cases hv : Nat.ble (Nat.succ (Nat.succ Nat.zero)) x with
      | true =>
        rw [hv] at hc
        have e2 : IsDefEq env U Γ
            (NatRef.succ (.app (recM mNN NatRef.log2Z NatRef.log2Step (.lit k))
              (NatRef.bin WK.natDiv (.lit x) NatRef.two)))
            (.lit (Nat.succ (log2Loop k (Nat.div x (Nat.succ (Nat.succ Nat.zero)))))) :=
          succ_lit hN (IsDefEq.trans (defeq_arg _ (div_sound' dd (IsDefEq.refl _) (two_lit hN))) (ih _))
        exact IsDefEq.trans e1 (IsDefEq.trans (ite_lit dd.brec hc _ _) e2)
      | false =>
        rw [hv] at hc
        exact IsDefEq.trans e1 (IsDefEq.trans (ite_lit dd.brec hc _ _) (zero_lit hN))
  exact IsDefEq.trans (defeq_arg _ hx)
    (IsDefEq.trans (defeq_fn _ (delta_op (op := .log2) h)) (IsDefEq.trans IsDefEq.beta (loop a a)))

/-- Every operation the bitwise operations use. -/
structure BitDeps (env : Env) : Prop where
  div : DivDeps env
  mod : ModDeps env

/-- The loop of `Nat.land` after `k` steps (the Prelude's definition). -/
def landLoop (k : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun (_ : Nat) (_ : Nat) => Nat.zero)
    (fun (_ : Nat) (r : Nat → Nat → Nat) (x : Nat) (y : Nat) =>
      Nat.add (Nat.mul (Nat.succ (Nat.succ Nat.zero))
          (r (Nat.div x (Nat.succ (Nat.succ Nat.zero))) (Nat.div y (Nat.succ (Nat.succ Nat.zero)))))
        (Nat.mul (Nat.mod x (Nat.succ (Nat.succ Nat.zero))) (Nat.mod y (Nat.succ (Nat.succ Nat.zero))))) k

theorem land_sound (bd : BitDeps env) (h : Unfolds env .land)
    {x y : Expr} {a b : Nat} (hx : IsDefEq env U Γ x (.lit a)) (hy : IsDefEq env U Γ y (.lit b)) :
    IsDefEq env U Γ (NatRef.bin WK.natLand x y) (.lit (Nat.land a b)) := by
  have dd := bd.div
  have dm := bd.mod
  have hN := dd.nat
  have hR := dd.nrec
  have loop : (k x y : Nat) → IsDefEq env U Γ
      (Expr.apps (recM mNNN NatRef.bitZ (NatRef.bitStep NatRef.landBit) (.lit k)) (.cons (.lit x) (.cons (.lit y) .nil)))
      (.lit (landLoop k x y)) := by
    intro k
    induction k with
    | zero =>
      intro x y
      exact IsDefEq.trans (defeq_apps_fn _ (natRec_zero hN hR _ _ _)) (IsDefEq.trans (beta2 _ _ _ _ _) (zero_lit hN))
    | succ k ih =>
      intro x y
      have e1 : IsDefEq env U Γ
          (Expr.apps (recM mNNN NatRef.bitZ (NatRef.bitStep NatRef.landBit) (.lit (k + 1))) (.cons (.lit x) (.cons (.lit y) .nil)))
          (NatRef.bin WK.natAdd
            (NatRef.bin WK.natMul NatRef.two
              (Expr.apps (recM mNNN NatRef.bitZ (NatRef.bitStep NatRef.landBit) (.lit k))
                (.cons (NatRef.bin WK.natDiv (.lit x) NatRef.two) (.cons (NatRef.bin WK.natDiv (.lit y) NatRef.two) .nil))))
            (NatRef.bin WK.natMul (NatRef.bin WK.natMod (.lit x) NatRef.two) (NatRef.bin WK.natMod (.lit y) NatRef.two))) :=
        IsDefEq.trans (defeq_apps_fn _ (natRec_succ hN hR _ _ _ k)) (beta4 _ _ _ _ _ _ _ _ _)
      have hmx : IsDefEq env U Γ (NatRef.bin WK.natMod (.lit x) NatRef.two)
          (.lit (Nat.mod x (Nat.succ (Nat.succ Nat.zero)))) := mod_sound' dm (IsDefEq.refl _) (two_lit hN)
      have hmy : IsDefEq env U Γ (NatRef.bin WK.natMod (.lit y) NatRef.two)
          (.lit (Nat.mod y (Nat.succ (Nat.succ Nat.zero)))) := mod_sound' dm (IsDefEq.refl _) (two_lit hN)
      have hr : IsDefEq env U Γ
          (Expr.apps (recM mNNN NatRef.bitZ (NatRef.bitStep NatRef.landBit) (.lit k))
            (.cons (NatRef.bin WK.natDiv (.lit x) NatRef.two) (.cons (NatRef.bin WK.natDiv (.lit y) NatRef.two) .nil)))
          (.lit (landLoop k (Nat.div x (Nat.succ (Nat.succ Nat.zero))) (Nat.div y (Nat.succ (Nat.succ Nat.zero))))) :=
        IsDefEq.trans
          (IsDefEq.app (defeq_arg _ (div_sound' dd (IsDefEq.refl _) (two_lit hN))) (div_sound' dd (IsDefEq.refl _) (two_lit hN)))
          (ih _ _)
      exact IsDefEq.trans e1 (add_sound hN hR dd.add (mul_sound hN hR dd.mul dd.add (two_lit hN) hr) (mul_sound hN hR dd.mul dd.add hmx hmy))
  have e1 : IsDefEq env U Γ (NatRef.bin WK.natLand x y)
      (Expr.apps (recM mNNN NatRef.bitZ (NatRef.bitStep NatRef.landBit) (NatRef.bin WK.natAdd (.lit a) (.lit b)))
        (.cons (.lit a) (.cons (.lit b) .nil))) :=
    IsDefEq.trans (defeq_bin _ hx hy) (unfold2 h rfl _ _)
  exact IsDefEq.trans e1 (IsDefEq.trans
    (defeq_apps_fn _ (defeq_arg _ (add_sound hN hR dd.add (IsDefEq.refl _) (IsDefEq.refl _)))) (loop _ a b))

/-- The loop of `Nat.lor` after `k` steps (the Prelude's definition). -/
def lorLoop (k : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun (_ : Nat) (_ : Nat) => Nat.zero)
    (fun (_ : Nat) (r : Nat → Nat → Nat) (x : Nat) (y : Nat) =>
      Nat.add (Nat.mul (Nat.succ (Nat.succ Nat.zero))
          (r (Nat.div x (Nat.succ (Nat.succ Nat.zero))) (Nat.div y (Nat.succ (Nat.succ Nat.zero)))))
        (Nat.sub (Nat.add (Nat.mod x (Nat.succ (Nat.succ Nat.zero))) (Nat.mod y (Nat.succ (Nat.succ Nat.zero))))
          (Nat.mul (Nat.mod x (Nat.succ (Nat.succ Nat.zero))) (Nat.mod y (Nat.succ (Nat.succ Nat.zero)))))) k

theorem lor_sound (bd : BitDeps env) (h : Unfolds env .lor)
    {x y : Expr} {a b : Nat} (hx : IsDefEq env U Γ x (.lit a)) (hy : IsDefEq env U Γ y (.lit b)) :
    IsDefEq env U Γ (NatRef.bin WK.natLor x y) (.lit (Nat.lor a b)) := by
  have dd := bd.div
  have dm := bd.mod
  have hN := dd.nat
  have hR := dd.nrec
  have loop : (k x y : Nat) → IsDefEq env U Γ
      (Expr.apps (recM mNNN NatRef.bitZ (NatRef.bitStep NatRef.lorBit) (.lit k)) (.cons (.lit x) (.cons (.lit y) .nil)))
      (.lit (lorLoop k x y)) := by
    intro k
    induction k with
    | zero =>
      intro x y
      exact IsDefEq.trans (defeq_apps_fn _ (natRec_zero hN hR _ _ _)) (IsDefEq.trans (beta2 _ _ _ _ _) (zero_lit hN))
    | succ k ih =>
      intro x y
      have e1 : IsDefEq env U Γ
          (Expr.apps (recM mNNN NatRef.bitZ (NatRef.bitStep NatRef.lorBit) (.lit (k + 1))) (.cons (.lit x) (.cons (.lit y) .nil)))
          (NatRef.bin WK.natAdd
            (NatRef.bin WK.natMul NatRef.two
              (Expr.apps (recM mNNN NatRef.bitZ (NatRef.bitStep NatRef.lorBit) (.lit k))
                (.cons (NatRef.bin WK.natDiv (.lit x) NatRef.two) (.cons (NatRef.bin WK.natDiv (.lit y) NatRef.two) .nil))))
            (NatRef.bin WK.natSub (NatRef.bin WK.natAdd (NatRef.bin WK.natMod (.lit x) NatRef.two) (NatRef.bin WK.natMod (.lit y) NatRef.two))
              (NatRef.bin WK.natMul (NatRef.bin WK.natMod (.lit x) NatRef.two) (NatRef.bin WK.natMod (.lit y) NatRef.two)))) :=
        IsDefEq.trans (defeq_apps_fn _ (natRec_succ hN hR _ _ _ k)) (beta4 _ _ _ _ _ _ _ _ _)
      have hmx : IsDefEq env U Γ (NatRef.bin WK.natMod (.lit x) NatRef.two)
          (.lit (Nat.mod x (Nat.succ (Nat.succ Nat.zero)))) := mod_sound' dm (IsDefEq.refl _) (two_lit hN)
      have hmy : IsDefEq env U Γ (NatRef.bin WK.natMod (.lit y) NatRef.two)
          (.lit (Nat.mod y (Nat.succ (Nat.succ Nat.zero)))) := mod_sound' dm (IsDefEq.refl _) (two_lit hN)
      have hr : IsDefEq env U Γ
          (Expr.apps (recM mNNN NatRef.bitZ (NatRef.bitStep NatRef.lorBit) (.lit k))
            (.cons (NatRef.bin WK.natDiv (.lit x) NatRef.two) (.cons (NatRef.bin WK.natDiv (.lit y) NatRef.two) .nil)))
          (.lit (lorLoop k (Nat.div x (Nat.succ (Nat.succ Nat.zero))) (Nat.div y (Nat.succ (Nat.succ Nat.zero))))) :=
        IsDefEq.trans
          (IsDefEq.app (defeq_arg _ (div_sound' dd (IsDefEq.refl _) (two_lit hN))) (div_sound' dd (IsDefEq.refl _) (two_lit hN)))
          (ih _ _)
      exact IsDefEq.trans e1 (add_sound hN hR dd.add (mul_sound hN hR dd.mul dd.add (two_lit hN) hr) (sub_sound hN hR dm.sub dm.pred (add_sound hN hR dd.add hmx hmy) (mul_sound hN hR dd.mul dd.add hmx hmy)))
  have e1 : IsDefEq env U Γ (NatRef.bin WK.natLor x y)
      (Expr.apps (recM mNNN NatRef.bitZ (NatRef.bitStep NatRef.lorBit) (NatRef.bin WK.natAdd (.lit a) (.lit b)))
        (.cons (.lit a) (.cons (.lit b) .nil))) :=
    IsDefEq.trans (defeq_bin _ hx hy) (unfold2 h rfl _ _)
  exact IsDefEq.trans e1 (IsDefEq.trans
    (defeq_apps_fn _ (defeq_arg _ (add_sound hN hR dd.add (IsDefEq.refl _) (IsDefEq.refl _)))) (loop _ a b))

/-- The loop of `Nat.xor` after `k` steps (the Prelude's definition). -/
def xorLoop (k : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun (_ : Nat) (_ : Nat) => Nat.zero)
    (fun (_ : Nat) (r : Nat → Nat → Nat) (x : Nat) (y : Nat) =>
      Nat.add (Nat.mul (Nat.succ (Nat.succ Nat.zero))
          (r (Nat.div x (Nat.succ (Nat.succ Nat.zero))) (Nat.div y (Nat.succ (Nat.succ Nat.zero)))))
        (Nat.mod (Nat.add (Nat.mod x (Nat.succ (Nat.succ Nat.zero))) (Nat.mod y (Nat.succ (Nat.succ Nat.zero))))
          (Nat.succ (Nat.succ Nat.zero)))) k

theorem xor_sound (bd : BitDeps env) (h : Unfolds env .xor)
    {x y : Expr} {a b : Nat} (hx : IsDefEq env U Γ x (.lit a)) (hy : IsDefEq env U Γ y (.lit b)) :
    IsDefEq env U Γ (NatRef.bin WK.natXor x y) (.lit (Nat.xor a b)) := by
  have dd := bd.div
  have dm := bd.mod
  have hN := dd.nat
  have hR := dd.nrec
  have loop : (k x y : Nat) → IsDefEq env U Γ
      (Expr.apps (recM mNNN NatRef.bitZ (NatRef.bitStep NatRef.xorBit) (.lit k)) (.cons (.lit x) (.cons (.lit y) .nil)))
      (.lit (xorLoop k x y)) := by
    intro k
    induction k with
    | zero =>
      intro x y
      exact IsDefEq.trans (defeq_apps_fn _ (natRec_zero hN hR _ _ _)) (IsDefEq.trans (beta2 _ _ _ _ _) (zero_lit hN))
    | succ k ih =>
      intro x y
      have e1 : IsDefEq env U Γ
          (Expr.apps (recM mNNN NatRef.bitZ (NatRef.bitStep NatRef.xorBit) (.lit (k + 1))) (.cons (.lit x) (.cons (.lit y) .nil)))
          (NatRef.bin WK.natAdd
            (NatRef.bin WK.natMul NatRef.two
              (Expr.apps (recM mNNN NatRef.bitZ (NatRef.bitStep NatRef.xorBit) (.lit k))
                (.cons (NatRef.bin WK.natDiv (.lit x) NatRef.two) (.cons (NatRef.bin WK.natDiv (.lit y) NatRef.two) .nil))))
            (NatRef.bin WK.natMod (NatRef.bin WK.natAdd (NatRef.bin WK.natMod (.lit x) NatRef.two) (NatRef.bin WK.natMod (.lit y) NatRef.two))
              NatRef.two)) :=
        IsDefEq.trans (defeq_apps_fn _ (natRec_succ hN hR _ _ _ k)) (beta4 _ _ _ _ _ _ _ _ _)
      have hmx : IsDefEq env U Γ (NatRef.bin WK.natMod (.lit x) NatRef.two)
          (.lit (Nat.mod x (Nat.succ (Nat.succ Nat.zero)))) := mod_sound' dm (IsDefEq.refl _) (two_lit hN)
      have hmy : IsDefEq env U Γ (NatRef.bin WK.natMod (.lit y) NatRef.two)
          (.lit (Nat.mod y (Nat.succ (Nat.succ Nat.zero)))) := mod_sound' dm (IsDefEq.refl _) (two_lit hN)
      have hr : IsDefEq env U Γ
          (Expr.apps (recM mNNN NatRef.bitZ (NatRef.bitStep NatRef.xorBit) (.lit k))
            (.cons (NatRef.bin WK.natDiv (.lit x) NatRef.two) (.cons (NatRef.bin WK.natDiv (.lit y) NatRef.two) .nil)))
          (.lit (xorLoop k (Nat.div x (Nat.succ (Nat.succ Nat.zero))) (Nat.div y (Nat.succ (Nat.succ Nat.zero))))) :=
        IsDefEq.trans
          (IsDefEq.app (defeq_arg _ (div_sound' dd (IsDefEq.refl _) (two_lit hN))) (div_sound' dd (IsDefEq.refl _) (two_lit hN)))
          (ih _ _)
      exact IsDefEq.trans e1 (add_sound hN hR dd.add (mul_sound hN hR dd.mul dd.add (two_lit hN) hr) (mod_sound' dm (add_sound hN hR dd.add hmx hmy) (two_lit hN)))
  have e1 : IsDefEq env U Γ (NatRef.bin WK.natXor x y)
      (Expr.apps (recM mNNN NatRef.bitZ (NatRef.bitStep NatRef.xorBit) (NatRef.bin WK.natAdd (.lit a) (.lit b)))
        (.cons (.lit a) (.cons (.lit b) .nil))) :=
    IsDefEq.trans (defeq_bin _ hx hy) (unfold2 h rfl _ _)
  exact IsDefEq.trans e1 (IsDefEq.trans
    (defeq_apps_fn _ (defeq_arg _ (add_sound hN hR dd.add (IsDefEq.refl _) (IsDefEq.refl _)))) (loop _ a b))

theorem shiftLeft_sound (hN : natStd env = true) (hR : natRecStd env = true) (h : Unfolds env .shiftLeft)
    (hp : Unfolds env .pow) (hm : Unfolds env .mul) (ha : Unfolds env .add)
    {x y : Expr} {a b : Nat} (hx : IsDefEq env U Γ x (.lit a)) (hy : IsDefEq env U Γ y (.lit b)) :
    IsDefEq env U Γ (NatRef.bin WK.natShiftLeft x y) (.lit (Nat.shiftLeft a b)) :=
  IsDefEq.trans (defeq_bin _ hx hy) (IsDefEq.trans (unfold2 h rfl _ _)
    (mul_sound hN hR hm ha (IsDefEq.refl _) (pow_sound hN hR hp hm ha (two_lit hN) (IsDefEq.refl _))))

theorem shiftRight_sound (dd : DivDeps env) (h : Unfolds env .shiftRight) (hp : Unfolds env .pow)
    {x y : Expr} {a b : Nat} (hx : IsDefEq env U Γ x (.lit a)) (hy : IsDefEq env U Γ y (.lit b)) :
    IsDefEq env U Γ (NatRef.bin WK.natShiftRight x y) (.lit (Nat.shiftRight a b)) :=
  IsDefEq.trans (defeq_bin _ hx hy) (IsDefEq.trans (unfold2 h rfl _ _)
    (div_sound' dd (IsDefEq.refl _) (pow_sound dd.nat dd.nrec hp dd.mul dd.add (two_lit dd.nat) (IsDefEq.refl _))))


/-! ## The gate gives the derivations -/

theorem refOK_spec {op : NatOp} (h : refOK env op = true) :
    natStd env = true ∧ natRecStd env = true ∧ (NatOp.usesBool op = true → boolRecStd env = true) ∧
      Unfolds env op := by
  unfold refOK at h
  obtain ⟨h123, h4⟩ := band_true h
  obtain ⟨h12, h3⟩ := band_true h123
  obtain ⟨h1, h2⟩ := band_true h12
  refine ⟨h1, h2, ?_, ?_⟩
  · intro hu
    cases bor_true h3 with
    | inl hn => rw [bnot_true hn] at hu; cases hu
    | inr hb => exact (band_true hb).2
  · cases hf : Env.find env (NatOp.const op) with
    | none => rw [hf] at h4; cases h4
    | some ci =>
      rw [hf] at h4
      try dsimp only at h4
      obtain ⟨h45, h6⟩ := band_true h4
      obtain ⟨h4', _⟩ := band_true h45
      cases hv : ci.value with
      | none => rw [hv] at h6; cases h6
      | some v =>
        rw [hv] at h6
        try dsimp only at h6
        exact ⟨ci, hf, by rw [hv, Expr.beq_eq v _ h6], Nat.eq_of_beq_eq_true _ _ h4'⟩

theorem accel_ref {op : NatOp} (h : accelOn env op = true) (k : Nat) {d : NatOp}
    (hk : List.get? (NatOp.closure op) k = .some d) : refOK env d = true :=
  lall_nth (NatOp.closure op) h k d hk

theorem ref_unfolds {d : NatOp} (h : refOK env d = true) : Unfolds env d := (refOK_spec h).2.2.2

theorem divDeps (h0 : refOK env .div = true) (h1 : refOK env .beq = true) (h2 : refOK env .ble = true)
    (h3 : refOK env .mul = true) (h4 : refOK env .add = true) : DivDeps env :=
  DivDeps.mk (refOK_spec h0).1 (refOK_spec h0).2.1 ((refOK_spec h0).2.2.1 rfl) (ref_unfolds h0) (ref_unfolds h1)
    (ref_unfolds h2) (ref_unfolds h3) (ref_unfolds h4)

theorem modDeps (h0 : refOK env .mod = true) (h1 : refOK env .ble = true) (h2 : refOK env .sub = true)
    (h3 : refOK env .pred = true) : ModDeps env :=
  ModDeps.mk (refOK_spec h0).1 (refOK_spec h0).2.1 ((refOK_spec h0).2.2.1 rfl) (ref_unfolds h0) (ref_unfolds h1)
    (ref_unfolds h2) (ref_unfolds h3)

/-- **Nat acceleration is derivable** (DESIGN.md §9a): when the gate holds,
the value the reference checker computes for an operation on literals is
definitionally equal to the operation applied to them. -/
theorem NatOp.eval_sound {op : NatOp} (h : accelOn env op = true) {ns : List Nat} {v : Expr}
    (he : NatOp.eval op ns = .some v) :
    IsDefEq env U Γ (Expr.apps (.const (NatOp.const op) .nil) (List.map Expr.lit ns)) v := by
  have r0 := accel_ref h 0 (d := op) (by cases op <;> rfl)
  obtain ⟨hN, hR, _, u0⟩ := refOK_spec r0
  cases ns with
  | nil => cases op <;> cases he
  | cons a ns =>
    cases ns with
    | nil =>
      cases op with
      | pred => cases he; exact pred_sound hN hR u0 (IsDefEq.refl _)
      | log2 =>
        cases he
        exact log2_sound (divDeps (accel_ref h 2 rfl) (accel_ref h 3 rfl) (accel_ref h 1 rfl) (accel_ref h 4 rfl)
          (accel_ref h 5 rfl)) u0 (IsDefEq.refl _)
      | _ => cases he
    | cons b ns =>
      cases ns with
      | cons _ _ => cases op <;> cases he
      | nil =>
        have rf : IsDefEq env U Γ (.lit a) (.lit a) := IsDefEq.refl _
        have rg : IsDefEq env U Γ (.lit b) (.lit b) := IsDefEq.refl _
        cases op with
        | pred => cases he
        | log2 => cases he
        | add => cases he; exact add_sound hN hR u0 rf rg
        | sub => cases he; exact sub_sound hN hR u0 (ref_unfolds (accel_ref h 1 rfl)) rf rg
        | mul => cases he; exact mul_sound hN hR u0 (ref_unfolds (accel_ref h 1 rfl)) rf rg
        | pow =>
          by_cases hb : Nat.ble b NatOp.maxExp = true
          · have he' : Option.some (Expr.lit (Nat.pow a b)) = Option.some v := by
              unfold NatOp.eval at he
              rw [if_pos hb] at he
              exact he
            cases he'
            exact pow_sound hN hR u0 (ref_unfolds (accel_ref h 1 rfl)) (ref_unfolds (accel_ref h 2 rfl)) rf rg
          · unfold NatOp.eval at he
            rw [if_neg hb] at he
            cases he
        | beq => cases he; exact beq_sound hN hR u0 rf rg
        | ble => cases he; exact ble_sound hN hR u0 rf rg
        | mod =>
          cases he
          exact mod_sound' (modDeps r0 (accel_ref h 1 rfl) (accel_ref h 2 rfl) (accel_ref h 3 rfl)) rf rg
        | div =>
          cases he
          exact div_sound' (divDeps r0 (accel_ref h 1 rfl) (accel_ref h 2 rfl) (accel_ref h 3 rfl)
            (accel_ref h 4 rfl)) rf rg
        | gcd =>
          cases he
          exact gcd_sound (modDeps (accel_ref h 2 rfl) (accel_ref h 3 rfl) (accel_ref h 4 rfl) (accel_ref h 5 rfl))
            u0 (ref_unfolds (accel_ref h 1 rfl)) rf rg
        | land =>
          cases he
          exact land_sound (BitDeps.mk
            (divDeps (accel_ref h 3 rfl) (accel_ref h 4 rfl) (accel_ref h 5 rfl) (accel_ref h 2 rfl) (accel_ref h 1 rfl))
            (modDeps (accel_ref h 6 rfl) (accel_ref h 5 rfl) (accel_ref h 7 rfl) (accel_ref h 8 rfl))) u0 rf rg
        | lor =>
          cases he
          exact lor_sound (BitDeps.mk
            (divDeps (accel_ref h 3 rfl) (accel_ref h 4 rfl) (accel_ref h 5 rfl) (accel_ref h 2 rfl) (accel_ref h 1 rfl))
            (modDeps (accel_ref h 6 rfl) (accel_ref h 5 rfl) (accel_ref h 7 rfl) (accel_ref h 8 rfl))) u0 rf rg
        | xor =>
          cases he
          exact xor_sound (BitDeps.mk
            (divDeps (accel_ref h 3 rfl) (accel_ref h 4 rfl) (accel_ref h 5 rfl) (accel_ref h 2 rfl) (accel_ref h 1 rfl))
            (modDeps (accel_ref h 6 rfl) (accel_ref h 5 rfl) (accel_ref h 7 rfl) (accel_ref h 8 rfl))) u0 rf rg
        | shiftLeft =>
          by_cases hb : Nat.ble b NatOp.maxExp = true
          · have he' : Option.some (Expr.lit (Nat.shiftLeft a b)) = Option.some v := by
              unfold NatOp.eval at he
              rw [if_pos hb] at he
              exact he
            cases he'
            exact shiftLeft_sound hN hR u0 (ref_unfolds (accel_ref h 3 rfl)) (ref_unfolds (accel_ref h 1 rfl))
              (ref_unfolds (accel_ref h 2 rfl)) rf rg
          · unfold NatOp.eval at he
            rw [if_neg hb] at he
            cases he
        | shiftRight =>
          cases he
          exact shiftRight_sound (divDeps (accel_ref h 1 rfl) (accel_ref h 2 rfl) (accel_ref h 3 rfl)
            (accel_ref h 4 rfl) (accel_ref h 5 rfl)) u0 (ref_unfolds (accel_ref h 6 rfl)) rf rg

end

end Selfcheck
