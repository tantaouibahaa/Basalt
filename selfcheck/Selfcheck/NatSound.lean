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
import Selfcheck.Subst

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

/-! ## Derived rules

Beta is typed (`IsDefEq.beta`): every argument a derivation below
contracts comes with a typing at the binder's type. -/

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
theorem beta2 {A B b x y : Expr} (hx : HasType env U Γ x A) (hy : HasType env U Γ y (Expr.instN x 0 B)) :
    IsDefEq env U Γ (.app (.app (.lam A (.lam B b)) x) y) (Expr.inst (Expr.instN x 1 b) y) :=
  IsDefEq.trans (defeq_fn y (IsDefEq.beta hx)) (IsDefEq.beta hy)

/-- Three beta steps. -/
theorem beta3 {A B C b x y z : Expr} (hx : HasType env U Γ x A) (hy : HasType env U Γ y (Expr.instN x 0 B))
    (hz : HasType env U Γ z (Expr.instN y 0 (Expr.instN x 1 C))) :
    IsDefEq env U Γ (.app (.app (.app (.lam A (.lam B (.lam C b))) x) y) z)
      (Expr.inst (Expr.instN y 1 (Expr.instN x 2 b)) z) :=
  IsDefEq.trans (defeq_fn z (defeq_fn y (IsDefEq.beta hx))) (beta2 hy hz)

/-- Four beta steps. -/
theorem beta4 {A B C D b w x y z : Expr} (hw : HasType env U Γ w A) (hx : HasType env U Γ x (Expr.instN w 0 B))
    (hy : HasType env U Γ y (Expr.instN x 0 (Expr.instN w 1 C)))
    (hz : HasType env U Γ z (Expr.instN y 0 (Expr.instN x 1 (Expr.instN w 2 D)))) :
    IsDefEq env U Γ (.app (.app (.app (.app (.lam A (.lam B (.lam C (.lam D b)))) w) x) y) z)
      (Expr.inst (Expr.instN y 1 (Expr.instN x 2 (Expr.instN w 3 b))) z) :=
  IsDefEq.trans (defeq_fn z (defeq_fn y (defeq_fn x (IsDefEq.beta hw)))) (beta3 hx hy hz)

end

/-! ## The environment's `Nat`, `Bool` and their recursors -/

/-- The constant `c` has `n` universe parameters and type `T`. -/
def ConstTy (env : Env) (c n : Nat) (T : Expr) : Prop :=
  ∃ ci, Env.find env c = .some ci ∧ ci.lparams = n ∧ ci.type = T

theorem natStd_spec {env : Env} (h : natStd env = true) :
    ConstTy env WK.nat 0 (.sort NatRef.one) ∧ ConstTy env WK.natZero 0 NatRef.nat ∧
      ConstTy env WK.natSucc 0 NatRef.nn := by
  unfold natStd at h
  cases hn : Env.find env WK.nat with
  | none => rw [hn] at h; cases h
  | some n =>
    cases hz : Env.find env WK.natZero with
    | none => rw [hn, hz] at h; cases h
    | some z =>
      cases hs : Env.find env WK.natSucc with
      | none => rw [hn, hz, hs] at h; cases h
      | some s =>
        rw [hn, hz, hs] at h
        try dsimp only at h
        cases hnk : n.kind with
        | induct np ni all cs r p =>
          cases hzk : z.kind with
          | ctor zi a b c =>
            cases hsk : s.kind with
            | ctor si a' b' c' =>
              rw [hnk, hzk, hsk] at h
              try dsimp only at h
              obtain ⟨h, h11⟩ := band_true h
              obtain ⟨h, h10⟩ := band_true h
              obtain ⟨h, h9⟩ := band_true h
              obtain ⟨h, h8⟩ := band_true h
              obtain ⟨h, _⟩ := band_true h
              obtain ⟨h, _⟩ := band_true h
              obtain ⟨h, _⟩ := band_true h
              obtain ⟨h, h4⟩ := band_true h
              obtain ⟨h, _⟩ := band_true h
              obtain ⟨h1, _⟩ := band_true h
              exact ⟨⟨n, hn, Nat.eq_of_beq_eq_true _ _ h1, Expr.beq_eq _ _ h4⟩,
                ⟨z, hz, Nat.eq_of_beq_eq_true _ _ h8, Expr.beq_eq _ _ h10⟩,
                ⟨s, hs, Nat.eq_of_beq_eq_true _ _ h9, Expr.beq_eq _ _ h11⟩⟩
            | _ => rw [hnk, hzk, hsk] at h; try dsimp only at h; cases h
          | _ => rw [hnk, hzk] at h; try dsimp only at h; cases h
        | _ => rw [hnk] at h; try dsimp only at h; cases h

theorem boolStd_spec {env : Env} (h : boolStd env = true) :
    ConstTy env WK.bool 0 (.sort NatRef.one) ∧ ConstTy env WK.boolFalse 0 NatRef.bool ∧
      ConstTy env WK.boolTrue 0 NatRef.bool := by
  unfold boolStd at h
  cases hn : Env.find env WK.bool with
  | none => rw [hn] at h; cases h
  | some n =>
    cases hz : Env.find env WK.boolFalse with
    | none => rw [hn, hz] at h; cases h
    | some z =>
      cases hs : Env.find env WK.boolTrue with
      | none => rw [hn, hz, hs] at h; cases h
      | some s =>
        rw [hn, hz, hs] at h
        try dsimp only at h
        cases hnk : n.kind with
        | induct np ni all cs r p =>
          cases hzk : z.kind with
          | ctor zi a b c =>
            cases hsk : s.kind with
            | ctor si a' b' c' =>
              rw [hnk, hzk, hsk] at h
              try dsimp only at h
              obtain ⟨h, h11⟩ := band_true h
              obtain ⟨h, h10⟩ := band_true h
              obtain ⟨h, h9⟩ := band_true h
              obtain ⟨h, h8⟩ := band_true h
              obtain ⟨h, _⟩ := band_true h
              obtain ⟨h, _⟩ := band_true h
              obtain ⟨h, _⟩ := band_true h
              obtain ⟨h, h4⟩ := band_true h
              obtain ⟨h, _⟩ := band_true h
              obtain ⟨h1, _⟩ := band_true h
              exact ⟨⟨n, hn, Nat.eq_of_beq_eq_true _ _ h1, Expr.beq_eq _ _ h4⟩,
                ⟨z, hz, Nat.eq_of_beq_eq_true _ _ h8, Expr.beq_eq _ _ h10⟩,
                ⟨s, hs, Nat.eq_of_beq_eq_true _ _ h9, Expr.beq_eq _ _ h11⟩⟩
            | _ => rw [hnk, hzk, hsk] at h; try dsimp only at h; cases h
          | _ => rw [hnk, hzk] at h; try dsimp only at h; cases h
        | _ => rw [hnk] at h; try dsimp only at h; cases h

theorem ruleIs_spec {r : RecRule} {c nf : Nat} {rhs : Expr} (h : ruleIs r c nf rhs = true) :
    r = RecRule.mk c 0 nf rhs := by
  unfold ruleIs at h
  obtain ⟨h12, h3⟩ := band_true h
  obtain ⟨h1p, h2⟩ := band_true h12
  obtain ⟨h1, hp⟩ := band_true h1p
  cases r with
  | mk c' np nf' rhs' =>
    have e1 : c' = c := Nat.eq_of_beq_eq_true _ _ h1
    have e2 : np = 0 := Nat.eq_of_beq_eq_true _ _ hp
    have e3 : nf' = nf := Nat.eq_of_beq_eq_true _ _ h2
    have e4 : rhs' = rhs := Expr.beq_eq _ _ h3
    rw [e1, e2, e3, e4]

/-- What `recIs` says. -/
structure RecStd (env : Env) (rc : Nat) (ty : Expr) (rules : List RecRule) (ci : ConstInfo) (ri : RecInfo) : Prop where
  find : Env.find env rc = .some ci
  lparams : ci.lparams = 1
  type : ci.type = ty
  kind : ci.kind = .recursor ri
  np : ri.nparams = 0
  nm : ri.nmotives = 1
  nmin : ri.nminors = 2
  ni : ri.nindices = 0
  prop : ri.prop = false
  rules : ri.rules = rules

theorem recIs_spec {env : Env} {rc : Nat} {ty : Expr} {p : List RecRule → Bool} (h : recIs env rc ty p = true) :
    ∃ rules ci ri, RecStd env rc ty rules ci ri ∧ p rules = true := by
  unfold recIs at h
  cases hf : Env.find env rc with
  | none => rw [hf] at h; cases h
  | some ci =>
    rw [hf] at h
    try dsimp only at h
    obtain ⟨h1t, h⟩ := band_true h
    obtain ⟨h1, ht⟩ := band_true h1t
    cases hk : ci.kind with
    | recursor ri =>
      rw [hk] at h
      try dsimp only at h
      obtain ⟨h, hp⟩ := band_true h
      obtain ⟨h, hpr⟩ := band_true h
      obtain ⟨h, hni⟩ := band_true h
      obtain ⟨h, hnmin⟩ := band_true h
      obtain ⟨hnp, hnm⟩ := band_true h
      exact ⟨ri.rules, ci, ri, RecStd.mk hf (Nat.eq_of_beq_eq_true _ _ h1) (Expr.beq_eq _ _ ht) hk
        (Nat.eq_of_beq_eq_true _ _ hnp) (Nat.eq_of_beq_eq_true _ _ hnm) (Nat.eq_of_beq_eq_true _ _ hnmin)
        (Nat.eq_of_beq_eq_true _ _ hni) (bnot_true hpr) rfl, hp⟩
    | _ => rw [hk] at h; cases h

/-- `Nat.rec`'s rules. -/
def natRules : List RecRule :=
  [RecRule.mk WK.natZero 0 0 NatRef.natZeroRhs, RecRule.mk WK.natSucc 0 1 NatRef.natSuccRhs]

/-- `Bool.rec`'s rules. -/
def boolRules : List RecRule :=
  [RecRule.mk WK.boolFalse 0 0 NatRef.boolFalseRhs, RecRule.mk WK.boolTrue 0 0 NatRef.boolTrueRhs]

/-- What the gate gives about `Nat`. -/
structure NatTy (env : Env) : Prop where
  std : natStd env = true
  nat : ConstTy env WK.nat 0 (.sort NatRef.one)
  zero : ConstTy env WK.natZero 0 NatRef.nat
  succ : ConstTy env WK.natSucc 0 NatRef.nn
  recs : ∃ ci ri, RecStd env WK.natRec NatRef.natRecType natRules ci ri

/-- What the gate gives about `Bool`. -/
structure BoolTy (env : Env) : Prop where
  bool : ConstTy env WK.bool 0 (.sort NatRef.one)
  ff : ConstTy env WK.boolFalse 0 NatRef.bool
  tt : ConstTy env WK.boolTrue 0 NatRef.bool
  recs : ∃ ci ri, RecStd env WK.boolRec NatRef.boolRecType boolRules ci ri

theorem natTy_of {env : Env} (hN : natStd env = true) (hR : natRecStd env = true) : NatTy env := by
  obtain ⟨hn, hz, hs⟩ := natStd_spec hN
  obtain ⟨rules, ci, ri, hst, hp⟩ := recIs_spec hR
  refine NatTy.mk hN hn hz hs ⟨ci, ri, ?_⟩
  cases rules with
  | nil => cases hp
  | cons r0 rs =>
    cases rs with
    | nil => cases hp
    | cons r1 rs =>
      cases rs with
      | nil =>
        obtain ⟨h0, h1⟩ := band_true hp
        rw [ruleIs_spec h0, ruleIs_spec h1] at hst
        exact hst
      | cons _ _ => cases hp

theorem boolTy_of {env : Env} (hB : boolStd env = true) (hR : boolRecStd env = true) : BoolTy env := by
  obtain ⟨hn, hz, hs⟩ := boolStd_spec hB
  obtain ⟨rules, ci, ri, hst, hp⟩ := recIs_spec hR
  refine BoolTy.mk hn hz hs ⟨ci, ri, ?_⟩
  cases rules with
  | nil => cases hp
  | cons r0 rs =>
    cases rs with
    | nil => cases hp
    | cons r1 rs =>
      cases rs with
      | nil =>
        obtain ⟨h0, h1⟩ := band_true hp
        rw [ruleIs_spec h0, ruleIs_spec h1] at hst
        exact hst
      | cons _ _ => cases hp

/-! ## Typing the terms the derivations contract -/

section
variable {env : Env} {U : Nat}

theorem constTy0 {Γ : Ctx} {c : Nat} {T : Expr} (h : ConstTy env c 0 T) :
    HasType env U Γ (.const c .nil) (Expr.instL .nil T) := by
  obtain ⟨ci, hf, hl, ht⟩ := h
  have := HasType.const (env := env) (U := U) (Γ := Γ) (ls := .nil) hf (by rw [hl]; rfl) rfl
  rw [ht] at this
  exact this

theorem natT (hn : NatTy env) (Γ : Ctx) : HasType env U Γ NatRef.nat (.sort NatRef.one) := constTy0 hn.nat
theorem zeroT (hn : NatTy env) (Γ : Ctx) : HasType env U Γ NatRef.zero NatRef.nat := constTy0 hn.zero
theorem succCT (hn : NatTy env) (Γ : Ctx) : HasType env U Γ NatRef.succC NatRef.nn := constTy0 hn.succ
theorem litT (hn : NatTy env) (Γ : Ctx) (n : Nat) : HasType env U Γ (.lit n) NatRef.nat := HasType.lit hn.std
theorem succT (hn : NatTy env) {Γ : Ctx} {x : Expr} (hx : HasType env U Γ x NatRef.nat) :
    HasType env U Γ (NatRef.succ x) NatRef.nat := HasType.app (succCT hn Γ) hx
theorem twoT (hn : NatTy env) (Γ : Ctx) : HasType env U Γ NatRef.two NatRef.nat :=
  succT hn (succT hn (zeroT hn Γ))
theorem boolT (hb : BoolTy env) (Γ : Ctx) : HasType env U Γ NatRef.bool (.sort NatRef.one) := constTy0 hb.bool
theorem ffT (hb : BoolTy env) (Γ : Ctx) : HasType env U Γ NatRef.ff NatRef.bool := constTy0 hb.ff
theorem ttT (hb : BoolTy env) (Γ : Ctx) : HasType env U Γ NatRef.tt NatRef.bool := constTy0 hb.tt
theorem boolLitT (hb : BoolTy env) (Γ : Ctx) (b : Bool) : HasType env U Γ (NatRef.boolLit b) NatRef.bool := by
  cases b with
  | true => exact ttT hb Γ
  | false => exact ffT hb Γ

/-- `A → B` with `A`, `B : Type` is a `Type`. -/
theorem piT {Γ : Ctx} {A B : Expr} (hA : HasType env U Γ A (.sort NatRef.one))
    (hB : HasType env U (LocalDecl.mk A .none :: Γ) B (.sort NatRef.one)) :
    HasType env U Γ (.pi A B) (.sort NatRef.one) :=
  HasType.conv (HasType.pi hA hB) (IsDefEq.sort (fun _ => rfl))

theorem nnT (hn : NatTy env) (Γ : Ctx) : HasType env U Γ NatRef.nn (.sort NatRef.one) :=
  piT (natT hn Γ) (natT hn _)
theorem nnnT (hn : NatTy env) (Γ : Ctx) : HasType env U Γ NatRef.nnn (.sort NatRef.one) :=
  piT (natT hn Γ) (nnT hn _)
theorem nbT (hn : NatTy env) (hb : BoolTy env) (Γ : Ctx) : HasType env U Γ NatRef.nb (.sort NatRef.one) :=
  piT (natT hn Γ) (boolT hb _)

/-- `c x y : R` for `c : Nat → Nat → R`. -/
theorem binT {Γ : Ctx} {c : Nat} {R x y : Expr} (hR : ∀ (e : Expr) (k : Nat), Expr.instN e k R = R)
    (hc : HasType env U Γ (.const c .nil) (.pi NatRef.nat (.pi NatRef.nat R)))
    (hx : HasType env U Γ x NatRef.nat) (hy : HasType env U Γ y NatRef.nat) :
    HasType env U Γ (NatRef.bin c x y) R := by
  have h1 : HasType env U Γ (.app (.const c .nil) x) (.pi NatRef.nat (Expr.instN x 1 R)) := HasType.app hc hx
  rw [hR] at h1
  have h2 : HasType env U Γ (NatRef.bin c x y) (Expr.instN y 0 R) := HasType.app h1 hy
  rw [hR] at h2
  exact h2

/-- A local of a closed type. -/
theorem bvarT {Γ : Ctx} {i : Nat} {T : Expr} (hT : Expr.closedN 0 T = true)
    (h : List.get? Γ i = .some (LocalDecl.mk T .none)) : HasType env U Γ (.bvar i) T := by
  have h1 : HasType env U Γ (.bvar i) (Expr.liftN (i + 1) 0 T) := HasType.bvar h
  rw [Expr.liftN_closed (i + 1) T 0 0 hT (Nat.le_refl 0)] at h1
  exact h1

/-- `(fun _ : Nat => T) x ≡ T` for closed `T` and `x : Nat`. -/
theorem motBeta {Δ : Ctx} {T x : Expr} (hc : Expr.closedN 0 T = true) (hx : HasType env U Δ x NatRef.nat) :
    IsDefEq env U Δ (.app (.lam NatRef.nat T) x) T := by
  have h1 : IsDefEq env U Δ (.app (.lam NatRef.nat T) x) (Expr.instN x 0 T) := IsDefEq.beta hx
  rw [Expr.instN_closed x T 0 0 hc (Nat.le_refl 0)] at h1
  exact h1

theorem motLift {T : Expr} (hc : Expr.closedN 0 T = true) (d : Nat) :
    Expr.liftN d 0 (.lam NatRef.nat T) = .lam NatRef.nat T := by
  show Expr.lam NatRef.nat (Expr.liftN d 1 T) = _
  rw [Expr.liftN_closed d T 0 1 hc (Nat.zero_le 1)]

theorem motInst {T : Expr} (hc : Expr.closedN 0 T = true) (e : Expr) (k : Nat) :
    Expr.instN e k (.lam NatRef.nat T) = .lam NatRef.nat T := by
  show Expr.lam NatRef.nat (Expr.instN e (k + 1) T) = _
  rw [Expr.instN_closed e T 0 (k + 1) hc (Nat.zero_le _)]

/-- The type of `Nat.rec`'s minor for `Nat.succ` with the motive `fun _ => T`. -/
def succMinorOf (T : Expr) : Expr :=
  .pi NatRef.nat (.pi (.app (.lam NatRef.nat T) (.bvar 0)) (.app (.lam NatRef.nat T) (NatRef.succ (.bvar 1))))

theorem succMinorOf_inst {T : Expr} (hc : Expr.closedN 0 T = true) (e : Expr) :
    Expr.instN e 0 (succMinorOf T) = succMinorOf T := by
  show Expr.pi NatRef.nat (.pi (.app (Expr.instN e 1 (.lam NatRef.nat T)) (.bvar 0))
    (.app (Expr.instN e 2 (.lam NatRef.nat T)) (NatRef.succ (.bvar 1)))) = _
  rw [motInst hc e 1, motInst hc e 2]
  rfl

/-- A step of type `Nat → T → T` is a minor for `Nat.succ`. -/
theorem stepConv (hn : NatTy env) {Γ : Ctx} {T : Expr} (hc : Expr.closedN 0 T = true) :
    IsDefEq env U Γ (.pi NatRef.nat (.pi T T)) (succMinorOf T) := by
  have b0 : HasType env U (LocalDecl.mk NatRef.nat .none :: Γ) (.bvar 0) NatRef.nat := bvarT rfl rfl
  have b1 : HasType env U (LocalDecl.mk T .none :: LocalDecl.mk NatRef.nat .none :: Γ) (.bvar 1) NatRef.nat :=
    bvarT rfl rfl
  exact IsDefEq.pi (IsDefEq.refl _)
    (IsDefEq.pi (IsDefEq.symm (motBeta hc b0)) (IsDefEq.symm (motBeta hc (succT hn b1))))

/-- `Nat.rec.{1}` applied to the motive `fun _ => T`. -/
theorem recMotT (hn : NatTy env) {Γ : Ctx} {T : Expr} (hT : ∀ (Δ : Ctx), HasType env U Δ T (.sort NatRef.one))
    (hc : Expr.closedN 0 T = true) :
    HasType env U Γ (.app NatRef.recC (.lam NatRef.nat T))
      (.pi (.app (.lam NatRef.nat T) NatRef.zero) (.pi (succMinorOf T) (.pi NatRef.nat (.app (.lam NatRef.nat T) (.bvar 0))))) := by
  obtain ⟨ci, ri, hst⟩ := hn.recs
  have h0 : HasType env U Γ NatRef.recC (Expr.instL (.cons NatRef.one .nil) NatRef.natRecType) := by
    have h := HasType.const (env := env) (U := U) (Γ := Γ) (ls := .cons NatRef.one .nil) hst.find
      (by rw [hst.lparams]; rfl) rfl
    rw [hst.type] at h
    exact h
  have hmot : HasType env U Γ (.lam NatRef.nat T) (.pi NatRef.nat (.sort NatRef.one)) :=
    HasType.lam (natT hn Γ) (hT _)
  have h1 : HasType env U Γ (.app NatRef.recC (.lam NatRef.nat T))
      (.pi (.app (Expr.liftN 0 0 (.lam NatRef.nat T)) NatRef.zero)
        (.pi (.pi NatRef.nat (.pi (.app (Expr.liftN 2 0 (.lam NatRef.nat T)) (.bvar 0))
          (.app (Expr.liftN 3 0 (.lam NatRef.nat T)) (NatRef.succ (.bvar 1)))))
          (.pi NatRef.nat (.app (Expr.liftN 3 0 (.lam NatRef.nat T)) (.bvar 0))))) := HasType.app h0 hmot
  rw [motLift hc 0, motLift hc 2, motLift hc 3] at h1
  exact h1

/-- `Nat.rec.{1} (fun _ => T) z s n : T` for a closed type `T`. -/
theorem recT (hn : NatTy env) {Γ : Ctx} {T z s n : Expr} (hT : ∀ (Δ : Ctx), HasType env U Δ T (.sort NatRef.one))
    (hc : Expr.closedN 0 T = true) (hz : HasType env U Γ z T)
    (hs : HasType env U Γ s (.pi NatRef.nat (.pi T T))) (hnat : HasType env U Γ n NatRef.nat) :
    HasType env U Γ (NatRef.rec T z s n) T := by
  have h1 := recMotT (Γ := Γ) hn hT hc
  have hz' : HasType env U Γ z (.app (.lam NatRef.nat T) NatRef.zero) :=
    HasType.conv hz (IsDefEq.symm (motBeta hc (zeroT hn Γ)))
  have h2 : HasType env U Γ (.app (.app NatRef.recC (.lam NatRef.nat T)) z)
      (.pi (Expr.instN z 0 (succMinorOf T)) (.pi NatRef.nat (.app (Expr.instN z 2 (.lam NatRef.nat T)) (.bvar 0)))) :=
    HasType.app h1 hz'
  rw [succMinorOf_inst hc, motInst hc] at h2
  have h3 : HasType env U Γ (.app (.app (.app NatRef.recC (.lam NatRef.nat T)) z) s)
      (.pi NatRef.nat (.app (Expr.instN s 1 (.lam NatRef.nat T)) (.bvar 0))) :=
    HasType.app h2 (HasType.conv hs (stepConv hn hc))
  rw [motInst hc] at h3
  have h4 : HasType env U Γ (NatRef.rec T z s n)
      (.app (Expr.instN n 0 (.lam NatRef.nat T)) (Expr.liftN 0 0 n)) := HasType.app h3 hnat
  rw [motInst hc, Expr.liftN_zero] at h4
  exact HasType.conv h4 (motBeta hc hnat)

/-- The arguments of `Nat.rec.{1} (fun _ => T) z s n` have their declared
types. -/
theorem recA (hn : NatTy env) {Γ : Ctx} {T z s n : Expr} (hT : ∀ (Δ : Ctx), HasType env U Δ T (.sort NatRef.one))
    (hc : Expr.closedN 0 T = true) (hz : HasType env U Γ z T)
    (hs : HasType env U Γ s (.pi NatRef.nat (.pi T T))) (hnat : HasType env U Γ n NatRef.nat) :
    ArgsTy env U Γ (Expr.instL (.cons NatRef.one .nil) NatRef.natRecType)
      (.cons (.lam NatRef.nat T) (.cons z (.cons s (.cons n .nil)))) := by
  have hmot : HasType env U Γ (.lam NatRef.nat T) (.pi NatRef.nat (.sort NatRef.one)) :=
    HasType.lam (natT hn Γ) (hT _)
  have hz' : HasType env U Γ z (.app (Expr.liftN 0 0 (.lam NatRef.nat T)) NatRef.zero) := by
    rw [motLift hc 0]
    exact HasType.conv hz (IsDefEq.symm (motBeta hc (zeroT hn Γ)))
  have hs' : HasType env U Γ s (Expr.instN z 0 (.pi NatRef.nat (.pi (.app (Expr.liftN 2 0 (.lam NatRef.nat T)) (.bvar 0))
      (.app (Expr.liftN 3 0 (.lam NatRef.nat T)) (NatRef.succ (.bvar 1)))))) := by
    rw [motLift hc 2, motLift hc 3]
    show HasType env U Γ s (Expr.instN z 0 (succMinorOf T))
    rw [succMinorOf_inst hc]
    exact HasType.conv hs (stepConv hn hc)
  exact ArgsTy.cons hmot (ArgsTy.cons hz' (ArgsTy.cons hs' (ArgsTy.cons hnat ArgsTy.nil)))

/-- A constructor without arguments. -/
theorem nilA {c : Nat} {T : Expr} (h : ConstTy env c 0 T) : ∃ ts, declTypes env c .nil .nil = .some ts ∧
    ∀ (i : Nat) (p : Prod Expr Expr), List.get? ts i = .some p → HasType env U Γ p.1 p.2 := by
  obtain ⟨ci, hf, hl, _⟩ := h
  exact ArgsTy.decl hf (by rw [hl]; rfl) ArgsTy.nil

/-- The argument of `Nat.succ`. -/
theorem succA (hn : NatTy env) {n : Expr} (h : HasType env U Γ n NatRef.nat) :
    ∃ ts, declTypes env WK.natSucc .nil (.cons n .nil) = .some ts ∧
      ∀ (i : Nat) (p : Prod Expr Expr), List.get? ts i = .some p → HasType env U Γ p.1 p.2 := by
  obtain ⟨ci, hf, hl, ht⟩ := hn.succ
  refine ArgsTy.decl hf (by rw [hl]; rfl) ?_
  rw [ht]
  exact ArgsTy.cons h ArgsTy.nil

/-- `(fun _ : Bool => Nat) x ≡ Nat` for `x : Bool`. -/
theorem boolMotBeta {Δ : Ctx} {x : Expr} (hx : HasType env U Δ x NatRef.bool) :
    IsDefEq env U Δ (.app (.lam NatRef.bool NatRef.nat) x) NatRef.nat := IsDefEq.beta hx

/-- `Bool.rec.{1} (fun _ => Nat)`. -/
theorem boolRecMotT (hn : NatTy env) (hb : BoolTy env) {Γ : Ctx} :
    HasType env U Γ (.app NatRef.boolRecC (.lam NatRef.bool NatRef.nat))
      (.pi (.app (.lam NatRef.bool NatRef.nat) NatRef.ff) (.pi (.app (.lam NatRef.bool NatRef.nat) NatRef.tt)
        (.pi NatRef.bool (.app (.lam NatRef.bool NatRef.nat) (.bvar 0))))) := by
  obtain ⟨ci, ri, hst⟩ := hb.recs
  have h0 : HasType env U Γ NatRef.boolRecC (Expr.instL (.cons NatRef.one .nil) NatRef.boolRecType) := by
    have h := HasType.const (env := env) (U := U) (Γ := Γ) (ls := .cons NatRef.one .nil) hst.find
      (by rw [hst.lparams]; rfl) rfl
    rw [hst.type] at h
    exact h
  exact HasType.app h0 (HasType.lam (boolT hb Γ) (natT hn _))

/-- `if c then a else b : Nat`. -/
theorem iteT (hn : NatTy env) (hb : BoolTy env) {Γ : Ctx} {c a b : Expr} (hc : HasType env U Γ c NatRef.bool)
    (ha : HasType env U Γ a NatRef.nat) (hb' : HasType env U Γ b NatRef.nat) :
    HasType env U Γ (NatRef.ite c a b) NatRef.nat := by
  have h1 := boolRecMotT (U := U) (Γ := Γ) hn hb
  have h2 : HasType env U Γ (.app (.app NatRef.boolRecC (.lam NatRef.bool NatRef.nat)) b)
      (.pi (.app (.lam NatRef.bool NatRef.nat) NatRef.tt) (.pi NatRef.bool (.app (.lam NatRef.bool NatRef.nat) (.bvar 0)))) :=
    HasType.app h1 (HasType.conv hb' (IsDefEq.symm (boolMotBeta (ffT hb Γ))))
  have h3 : HasType env U Γ (.app (.app (.app NatRef.boolRecC (.lam NatRef.bool NatRef.nat)) b) a)
      (.pi NatRef.bool (.app (.lam NatRef.bool NatRef.nat) (.bvar 0))) :=
    HasType.app h2 (HasType.conv ha (IsDefEq.symm (boolMotBeta (ttT hb Γ))))
  have h4 : HasType env U Γ (NatRef.ite c a b) (.app (.lam NatRef.bool NatRef.nat) (Expr.liftN 0 0 c)) :=
    HasType.app h3 hc
  rw [Expr.liftN_zero] at h4
  exact HasType.conv h4 (boolMotBeta hc)

end

/-! ## Iota for `Nat.rec` and `Bool.rec` -/

section
variable {env : Env} {U : Nat} {Γ : Ctx}

/-- Iota for a recursor of `RecStd` shape. -/
theorem iota_std {rc : Nat} {ty : Expr} {rules : List RecRule} {ci : ConstInfo} {ri : RecInfo}
    (hs : RecStd env rc ty rules ci ri) {k : Nat} {rule : RecRule}
    (hk : findRule rules k = .some rule) (M z s : Expr) {cargs : List Expr} (hnp : rule.nparams = 0)
    (hc : List.length cargs = rule.nfields)
    (h1 : ArgsTy env U Γ (Expr.instL (.cons NatRef.one .nil) ty)
      (.cons M (.cons z (.cons s (.cons (Expr.apps (.const k .nil) cargs) .nil)))))
    (h2 : ∃ ts, declTypes env k .nil cargs = .some ts ∧
      ∀ (i : Nat) (p : Prod Expr Expr), List.get? ts i = .some p → HasType env U Γ p.1 p.2) :
    IsDefEq env U Γ (.app (Expr.apps (.const rc (.cons NatRef.one .nil)) (.cons M (.cons z (.cons s .nil))))
        (Expr.apps (.const k .nil) cargs))
      (Expr.apps (Expr.instL (.cons NatRef.one .nil) rule.rhs) (.cons M (.cons z (.cons s cargs)))) := by
  have hr : findRule ri.rules k = .some rule := by rw [hs.rules]; exact hk
  have hargs : iotaArgs ri rule.nparams (.cons M (.cons z (.cons s .nil))) cargs = .cons M (.cons z (.cons s cargs)) := by
    unfold iotaArgs
    rw [hs.np, hs.nm, hs.nmin, hnp]
    rfl
  rw [← hs.type] at h1
  obtain ⟨ts, hts, ha⟩ := ArgsTy.decl hs.find (by rw [hs.lparams]; rfl) h1
  obtain ⟨ts', hts', ha'⟩ := h2
  have := IsDefEq.iota (env := env) (U := U) (Γ := Γ) (ls := .cons NatRef.one .nil) (ls' := .nil)
    (args := .cons M (.cons z (.cons s .nil))) (cargs := cargs) hs.find hs.kind
    (by rw [hs.lparams]; rfl) (by rw [hs.np, hs.nm, hs.nmin, hs.ni]; rfl) hr
    (by rw [hnp, hc, Nat.zero_add]) hts hts' (all_append ha ha')
  rw [hargs] at this
  exact this

/-- `Nat.rec.{1} M z s major`. -/
def recM (M z s major : Expr) : Expr :=
  Expr.apps NatRef.recC (.cons M (.cons z (.cons s (.cons major .nil))))

/-- The prefix of `Nat.rec`'s rules (motive and minors) applied to the
motive `fun _ => T` and to minors of the right types. -/
theorem natPrefix_beta (hn : NatTy env) {T z s X : Expr} (hT : ∀ (Δ : Ctx), HasType env U Δ T (.sort NatRef.one))
    (hc : Expr.closedN 0 T = true) (hz : HasType env U Γ z T)
    (hs : HasType env U Γ s (.pi NatRef.nat (.pi T T))) :
    IsDefEq env U Γ
      (Expr.apps (Expr.instL (.cons NatRef.one .nil) (.lam NatRef.natMotive (.lam NatRef.natZeroMinor (.lam NatRef.natSuccMinor X))))
        (.cons (.lam NatRef.nat T) (.cons z (.cons s .nil))))
      (Expr.inst (Expr.instN z 1 (Expr.instN (.lam NatRef.nat T) 2 (Expr.instL (.cons NatRef.one .nil) X))) s) := by
  have hmot : HasType env U Γ (.lam NatRef.nat T) (.pi NatRef.nat (.sort NatRef.one)) :=
    HasType.lam (natT hn Γ) (hT _)
  have b1 : IsDefEq env U Γ
      (.app (.lam (.pi NatRef.nat (.sort NatRef.one)) (.lam NatRef.natZeroMinor
        (.lam NatRef.natSuccMinor (Expr.instL (.cons NatRef.one .nil) X)))) (.lam NatRef.nat T))
      (.lam (.app (Expr.liftN 0 0 (.lam NatRef.nat T)) NatRef.zero)
        (.lam (.pi NatRef.nat (.pi (.app (Expr.liftN 2 0 (.lam NatRef.nat T)) (.bvar 0))
            (.app (Expr.liftN 3 0 (.lam NatRef.nat T)) (NatRef.succ (.bvar 1)))))
          (Expr.instN (.lam NatRef.nat T) 2 (Expr.instL (.cons NatRef.one .nil) X)))) :=
    IsDefEq.beta hmot
  rw [motLift hc 0, motLift hc 2, motLift hc 3] at b1
  have hz' : HasType env U Γ z (.app (.lam NatRef.nat T) NatRef.zero) :=
    HasType.conv hz (IsDefEq.symm (motBeta hc (zeroT hn Γ)))
  have b2 : IsDefEq env U Γ
      (.app (.lam (.app (.lam NatRef.nat T) NatRef.zero) (.lam (succMinorOf T)
        (Expr.instN (.lam NatRef.nat T) 2 (Expr.instL (.cons NatRef.one .nil) X)))) z)
      (.lam (Expr.instN z 0 (succMinorOf T))
        (Expr.instN z 1 (Expr.instN (.lam NatRef.nat T) 2 (Expr.instL (.cons NatRef.one .nil) X)))) :=
    IsDefEq.beta hz'
  rw [succMinorOf_inst hc] at b2
  have b3 : IsDefEq env U Γ
      (.app (.lam (succMinorOf T) (Expr.instN z 1 (Expr.instN (.lam NatRef.nat T) 2 (Expr.instL (.cons NatRef.one .nil) X)))) s)
      (Expr.inst (Expr.instN z 1 (Expr.instN (.lam NatRef.nat T) 2 (Expr.instL (.cons NatRef.one .nil) X))) s) :=
    IsDefEq.beta (HasType.conv hs (stepConv hn hc))
  exact IsDefEq.trans (defeq_fn s (defeq_fn z b1)) (IsDefEq.trans (defeq_fn s b2) b3)

theorem natRec_zero (hn : NatTy env) {T z s : Expr} (hT : ∀ (Δ : Ctx), HasType env U Δ T (.sort NatRef.one))
    (hc : Expr.closedN 0 T = true) (hz : HasType env U Γ z T) (hs : HasType env U Γ s (.pi NatRef.nat (.pi T T))) :
    IsDefEq env U Γ (NatRef.rec T z s (.lit 0)) z := by
  obtain ⟨ci, ri, hst⟩ := hn.recs
  have e1 : IsDefEq env U Γ (NatRef.rec T z s (.lit 0)) (NatRef.rec T z s NatRef.zero) :=
    defeq_arg _ (IsDefEq.litZero hn.std)
  have e2 := iota_std (U := U) (Γ := Γ) hst (k := WK.natZero) (rule := RecRule.mk WK.natZero 0 0 NatRef.natZeroRhs)
    rfl (.lam NatRef.nat T) z s (cargs := .nil) rfl rfl (recA hn hT hc hz hs (zeroT hn Γ)) (nilA hn.zero)
  have e3 := natPrefix_beta (X := .bvar 1) hn hT hc hz hs
  have e4 : Expr.inst (Expr.instN z 1 (Expr.instN (.lam NatRef.nat T) 2 (Expr.instL (.cons NatRef.one .nil) (.bvar 1)))) s = z :=
    Expr.inst_lift s z
  rw [e4] at e3
  exact IsDefEq.trans e1 (IsDefEq.trans e2 e3)

theorem natRec_succ (hn : NatTy env) {T z s : Expr} (hT : ∀ (Δ : Ctx), HasType env U Δ T (.sort NatRef.one))
    (hc : Expr.closedN 0 T = true) (hz : HasType env U Γ z T) (hs : HasType env U Γ s (.pi NatRef.nat (.pi T T)))
    (n : Nat) :
    IsDefEq env U Γ (NatRef.rec T z s (.lit (n + 1))) (.app (.app s (.lit n)) (NatRef.rec T z s (.lit n))) := by
  obtain ⟨ci, ri, hst⟩ := hn.recs
  have e1 : IsDefEq env U Γ (NatRef.rec T z s (.lit (n + 1))) (NatRef.rec T z s (NatRef.succ (.lit n))) :=
    defeq_arg _ (IsDefEq.litSucc hn.std)
  have e2 := iota_std (U := U) (Γ := Γ) hst (k := WK.natSucc) (rule := RecRule.mk WK.natSucc 0 1 NatRef.natSuccRhs)
    rfl (.lam NatRef.nat T) z s (cargs := .cons (.lit n) .nil) rfl rfl
    (recA hn hT hc hz hs (succT hn (litT hn Γ n))) (succA hn (litT hn Γ n))
  have e3 := defeq_fn (.lit n) (natPrefix_beta (X := .lam NatRef.nat NatRef.natSuccRuleBody) hn hT hc hz hs)
  have e4 : IsDefEq env U Γ
      (.app (.lam NatRef.nat (Expr.instN s 1 (Expr.instN z 2 (Expr.instN (.lam NatRef.nat T) 3
        (Expr.instL (.cons NatRef.one .nil) NatRef.natSuccRuleBody))))) (.lit n))
      (Expr.inst (Expr.instN s 1 (Expr.instN z 2 (Expr.instN (.lam NatRef.nat T) 3
        (Expr.instL (.cons NatRef.one .nil) NatRef.natSuccRuleBody)))) (.lit n)) :=
    IsDefEq.beta (litT hn Γ n)
  have e5 : Expr.inst (Expr.instN s 1 (Expr.instN z 2 (Expr.instN (.lam NatRef.nat T) 3
      (Expr.instL (.cons NatRef.one .nil) NatRef.natSuccRuleBody)))) (.lit n) =
      .app (.app s (.lit n)) (NatRef.rec T z s (.lit n)) := by
    show Expr.app (Expr.app (Expr.instN (.lit n) 0 (Expr.liftN 1 0 s)) (.lit n))
        (Expr.apps NatRef.recC (.cons (Expr.instN (.lit n) 0 (Expr.instN s 1 (Expr.instN z 2 (Expr.liftN 3 0 (.lam NatRef.nat T)))))
          (.cons (Expr.instN (.lit n) 0 (Expr.instN s 1 (Expr.liftN 2 0 z)))
            (.cons (Expr.instN (.lit n) 0 (Expr.liftN 1 0 s)) (.cons (.lit n) .nil))))) = _
    rw [Expr.instN_liftN z (.lam NatRef.nat T) 0 2 2 (by omega) (by omega),
      Expr.instN_liftN s (.lam NatRef.nat T) 0 1 1 (by omega) (by omega),
      Expr.instN_liftN s z 0 1 1 (by omega) (by omega), Expr.inst_lift, Expr.inst_lift, Expr.inst_lift]
    rfl
  rw [e5] at e4
  exact IsDefEq.trans e1 (IsDefEq.trans e2 (IsDefEq.trans e3 e4))

/-- `if b then t else f`, evaluated. -/
def bsel (b : Bool) (t f : Expr) : Expr :=
  match b with
  | true => t
  | false => f

theorem boolRec_lit (hn : NatTy env) (hb : BoolTy env) {f t : Expr} (hf : HasType env U Γ f NatRef.nat)
    (ht : HasType env U Γ t NatRef.nat) (b : Bool) :
    IsDefEq env U Γ (NatRef.ite (NatRef.boolLit b) t f) (bsel b t f) := by
  obtain ⟨ci, ri, hst⟩ := hb.recs
  have hmot : HasType env U Γ (.lam NatRef.bool NatRef.nat) (.pi NatRef.bool (.sort NatRef.one)) :=
    HasType.lam (boolT hb Γ) (natT hn _)
  have hf' : HasType env U Γ f (.app (.lam NatRef.bool NatRef.nat) NatRef.ff) :=
    HasType.conv hf (IsDefEq.symm (boolMotBeta (ffT hb Γ)))
  have ht' : HasType env U Γ t (.app (.lam NatRef.bool NatRef.nat) NatRef.tt) :=
    HasType.conv ht (IsDefEq.symm (boolMotBeta (ttT hb Γ)))
  cases b with
  | false =>
    have e2 := iota_std (U := U) (Γ := Γ) hst (k := WK.boolFalse) (rule := RecRule.mk WK.boolFalse 0 0 NatRef.boolFalseRhs)
      rfl (.lam NatRef.bool NatRef.nat) f t (cargs := .nil) rfl rfl
      (ArgsTy.cons hmot (ArgsTy.cons hf' (ArgsTy.cons ht' (ArgsTy.cons (ffT hb Γ) ArgsTy.nil)))) (nilA hb.ff)
    have e3 : IsDefEq env U Γ
        (Expr.apps (Expr.instL (.cons NatRef.one .nil) NatRef.boolFalseRhs) (.cons (.lam NatRef.bool NatRef.nat) (.cons f (.cons t .nil))))
        (Expr.inst (Expr.instN f 1 (Expr.instN (.lam NatRef.bool NatRef.nat) 2 (.bvar 1))) t) :=
      beta3 hmot hf' ht'
    have e4 : Expr.inst (Expr.instN f 1 (Expr.instN (.lam NatRef.bool NatRef.nat) 2 (.bvar 1))) t = f :=
      Expr.inst_lift t f
    rw [e4] at e3
    exact IsDefEq.trans e2 e3
  | true =>
    have e2 := iota_std (U := U) (Γ := Γ) hst (k := WK.boolTrue) (rule := RecRule.mk WK.boolTrue 0 0 NatRef.boolTrueRhs)
      rfl (.lam NatRef.bool NatRef.nat) f t (cargs := .nil) rfl rfl
      (ArgsTy.cons hmot (ArgsTy.cons hf' (ArgsTy.cons ht' (ArgsTy.cons (ttT hb Γ) ArgsTy.nil)))) (nilA hb.tt)
    have e3 : IsDefEq env U Γ
        (Expr.apps (Expr.instL (.cons NatRef.one .nil) NatRef.boolTrueRhs) (.cons (.lam NatRef.bool NatRef.nat) (.cons f (.cons t .nil))))
        (Expr.inst (Expr.instN f 1 (Expr.instN (.lam NatRef.bool NatRef.nat) 2 (.bvar 0))) t) :=
      beta3 hmot hf' ht'
    have e4 : Expr.inst (Expr.instN f 1 (Expr.instN (.lam NatRef.bool NatRef.nat) 2 (.bvar 0))) t = t :=
      Expr.liftN_zero t 0
    rw [e4] at e3
    exact IsDefEq.trans e2 e3

/-- `if c then a else b` with `c` definitionally a Boolean literal. -/
theorem ite_lit (hn : NatTy env) (hb : BoolTy env) {c : Expr} {v : Bool}
    (hc : IsDefEq env U Γ c (NatRef.boolLit v)) {a b : Expr} (ha : HasType env U Γ a NatRef.nat)
    (hb' : HasType env U Γ b NatRef.nat) : IsDefEq env U Γ (NatRef.ite c a b) (bsel v a b) :=
  IsDefEq.trans (defeq_arg _ hc) (boolRec_lit hn hb hb' ha v)

end

/-! ## Literals -/

section
variable {env : Env} {U : Nat} {Γ : Ctx}

theorem zero_lit (hN : natStd env = true) : IsDefEq env U Γ NatRef.zero (.lit 0) :=
  IsDefEq.symm (IsDefEq.litZero hN)

theorem succ_lit (hN : natStd env = true) {x : Expr} {n : Nat} (h : IsDefEq env U Γ x (.lit n)) :
    IsDefEq env U Γ (NatRef.succ x) (.lit (n + 1)) :=
  IsDefEq.trans (defeq_arg _ h) (IsDefEq.symm (IsDefEq.litSucc hN))

theorem two_lit (hN : natStd env = true) : IsDefEq env U Γ NatRef.two (.lit 2) :=
  succ_lit hN (succ_lit hN (zero_lit hN))

/-! ## Unfolding an operation -/

/-- The environment defines the operation by its reference body, at its
reference type. -/
def Unfolds (env : Env) (op : NatOp) : Prop :=
  ∃ ci, Env.find env (NatOp.const op) = .some ci ∧ ci.value = .some (NatOp.ref op) ∧ ci.lparams = 0 ∧
    ci.type = NatOp.type op

theorem delta_op {op : NatOp} (h : Unfolds env op) :
    IsDefEq env U Γ (.const (NatOp.const op) .nil) (Expr.instL .nil (NatOp.ref op)) := by
  obtain ⟨ci, hf, hv, hl, _⟩ := h
  exact IsDefEq.delta hf hv (by rw [hl]; rfl)

theorem opT {op : NatOp} (h : Unfolds env op) :
    HasType env U Γ (.const (NatOp.const op) .nil) (Expr.instL .nil (NatOp.type op)) := by
  obtain ⟨ci, hf, _, hl, ht⟩ := h
  exact constTy0 ⟨ci, hf, hl, ht⟩

/-- A binary operation applied to `x` and `y`, unfolded and beta-reduced. -/
theorem unfold2 {op : NatOp} (h : Unfolds env op) {A B b : Expr}
    (hr : Expr.instL .nil (NatOp.ref op) = .lam A (.lam B b)) {x y : Expr} (hx : HasType env U Γ x A)
    (hy : HasType env U Γ y (Expr.instN x 0 B)) :
    IsDefEq env U Γ (NatRef.bin (NatOp.const op) x y) (Expr.inst (Expr.instN x 1 b) y) := by
  have e1 := defeq_fn y (defeq_fn x (delta_op (U := U) (Γ := Γ) h))
  rw [hr] at e1
  exact IsDefEq.trans e1 (beta2 hx hy)

end

/-! ## Typing the operations and the loops' minors -/

section
variable {env : Env} {U : Nat}

theorem nat_closed : Expr.closedN 0 NatRef.nat = true := rfl
theorem bool_closed : Expr.closedN 0 NatRef.bool = true := rfl

theorem binNatT {Γ : Ctx} {op : NatOp} (h : Unfolds env op) (hty : NatOp.type op = NatRef.nnn) {x y : Expr}
    (hx : HasType env U Γ x NatRef.nat) (hy : HasType env U Γ y NatRef.nat) :
    HasType env U Γ (NatRef.bin (NatOp.const op) x y) NatRef.nat := by
  have hc := opT (U := U) (Γ := Γ) h
  rw [hty] at hc
  exact binT (fun _ _ => rfl) hc hx hy

theorem binBoolT {Γ : Ctx} {op : NatOp} (h : Unfolds env op) (hty : NatOp.type op = .pi NatRef.nat NatRef.nb)
    {x y : Expr} (hx : HasType env U Γ x NatRef.nat) (hy : HasType env U Γ y NatRef.nat) :
    HasType env U Γ (NatRef.bin (NatOp.const op) x y) NatRef.bool := by
  have hc := opT (U := U) (Γ := Γ) h
  rw [hty] at hc
  exact binT (fun _ _ => rfl) hc hx hy

/-- The motive `fun _ => T` and two minors, for the loops below. -/
def mNat : Expr := .lam NatRef.nat NatRef.nat
def mNB : Expr := .lam NatRef.nat NatRef.nb
def mNN : Expr := .lam NatRef.nat NatRef.nn
def mNNN : Expr := .lam NatRef.nat NatRef.nnn

def addS : Expr := .lam NatRef.nat (.lam NatRef.nat (NatRef.succ (.bvar 0)))
def predS : Expr := .lam NatRef.nat (.lam NatRef.nat (.bvar 1))
def subS : Expr := .lam NatRef.nat (.lam NatRef.nat (.app (.const WK.natPred .nil) (.bvar 0)))
def mulS (a : Nat) : Expr := .lam NatRef.nat (.lam NatRef.nat (NatRef.bin WK.natAdd (.bvar 0) (.lit a)))
def powS (a : Nat) : Expr := .lam NatRef.nat (.lam NatRef.nat (NatRef.bin WK.natMul (.bvar 0) (.lit a)))
def modS (b : Nat) : Expr :=
  .lam NatRef.nat (.lam NatRef.nat
    (NatRef.ite (NatRef.bin WK.natBle (.lit b) (.bvar 0)) (NatRef.bin WK.natSub (.bvar 0) (.lit b)) (.bvar 0)))
def divS (a b : Nat) : Expr :=
  .lam NatRef.nat (.lam NatRef.nat
    (NatRef.ite (NatRef.bin WK.natBle (NatRef.bin WK.natMul (NatRef.succ (.bvar 0)) (.lit b)) (.lit a))
      (NatRef.succ (.bvar 0)) (.bvar 0)))

/-- The type of a minor for `Nat.succ` with motive `fun _ => T`. -/
abbrev StepTy (T : Expr) : Expr := .pi NatRef.nat (.pi T T)

theorem addS_ty (hn : NatTy env) (Γ : Ctx) : HasType env U Γ addS (StepTy NatRef.nat) :=
  HasType.lam (natT hn Γ) (HasType.lam (natT hn _) (succT hn (bvarT rfl rfl)))

theorem predS_ty (hn : NatTy env) (Γ : Ctx) : HasType env U Γ predS (StepTy NatRef.nat) :=
  HasType.lam (natT hn Γ) (HasType.lam (natT hn _) (bvarT rfl rfl))

theorem subS_ty (hn : NatTy env) (hp : Unfolds env .pred) (Γ : Ctx) : HasType env U Γ subS (StepTy NatRef.nat) :=
  HasType.lam (natT hn Γ) (HasType.lam (natT hn _) (HasType.app (opT hp) (bvarT rfl rfl)))

theorem mulS_ty (hn : NatTy env) (ha : Unfolds env .add) (a : Nat) (Γ : Ctx) :
    HasType env U Γ (mulS a) (StepTy NatRef.nat) :=
  HasType.lam (natT hn Γ) (HasType.lam (natT hn _) (binNatT ha rfl (bvarT rfl rfl) (litT hn _ a)))

theorem powS_ty (hn : NatTy env) (hm : Unfolds env .mul) (a : Nat) (Γ : Ctx) :
    HasType env U Γ (powS a) (StepTy NatRef.nat) :=
  HasType.lam (natT hn Γ) (HasType.lam (natT hn _) (binNatT hm rfl (bvarT rfl rfl) (litT hn _ a)))

theorem modS_ty (hn : NatTy env) (hb : BoolTy env) (hl : Unfolds env .ble) (hs : Unfolds env .sub) (b : Nat)
    (Γ : Ctx) : HasType env U Γ (modS b) (StepTy NatRef.nat) :=
  HasType.lam (natT hn Γ) (HasType.lam (natT hn _)
    (iteT hn hb (binBoolT hl rfl (litT hn _ b) (bvarT rfl rfl)) (binNatT hs rfl (bvarT rfl rfl) (litT hn _ b))
      (bvarT rfl rfl)))

theorem divS_ty (hn : NatTy env) (hb : BoolTy env) (hl : Unfolds env .ble) (hm : Unfolds env .mul) (a b : Nat)
    (Γ : Ctx) : HasType env U Γ (divS a b) (StepTy NatRef.nat) :=
  HasType.lam (natT hn Γ) (HasType.lam (natT hn _)
    (iteT hn hb (binBoolT hl rfl (binNatT hm rfl (succT hn (bvarT rfl rfl)) (litT hn _ b)) (litT hn _ a))
      (succT hn (bvarT rfl rfl)) (bvarT rfl rfl)))

theorem beqZ_ty (hn : NatTy env) (hb : BoolTy env) (Γ : Ctx) : HasType env U Γ NatRef.beqZ NatRef.nb :=
  HasType.lam (natT hn Γ) (recT hn (boolT hb) rfl (ttT hb _)
    (HasType.lam (natT hn _) (HasType.lam (boolT hb _) (ffT hb _))) (bvarT rfl rfl))

theorem bleZ_ty (hn : NatTy env) (hb : BoolTy env) (Γ : Ctx) : HasType env U Γ NatRef.bleZ NatRef.nb :=
  HasType.lam (natT hn Γ) (ttT hb _)

theorem cmpStep_ty (hn : NatTy env) (hb : BoolTy env) (Γ : Ctx) : HasType env U Γ NatRef.cmpStep (StepTy NatRef.nb) :=
  HasType.lam (natT hn Γ) (HasType.lam (nbT hn hb _) (HasType.lam (natT hn _)
    (recT hn (boolT hb) rfl (ffT hb _)
      (HasType.lam (natT hn _) (HasType.lam (boolT hb _) (HasType.app (bvarT rfl rfl) (bvarT rfl rfl))))
      (bvarT rfl rfl))))

theorem gcdZ_ty (hn : NatTy env) (Γ : Ctx) : HasType env U Γ NatRef.gcdZ NatRef.nnn :=
  HasType.lam (natT hn Γ) (HasType.lam (natT hn _) (bvarT rfl rfl))

theorem gcdStep_ty (hn : NatTy env) (hb : BoolTy env) (hbe : Unfolds env .beq) (hmo : Unfolds env .mod) (Γ : Ctx) :
    HasType env U Γ NatRef.gcdStep (StepTy NatRef.nnn) :=
  HasType.lam (natT hn Γ) (HasType.lam (nnnT hn _) (HasType.lam (natT hn _) (HasType.lam (natT hn _)
    (iteT hn hb (binBoolT hbe rfl (bvarT rfl rfl) (zeroT hn _)) (bvarT rfl rfl)
      (HasType.app (HasType.app (bvarT rfl rfl) (binNatT hmo rfl (bvarT rfl rfl) (bvarT rfl rfl))) (bvarT rfl rfl))))))

theorem log2Z_ty (hn : NatTy env) (Γ : Ctx) : HasType env U Γ NatRef.log2Z NatRef.nn :=
  HasType.lam (natT hn Γ) (zeroT hn _)

theorem log2Step_ty (hn : NatTy env) (hb : BoolTy env) (hl : Unfolds env .ble) (hd : Unfolds env .div) (Γ : Ctx) :
    HasType env U Γ NatRef.log2Step (StepTy NatRef.nn) :=
  HasType.lam (natT hn Γ) (HasType.lam (nnT hn _) (HasType.lam (natT hn _)
    (iteT hn hb (binBoolT hl rfl (twoT hn _) (bvarT rfl rfl))
      (succT hn (HasType.app (bvarT rfl rfl) (binNatT hd rfl (bvarT rfl rfl) (twoT hn _)))) (zeroT hn _))))

theorem bitZ_ty (hn : NatTy env) (Γ : Ctx) : HasType env U Γ NatRef.bitZ NatRef.nnn :=
  HasType.lam (natT hn Γ) (HasType.lam (natT hn _) (zeroT hn _))

/-- The operations the bitwise steps use. -/
structure BitOps (env : Env) : Prop where
  add : Unfolds env .add
  mul : Unfolds env .mul
  div : Unfolds env .div
  mod : Unfolds env .mod
  sub : Unfolds env .sub

theorem bitA_ty (hn : NatTy env) (o : BitOps env) {Γ : Ctx} (h1 : List.get? Γ 1 = .some (LocalDecl.mk NatRef.nat .none)) :
    HasType env U Γ NatRef.bitA NatRef.nat := binNatT o.mod rfl (bvarT rfl h1) (twoT hn _)

theorem bitB_ty (hn : NatTy env) (o : BitOps env) {Γ : Ctx} (h0 : List.get? Γ 0 = .some (LocalDecl.mk NatRef.nat .none)) :
    HasType env U Γ NatRef.bitB NatRef.nat := binNatT o.mod rfl (bvarT rfl h0) (twoT hn _)

theorem bitStep_ty (hn : NatTy env) (o : BitOps env) {bit : Expr}
    (hbit : ∀ (Δ : Ctx), HasType env U (LocalDecl.mk NatRef.nat .none :: LocalDecl.mk NatRef.nat .none ::
      LocalDecl.mk NatRef.nnn .none :: LocalDecl.mk NatRef.nat .none :: Δ) bit NatRef.nat) (Γ : Ctx) :
    HasType env U Γ (NatRef.bitStep bit) (StepTy NatRef.nnn) :=
  HasType.lam (natT hn Γ) (HasType.lam (nnnT hn _) (HasType.lam (natT hn _) (HasType.lam (natT hn _)
    (binNatT o.add rfl
      (binNatT o.mul rfl (twoT hn _)
        (HasType.app (HasType.app (bvarT rfl rfl) (binNatT o.div rfl (bvarT rfl rfl) (twoT hn _)))
          (binNatT o.div rfl (bvarT rfl rfl) (twoT hn _))))
      (hbit Γ)))))

theorem landBit_ty (hn : NatTy env) (o : BitOps env) (Δ : Ctx) :
    HasType env U (LocalDecl.mk NatRef.nat .none :: LocalDecl.mk NatRef.nat .none ::
      LocalDecl.mk NatRef.nnn .none :: LocalDecl.mk NatRef.nat .none :: Δ) NatRef.landBit NatRef.nat :=
  binNatT o.mul rfl (bitA_ty hn o rfl) (bitB_ty hn o rfl)

theorem lorBit_ty (hn : NatTy env) (o : BitOps env) (Δ : Ctx) :
    HasType env U (LocalDecl.mk NatRef.nat .none :: LocalDecl.mk NatRef.nat .none ::
      LocalDecl.mk NatRef.nnn .none :: LocalDecl.mk NatRef.nat .none :: Δ) NatRef.lorBit NatRef.nat :=
  binNatT o.sub rfl (binNatT o.add rfl (bitA_ty hn o rfl) (bitB_ty hn o rfl))
    (binNatT o.mul rfl (bitA_ty hn o rfl) (bitB_ty hn o rfl))

theorem xorBit_ty (hn : NatTy env) (o : BitOps env) (Δ : Ctx) :
    HasType env U (LocalDecl.mk NatRef.nat .none :: LocalDecl.mk NatRef.nat .none ::
      LocalDecl.mk NatRef.nnn .none :: LocalDecl.mk NatRef.nat .none :: Δ) NatRef.xorBit NatRef.nat :=
  binNatT o.mod rfl (binNatT o.add rfl (bitA_ty hn o rfl) (bitB_ty hn o rfl)) (twoT hn _)

end

/-! ## The sixteen operations

Each lemma states the operation on arguments that are definitionally
literals. The loops are proved by induction on their counter, generalizing
the other arguments of a loop that carries a function. -/

section
variable {env : Env} {U : Nat} {Γ : Ctx}

theorem add_loop (hn : NatTy env) (a : Nat) :
    (k : Nat) → IsDefEq env U Γ (recM mNat (.lit a) addS (.lit k)) (.lit (Nat.add a k)) := by
  intro k
  induction k with
  | zero => exact natRec_zero hn (natT hn) rfl (litT hn Γ a) (addS_ty hn Γ)
  | succ k ih =>
    exact IsDefEq.trans (natRec_succ hn (natT hn) rfl (litT hn Γ a) (addS_ty hn Γ) k)
      (IsDefEq.trans (beta2 (litT hn Γ k) (recT hn (natT hn) rfl (litT hn Γ a) (addS_ty hn Γ) (litT hn Γ k)))
        (succ_lit hn.std ih))

theorem add_sound (hn : NatTy env) (h : Unfolds env .add)
    {x y : Expr} {a b : Nat} (hx : IsDefEq env U Γ x (.lit a)) (hy : IsDefEq env U Γ y (.lit b)) :
    IsDefEq env U Γ (NatRef.bin WK.natAdd x y) (.lit (Nat.add a b)) :=
  IsDefEq.trans (defeq_bin _ hx hy) (IsDefEq.trans (unfold2 h rfl (litT hn Γ a) (litT hn Γ b)) (add_loop hn a b))

theorem pred_sound (hn : NatTy env) (h : Unfolds env .pred)
    {x : Expr} {a : Nat} (hx : IsDefEq env U Γ x (.lit a)) :
    IsDefEq env U Γ (.app (.const WK.natPred .nil) x) (.lit (Nat.pred a)) := by
  have e1 : IsDefEq env U Γ (.app (.const WK.natPred .nil) x) (recM mNat NatRef.zero predS (.lit a)) :=
    IsDefEq.trans (defeq_arg _ hx) (IsDefEq.trans (defeq_fn _ (delta_op (op := .pred) h)) (IsDefEq.beta (litT hn Γ a)))
  cases a with
  | zero => exact IsDefEq.trans e1 (IsDefEq.trans (natRec_zero hn (natT hn) rfl (zeroT hn Γ) (predS_ty hn Γ))
      (zero_lit hn.std))
  | succ k => exact IsDefEq.trans e1 (IsDefEq.trans (natRec_succ hn (natT hn) rfl (zeroT hn Γ) (predS_ty hn Γ) k)
      (beta2 (litT hn Γ k) (recT hn (natT hn) rfl (zeroT hn Γ) (predS_ty hn Γ) (litT hn Γ k))))

theorem sub_sound (hn : NatTy env) (h : Unfolds env .sub)
    (hp : Unfolds env .pred) {x y : Expr} {a b : Nat} (hx : IsDefEq env U Γ x (.lit a))
    (hy : IsDefEq env U Γ y (.lit b)) :
    IsDefEq env U Γ (NatRef.bin WK.natSub x y) (.lit (Nat.sub a b)) := by
  have loop : (k : Nat) → IsDefEq env U Γ (recM mNat (.lit a) subS (.lit k)) (.lit (Nat.sub a k)) := by
    intro k
    induction k with
    | zero => exact natRec_zero hn (natT hn) rfl (litT hn Γ a) (subS_ty hn hp Γ)
    | succ k ih =>
      exact IsDefEq.trans (natRec_succ hn (natT hn) rfl (litT hn Γ a) (subS_ty hn hp Γ) k)
        (IsDefEq.trans (beta2 (litT hn Γ k) (recT hn (natT hn) rfl (litT hn Γ a) (subS_ty hn hp Γ) (litT hn Γ k)))
          (pred_sound hn hp ih))
  exact IsDefEq.trans (defeq_bin _ hx hy) (IsDefEq.trans (unfold2 h rfl (litT hn Γ a) (litT hn Γ b)) (loop b))

theorem mul_sound (hn : NatTy env) (h : Unfolds env .mul)
    (ha : Unfolds env .add) {x y : Expr} {a b : Nat} (hx : IsDefEq env U Γ x (.lit a))
    (hy : IsDefEq env U Γ y (.lit b)) :
    IsDefEq env U Γ (NatRef.bin WK.natMul x y) (.lit (Nat.mul a b)) := by
  have loop : (k : Nat) → IsDefEq env U Γ (recM mNat NatRef.zero (mulS a) (.lit k)) (.lit (Nat.mul a k)) := by
    intro k
    induction k with
    | zero => exact IsDefEq.trans (natRec_zero hn (natT hn) rfl (zeroT hn Γ) (mulS_ty hn ha a Γ)) (zero_lit hn.std)
    | succ k ih =>
      exact IsDefEq.trans (natRec_succ hn (natT hn) rfl (zeroT hn Γ) (mulS_ty hn ha a Γ) k)
        (IsDefEq.trans (beta2 (litT hn Γ k) (recT hn (natT hn) rfl (zeroT hn Γ) (mulS_ty hn ha a Γ) (litT hn Γ k)))
          (add_sound hn ha ih (IsDefEq.refl _)))
  exact IsDefEq.trans (defeq_bin _ hx hy) (IsDefEq.trans (unfold2 h rfl (litT hn Γ a) (litT hn Γ b)) (loop b))

theorem pow_sound (hn : NatTy env) (h : Unfolds env .pow)
    (hm : Unfolds env .mul) (ha : Unfolds env .add) {x y : Expr} {a b : Nat} (hx : IsDefEq env U Γ x (.lit a))
    (hy : IsDefEq env U Γ y (.lit b)) :
    IsDefEq env U Γ (NatRef.bin WK.natPow x y) (.lit (Nat.pow a b)) := by
  have loop : (k : Nat) → IsDefEq env U Γ (recM mNat (NatRef.succ NatRef.zero) (powS a) (.lit k))
      (.lit (Nat.pow a k)) := by
    intro k
    induction k with
    | zero =>
      exact IsDefEq.trans (natRec_zero hn (natT hn) rfl (succT hn (zeroT hn Γ)) (powS_ty hn hm a Γ))
        (succ_lit hn.std (zero_lit hn.std))
    | succ k ih =>
      exact IsDefEq.trans (natRec_succ hn (natT hn) rfl (succT hn (zeroT hn Γ)) (powS_ty hn hm a Γ) k)
        (IsDefEq.trans
          (beta2 (litT hn Γ k) (recT hn (natT hn) rfl (succT hn (zeroT hn Γ)) (powS_ty hn hm a Γ) (litT hn Γ k)))
          (mul_sound hn hm ha ih (IsDefEq.refl _)))
  exact IsDefEq.trans (defeq_bin _ hx hy) (IsDefEq.trans (unfold2 h rfl (litT hn Γ a) (litT hn Γ b)) (loop b))

/-- The minor `fun m _ => ih m` of the inner loop of `beq` and `ble`, for `ih : Nat → Bool`. -/
theorem cmpInner_ty (hn : NatTy env) (hb : BoolTy env) {R : Expr} (hR : ∀ (Δ : Ctx), HasType env U Δ R NatRef.nb) :
    HasType env U Γ (.lam NatRef.nat (.lam NatRef.bool (.app R (.bvar 1)))) (StepTy NatRef.bool) :=
  HasType.lam (natT hn Γ) (HasType.lam (boolT hb _) (HasType.app (hR _) (bvarT rfl rfl)))

/-- The loop of `beq` and `ble` (they differ in the base case `z`). -/
theorem cmp_loop (hn : NatTy env) (hb : BoolTy env) {z : Expr} {f : Nat → Nat → Bool}
    (hz : ∀ (Δ : Ctx), HasType env U Δ z NatRef.nb) (hzc : Expr.closedN 0 z = true)
    (h0 : ∀ (m : Nat), IsDefEq env U Γ (.app (recM mNB z NatRef.cmpStep (.lit 0)) (.lit m)) (NatRef.boolLit (f 0 m)))
    (hk : ∀ (k : Nat), f (k + 1) 0 = false) (hs : ∀ (k m : Nat), f (k + 1) (m + 1) = f k m) :
    (k m : Nat) → IsDefEq env U Γ (.app (recM mNB z NatRef.cmpStep (.lit k)) (.lit m)) (NatRef.boolLit (f k m)) := by
  have hR : ∀ (k : Nat) (Δ : Ctx), HasType env U Δ (recM mNB z NatRef.cmpStep (.lit k)) NatRef.nb :=
    fun k Δ => recT hn (nbT hn hb) rfl (hz Δ) (cmpStep_ty hn hb Δ) (litT hn Δ k)
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    intro m
    have hRc : Expr.closedN 0 (recM mNB z NatRef.cmpStep (.lit k)) = true := by
      show ((Expr.closedN 0 z && true) && true) = true
      rw [hzc]
      rfl
    have e0 := beta3 (B := NatRef.nb) (C := NatRef.nat)
      (b := NatRef.rec NatRef.bool NatRef.ff (.lam NatRef.nat (.lam NatRef.bool (.app (.bvar 3) (.bvar 1)))) (.bvar 0))
      (litT hn Γ k) (hR k Γ) (litT hn Γ m)
    have q : Expr.inst (Expr.instN (recM mNB z NatRef.cmpStep (.lit k)) 1 (Expr.instN (.lit k) 2
        (NatRef.rec NatRef.bool NatRef.ff (.lam NatRef.nat (.lam NatRef.bool (.app (.bvar 3) (.bvar 1)))) (.bvar 0))))
        (.lit m) =
        recM (.lam NatRef.nat NatRef.bool) NatRef.ff
          (.lam NatRef.nat (.lam NatRef.bool (.app (recM mNB z NatRef.cmpStep (.lit k)) (.bvar 1)))) (.lit m) := by
      show recM (.lam NatRef.nat NatRef.bool) NatRef.ff
          (.lam NatRef.nat (.lam NatRef.bool (.app (Expr.instN (.lit m) 2
            (Expr.liftN 3 0 (recM mNB z NatRef.cmpStep (.lit k)))) (.bvar 1)))) (.lit m) = _
      rw [Expr.liftN_closed 3 _ 0 0 hRc (Nat.le_refl 0), Expr.instN_closed (.lit m) _ 0 2 hRc (Nat.zero_le 2)]
    rw [q] at e0
    have e1 : IsDefEq env U Γ (.app (recM mNB z NatRef.cmpStep (.lit (k + 1))) (.lit m))
        (recM (.lam NatRef.nat NatRef.bool) NatRef.ff
          (.lam NatRef.nat (.lam NatRef.bool (.app (recM mNB z NatRef.cmpStep (.lit k)) (.bvar 1))))
          (.lit m)) :=
      IsDefEq.trans (defeq_fn _ (natRec_succ hn (nbT hn hb) rfl (hz Γ) (cmpStep_ty hn hb Γ) k)) e0
    have hi := cmpInner_ty (Γ := Γ) hn hb (hR k)
    cases m with
    | zero =>
      rw [hk k]
      exact IsDefEq.trans e1 (natRec_zero hn (boolT hb) rfl (ffT hb Γ) hi)
    | succ m =>
      rw [hs k m]
      have e2 := beta2 (A := NatRef.nat) (B := NatRef.bool) (b := .app (recM mNB z NatRef.cmpStep (.lit k)) (.bvar 1))
        (litT hn Γ m) (recT hn (boolT hb) rfl (ffT hb Γ) hi (litT hn Γ m))
      have q2 : Expr.inst (Expr.instN (.lit m) 1 (.app (recM mNB z NatRef.cmpStep (.lit k)) (.bvar 1)))
          (NatRef.rec NatRef.bool NatRef.ff
            (.lam NatRef.nat (.lam NatRef.bool (.app (recM mNB z NatRef.cmpStep (.lit k)) (.bvar 1)))) (.lit m)) =
          .app (recM mNB z NatRef.cmpStep (.lit k)) (.lit m) := by
        show Expr.app (Expr.instN (NatRef.rec NatRef.bool NatRef.ff
            (.lam NatRef.nat (.lam NatRef.bool (.app (recM mNB z NatRef.cmpStep (.lit k)) (.bvar 1)))) (.lit m)) 0
          (Expr.instN (.lit m) 1 (recM mNB z NatRef.cmpStep (.lit k)))) (.lit m) = _
        rw [Expr.instN_closed (.lit m) _ 0 1 hRc (Nat.zero_le 1), Expr.instN_closed _ _ 0 0 hRc (Nat.le_refl 0)]
      rw [q2] at e2
      exact IsDefEq.trans e1 (IsDefEq.trans (natRec_succ hn (boolT hb) rfl (ffT hb Γ) hi m)
        (IsDefEq.trans e2 (ih m)))

theorem beq_sound (hn : NatTy env) (hb : BoolTy env) (h : Unfolds env .beq)
    {x y : Expr} {a b : Nat} (hx : IsDefEq env U Γ x (.lit a)) (hy : IsDefEq env U Γ y (.lit b)) :
    IsDefEq env U Γ (NatRef.bin WK.natBeq x y) (NatRef.boolLit (Nat.beq a b)) := by
  have h0 : ∀ (m : Nat), IsDefEq env U Γ (.app (recM mNB NatRef.beqZ NatRef.cmpStep (.lit 0)) (.lit m))
      (NatRef.boolLit (Nat.beq 0 m)) := by
    intro m
    have hs : HasType env U Γ (.lam NatRef.nat (.lam NatRef.bool NatRef.ff)) (StepTy NatRef.bool) :=
      HasType.lam (natT hn Γ) (HasType.lam (boolT hb _) (ffT hb _))
    have e1 : IsDefEq env U Γ (.app (recM mNB NatRef.beqZ NatRef.cmpStep (.lit 0)) (.lit m))
        (recM (.lam NatRef.nat NatRef.bool) NatRef.tt (.lam NatRef.nat (.lam NatRef.bool NatRef.ff)) (.lit m)) :=
      IsDefEq.trans (defeq_fn _ (natRec_zero hn (nbT hn hb) rfl (beqZ_ty hn hb Γ) (cmpStep_ty hn hb Γ)))
        (IsDefEq.beta (litT hn Γ m))
    cases m with
    | zero => exact IsDefEq.trans e1 (natRec_zero hn (boolT hb) rfl (ttT hb Γ) hs)
    | succ m => exact IsDefEq.trans e1 (IsDefEq.trans (natRec_succ hn (boolT hb) rfl (ttT hb Γ) hs m)
        (beta2 (litT hn Γ m) (recT hn (boolT hb) rfl (ttT hb Γ) hs (litT hn Γ m))))
  have loop := cmp_loop (f := Nat.beq) hn hb (beqZ_ty hn hb) rfl h0 (fun _ => rfl) (fun _ _ => rfl)
  exact IsDefEq.trans (defeq_bin _ hx hy) (IsDefEq.trans (unfold2 h rfl (litT hn Γ a) (litT hn Γ b)) (loop a b))

theorem ble_sound (hn : NatTy env) (hb : BoolTy env) (h : Unfolds env .ble)
    {x y : Expr} {a b : Nat} (hx : IsDefEq env U Γ x (.lit a)) (hy : IsDefEq env U Γ y (.lit b)) :
    IsDefEq env U Γ (NatRef.bin WK.natBle x y) (NatRef.boolLit (Nat.ble a b)) := by
  have h0 : ∀ (m : Nat), IsDefEq env U Γ (.app (recM mNB NatRef.bleZ NatRef.cmpStep (.lit 0)) (.lit m))
      (NatRef.boolLit (Nat.ble 0 m)) := fun m =>
    IsDefEq.trans (defeq_fn _ (natRec_zero hn (nbT hn hb) rfl (bleZ_ty hn hb Γ) (cmpStep_ty hn hb Γ)))
      (IsDefEq.beta (litT hn Γ m))
  have loop := cmp_loop (f := Nat.ble) hn hb (bleZ_ty hn hb) rfl h0 (fun _ => rfl) (fun _ _ => rfl)
  exact IsDefEq.trans (defeq_bin _ hx hy) (IsDefEq.trans (unfold2 h rfl (litT hn Γ a) (litT hn Γ b)) (loop a b))

/-- The loop of `Nat.mod a b` after `k` steps (the Prelude's definition). -/
def modLoop (a b k : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) a
    (fun (_ : Nat) (r : Nat) => Bool.rec (motive := fun _ => Nat) r (Nat.sub r b) (Nat.ble b r)) k

theorem mod_sound (hn : NatTy env) (hb : BoolTy env)
    (h : Unfolds env .mod) (hl : Unfolds env .ble) (hs : Unfolds env .sub) (hp : Unfolds env .pred)
    {x y : Expr} {a b : Nat} (hx : IsDefEq env U Γ x (.lit a)) (hy : IsDefEq env U Γ y (.lit b)) :
    IsDefEq env U Γ (NatRef.bin WK.natMod x y) (.lit (Nat.mod a b)) := by
  have hS := modS_ty (U := U) hn hb hl hs b Γ
  have hR : ∀ (k : Nat), HasType env U Γ (recM mNat (.lit a) (modS b) (.lit k)) NatRef.nat :=
    fun k => recT hn (natT hn) rfl (litT hn Γ a) hS (litT hn Γ k)
  have loop : (k : Nat) → IsDefEq env U Γ (recM mNat (.lit a) (modS b) (.lit k)) (.lit (modLoop a b k)) := by
    intro k
    induction k with
    | zero => exact natRec_zero hn (natT hn) rfl (litT hn Γ a) hS
    | succ k ih =>
      have e1 : IsDefEq env U Γ (recM mNat (.lit a) (modS b) (.lit (k + 1)))
          (NatRef.ite (NatRef.bin WK.natBle (.lit b) (recM mNat (.lit a) (modS b) (.lit k)))
            (NatRef.bin WK.natSub (recM mNat (.lit a) (modS b) (.lit k)) (.lit b))
            (recM mNat (.lit a) (modS b) (.lit k))) :=
        IsDefEq.trans (natRec_succ hn (natT hn) rfl (litT hn Γ a) hS k) (beta2 (litT hn Γ k) (hR k))
      have hc := ble_sound (U := U) (Γ := Γ) hn hb hl (IsDefEq.refl (.lit b)) ih
      have hsub : HasType env U Γ (NatRef.bin WK.natSub (recM mNat (.lit a) (modS b) (.lit k)) (.lit b)) NatRef.nat :=
        binNatT hs rfl (hR k) (litT hn Γ b)
      show IsDefEq env U Γ (recM mNat (.lit a) (modS b) (.lit (k + 1)))
        (.lit (Bool.rec (motive := fun _ => Nat) (modLoop a b k) (Nat.sub (modLoop a b k) b)
          (Nat.ble b (modLoop a b k))))
      cases hv : Nat.ble b (modLoop a b k) with
      | true =>
        rw [hv] at hc
        exact IsDefEq.trans e1 (IsDefEq.trans (ite_lit hn hb hc hsub (hR k)) (sub_sound hn hs hp ih (IsDefEq.refl _)))
      | false =>
        rw [hv] at hc
        exact IsDefEq.trans e1 (IsDefEq.trans (ite_lit hn hb hc hsub (hR k)) ih)
  exact IsDefEq.trans (defeq_bin _ hx hy) (IsDefEq.trans (unfold2 h rfl (litT hn Γ a) (litT hn Γ b)) (loop a))

/-- The loop of `Nat.div a b` after `k` steps (the Prelude's definition). -/
def divLoop (a b k : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) Nat.zero
    (fun (_ : Nat) (q : Nat) =>
      Bool.rec (motive := fun _ => Nat) q (Nat.succ q) (Nat.ble (Nat.mul (Nat.succ q) b) a)) k

theorem div_sound (hn : NatTy env) (hb : BoolTy env)
    (h : Unfolds env .div) (hbe : Unfolds env .beq) (hl : Unfolds env .ble) (hm : Unfolds env .mul)
    (ha : Unfolds env .add)
    {x y : Expr} {a b : Nat} (hx : IsDefEq env U Γ x (.lit a)) (hy : IsDefEq env U Γ y (.lit b)) :
    IsDefEq env U Γ (NatRef.bin WK.natDiv x y) (.lit (Nat.div a b)) := by
  have hS := divS_ty (U := U) hn hb hl hm a b Γ
  have hR : ∀ (k : Nat), HasType env U Γ (recM mNat NatRef.zero (divS a b) (.lit k)) NatRef.nat :=
    fun k => recT hn (natT hn) rfl (zeroT hn Γ) hS (litT hn Γ k)
  have loop : (k : Nat) → IsDefEq env U Γ (recM mNat NatRef.zero (divS a b) (.lit k)) (.lit (divLoop a b k)) := by
    intro k
    induction k with
    | zero => exact IsDefEq.trans (natRec_zero hn (natT hn) rfl (zeroT hn Γ) hS) (zero_lit hn.std)
    | succ k ih =>
      have e1 : IsDefEq env U Γ (recM mNat NatRef.zero (divS a b) (.lit (k + 1)))
          (NatRef.ite
            (NatRef.bin WK.natBle
              (NatRef.bin WK.natMul (NatRef.succ (recM mNat NatRef.zero (divS a b) (.lit k))) (.lit b)) (.lit a))
            (NatRef.succ (recM mNat NatRef.zero (divS a b) (.lit k)))
            (recM mNat NatRef.zero (divS a b) (.lit k))) :=
        IsDefEq.trans (natRec_succ hn (natT hn) rfl (zeroT hn Γ) hS k) (beta2 (litT hn Γ k) (hR k))
      have hsq : IsDefEq env U Γ (NatRef.succ (recM mNat NatRef.zero (divS a b) (.lit k)))
          (.lit (Nat.succ (divLoop a b k))) := succ_lit hn.std ih
      have hc : IsDefEq env U Γ
          (NatRef.bin WK.natBle
            (NatRef.bin WK.natMul (NatRef.succ (recM mNat NatRef.zero (divS a b) (.lit k))) (.lit b)) (.lit a))
          (NatRef.boolLit (Nat.ble (Nat.mul (Nat.succ (divLoop a b k)) b) a)) :=
        ble_sound hn hb hl (mul_sound hn hm ha hsq (IsDefEq.refl _)) (IsDefEq.refl _)
      show IsDefEq env U Γ (recM mNat NatRef.zero (divS a b) (.lit (k + 1)))
        (.lit (Bool.rec (motive := fun _ => Nat) (divLoop a b k) (Nat.succ (divLoop a b k))
          (Nat.ble (Nat.mul (Nat.succ (divLoop a b k)) b) a)))
      cases hv : Nat.ble (Nat.mul (Nat.succ (divLoop a b k)) b) a with
      | true =>
        rw [hv] at hc
        exact IsDefEq.trans e1 (IsDefEq.trans (ite_lit hn hb hc (succT hn (hR k)) (hR k)) hsq)
      | false =>
        rw [hv] at hc
        exact IsDefEq.trans e1 (IsDefEq.trans (ite_lit hn hb hc (succT hn (hR k)) (hR k)) ih)
  have e1 : IsDefEq env U Γ (NatRef.bin WK.natDiv x y)
      (NatRef.ite (NatRef.bin WK.natBeq (.lit b) NatRef.zero) NatRef.zero
        (recM mNat NatRef.zero (divS a b) (.lit a))) :=
    IsDefEq.trans (defeq_bin _ hx hy) (unfold2 h rfl (litT hn Γ a) (litT hn Γ b))
  have hc : IsDefEq env U Γ (NatRef.bin WK.natBeq (.lit b) NatRef.zero) (NatRef.boolLit (Nat.beq b Nat.zero)) :=
    beq_sound hn hb hbe (IsDefEq.refl _) (zero_lit hn.std)
  show IsDefEq env U Γ (NatRef.bin WK.natDiv x y)
    (.lit (Bool.rec (motive := fun _ => Nat) (divLoop a b a) Nat.zero (Nat.beq b Nat.zero)))
  cases hv : Nat.beq b Nat.zero with
  | true =>
    rw [hv] at hc
    exact IsDefEq.trans e1 (IsDefEq.trans (ite_lit hn hb hc (zeroT hn Γ) (hR a)) (zero_lit hn.std))
  | false =>
    rw [hv] at hc
    exact IsDefEq.trans e1 (IsDefEq.trans (ite_lit hn hb hc (zeroT hn Γ) (hR a)) (loop a))

/-- Every operation `div` uses. -/
structure DivDeps (env : Env) : Prop where
  nat : NatTy env
  bool : BoolTy env
  div : Unfolds env .div
  beq : Unfolds env .beq
  ble : Unfolds env .ble
  mul : Unfolds env .mul
  add : Unfolds env .add

/-- Every operation `mod` uses. -/
structure ModDeps (env : Env) : Prop where
  nat : NatTy env
  bool : BoolTy env
  mod : Unfolds env .mod
  ble : Unfolds env .ble
  sub : Unfolds env .sub
  pred : Unfolds env .pred

theorem div_sound' (d : DivDeps env) {x y : Expr} {a b : Nat} (hx : IsDefEq env U Γ x (.lit a))
    (hy : IsDefEq env U Γ y (.lit b)) : IsDefEq env U Γ (NatRef.bin WK.natDiv x y) (.lit (Nat.div a b)) :=
  div_sound d.nat d.bool d.div d.beq d.ble d.mul d.add hx hy

theorem mod_sound' (d : ModDeps env) {x y : Expr} {a b : Nat} (hx : IsDefEq env U Γ x (.lit a))
    (hy : IsDefEq env U Γ y (.lit b)) : IsDefEq env U Γ (NatRef.bin WK.natMod x y) (.lit (Nat.mod a b)) :=
  mod_sound d.nat d.bool d.mod d.ble d.sub d.pred hx hy

/-- The loop of `Nat.gcd` after `k` steps (the Prelude's definition). -/
def gcdLoop (k : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun (_ : Nat) (y : Nat) => y)
    (fun (_ : Nat) (g : Nat → Nat → Nat) (x : Nat) (y : Nat) =>
      Bool.rec (motive := fun _ => Nat) (g (Nat.mod y x) x) y (Nat.beq x Nat.zero)) k

theorem gcd_sound (dm : ModDeps env) (h : Unfolds env .gcd) (hbe : Unfolds env .beq)
    {x y : Expr} {a b : Nat} (hx : IsDefEq env U Γ x (.lit a)) (hy : IsDefEq env U Γ y (.lit b)) :
    IsDefEq env U Γ (NatRef.bin WK.natGcd x y) (.lit (Nat.gcd a b)) := by
  have hn := dm.nat
  have hb := dm.bool
  have hS := gcdStep_ty (U := U) hn hb hbe dm.mod Γ
  have hZ := gcdZ_ty (U := U) hn Γ
  have hR : ∀ (k : Nat), HasType env U Γ (recM mNNN NatRef.gcdZ NatRef.gcdStep (.lit k)) NatRef.nnn :=
    fun k => recT hn (nnnT hn) rfl hZ hS (litT hn Γ k)
  have loop : (k x y : Nat) → IsDefEq env U Γ
      (Expr.apps (recM mNNN NatRef.gcdZ NatRef.gcdStep (.lit k)) (.cons (.lit x) (.cons (.lit y) .nil)))
      (.lit (gcdLoop k x y)) := by
    intro k
    induction k with
    | zero =>
      intro x y
      exact IsDefEq.trans (defeq_apps_fn _ (natRec_zero hn (nnnT hn) rfl hZ hS)) (beta2 (litT hn Γ x) (litT hn Γ y))
    | succ k ih =>
      intro x y
      have e1 : IsDefEq env U Γ
          (Expr.apps (recM mNNN NatRef.gcdZ NatRef.gcdStep (.lit (k + 1))) (.cons (.lit x) (.cons (.lit y) .nil)))
          (NatRef.ite (NatRef.bin WK.natBeq (.lit x) NatRef.zero) (.lit y)
            (Expr.apps (recM mNNN NatRef.gcdZ NatRef.gcdStep (.lit k))
              (.cons (NatRef.bin WK.natMod (.lit y) (.lit x)) (.cons (.lit x) .nil)))) :=
        IsDefEq.trans (defeq_apps_fn _ (natRec_succ hn (nnnT hn) rfl hZ hS k))
          (beta4 (litT hn Γ k) (hR k) (litT hn Γ x) (litT hn Γ y))
      have hc : IsDefEq env U Γ (NatRef.bin WK.natBeq (.lit x) NatRef.zero) (NatRef.boolLit (Nat.beq x Nat.zero)) :=
        beq_sound hn hb hbe (IsDefEq.refl _) (zero_lit hn.std)
      have hg : HasType env U Γ (Expr.apps (recM mNNN NatRef.gcdZ NatRef.gcdStep (.lit k))
          (.cons (NatRef.bin WK.natMod (.lit y) (.lit x)) (.cons (.lit x) .nil))) NatRef.nat :=
        HasType.app (HasType.app (hR k) (binNatT dm.mod rfl (litT hn Γ y) (litT hn Γ x))) (litT hn Γ x)
      show IsDefEq env U Γ
        (Expr.apps (recM mNNN NatRef.gcdZ NatRef.gcdStep (.lit (k + 1))) (.cons (.lit x) (.cons (.lit y) .nil)))
        (.lit (Bool.rec (motive := fun _ => Nat) (gcdLoop k (Nat.mod y x) x) y (Nat.beq x Nat.zero)))
      cases hv : Nat.beq x Nat.zero with
      | true =>
        rw [hv] at hc
        exact IsDefEq.trans e1 (ite_lit hn hb hc (litT hn Γ y) hg)
      | false =>
        rw [hv] at hc
        have e2 : IsDefEq env U Γ
            (Expr.apps (recM mNNN NatRef.gcdZ NatRef.gcdStep (.lit k))
              (.cons (NatRef.bin WK.natMod (.lit y) (.lit x)) (.cons (.lit x) .nil)))
            (.lit (gcdLoop k (Nat.mod y x) x)) :=
          IsDefEq.trans (defeq_fn _ (defeq_arg _ (mod_sound' dm (IsDefEq.refl _) (IsDefEq.refl _)))) (ih _ _)
        exact IsDefEq.trans e1 (IsDefEq.trans (ite_lit hn hb hc (litT hn Γ y) hg) e2)
  exact IsDefEq.trans (defeq_bin _ hx hy) (IsDefEq.trans (unfold2 h rfl (litT hn Γ a) (litT hn Γ b)) (loop a a b))

/-- The loop of `Nat.log2` after `k` steps (the Prelude's definition). -/
def log2Loop (k : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun (_ : Nat) => Nat.zero)
    (fun (_ : Nat) (l : Nat → Nat) (x : Nat) =>
      Bool.rec (motive := fun _ => Nat) Nat.zero (Nat.succ (l (Nat.div x (Nat.succ (Nat.succ Nat.zero)))))
        (Nat.ble (Nat.succ (Nat.succ Nat.zero)) x)) k

theorem log2_sound (dd : DivDeps env) (h : Unfolds env .log2)
    {x : Expr} {a : Nat} (hx : IsDefEq env U Γ x (.lit a)) :
    IsDefEq env U Γ (.app (.const WK.natLog2 .nil) x) (.lit (Nat.log2 a)) := by
  have hn := dd.nat
  have hb := dd.bool
  have hS := log2Step_ty (U := U) hn hb dd.ble dd.div Γ
  have hZ := log2Z_ty (U := U) hn Γ
  have hR : ∀ (k : Nat), HasType env U Γ (recM mNN NatRef.log2Z NatRef.log2Step (.lit k)) NatRef.nn :=
    fun k => recT hn (nnT hn) rfl hZ hS (litT hn Γ k)
  have loop : (k x : Nat) → IsDefEq env U Γ (.app (recM mNN NatRef.log2Z NatRef.log2Step (.lit k)) (.lit x))
      (.lit (log2Loop k x)) := by
    intro k
    induction k with
    | zero =>
      intro x
      exact IsDefEq.trans (defeq_fn _ (natRec_zero hn (nnT hn) rfl hZ hS))
        (IsDefEq.trans (IsDefEq.beta (litT hn Γ x)) (zero_lit hn.std))
    | succ k ih =>
      intro x
      have e1 : IsDefEq env U Γ (.app (recM mNN NatRef.log2Z NatRef.log2Step (.lit (k + 1))) (.lit x))
          (NatRef.ite (NatRef.bin WK.natBle NatRef.two (.lit x))
            (NatRef.succ (.app (recM mNN NatRef.log2Z NatRef.log2Step (.lit k))
              (NatRef.bin WK.natDiv (.lit x) NatRef.two)))
            NatRef.zero) :=
        IsDefEq.trans (defeq_fn _ (natRec_succ hn (nnT hn) rfl hZ hS k))
          (beta3 (litT hn Γ k) (hR k) (litT hn Γ x))
      have hc : IsDefEq env U Γ (NatRef.bin WK.natBle NatRef.two (.lit x))
          (NatRef.boolLit (Nat.ble (Nat.succ (Nat.succ Nat.zero)) x)) :=
        ble_sound hn hb dd.ble (two_lit hn.std) (IsDefEq.refl _)
      have ht : HasType env U Γ (NatRef.succ (.app (recM mNN NatRef.log2Z NatRef.log2Step (.lit k))
          (NatRef.bin WK.natDiv (.lit x) NatRef.two))) NatRef.nat :=
        succT hn (HasType.app (hR k) (binNatT dd.div rfl (litT hn Γ x) (twoT hn Γ)))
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
          succ_lit hn.std (IsDefEq.trans (defeq_arg _ (div_sound' dd (IsDefEq.refl _) (two_lit hn.std))) (ih _))
        exact IsDefEq.trans e1 (IsDefEq.trans (ite_lit hn hb hc ht (zeroT hn Γ)) e2)
      | false =>
        rw [hv] at hc
        exact IsDefEq.trans e1 (IsDefEq.trans (ite_lit hn hb hc ht (zeroT hn Γ)) (zero_lit hn.std))
  exact IsDefEq.trans (defeq_arg _ hx)
    (IsDefEq.trans (defeq_fn _ (delta_op (op := .log2) h)) (IsDefEq.trans (IsDefEq.beta (litT hn Γ a)) (loop a a)))

/-- Every operation the bitwise operations use. -/
structure BitDeps (env : Env) : Prop where
  div : DivDeps env
  mod : ModDeps env

theorem BitDeps.ops (bd : BitDeps env) : BitOps env :=
  BitOps.mk bd.div.add bd.div.mul bd.div.div bd.mod.mod bd.mod.sub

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
  have hn := dd.nat
  have hS := bitStep_ty (U := U) hn bd.ops (landBit_ty hn bd.ops) Γ
  have hZ := bitZ_ty (U := U) hn Γ
  have hR : ∀ (k : Nat), HasType env U Γ (recM mNNN NatRef.bitZ (NatRef.bitStep NatRef.landBit) (.lit k)) NatRef.nnn :=
    fun k => recT hn (nnnT hn) rfl hZ hS (litT hn Γ k)
  have loop : (k x y : Nat) → IsDefEq env U Γ
      (Expr.apps (recM mNNN NatRef.bitZ (NatRef.bitStep NatRef.landBit) (.lit k)) (.cons (.lit x) (.cons (.lit y) .nil)))
      (.lit (landLoop k x y)) := by
    intro k
    induction k with
    | zero =>
      intro x y
      exact IsDefEq.trans (defeq_apps_fn _ (natRec_zero hn (nnnT hn) rfl hZ hS))
        (IsDefEq.trans (beta2 (litT hn Γ x) (litT hn Γ y)) (zero_lit hn.std))
    | succ k ih =>
      intro x y
      have e1 : IsDefEq env U Γ
          (Expr.apps (recM mNNN NatRef.bitZ (NatRef.bitStep NatRef.landBit) (.lit (k + 1))) (.cons (.lit x) (.cons (.lit y) .nil)))
          (NatRef.bin WK.natAdd
            (NatRef.bin WK.natMul NatRef.two
              (Expr.apps (recM mNNN NatRef.bitZ (NatRef.bitStep NatRef.landBit) (.lit k))
                (.cons (NatRef.bin WK.natDiv (.lit x) NatRef.two) (.cons (NatRef.bin WK.natDiv (.lit y) NatRef.two) .nil))))
            (NatRef.bin WK.natMul (NatRef.bin WK.natMod (.lit x) NatRef.two) (NatRef.bin WK.natMod (.lit y) NatRef.two))) :=
        IsDefEq.trans (defeq_apps_fn _ (natRec_succ hn (nnnT hn) rfl hZ hS k))
          (beta4 (litT hn Γ k) (hR k) (litT hn Γ x) (litT hn Γ y))
      have hmx : IsDefEq env U Γ (NatRef.bin WK.natMod (.lit x) NatRef.two)
          (.lit (Nat.mod x (Nat.succ (Nat.succ Nat.zero)))) := mod_sound' dm (IsDefEq.refl _) (two_lit hn.std)
      have hmy : IsDefEq env U Γ (NatRef.bin WK.natMod (.lit y) NatRef.two)
          (.lit (Nat.mod y (Nat.succ (Nat.succ Nat.zero)))) := mod_sound' dm (IsDefEq.refl _) (two_lit hn.std)
      have hr : IsDefEq env U Γ
          (Expr.apps (recM mNNN NatRef.bitZ (NatRef.bitStep NatRef.landBit) (.lit k))
            (.cons (NatRef.bin WK.natDiv (.lit x) NatRef.two) (.cons (NatRef.bin WK.natDiv (.lit y) NatRef.two) .nil)))
          (.lit (landLoop k (Nat.div x (Nat.succ (Nat.succ Nat.zero))) (Nat.div y (Nat.succ (Nat.succ Nat.zero))))) :=
        IsDefEq.trans
          (IsDefEq.app (defeq_arg _ (div_sound' dd (IsDefEq.refl _) (two_lit hn.std))) (div_sound' dd (IsDefEq.refl _) (two_lit hn.std)))
          (ih _ _)
      exact IsDefEq.trans e1 (add_sound hn dd.add (mul_sound hn dd.mul dd.add (two_lit hn.std) hr)
        (mul_sound hn dd.mul dd.add hmx hmy))
  have e1 : IsDefEq env U Γ (NatRef.bin WK.natLand x y)
      (Expr.apps (recM mNNN NatRef.bitZ (NatRef.bitStep NatRef.landBit) (NatRef.bin WK.natAdd (.lit a) (.lit b)))
        (.cons (.lit a) (.cons (.lit b) .nil))) :=
    IsDefEq.trans (defeq_bin _ hx hy) (unfold2 h rfl (litT hn Γ a) (litT hn Γ b))
  exact IsDefEq.trans e1 (IsDefEq.trans
    (defeq_apps_fn _ (defeq_arg _ (add_sound hn dd.add (IsDefEq.refl _) (IsDefEq.refl _)))) (loop _ a b))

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
  have hn := dd.nat
  have hS := bitStep_ty (U := U) hn bd.ops (lorBit_ty hn bd.ops) Γ
  have hZ := bitZ_ty (U := U) hn Γ
  have hR : ∀ (k : Nat), HasType env U Γ (recM mNNN NatRef.bitZ (NatRef.bitStep NatRef.lorBit) (.lit k)) NatRef.nnn :=
    fun k => recT hn (nnnT hn) rfl hZ hS (litT hn Γ k)
  have loop : (k x y : Nat) → IsDefEq env U Γ
      (Expr.apps (recM mNNN NatRef.bitZ (NatRef.bitStep NatRef.lorBit) (.lit k)) (.cons (.lit x) (.cons (.lit y) .nil)))
      (.lit (lorLoop k x y)) := by
    intro k
    induction k with
    | zero =>
      intro x y
      exact IsDefEq.trans (defeq_apps_fn _ (natRec_zero hn (nnnT hn) rfl hZ hS))
        (IsDefEq.trans (beta2 (litT hn Γ x) (litT hn Γ y)) (zero_lit hn.std))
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
        IsDefEq.trans (defeq_apps_fn _ (natRec_succ hn (nnnT hn) rfl hZ hS k))
          (beta4 (litT hn Γ k) (hR k) (litT hn Γ x) (litT hn Γ y))
      have hmx : IsDefEq env U Γ (NatRef.bin WK.natMod (.lit x) NatRef.two)
          (.lit (Nat.mod x (Nat.succ (Nat.succ Nat.zero)))) := mod_sound' dm (IsDefEq.refl _) (two_lit hn.std)
      have hmy : IsDefEq env U Γ (NatRef.bin WK.natMod (.lit y) NatRef.two)
          (.lit (Nat.mod y (Nat.succ (Nat.succ Nat.zero)))) := mod_sound' dm (IsDefEq.refl _) (two_lit hn.std)
      have hr : IsDefEq env U Γ
          (Expr.apps (recM mNNN NatRef.bitZ (NatRef.bitStep NatRef.lorBit) (.lit k))
            (.cons (NatRef.bin WK.natDiv (.lit x) NatRef.two) (.cons (NatRef.bin WK.natDiv (.lit y) NatRef.two) .nil)))
          (.lit (lorLoop k (Nat.div x (Nat.succ (Nat.succ Nat.zero))) (Nat.div y (Nat.succ (Nat.succ Nat.zero))))) :=
        IsDefEq.trans
          (IsDefEq.app (defeq_arg _ (div_sound' dd (IsDefEq.refl _) (two_lit hn.std))) (div_sound' dd (IsDefEq.refl _) (two_lit hn.std)))
          (ih _ _)
      exact IsDefEq.trans e1 (add_sound hn dd.add (mul_sound hn dd.mul dd.add (two_lit hn.std) hr)
        (sub_sound hn dm.sub dm.pred (add_sound hn dd.add hmx hmy) (mul_sound hn dd.mul dd.add hmx hmy)))
  have e1 : IsDefEq env U Γ (NatRef.bin WK.natLor x y)
      (Expr.apps (recM mNNN NatRef.bitZ (NatRef.bitStep NatRef.lorBit) (NatRef.bin WK.natAdd (.lit a) (.lit b)))
        (.cons (.lit a) (.cons (.lit b) .nil))) :=
    IsDefEq.trans (defeq_bin _ hx hy) (unfold2 h rfl (litT hn Γ a) (litT hn Γ b))
  exact IsDefEq.trans e1 (IsDefEq.trans
    (defeq_apps_fn _ (defeq_arg _ (add_sound hn dd.add (IsDefEq.refl _) (IsDefEq.refl _)))) (loop _ a b))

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
  have hn := dd.nat
  have hS := bitStep_ty (U := U) hn bd.ops (xorBit_ty hn bd.ops) Γ
  have hZ := bitZ_ty (U := U) hn Γ
  have hR : ∀ (k : Nat), HasType env U Γ (recM mNNN NatRef.bitZ (NatRef.bitStep NatRef.xorBit) (.lit k)) NatRef.nnn :=
    fun k => recT hn (nnnT hn) rfl hZ hS (litT hn Γ k)
  have loop : (k x y : Nat) → IsDefEq env U Γ
      (Expr.apps (recM mNNN NatRef.bitZ (NatRef.bitStep NatRef.xorBit) (.lit k)) (.cons (.lit x) (.cons (.lit y) .nil)))
      (.lit (xorLoop k x y)) := by
    intro k
    induction k with
    | zero =>
      intro x y
      exact IsDefEq.trans (defeq_apps_fn _ (natRec_zero hn (nnnT hn) rfl hZ hS))
        (IsDefEq.trans (beta2 (litT hn Γ x) (litT hn Γ y)) (zero_lit hn.std))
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
        IsDefEq.trans (defeq_apps_fn _ (natRec_succ hn (nnnT hn) rfl hZ hS k))
          (beta4 (litT hn Γ k) (hR k) (litT hn Γ x) (litT hn Γ y))
      have hmx : IsDefEq env U Γ (NatRef.bin WK.natMod (.lit x) NatRef.two)
          (.lit (Nat.mod x (Nat.succ (Nat.succ Nat.zero)))) := mod_sound' dm (IsDefEq.refl _) (two_lit hn.std)
      have hmy : IsDefEq env U Γ (NatRef.bin WK.natMod (.lit y) NatRef.two)
          (.lit (Nat.mod y (Nat.succ (Nat.succ Nat.zero)))) := mod_sound' dm (IsDefEq.refl _) (two_lit hn.std)
      have hr : IsDefEq env U Γ
          (Expr.apps (recM mNNN NatRef.bitZ (NatRef.bitStep NatRef.xorBit) (.lit k))
            (.cons (NatRef.bin WK.natDiv (.lit x) NatRef.two) (.cons (NatRef.bin WK.natDiv (.lit y) NatRef.two) .nil)))
          (.lit (xorLoop k (Nat.div x (Nat.succ (Nat.succ Nat.zero))) (Nat.div y (Nat.succ (Nat.succ Nat.zero))))) :=
        IsDefEq.trans
          (IsDefEq.app (defeq_arg _ (div_sound' dd (IsDefEq.refl _) (two_lit hn.std))) (div_sound' dd (IsDefEq.refl _) (two_lit hn.std)))
          (ih _ _)
      exact IsDefEq.trans e1 (add_sound hn dd.add (mul_sound hn dd.mul dd.add (two_lit hn.std) hr)
        (mod_sound' dm (add_sound hn dd.add hmx hmy) (two_lit hn.std)))
  have e1 : IsDefEq env U Γ (NatRef.bin WK.natXor x y)
      (Expr.apps (recM mNNN NatRef.bitZ (NatRef.bitStep NatRef.xorBit) (NatRef.bin WK.natAdd (.lit a) (.lit b)))
        (.cons (.lit a) (.cons (.lit b) .nil))) :=
    IsDefEq.trans (defeq_bin _ hx hy) (unfold2 h rfl (litT hn Γ a) (litT hn Γ b))
  exact IsDefEq.trans e1 (IsDefEq.trans
    (defeq_apps_fn _ (defeq_arg _ (add_sound hn dd.add (IsDefEq.refl _) (IsDefEq.refl _)))) (loop _ a b))

theorem shiftLeft_sound (hn : NatTy env) (h : Unfolds env .shiftLeft)
    (hp : Unfolds env .pow) (hm : Unfolds env .mul) (ha : Unfolds env .add)
    {x y : Expr} {a b : Nat} (hx : IsDefEq env U Γ x (.lit a)) (hy : IsDefEq env U Γ y (.lit b)) :
    IsDefEq env U Γ (NatRef.bin WK.natShiftLeft x y) (.lit (Nat.shiftLeft a b)) :=
  IsDefEq.trans (defeq_bin _ hx hy) (IsDefEq.trans (unfold2 h rfl (litT hn Γ a) (litT hn Γ b))
    (mul_sound hn hm ha (IsDefEq.refl _) (pow_sound hn hp hm ha (two_lit hn.std) (IsDefEq.refl _))))

theorem shiftRight_sound (dd : DivDeps env) (h : Unfolds env .shiftRight) (hp : Unfolds env .pow)
    {x y : Expr} {a b : Nat} (hx : IsDefEq env U Γ x (.lit a)) (hy : IsDefEq env U Γ y (.lit b)) :
    IsDefEq env U Γ (NatRef.bin WK.natShiftRight x y) (.lit (Nat.shiftRight a b)) :=
  IsDefEq.trans (defeq_bin _ hx hy) (IsDefEq.trans (unfold2 h rfl (litT dd.nat Γ a) (litT dd.nat Γ b))
    (div_sound' dd (IsDefEq.refl _) (pow_sound dd.nat hp dd.mul dd.add (two_lit dd.nat.std) (IsDefEq.refl _))))

end

/-! ## The gate gives the derivations -/

section
variable {env : Env} {U : Nat} {Γ : Ctx}

theorem refOK_spec {op : NatOp} (h : refOK env op = true) :
    natStd env = true ∧ natRecStd env = true ∧
      (NatOp.usesBool op = true → boolStd env = true ∧ boolRecStd env = true) ∧ Unfolds env op := by
  unfold refOK at h
  obtain ⟨h123, h4⟩ := band_true h
  obtain ⟨h12, h3⟩ := band_true h123
  obtain ⟨h1, h2⟩ := band_true h12
  refine ⟨h1, h2, ?_, ?_⟩
  · intro hu
    cases bor_true h3 with
    | inl hn => rw [bnot_true hn] at hu; cases hu
    | inr hb => exact band_true hb
  · cases hf : Env.find env (NatOp.const op) with
    | none => rw [hf] at h4; cases h4
    | some ci =>
      rw [hf] at h4
      try dsimp only at h4
      obtain ⟨h45, h6⟩ := band_true h4
      obtain ⟨h4t, _⟩ := band_true h45
      obtain ⟨h4', ht⟩ := band_true h4t
      cases hv : ci.value with
      | none => rw [hv] at h6; cases h6
      | some v =>
        rw [hv] at h6
        try dsimp only at h6
        exact ⟨ci, hf, by rw [hv, Expr.beq_eq v _ h6], Nat.eq_of_beq_eq_true _ _ h4', Expr.beq_eq _ _ ht⟩

theorem accel_ref {op : NatOp} (h : accelOn env op = true) (k : Nat) {d : NatOp}
    (hk : List.get? (NatOp.closure op) k = .some d) : refOK env d = true :=
  lall_nth (NatOp.closure op) h k d hk

theorem ref_unfolds {d : NatOp} (h : refOK env d = true) : Unfolds env d := (refOK_spec h).2.2.2

theorem ref_nat {d : NatOp} (h : refOK env d = true) : NatTy env :=
  natTy_of (refOK_spec h).1 (refOK_spec h).2.1

theorem ref_bool {d : NatOp} (h : refOK env d = true) (hu : NatOp.usesBool d = true) : BoolTy env :=
  boolTy_of ((refOK_spec h).2.2.1 hu).1 ((refOK_spec h).2.2.1 hu).2

theorem divDeps (h0 : refOK env .div = true) (h1 : refOK env .beq = true) (h2 : refOK env .ble = true)
    (h3 : refOK env .mul = true) (h4 : refOK env .add = true) : DivDeps env :=
  DivDeps.mk (ref_nat h0) (ref_bool h0 rfl) (ref_unfolds h0) (ref_unfolds h1)
    (ref_unfolds h2) (ref_unfolds h3) (ref_unfolds h4)

theorem modDeps (h0 : refOK env .mod = true) (h1 : refOK env .ble = true) (h2 : refOK env .sub = true)
    (h3 : refOK env .pred = true) : ModDeps env :=
  ModDeps.mk (ref_nat h0) (ref_bool h0 rfl) (ref_unfolds h0) (ref_unfolds h1)
    (ref_unfolds h2) (ref_unfolds h3)

/-- **Nat acceleration is derivable** (DESIGN.md §9a): when the gate holds,
the value the reference checker computes for an operation on literals is
definitionally equal to the operation applied to them. -/
theorem NatOp.eval_sound {op : NatOp} (h : accelOn env op = true) {ns : List Nat} {v : Expr}
    (he : NatOp.eval op ns = .some v) :
    IsDefEq env U Γ (Expr.apps (.const (NatOp.const op) .nil) (List.map Expr.lit ns)) v := by
  have r0 := accel_ref h 0 (d := op) (by cases op <;> rfl)
  have hn := ref_nat r0
  have u0 := ref_unfolds r0
  cases ns with
  | nil => cases op <;> cases he
  | cons a ns =>
    cases ns with
    | nil =>
      cases op with
      | pred => cases he; exact pred_sound hn u0 (IsDefEq.refl _)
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
        | add => cases he; exact add_sound hn u0 rf rg
        | sub => cases he; exact sub_sound hn u0 (ref_unfolds (accel_ref h 1 rfl)) rf rg
        | mul => cases he; exact mul_sound hn u0 (ref_unfolds (accel_ref h 1 rfl)) rf rg
        | pow =>
          by_cases hb : Nat.ble b NatOp.maxExp = true
          · have he' : Option.some (Expr.lit (Nat.pow a b)) = Option.some v := by
              unfold NatOp.eval at he
              rw [if_pos hb] at he
              exact he
            cases he'
            exact pow_sound hn u0 (ref_unfolds (accel_ref h 1 rfl)) (ref_unfolds (accel_ref h 2 rfl)) rf rg
          · unfold NatOp.eval at he
            rw [if_neg hb] at he
            cases he
        | beq => cases he; exact beq_sound hn (ref_bool r0 rfl) u0 rf rg
        | ble => cases he; exact ble_sound hn (ref_bool r0 rfl) u0 rf rg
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
            exact shiftLeft_sound hn u0 (ref_unfolds (accel_ref h 3 rfl)) (ref_unfolds (accel_ref h 1 rfl))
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
