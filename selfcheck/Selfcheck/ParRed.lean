/-!
# Parallel reduction

The computational rules of `IsDefEq` as a parallel reduction `PRed env L a b`
(`a ⇛ b`), the first step towards confluence (see `selfcheck/README.md`,
"Confluence"):

* beta, zeta, zeta-delta (`L` lists the values of the `let`-bound locals,
  `L[i] = some v`; binders push `none`), delta, iota, projection reduction,
  Nat and string literals, `Quot.lift` and `Quot.ind`, all *untyped*: the
  typed side conditions of iota and projection reduction for propositions
  are dropped (the relation is larger than the rules of `IsDefEq`, which is
  the direction injectivity needs);
* every rule reduces its subterms in parallel, and sorts and constants may
  replace their levels by equivalent ones (so `Sort l ⇛ Sort l'` when
  `l ≈ l'`: level equivalence is part of reduction, not a separate
  quotient).

The redexes whose left-hand side is an application spine (iota, projection
reduction, the quotient rules) take their reduced subterms through a single
premise on the spine: `c.{ls} args ⇛ c.{ls'} args'`.

This file proves the structural lemmas: reflexivity (`PRed.refl`), that
equivalent levels give reducing terms (`PRed.instL_equiv`), weakening
(`PRed.lift`) and substitution (`PRed.subst`). Weakening and substitution
need closed constants (`Env.Closed`, which replay guarantees:
`Replays.closed`).
-/

import Selfcheck.Closed

namespace Selfcheck

/-- The values of the locals, innermost first (`none` for an assumption). -/
abbrev LCtx := List (Option Expr)

/-- `k` assumptions. -/
def nones : Nat → LCtx
  | 0 => .nil
  | k + 1 => .cons .none (nones k)

/-- Parallel reduction. -/
inductive PRed (env : Env) : LCtx → Expr → Expr → Prop where
  | bvar {L : LCtx} {i : Nat} : PRed env L (.bvar i) (.bvar i)
  | zetaDelta {L : LCtx} {i : Nat} {v : Expr} :
      List.get? L i = .some (.some v) → PRed env L (.bvar i) (Expr.liftN (i + 1) 0 v)
  | sort {L : LCtx} {l l' : Level} : Level.Equiv l l' → PRed env L (.sort l) (.sort l')
  | const {L : LCtx} {c : Nat} {ls ls' : List Level} : Level.Equivs ls ls' → PRed env L (.const c ls) (.const c ls')
  | app {L : LCtx} {f f' a a' : Expr} : PRed env L f f' → PRed env L a a' → PRed env L (.app f a) (.app f' a')
  | lam {L : LCtx} {A A' b b' : Expr} :
      PRed env L A A' → PRed env (.cons .none L) b b' → PRed env L (.lam A b) (.lam A' b')
  | pi {L : LCtx} {A A' b b' : Expr} :
      PRed env L A A' → PRed env (.cons .none L) b b' → PRed env L (.pi A b) (.pi A' b')
  | letE {L : LCtx} {T T' v v' b b' : Expr} :
      PRed env L T T' → PRed env L v v' → PRed env (.cons .none L) b b' →
      PRed env L (.letE T v b) (.letE T' v' b')
  | lit {L : LCtx} {n : Nat} : PRed env L (.lit n) (.lit n)
  | str {L : LCtx} {s : List Nat} : PRed env L (.str s) (.str s)
  | proj {L : LCtx} {s i : Nat} {e e' : Expr} : PRed env L e e' → PRed env L (.proj s i e) (.proj s i e')
  | beta {L : LCtx} {A b b' a a' : Expr} :
      PRed env (.cons .none L) b b' → PRed env L a a' → PRed env L (.app (.lam A b) a) (Expr.inst b' a')
  | zeta {L : LCtx} {T v v' b b' : Expr} :
      PRed env L v v' → PRed env (.cons .none L) b b' → PRed env L (.letE T v b) (Expr.inst b' v')
  | delta {L : LCtx} {c : Nat} {ls ls' : List Level} {ci : ConstInfo} {v : Expr} :
      Env.find env c = .some ci → ci.value = .some v → List.length ls = ci.lparams → Level.Equivs ls ls' →
      PRed env L (.const c ls) (Expr.instL ls' v)
  | iota {L : LCtx} {c k : Nat} {ls ls2 ls' ls3 : List Level} {ci : ConstInfo} {ri : RecInfo} {rule : RecRule}
      {args args2 cargs cargs2 : List Expr} :
      Env.find env c = .some ci → ci.kind = .recursor ri → List.length ls = ci.lparams →
      List.length args = ri.nparams + ri.nmotives + ri.nminors + ri.nindices →
      findRule ri.rules k = .some rule → List.length cargs = rule.nparams + rule.nfields →
      PRed env L (Expr.apps (.const c ls) args) (Expr.apps (.const c ls2) args2) →
      List.length args2 = List.length args →
      PRed env L (Expr.apps (.const k ls') cargs) (Expr.apps (.const k ls3) cargs2) →
      List.length cargs2 = List.length cargs →
      PRed env L (.app (Expr.apps (.const c ls) args) (Expr.apps (.const k ls') cargs))
        (Expr.apps (Expr.instL ls2 rule.rhs) (iotaArgs ri rule.nparams args2 cargs2))
  | projIota {L : LCtx} {S i c np nf : Nat} {ls ls2 : List Level} {args args2 : List Expr} {a : Expr} :
      Env.ctorOf env c = .some (S, (np, nf)) → List.length args = np + nf →
      PRed env L (Expr.apps (.const c ls) args) (Expr.apps (.const c ls2) args2) →
      List.length args2 = List.length args → List.get? args2 (np + i) = .some a →
      PRed env L (.proj S i (Expr.apps (.const c ls) args)) a
  | litZero {L : LCtx} : natStd env = true → PRed env L (.lit 0) (.const WK.natZero .nil)
  | litSucc {L : LCtx} {n : Nat} :
      natStd env = true → PRed env L (.lit (n + 1)) (.app (.const WK.natSucc .nil) (.lit n))
  | strLit {L : LCtx} {s : List Nat} : PRed env L (.str s) (strExpand s)
  | quotLift {L : LCtx} {ls ls2 ls' ls3 : List Level} {α r β f h α' r' a α2 r2 β2 f2 h2 α3 r3 a3 : Expr} :
      quotOn env = true →
      PRed env L (Expr.apps (.const WK.quotLift ls) [α, r, β, f, h])
        (Expr.apps (.const WK.quotLift ls2) [α2, r2, β2, f2, h2]) →
      PRed env L (Expr.apps (.const WK.quotMk ls') [α', r', a]) (Expr.apps (.const WK.quotMk ls3) [α3, r3, a3]) →
      PRed env L (.app (Expr.apps (.const WK.quotLift ls) [α, r, β, f, h])
        (Expr.apps (.const WK.quotMk ls') [α', r', a])) (.app f2 a3)
  | quotInd {L : LCtx} {ls ls2 ls' ls3 : List Level} {α r β h α' r' a α2 r2 β2 h2 α3 r3 a3 : Expr} :
      quotOn env = true →
      PRed env L (Expr.apps (.const WK.quotInd ls) [α, r, β, h])
        (Expr.apps (.const WK.quotInd ls2) [α2, r2, β2, h2]) →
      PRed env L (Expr.apps (.const WK.quotMk ls') [α', r', a]) (Expr.apps (.const WK.quotMk ls3) [α3, r3, a3]) →
      PRed env L (.app (Expr.apps (.const WK.quotInd ls) [α, r, β, h])
        (Expr.apps (.const WK.quotMk ls') [α', r', a])) (.app h2 a3)

/-- Pointwise parallel reduction of two lists. -/
inductive PReds (env : Env) (L : LCtx) : List Expr → List Expr → Prop where
  | nil : PReds env L .nil .nil
  | cons {a a' : Expr} {as as' : List Expr} : PRed env L a a' → PReds env L as as' → PReds env L (a :: as) (a' :: as')

/-! ## Levels -/

theorem Level.equiv_refl (l : Level) : Level.Equiv l l := fun _ => rfl

theorem Level.equiv_symm {l l' : Level} (h : Level.Equiv l l') : Level.Equiv l' l := fun σ => Eq.symm (h σ)

theorem Level.equiv_trans {a b c : Level} (h1 : Level.Equiv a b) (h2 : Level.Equiv b c) : Level.Equiv a c :=
  fun σ => Eq.trans (h1 σ) (h2 σ)

theorem Level.equivs_refl : (ls : List Level) → Level.Equivs ls ls := by
  intro ls
  induction ls with
  | nil => exact Level.Equivs.nil
  | cons l ls ih => exact Level.Equivs.cons (Level.equiv_refl l) ih

theorem Level.equivs_symm {ls ls' : List Level} (h : Level.Equivs ls ls') : Level.Equivs ls' ls := by
  induction h with
  | nil => exact Level.Equivs.nil
  | cons ha _ ih => exact Level.Equivs.cons (Level.equiv_symm ha) ih

theorem Level.equivs_trans {as bs cs : List Level} (h1 : Level.Equivs as bs) : Level.Equivs bs cs → Level.Equivs as cs := by
  induction h1 generalizing cs with
  | nil => intro h; exact h
  | cons hab _ ih =>
    intro h
    cases h with
    | cons hbc h' => exact Level.Equivs.cons (Level.equiv_trans hab hbc) (ih h')

theorem Level.equivs_length {ls ls' : List Level} (h : Level.Equivs ls ls') : List.length ls = List.length ls' := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem Level.equivs_get {ls ls' : List Level} (h : Level.Equivs ls ls') (σ : Nat → Nat) :
    ∀ (i : Nat), Level.eval σ ((List.get? ls i).getD .zero) = Level.eval σ ((List.get? ls' i).getD .zero) := by
  induction h with
  | nil => intro i; rfl
  | cons ha _ ih =>
    intro i
    cases i with
    | zero => exact ha σ
    | succ i => exact ih i

theorem Level.eval_congr {σ σ' : Nat → Nat} (h : ∀ (i : Nat), σ i = σ' i) : (l : Level) →
    Level.eval σ l = Level.eval σ' l := by
  intro l
  induction l with
  | zero => rfl
  | succ l ih => show Level.eval σ l + 1 = Level.eval σ' l + 1; rw [ih]
  | max a b iha ihb =>
    show Nat.max (Level.eval σ a) (Level.eval σ b) = Nat.max (Level.eval σ' a) (Level.eval σ' b)
    rw [iha, ihb]
  | imax a b iha ihb =>
    show (if Level.eval σ b = 0 then 0 else Nat.max (Level.eval σ a) (Level.eval σ b)) =
      (if Level.eval σ' b = 0 then 0 else Nat.max (Level.eval σ' a) (Level.eval σ' b))
    rw [iha, ihb]
  | param i => exact h i

/-- Instantiating with equivalent levels gives equivalent levels. -/
theorem Level.inst_equivs {ls ls' : List Level} (h : Level.Equivs ls ls') (l : Level) :
    Level.Equiv (Level.inst ls l) (Level.inst ls' l) := by
  intro σ
  rw [Level.eval_inst, Level.eval_inst]
  exact Level.eval_congr (Level.equivs_get h σ) l

theorem Level.map_inst_equivs {ls ls' : List Level} (h : Level.Equivs ls ls') : (us : List Level) →
    Level.Equivs (List.map (Level.inst ls) us) (List.map (Level.inst ls') us) := by
  intro us
  induction us with
  | nil => exact Level.Equivs.nil
  | cons u us ih => exact Level.Equivs.cons (Level.inst_equivs h u) ih

/-! ## Reflexivity -/

section
variable {env : Env}

theorem PRed.refl : (e : Expr) → (L : LCtx) → PRed env L e e := by
  intro e
  induction e with
  | bvar i => intro L; exact PRed.bvar
  | sort l => intro L; exact PRed.sort (Level.equiv_refl l)
  | const c ls => intro L; exact PRed.const (Level.equivs_refl ls)
  | app f a ihf iha => intro L; exact PRed.app (ihf L) (iha L)
  | lam A b ihA ihb => intro L; exact PRed.lam (ihA L) (ihb _)
  | pi A b ihA ihb => intro L; exact PRed.pi (ihA L) (ihb _)
  | letE T v b ihT ihv ihb => intro L; exact PRed.letE (ihT L) (ihv L) (ihb _)
  | lit n => intro L; exact PRed.lit
  | str s => intro L; exact PRed.str
  | proj s i e ih => intro L; exact PRed.proj (ih L)

theorem PReds.refl {L : LCtx} : (as : List Expr) → PReds env L as as := by
  intro as
  induction as with
  | nil => exact PReds.nil
  | cons a as ih => exact PReds.cons (PRed.refl a L) ih

theorem PReds.length {L : LCtx} {as as' : List Expr} (h : PReds env L as as') : List.length as = List.length as' := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem PReds.get {L : LCtx} {as as' : List Expr} (h : PReds env L as as') :
    ∀ (i : Nat) (a : Expr), List.get? as i = .some a → ∃ a', List.get? as' i = .some a' ∧ PRed env L a a' := by
  induction h with
  | nil => intro i a h; cases h
  | cons ha _ ih =>
    intro i a hi
    cases i with
    | zero => cases hi; exact ⟨_, rfl, ha⟩
    | succ i => exact ih i a hi

theorem PReds.get' {L : LCtx} {as as' : List Expr} (h : PReds env L as as') :
    ∀ (i : Nat) (a' : Expr), List.get? as' i = .some a' → ∃ a, List.get? as i = .some a ∧ PRed env L a a' := by
  induction h with
  | nil => intro i a h; cases h
  | cons ha _ ih =>
    intro i a hi
    cases i with
    | zero => cases hi; exact ⟨_, rfl, ha⟩
    | succ i => exact ih i a hi

theorem PReds.append {L : LCtx} {as as' : List Expr} (h : PReds env L as as') :
    (bs bs' : List Expr) → PReds env L bs bs' → PReds env L (as ++ bs) (as' ++ bs') := by
  induction h with
  | nil => intro bs bs' hb; exact hb
  | cons ha _ ih => intro bs bs' hb; exact PReds.cons ha (ih bs bs' hb)

theorem PReds.ltake {L : LCtx} : (n : Nat) → {as as' : List Expr} → PReds env L as as' →
    PReds env L (ltake n as) (ltake n as') := by
  intro n
  induction n with
  | zero => intro as as' _; exact PReds.nil
  | succ n ih =>
    intro as as' h
    cases h with
    | nil => exact PReds.nil
    | cons ha h' => exact PReds.cons ha (ih h')

theorem PReds.ldrop {L : LCtx} : (n : Nat) → {as as' : List Expr} → PReds env L as as' →
    PReds env L (ldrop n as) (ldrop n as') := by
  intro n
  induction n with
  | zero => intro as as' h; exact h
  | succ n ih =>
    intro as as' h
    cases h with
    | nil => exact PReds.nil
    | cons _ h' => exact ih h'

theorem PReds.iotaArgs {L : LCtx} (ri : RecInfo) (cnp : Nat) {as as' bs bs' : List Expr}
    (ha : PReds env L as as') (hb : PReds env L bs bs') :
    PReds env L (iotaArgs ri cnp as bs) (iotaArgs ri cnp as' bs') :=
  PReds.append (PReds.ltake _ ha) _ _ (PReds.ldrop _ hb)

/-- Reducing the head and the arguments of an application spine. -/
theorem PRed.apps {L : LCtx} {as as' : List Expr} (h : PReds env L as as') :
    (f f' : Expr) → PRed env L f f' → PRed env L (Expr.apps f as) (Expr.apps f' as') := by
  induction h with
  | nil => intro f f' hf; exact hf
  | cons ha _ ih => intro f f' hf; exact ih _ _ (PRed.app hf ha)

/-! ## Equivalent levels -/

/-- A term instantiated with equivalent levels reduces to itself. -/
theorem PRed.instL_equiv {ls ls' : List Level} (hl : Level.Equivs ls ls') : (e : Expr) → (L : LCtx) →
    PRed env L (Expr.instL ls e) (Expr.instL ls' e) := by
  intro e
  induction e with
  | bvar i => intro L; exact PRed.bvar
  | sort l => intro L; exact PRed.sort (Level.inst_equivs hl l)
  | const c us => intro L; exact PRed.const (Level.map_inst_equivs hl us)
  | app f a ihf iha => intro L; exact PRed.app (ihf L) (iha L)
  | lam A b ihA ihb => intro L; exact PRed.lam (ihA L) (ihb _)
  | pi A b ihA ihb => intro L; exact PRed.pi (ihA L) (ihb _)
  | letE T v b ihT ihv ihb => intro L; exact PRed.letE (ihT L) (ihv L) (ihb _)
  | lit n => intro L; exact PRed.lit
  | str s => intro L; exact PRed.str
  | proj s i e ih => intro L; exact PRed.proj (ih L)

end

/-! ## Contexts of assumptions -/

theorem length_nones : (k : Nat) → List.length (nones k) = k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem get?_nones_lt {L : LCtx} : (k i : Nat) → i < k → List.get? (nones k ++ L) i = .some .none := by
  intro k
  induction k with
  | zero => intro i h; exact absurd h (by omega)
  | succ k ih =>
    intro i h
    cases i with
    | zero => rfl
    | succ i => exact ih i (by omega)

theorem get?_nones_ge {L : LCtx} : (k i : Nat) → k ≤ i → List.get? (nones k ++ L) i = List.get? L (i - k) := by
  intro k
  induction k with
  | zero => intro i _; rfl
  | succ k ih =>
    intro i h
    cases i with
    | zero => exact absurd h (by omega)
    | succ i =>
      show List.get? (nones k ++ L) i = _
      rw [ih i (by omega), show i + 1 - (k + 1) = i - k by omega]

theorem nones_succ (k : Nat) (L : LCtx) : (.cons .none (nones k ++ L) : LCtx) = nones (k + 1) ++ L := rfl

/-- `L[i]` is a value: then `i` is past the assumptions. -/
theorem get?_nones_val {L : LCtx} {k i : Nat} {v : Expr} (h : List.get? (nones k ++ L) i = .some (.some v)) :
    k ≤ i ∧ List.get? L (i - k) = .some (.some v) := by
  by_cases hi : i < k
  · rw [get?_nones_lt k i hi] at h; cases h
  · refine ⟨by omega, ?_⟩
    rw [← get?_nones_ge k i (by omega)]
    exact h

/-! ## Closed constants -/

section
variable {env : Env}

theorem closed_value (hc : Env.Closed env) {c : Nat} {ci : ConstInfo} {v : Expr} (h1 : Env.find env c = .some ci)
    (h2 : ci.value = .some v) (ls : List Level) : Expr.closedN 0 (Expr.instL ls v) = true := by
  rw [Expr.closedN_instL]
  exact (hc c ci h1).value v h2

theorem closed_rhs (hc : Env.Closed env) {c k : Nat} {ci : ConstInfo} {ri : RecInfo} {rule : RecRule}
    (h1 : Env.find env c = .some ci) (h2 : ci.kind = .recursor ri) (h3 : findRule ri.rules k = .some rule)
    (ls : List Level) : Expr.closedN 0 (Expr.instL ls rule.rhs) = true := by
  rw [Expr.closedN_instL]
  exact (hc c ci h1).rules ri h2 k rule h3

theorem get?_map_some' {f : Expr → Expr} {l : List Expr} {k : Nat} {x : Expr} (h : List.get? l k = .some x) :
    List.get? (List.map f l) k = .some (f x) := get?_map_some f h

/-! ## Weakening -/

theorem liftN_inst (n k : Nat) (b a : Expr) :
    Expr.liftN n k (Expr.inst b a) = Expr.inst (Expr.liftN n (k + 1) b) (Expr.liftN n k a) := by
  have e := Expr.liftN_instN n a b 0 k
  rw [Nat.add_zero] at e
  exact e

/-- Parallel reduction survives inserting locals (`Ξ`) under `k`
assumptions. -/
theorem PRed.lift (hc : Env.Closed env) {L : LCtx} {a b : Expr} (h : PRed env L a b) :
    ∀ (k : Nat) (L0 Ξ : LCtx), L = nones k ++ L0 →
      PRed env (nones k ++ (Ξ ++ L0)) (Expr.liftN (List.length Ξ) k a) (Expr.liftN (List.length Ξ) k b) := by
  induction h with
  | bvar =>
    intro k L0 Ξ hL0
    rename_i L i
    by_cases hi : i < k
    · rw [Expr.liftN_bvar_lt hi]; exact PRed.bvar
    · rw [Expr.liftN_bvar_ge (by omega)]; exact PRed.bvar
  | zetaDelta hi =>
    intro k L0 Ξ hL
    rename_i L i v
    rw [hL] at hi
    obtain ⟨hk, hv⟩ := get?_nones_val hi
    rw [Expr.liftN_bvar_ge hk, liftN_bvar_type' _ k i v hk]
    apply PRed.zetaDelta
    rw [get?_nones_ge k _ (by omega), show i + List.length Ξ - k = (i - k) + List.length Ξ by omega,
      get?_append_length]
    exact hv
  | sort h => intro _ _ _ _; exact PRed.sort h
  | const h => intro _ _ _ _; exact PRed.const h
  | app _ _ ih1 ih2 => intro k L0 Ξ hL; exact PRed.app (ih1 k L0 Ξ hL) (ih2 k L0 Ξ hL)
  | lam _ _ ih1 ih2 =>
    intro k L0 Ξ hL
    exact PRed.lam (ih1 k L0 Ξ hL) (ih2 (k + 1) L0 Ξ (by rw [hL]; rfl))
  | pi _ _ ih1 ih2 =>
    intro k L0 Ξ hL
    exact PRed.pi (ih1 k L0 Ξ hL) (ih2 (k + 1) L0 Ξ (by rw [hL]; rfl))
  | letE _ _ _ ih1 ih2 ih3 =>
    intro k L0 Ξ hL
    exact PRed.letE (ih1 k L0 Ξ hL) (ih2 k L0 Ξ hL) (ih3 (k + 1) L0 Ξ (by rw [hL]; rfl))
  | lit => intro _ _ _ _; exact PRed.lit
  | str => intro _ _ _ _; exact PRed.str
  | proj _ ih => intro k L0 Ξ hL; exact PRed.proj (ih k L0 Ξ hL)
  | beta hb0 ha0 ih1 ih2 =>
    intro k L0 Ξ hL
    rename_i L A b b' a a'
    rw [liftN_inst]
    exact PRed.beta (ih1 (k + 1) L0 Ξ (by rw [hL]; rfl)) (ih2 k L0 Ξ hL)
  | zeta hv0 hb0 ih1 ih2 =>
    intro k L0 Ξ hL
    rename_i L T v v' b b'
    rw [liftN_inst]
    exact PRed.zeta (ih1 k L0 Ξ hL) (ih2 (k + 1) L0 Ξ (by rw [hL]; rfl))
  | delta h1 h2 h3 h4 =>
    intro k L0 Ξ hL0
    rename_i L c ls ls' ci v
    rw [Expr.liftN_closed _ _ 0 k (closed_value hc h1 h2 ls') (Nat.zero_le k)]
    exact PRed.delta h1 h2 h3 h4
  | iota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih1 ih2 =>
    intro k L0 Ξ hL
    rename_i L c kc ls ls2 ls' ls3 ci ri rule args args2 cargs cargs2
    have e1 := ih1 k L0 Ξ hL
    have e2 := ih2 k L0 Ξ hL
    rw [Expr.liftN_apps, Expr.liftN_apps] at e1
    rw [Expr.liftN_apps, Expr.liftN_apps] at e2
    show PRed env _ (.app (Expr.liftN _ k (Expr.apps (.const c ls) args)) (Expr.liftN _ k (Expr.apps (.const kc ls') cargs))) _
    rw [Expr.liftN_apps, Expr.liftN_apps, Expr.liftN_apps,
      Expr.liftN_closed _ _ 0 k (closed_rhs hc h1 h2 h5 ls2) (Nat.zero_le k), ← iotaArgs_map]
    exact PRed.iota h1 h2 h3 (by rw [List.length_map]; exact h4) h5 (by rw [List.length_map]; exact h6)
      e1 (by rw [List.length_map, List.length_map]; exact h8) e2 (by rw [List.length_map, List.length_map]; exact h10)
  | projIota h1 h2 _ h4 h5 ih =>
    intro k L0 Ξ hL
    have e := ih k L0 Ξ hL
    rw [Expr.liftN_apps, Expr.liftN_apps] at e
    show PRed env _ (.proj _ _ (Expr.liftN _ k (Expr.apps _ _))) _
    rw [Expr.liftN_apps]
    exact PRed.projIota h1 (by rw [List.length_map]; exact h2) e (by rw [List.length_map, List.length_map]; exact h4)
      (get?_map_some' h5)
  | litZero h => intro _ _ _ _; exact PRed.litZero h
  | litSucc h => intro _ _ _ _; exact PRed.litSucc h
  | strLit =>
    intro k L0 Ξ hL0
    rename_i L s
    show PRed env _ (.str s) _
    rw [Expr.liftN_closed _ _ 0 k (strExpand_closed s) (Nat.zero_le k)]
    exact PRed.strLit
  | quotLift hq _ _ ih1 ih2 =>
    intro k L0 Ξ hL
    exact PRed.quotLift hq (ih1 k L0 Ξ hL) (ih2 k L0 Ξ hL)
  | quotInd hq _ _ ih1 ih2 =>
    intro k L0 Ξ hL
    exact PRed.quotInd hq (ih1 k L0 Ξ hL) (ih2 k L0 Ξ hL)

/-! ## Substitution -/

/-- Parallel reduction is stable under substituting, for an assumption
under `k` others, a term by its reduct. -/
theorem PRed.subst (hc : Env.Closed env) {L : LCtx} {b b' : Expr} (h : PRed env L b b') :
    ∀ (k : Nat) (L0 : LCtx), L = nones k ++ (.cons .none L0) → ∀ (a a' : Expr), PRed env L0 a a' →
      PRed env (nones k ++ L0) (Expr.instN a k b) (Expr.instN a' k b') := by
  induction h with
  | bvar =>
    intro k L0 hL0 a a' ha
    rename_i L i
    by_cases hi : i < k
    · rw [Expr.instN_bvar_lt hi, Expr.instN_bvar_lt hi]; exact PRed.bvar
    · by_cases he : i = k
      · rw [he, Expr.instN_bvar_eq, Expr.instN_bvar_eq]
        have := PRed.lift hc ha 0 L0 (nones k) rfl
        rw [length_nones] at this
        exact this
      · rw [Expr.instN_bvar_gt (by omega), Expr.instN_bvar_gt (by omega)]; exact PRed.bvar
  | zetaDelta hi =>
    intro k L0 hL a a' ha0
    rename_i L i v
    rw [hL] at hi
    obtain ⟨hk, hv⟩ := get?_nones_val hi
    have hik : k < i := by
      by_cases e : i = k
      · rw [e, Nat.sub_self] at hv; cases hv
      · omega
    rw [Expr.instN_bvar_gt hik, Expr.instN_lift_cancel a' i v 0 k (Nat.zero_le k) (by omega)]
    have hv' : List.get? (nones k ++ L0) (i - 1) = .some (.some v) := by
      rw [get?_nones_ge k _ (by omega)]
      rw [show i - k = (i - 1 - k) + 1 by omega] at hv
      exact hv
    have := PRed.zetaDelta (env := env) hv'
    rw [show i - 1 + 1 = i by omega] at this
    exact this
  | sort h => intro _ _ _ _ _ _; exact PRed.sort h
  | const h => intro _ _ _ _ _ _; exact PRed.const h
  | app _ _ ih1 ih2 => intro k L0 hL a a' ha; exact PRed.app (ih1 k L0 hL a a' ha) (ih2 k L0 hL a a' ha)
  | lam _ _ ih1 ih2 =>
    intro k L0 hL a a' ha
    exact PRed.lam (ih1 k L0 hL a a' ha) (ih2 (k + 1) L0 (by rw [hL]; rfl) a a' ha)
  | pi _ _ ih1 ih2 =>
    intro k L0 hL a a' ha
    exact PRed.pi (ih1 k L0 hL a a' ha) (ih2 (k + 1) L0 (by rw [hL]; rfl) a a' ha)
  | letE _ _ _ ih1 ih2 ih3 =>
    intro k L0 hL a a' ha
    exact PRed.letE (ih1 k L0 hL a a' ha) (ih2 k L0 hL a a' ha) (ih3 (k + 1) L0 (by rw [hL]; rfl) a a' ha)
  | lit => intro _ _ _ _ _ _; exact PRed.lit
  | str => intro _ _ _ _ _ _; exact PRed.str
  | proj _ ih => intro k L0 hL a a' ha; exact PRed.proj (ih k L0 hL a a' ha)
  | beta hb0 ha0 ih1 ih2 =>
    intro k L0 hL a a' ha
    rw [instN_inst]
    exact PRed.beta (ih1 (k + 1) L0 (by rw [hL]; rfl) a a' ha) (ih2 k L0 hL a a' ha)
  | zeta hv0 hb0 ih1 ih2 =>
    intro k L0 hL a a' ha
    rw [instN_inst]
    exact PRed.zeta (ih1 k L0 hL a a' ha) (ih2 (k + 1) L0 (by rw [hL]; rfl) a a' ha)
  | delta h1 h2 h3 h4 =>
    intro k L0 hL a a' ha0
    rename_i L c ls ls' ci v
    rw [Expr.instN_closed _ _ 0 k (closed_value hc h1 h2 ls') (Nat.zero_le k)]
    exact PRed.delta h1 h2 h3 h4
  | iota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih1 ih2 =>
    intro k L0 hL a a' ha
    rename_i L c kc ls ls2 ls' ls3 ci ri rule args args2 cargs cargs2
    have e1 := ih1 k L0 hL a a' ha
    have e2 := ih2 k L0 hL a a' ha
    rw [Expr.instN_apps, Expr.instN_apps] at e1
    rw [Expr.instN_apps, Expr.instN_apps] at e2
    show PRed env _ (.app (Expr.instN a k (Expr.apps (.const c ls) args)) (Expr.instN a k (Expr.apps (.const kc ls') cargs))) _
    rw [Expr.instN_apps, Expr.instN_apps, Expr.instN_apps,
      Expr.instN_closed _ _ 0 k (closed_rhs hc h1 h2 h5 ls2) (Nat.zero_le k), ← iotaArgs_map]
    exact PRed.iota h1 h2 h3 (by rw [List.length_map]; exact h4) h5 (by rw [List.length_map]; exact h6)
      e1 (by rw [List.length_map, List.length_map]; exact h8) e2 (by rw [List.length_map, List.length_map]; exact h10)
  | projIota h1 h2 h3 h4 h5 ih =>
    intro k L0 hL a a' ha
    have e := ih k L0 hL a a' ha
    rw [Expr.instN_apps, Expr.instN_apps] at e
    show PRed env _ (.proj _ _ (Expr.instN a k (Expr.apps _ _))) _
    rw [Expr.instN_apps]
    exact PRed.projIota h1 (by rw [List.length_map]; exact h2) e (by rw [List.length_map, List.length_map]; exact h4)
      (get?_map_some' h5)
  | litZero h => intro _ _ _ _ _ _; exact PRed.litZero h
  | litSucc h => intro _ _ _ _ _ _; exact PRed.litSucc h
  | strLit =>
    intro k L0 hL a a' ha0
    rename_i L s
    show PRed env _ (.str s) _
    rw [Expr.instN_closed _ _ 0 k (strExpand_closed s) (Nat.zero_le k)]
    exact PRed.strLit
  | quotLift hq _ _ ih1 ih2 =>
    intro k L0 hL a a' ha
    exact PRed.quotLift hq (ih1 k L0 hL a a' ha) (ih2 k L0 hL a a' ha)
  | quotInd hq _ _ ih1 ih2 =>
    intro k L0 hL a a' ha
    exact PRed.quotInd hq (ih1 k L0 hL a a' ha) (ih2 k L0 hL a a' ha)

/-- Substitution for the outermost binder. -/
theorem PRed.inst (hc : Env.Closed env) {L : LCtx} {b b' a a' : Expr} (hb : PRed env (.cons .none L) b b')
    (ha : PRed env L a a') : PRed env L (Expr.inst b a) (Expr.inst b' a') :=
  PRed.subst hc hb 0 L rfl a a' ha

end

end Selfcheck
