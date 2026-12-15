/-!
# Confluence of parallel reduction

Takahashi's method: every term has a *complete development* (`Dev env L a
a*`, contracting every redex of `a` at once: `Dev.exists`), and every
parallel reduct of `a` reduces to it in one step (`PRed.triangle`), so
`PRed` has the diamond property (`PRed.diamond`) and its reflexive
transitive closure is confluent (`PRedStar.confluent`); the equivalence
it generates (`PConv`) is Church–Rosser (`PConv.church_rosser`).

Redexes overlap only through constants, so the environment must keep
recursors, constructors and the quotient constants from unfolding or
being other redexes' heads (`Env.Ortho`): recursors, the quotient
constants and the constructors iota rules fire on have no value; the
constructors are not recursors; and once `QUOT` is declared, `Quot.lift`
and `Quot.ind` are the quotient constants. `Replays.ortho`
(`Ortho.lean`) proves it for replayed environments.

Weakening and substitution of `PRed` need `Env.Closed` (`Replays.closed`).
-/

import Selfcheck.ParRed

namespace Selfcheck

/-! ## Application spines -/

theorem spineAux_apps : (xs : List Expr) → (f : Expr) → (ys : List Expr) →
    Expr.spineAux (Expr.apps f xs) ys = Expr.spineAux f (xs ++ ys) := by
  intro xs
  induction xs with
  | nil => intro f ys; rfl
  | cons x xs ih => intro f ys; exact ih (.app f x) ys

theorem spine_apps_const (c : Nat) (ls : List Level) (xs : List Expr) :
    Expr.spine (Expr.apps (.const c ls) xs) = (.const c ls, xs) := by
  show Expr.spineAux (Expr.apps (.const c ls) xs) .nil = _
  rw [spineAux_apps, List.append_nil]
  rfl

theorem apps_const_inj {c c' : Nat} {ls ls' : List Level} {xs xs' : List Expr}
    (h : Expr.apps (.const c ls) xs = Expr.apps (.const c' ls') xs') : c = c' ∧ ls = ls' ∧ xs = xs' := by
  have e := congrArg Expr.spine h
  rw [spine_apps_const, spine_apps_const] at e
  cases e
  exact ⟨rfl, rfl, rfl⟩

theorem apps_const_ne_lam {c : Nat} {ls : List Level} {xs : List Expr} {A b : Expr}
    (h : Expr.apps (.const c ls) xs = .lam A b) : False := by
  have e := congrArg Expr.spine h
  rw [spine_apps_const] at e
  cases e

theorem apps_snoc (f : Expr) : (xs : List Expr) → (y : Expr) →
    Expr.apps f (xs ++ .cons y .nil) = .app (Expr.apps f xs) y := by
  intro xs
  induction xs generalizing f with
  | nil => intro y; rfl
  | cons x xs ih => intro y; exact ih (.app f x) y

theorem exists_snoc {α : Type} : (n : Nat) → (xs : List α) → List.length xs = n + 1 →
    ∃ (ys : List α) (y : α), xs = ys ++ .cons y .nil ∧ List.length ys = n := by
  intro n
  induction n with
  | zero =>
    intro xs h
    cases xs with
    | nil => cases h
    | cons x xs =>
      cases xs with
      | nil => exact ⟨.nil, x, rfl, rfl⟩
      | cons z zs => exact absurd (show List.length zs + 1 + 1 = 0 + 1 from h) (by omega)
  | succ n ih =>
    intro xs h
    cases xs with
    | nil => cases h
    | cons x xs =>
      obtain ⟨ys, y, e, hl⟩ := ih xs (Nat.succ.inj h)
      exact ⟨.cons x ys, y, by rw [e]; rfl, by show List.length ys + 1 = n + 1; rw [hl]⟩

/-! ## Orthogonality of the environment -/

/-- A constant that is not a redex head: no value, not a recursor, not
`Quot.lift`/`Quot.ind` once `QUOT` is declared. -/
def Inert (env : Env) (c : Nat) : Prop :=
  (∀ (ci : ConstInfo), Env.find env c = .some ci → ci.value = .none ∧ ∀ (ri : RecInfo), ci.kind ≠ .recursor ri) ∧
  (quotOn env = true → c ≠ WK.quotLift ∧ c ≠ WK.quotInd)

/-- The redexes of the environment's constants do not overlap. -/
structure Env.Ortho (env : Env) : Prop where
  /-- Recursors have no value. -/
  recValue : ∀ (c : Nat) (ci : ConstInfo) (ri : RecInfo), Env.find env c = .some ci → ci.kind = .recursor ri →
    ci.value = .none
  /-- Once `QUOT` is declared, `Quot.lift` and `Quot.ind` are not recursors. -/
  recQuot : quotOn env = true → ∀ (c : Nat) (ci : ConstInfo) (ri : RecInfo), Env.find env c = .some ci →
    ci.kind = .recursor ri → c ≠ WK.quotLift ∧ c ≠ WK.quotInd
  /-- The constructors iota rules fire on are inert. -/
  ruleCtor : ∀ (c : Nat) (ci : ConstInfo) (ri : RecInfo) (k : Nat) (rule : RecRule), Env.find env c = .some ci →
    ci.kind = .recursor ri → findRule ri.rules k = .some rule → Inert env k
  /-- Constructors are inert. -/
  ctor : ∀ (c S np nf : Nat), Env.ctorOf env c = .some (S, (np, nf)) → Inert env c
  /-- The quotient constants have no value and are not recursors; `Quot.mk` is inert. -/
  quot : quotOn env = true →
    (∀ (ci : ConstInfo), Env.find env WK.quotLift = .some ci → ci.value = .none ∧ ∀ (ri : RecInfo), ci.kind ≠ .recursor ri) ∧
    (∀ (ci : ConstInfo), Env.find env WK.quotInd = .some ci → ci.value = .none ∧ ∀ (ri : RecInfo), ci.kind ≠ .recursor ri) ∧
    Inert env WK.quotMk

/-- `c` applied to `n` arguments has no redex at the root of the spine or
of a prefix of it. -/
def SpineInert (env : Env) (c n : Nat) : Prop :=
  (∀ (ci : ConstInfo), Env.find env c = .some ci → ci.value = .none) ∧
  (∀ (ci : ConstInfo) (ri : RecInfo), Env.find env c = .some ci → ci.kind = .recursor ri →
    n ≤ ri.nparams + ri.nmotives + ri.nminors + ri.nindices) ∧
  (quotOn env = true → c = WK.quotLift → n ≤ 5) ∧
  (quotOn env = true → c = WK.quotInd → n ≤ 4)

section
variable {env : Env}

theorem SpineInert.pred {c n : Nat} (h : SpineInert env c (n + 1)) : SpineInert env c n :=
  ⟨h.1, fun ci ri h1 h2 => by have := h.2.1 ci ri h1 h2; omega,
    fun hq hc => by have := h.2.2.1 hq hc; omega, fun hq hc => by have := h.2.2.2 hq hc; omega⟩

theorem Inert.spine {c : Nat} (h : Inert env c) (n : Nat) : SpineInert env c n :=
  ⟨fun ci hc => (h.1 ci hc).1, fun ci ri hc hk => absurd hk ((h.1 ci hc).2 ri),
    fun hq e => absurd e (h.2 hq).1, fun hq e => absurd e (h.2 hq).2⟩

theorem Env.Ortho.spine_rec (ho : Env.Ortho env) {c : Nat} {ci : ConstInfo} {ri : RecInfo}
    (h1 : Env.find env c = .some ci) (h2 : ci.kind = .recursor ri) :
    SpineInert env c (ri.nparams + ri.nmotives + ri.nminors + ri.nindices) := by
  refine ⟨fun ci' h => ?_, fun ci' ri' h h' => ?_, fun hq e => absurd e (ho.recQuot hq c ci ri h1 h2).1,
    fun hq e => absurd e (ho.recQuot hq c ci ri h1 h2).2⟩
  · rw [h1] at h; cases h; exact ho.recValue c ci ri h1 h2
  · rw [h1] at h; cases h; rw [h2] at h'; cases h'; exact Nat.le_refl _

theorem Env.Ortho.spine_quotLift (ho : Env.Ortho env) (hq : quotOn env = true) : SpineInert env WK.quotLift 5 :=
  ⟨fun ci h => ((ho.quot hq).1 ci h).1, fun ci ri h h' => absurd h' (((ho.quot hq).1 ci h).2 ri),
    fun _ _ => Nat.le_refl _, fun _ e => by cases e⟩

theorem Env.Ortho.spine_quotInd (ho : Env.Ortho env) (hq : quotOn env = true) : SpineInert env WK.quotInd 4 :=
  ⟨fun ci h => ((ho.quot hq).2.1 ci h).1, fun ci ri h h' => absurd h' (((ho.quot hq).2.1 ci h).2 ri),
    fun _ e => by cases e, fun _ _ => Nat.le_refl _⟩

/-! ## Inversion of parallel reduction -/

/-- What `a ⇛ X` says about `X`, by the shape of `a`. -/
def PInv (env : Env) (L : LCtx) : Expr → Expr → Prop
  | .bvar i, X => X = .bvar i ∨ ∃ (v : Expr), List.get? L i = .some (.some v) ∧ X = Expr.liftN (i + 1) 0 v
  | .sort l, X => ∃ (l' : Level), Level.Equiv l l' ∧ X = .sort l'
  | .const c ls, X => (∃ (ls' : List Level), Level.Equivs ls ls' ∧ X = .const c ls') ∨
      ∃ (ci : ConstInfo) (v : Expr) (ls' : List Level), Env.find env c = .some ci ∧ ci.value = .some v ∧
        List.length ls = ci.lparams ∧ Level.Equivs ls ls' ∧ X = Expr.instL ls' v
  | .app f a, X => (∃ (f' a' : Expr), PRed env L f f' ∧ PRed env L a a' ∧ X = .app f' a') ∨
      (∃ (A b b' a' : Expr), f = .lam A b ∧ PRed env (.cons .none L) b b' ∧ PRed env L a a' ∧ X = Expr.inst b' a') ∨
      (∃ (c k : Nat) (ls ls2 ls' ls3 : List Level) (ci : ConstInfo) (ri : RecInfo) (rule : RecRule)
        (args args2 cargs cargs2 : List Expr),
        f = Expr.apps (.const c ls) args ∧ a = Expr.apps (.const k ls') cargs ∧
        Env.find env c = .some ci ∧ ci.kind = .recursor ri ∧ List.length ls = ci.lparams ∧
        List.length args = ri.nparams + ri.nmotives + ri.nminors + ri.nindices ∧
        findRule ri.rules k = .some rule ∧ List.length cargs = rule.nparams + rule.nfields ∧
        PRed env L (Expr.apps (.const c ls) args) (Expr.apps (.const c ls2) args2) ∧
        List.length args2 = List.length args ∧
        PRed env L (Expr.apps (.const k ls') cargs) (Expr.apps (.const k ls3) cargs2) ∧
        List.length cargs2 = List.length cargs ∧
        X = Expr.apps (Expr.instL ls2 rule.rhs) (iotaArgs ri rule.nparams args2 cargs2)) ∨
      (∃ (ls ls2 ls' ls3 : List Level) (α r β g h α' r' x α2 r2 β2 g2 h2 α3 r3 x3 : Expr),
        quotOn env = true ∧ f = Expr.apps (.const WK.quotLift ls) [α, r, β, g, h] ∧
        a = Expr.apps (.const WK.quotMk ls') [α', r', x] ∧
        PRed env L (Expr.apps (.const WK.quotLift ls) [α, r, β, g, h])
          (Expr.apps (.const WK.quotLift ls2) [α2, r2, β2, g2, h2]) ∧
        PRed env L (Expr.apps (.const WK.quotMk ls') [α', r', x]) (Expr.apps (.const WK.quotMk ls3) [α3, r3, x3]) ∧
        X = .app g2 x3) ∨
      (∃ (ls ls2 ls' ls3 : List Level) (α r β h α' r' x α2 r2 β2 h2 α3 r3 x3 : Expr),
        quotOn env = true ∧ f = Expr.apps (.const WK.quotInd ls) [α, r, β, h] ∧
        a = Expr.apps (.const WK.quotMk ls') [α', r', x] ∧
        PRed env L (Expr.apps (.const WK.quotInd ls) [α, r, β, h])
          (Expr.apps (.const WK.quotInd ls2) [α2, r2, β2, h2]) ∧
        PRed env L (Expr.apps (.const WK.quotMk ls') [α', r', x]) (Expr.apps (.const WK.quotMk ls3) [α3, r3, x3]) ∧
        X = .app h2 x3)
  | .lam A b, X => ∃ (A' b' : Expr), PRed env L A A' ∧ PRed env (.cons .none L) b b' ∧ X = .lam A' b'
  | .pi A b, X => ∃ (A' b' : Expr), PRed env L A A' ∧ PRed env (.cons .none L) b b' ∧ X = .pi A' b'
  | .letE T v b, X =>
      (∃ (T' v' b' : Expr), PRed env L T T' ∧ PRed env L v v' ∧ PRed env (.cons .none L) b b' ∧ X = .letE T' v' b') ∨
      ∃ (v' b' : Expr), PRed env L v v' ∧ PRed env (.cons .none L) b b' ∧ X = Expr.inst b' v'
  | .lit n, X => X = .lit n ∨ (natStd env = true ∧ n = 0 ∧ X = .const WK.natZero .nil) ∨
      ∃ (m : Nat), natStd env = true ∧ n = m + 1 ∧ X = .app (.const WK.natSucc .nil) (.lit m)
  | .str s, X => X = .str s ∨ X = strExpand s
  | .proj S i e, X => (∃ (e' : Expr), PRed env L e e' ∧ X = .proj S i e') ∨
      ∃ (c np nf : Nat) (ls ls2 : List Level) (args args2 : List Expr),
        e = Expr.apps (.const c ls) args ∧ Env.ctorOf env c = .some (S, (np, nf)) ∧
        List.length args = np + nf ∧
        PRed env L (Expr.apps (.const c ls) args) (Expr.apps (.const c ls2) args2) ∧
        List.length args2 = List.length args ∧ List.get? args2 (np + i) = .some X

theorem PRed.inv {L : LCtx} {a X : Expr} (h : PRed env L a X) : PInv env L a X := by
  induction h with
  | bvar => exact Or.inl rfl
  | zetaDelta hi => exact Or.inr ⟨_, hi, rfl⟩
  | sort h => exact ⟨_, h, rfl⟩
  | const h => exact Or.inl ⟨_, h, rfl⟩
  | app h1 h2 _ _ => exact Or.inl ⟨_, _, h1, h2, rfl⟩
  | lam h1 h2 _ _ => exact ⟨_, _, h1, h2, rfl⟩
  | pi h1 h2 _ _ => exact ⟨_, _, h1, h2, rfl⟩
  | letE h1 h2 h3 _ _ _ => exact Or.inl ⟨_, _, _, h1, h2, h3, rfl⟩
  | lit => exact Or.inl rfl
  | str => exact Or.inl rfl
  | proj h _ => exact Or.inl ⟨_, h, rfl⟩
  | beta h1 h2 _ _ => exact Or.inr (Or.inl ⟨_, _, _, _, rfl, h1, h2, rfl⟩)
  | zeta h1 h2 _ _ => exact Or.inr ⟨_, _, h1, h2, rfl⟩
  | delta h1 h2 h3 h4 => exact Or.inr ⟨_, _, _, h1, h2, h3, h4, rfl⟩
  | iota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ _ =>
    exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      h10, rfl⟩))
  | projIota h1 h2 h3 h4 h5 _ => exact Or.inr ⟨_, _, _, _, _, _, _, rfl, h1, h2, h3, h4, h5⟩
  | litZero h => exact Or.inr (Or.inl ⟨h, rfl, rfl⟩)
  | litSucc h => exact Or.inr (Or.inr ⟨_, h, rfl, rfl⟩)
  | strLit => exact Or.inr rfl
  | quotLift hq h1 h2 _ _ =>
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq, rfl, rfl,
      h1, h2, rfl⟩)))
  | quotInd hq h1 h2 _ _ =>
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq, rfl, rfl,
      h1, h2, rfl⟩)))

/-- Parallel reduction of an inert spine stays an inert spine. -/
theorem PRed.spine {L : LCtx} : (n c : Nat) → (ls : List Level) → (args : List Expr) → (X : Expr) →
    List.length args = n → SpineInert env c n → PRed env L (Expr.apps (.const c ls) args) X →
    ∃ (ls' : List Level) (args' : List Expr), X = Expr.apps (.const c ls') args' ∧ Level.Equivs ls ls' ∧
      PReds env L args args' := by
  intro n
  induction n with
  | zero =>
    intro c ls args X hl hs h
    cases args with
    | cons _ _ => cases hl
    | nil =>
      cases PRed.inv h with
      | inl h1 => obtain ⟨ls', h2, e⟩ := h1; exact ⟨ls', .nil, e, h2, PReds.nil⟩
      | inr h1 =>
        obtain ⟨ci, v, ls', hf, hv, _, _, _⟩ := h1
        rw [hs.1 ci hf] at hv
        cases hv
  | succ n ih =>
    intro c ls args X hl hs h
    obtain ⟨init, y, e, hn⟩ := exists_snoc n args hl
    rw [e, apps_snoc] at h
    rw [e]
    cases PRed.inv h with
    | inl h1 =>
      obtain ⟨f', a', hf, ha, eX⟩ := h1
      obtain ⟨ls', init', ef, hls, hps⟩ := ih c ls init f' hn hs.pred hf
      rw [ef] at eX
      exact ⟨ls', init' ++ .cons a' .nil, by rw [eX, apps_snoc], hls, PReds.append hps _ _ (PReds.cons ha PReds.nil)⟩
    | inr h1 =>
      cases h1 with
      | inl h2 => obtain ⟨A, b, _, _, ef, _⟩ := h2; exact absurd ef (fun e => apps_const_ne_lam e)
      | inr h2 =>
        cases h2 with
        | inl h3 =>
          obtain ⟨c2, k, ls0, ls2, ls', ls3, ci, ri, rule, args0, args2, cargs, cargs2, ef, _, hf, hk, _, hl0, _⟩ := h3
          obtain ⟨ec, _, ea⟩ := apps_const_inj ef
          rw [← ec] at hf
          have := hs.2.1 ci ri hf hk
          rw [← ea, hn] at hl0
          exfalso; omega
        | inr h3 =>
          cases h3 with
          | inl h4 =>
            obtain ⟨ls0, _, _, _, α, r, β, g, hh, _, _, _, _, _, _, _, _, _, _, _, hq, ef, _⟩ := h4
            obtain ⟨ec, _, ea⟩ := apps_const_inj ef
            have := hs.2.2.1 hq ec
            rw [ea] at hn
            have hn' : 5 = n := hn
            exfalso; omega
          | inr h4 =>
            obtain ⟨ls0, _, _, _, α, r, β, hh, _, _, _, _, _, _, _, _, _, _, hq, ef, _⟩ := h4
            obtain ⟨ec, _, ea⟩ := apps_const_inj ef
            have := hs.2.2.2 hq ec
            rw [ea] at hn
            have hn' : 4 = n := hn
            exfalso; omega

end

/-! ## Complete development -/

/-- `c.{ls}` unfolds. -/
def DeltaRedex (env : Env) (c : Nat) (ls : List Level) : Prop :=
  ∃ (ci : ConstInfo) (v : Expr), Env.find env c = .some ci ∧ ci.value = .some v ∧ List.length ls = ci.lparams

/-- The recursor `c.{ls} args` fires on the constructor application `k cargs`. -/
def IotaOK (env : Env) (c : Nat) (ls : List Level) (args : List Expr) (k : Nat) (cargs : List Expr) : Prop :=
  ∃ (ci : ConstInfo) (ri : RecInfo) (rule : RecRule), Env.find env c = .some ci ∧ ci.kind = .recursor ri ∧
    List.length ls = ci.lparams ∧ List.length args = ri.nparams + ri.nmotives + ri.nminors + ri.nindices ∧
    findRule ri.rules k = .some rule ∧ List.length cargs = rule.nparams + rule.nfields

/-- `c args` is `Quot.lift` or `Quot.ind`, applied to `Quot.mk` (`k cargs`). -/
def QuotRedOK (env : Env) (c : Nat) (args : List Expr) (k : Nat) (cargs : List Expr) : Prop :=
  quotOn env = true ∧ k = WK.quotMk ∧ List.length cargs = 3 ∧
    ((c = WK.quotLift ∧ List.length args = 5) ∨ (c = WK.quotInd ∧ List.length args = 4))

/-- `f a` is a beta, iota or quotient redex. -/
def AppRedex (env : Env) (f a : Expr) : Prop :=
  (∃ (A b : Expr), f = .lam A b) ∨
  (∃ (c : Nat) (ls : List Level) (args : List Expr), f = Expr.apps (.const c ls) args ∧
    ∃ (k : Nat) (ls' : List Level) (cargs : List Expr), a = Expr.apps (.const k ls') cargs ∧
      IotaOK env c ls args k cargs) ∨
  (∃ (c : Nat) (ls : List Level) (args : List Expr), f = Expr.apps (.const c ls) args ∧
    ∃ (k : Nat) (ls' : List Level) (cargs : List Expr), a = Expr.apps (.const k ls') cargs ∧
      QuotRedOK env c args k cargs)

/-- The constructor application `c args` has an `i`-th field of structure `S`. -/
def ProjOK (env : Env) (S i c : Nat) (args : List Expr) : Prop :=
  ∃ (np nf : Nat) (x : Expr), Env.ctorOf env c = .some (S, (np, nf)) ∧ List.length args = np + nf ∧
    List.get? args (np + i) = .some x

/-- `proj S i e` is a projection redex. -/
def ProjRedex (env : Env) (S i : Nat) (e : Expr) : Prop :=
  ∃ (c : Nat) (ls : List Level) (args : List Expr), e = Expr.apps (.const c ls) args ∧ ProjOK env S i c args

/-- The complete development `a*` of `a`: every redex of `a` contracted. -/
inductive Dev (env : Env) : LCtx → Expr → Expr → Prop where
  | bvar {L : LCtx} {i : Nat} : (∀ (v : Expr), List.get? L i ≠ .some (.some v)) → Dev env L (.bvar i) (.bvar i)
  | zetaDelta {L : LCtx} {i : Nat} {v : Expr} :
      List.get? L i = .some (.some v) → Dev env L (.bvar i) (Expr.liftN (i + 1) 0 v)
  | sort {L : LCtx} {l : Level} : Dev env L (.sort l) (.sort l)
  | const {L : LCtx} {c : Nat} {ls : List Level} : ¬DeltaRedex env c ls → Dev env L (.const c ls) (.const c ls)
  | delta {L : LCtx} {c : Nat} {ls : List Level} {ci : ConstInfo} {v : Expr} :
      Env.find env c = .some ci → ci.value = .some v → List.length ls = ci.lparams →
      Dev env L (.const c ls) (Expr.instL ls v)
  | app {L : LCtx} {f f' a a' : Expr} :
      ¬AppRedex env f a → Dev env L f f' → Dev env L a a' → Dev env L (.app f a) (.app f' a')
  | beta {L : LCtx} {A b b' a a' : Expr} :
      Dev env (.cons .none L) b b' → Dev env L a a' → Dev env L (.app (.lam A b) a) (Expr.inst b' a')
  | iota {L : LCtx} {c k : Nat} {ls ls' : List Level} {ci : ConstInfo} {ri : RecInfo} {rule : RecRule}
      {args args2 cargs cargs2 : List Expr} :
      Env.find env c = .some ci → ci.kind = .recursor ri → List.length ls = ci.lparams →
      List.length args = ri.nparams + ri.nmotives + ri.nminors + ri.nindices →
      findRule ri.rules k = .some rule → List.length cargs = rule.nparams + rule.nfields →
      Dev env L (Expr.apps (.const c ls) args) (Expr.apps (.const c ls) args2) →
      Dev env L (Expr.apps (.const k ls') cargs) (Expr.apps (.const k ls') cargs2) →
      Dev env L (.app (Expr.apps (.const c ls) args) (Expr.apps (.const k ls') cargs))
        (Expr.apps (Expr.instL ls rule.rhs) (iotaArgs ri rule.nparams args2 cargs2))
  | quotLift {L : LCtx} {ls ls' : List Level} {α r β g h α' r' x α2 r2 β2 g2 h2 α3 r3 x3 : Expr} :
      quotOn env = true →
      Dev env L (Expr.apps (.const WK.quotLift ls) [α, r, β, g, h])
        (Expr.apps (.const WK.quotLift ls) [α2, r2, β2, g2, h2]) →
      Dev env L (Expr.apps (.const WK.quotMk ls') [α', r', x]) (Expr.apps (.const WK.quotMk ls') [α3, r3, x3]) →
      Dev env L (.app (Expr.apps (.const WK.quotLift ls) [α, r, β, g, h])
        (Expr.apps (.const WK.quotMk ls') [α', r', x])) (.app g2 x3)
  | quotInd {L : LCtx} {ls ls' : List Level} {α r β h α' r' x α2 r2 β2 h2 α3 r3 x3 : Expr} :
      quotOn env = true →
      Dev env L (Expr.apps (.const WK.quotInd ls) [α, r, β, h])
        (Expr.apps (.const WK.quotInd ls) [α2, r2, β2, h2]) →
      Dev env L (Expr.apps (.const WK.quotMk ls') [α', r', x]) (Expr.apps (.const WK.quotMk ls') [α3, r3, x3]) →
      Dev env L (.app (Expr.apps (.const WK.quotInd ls) [α, r, β, h])
        (Expr.apps (.const WK.quotMk ls') [α', r', x])) (.app h2 x3)
  | lam {L : LCtx} {A A' b b' : Expr} :
      Dev env L A A' → Dev env (.cons .none L) b b' → Dev env L (.lam A b) (.lam A' b')
  | pi {L : LCtx} {A A' b b' : Expr} :
      Dev env L A A' → Dev env (.cons .none L) b b' → Dev env L (.pi A b) (.pi A' b')
  | letE {L : LCtx} {T v v' b b' : Expr} :
      Dev env L v v' → Dev env (.cons .none L) b b' → Dev env L (.letE T v b) (Expr.inst b' v')
  | lit {L : LCtx} {n : Nat} : natStd env = false → Dev env L (.lit n) (.lit n)
  | litZero {L : LCtx} : natStd env = true → Dev env L (.lit 0) (.const WK.natZero .nil)
  | litSucc {L : LCtx} {n : Nat} :
      natStd env = true → Dev env L (.lit (n + 1)) (.app (.const WK.natSucc .nil) (.lit n))
  | str {L : LCtx} {s : List Nat} : Dev env L (.str s) (strExpand s)
  | proj {L : LCtx} {S i : Nat} {e e' : Expr} :
      ¬ProjRedex env S i e → Dev env L e e' → Dev env L (.proj S i e) (.proj S i e')
  | projIota {L : LCtx} {S i c np nf : Nat} {ls : List Level} {args args2 : List Expr} {x : Expr} :
      Env.ctorOf env c = .some (S, (np, nf)) → List.length args = np + nf →
      Dev env L (Expr.apps (.const c ls) args) (Expr.apps (.const c ls) args2) →
      List.get? args2 (np + i) = .some x →
      Dev env L (.proj S i (Expr.apps (.const c ls) args)) x

/-- Pointwise complete development. -/
inductive Devs (env : Env) (L : LCtx) : List Expr → List Expr → Prop where
  | nil : Devs env L .nil .nil
  | cons {a a' : Expr} {as as' : List Expr} : Dev env L a a' → Devs env L as as' → Devs env L (a :: as) (a' :: as')

section
variable {env : Env}

theorem Devs.length {L : LCtx} {as as' : List Expr} (h : Devs env L as as') : List.length as = List.length as' := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem Devs.get {L : LCtx} {as as' : List Expr} (h : Devs env L as as') :
    ∀ (i : Nat) (a : Expr), List.get? as i = .some a → ∃ a', List.get? as' i = .some a' ∧ Dev env L a a' := by
  induction h with
  | nil => intro i a h; cases h
  | cons ha _ ih =>
    intro i a hi
    cases i with
    | zero => cases hi; exact ⟨_, rfl, ha⟩
    | succ i => exact ih i a hi

theorem Devs.get' {L : LCtx} {as as' : List Expr} (h : Devs env L as as') :
    ∀ (i : Nat) (a' : Expr), List.get? as' i = .some a' → ∃ a, List.get? as i = .some a ∧ Dev env L a a' := by
  induction h with
  | nil => intro i a h; cases h
  | cons ha _ ih =>
    intro i a hi
    cases i with
    | zero => cases hi; exact ⟨_, rfl, ha⟩
    | succ i => exact ih i a hi

theorem Devs.append {L : LCtx} {as as' : List Expr} (h : Devs env L as as') :
    (bs bs' : List Expr) → Devs env L bs bs' → Devs env L (as ++ bs) (as' ++ bs') := by
  induction h with
  | nil => intro bs bs' hb; exact hb
  | cons ha _ ih => intro bs bs' hb; exact Devs.cons ha (ih bs bs' hb)

/-- What `Dev a X` says about `X`, by the shape of `a`. -/
def DevInv (env : Env) (L : LCtx) : Expr → Expr → Prop
  | .bvar i, X => ((∀ (v : Expr), List.get? L i ≠ .some (.some v)) ∧ X = .bvar i) ∨
      ∃ (v : Expr), List.get? L i = .some (.some v) ∧ X = Expr.liftN (i + 1) 0 v
  | .sort l, X => X = .sort l
  | .const c ls, X => (¬DeltaRedex env c ls ∧ X = .const c ls) ∨
      ∃ (ci : ConstInfo) (v : Expr), Env.find env c = .some ci ∧ ci.value = .some v ∧
        List.length ls = ci.lparams ∧ X = Expr.instL ls v
  | .app f a, X => (¬AppRedex env f a ∧ ∃ (f' a' : Expr), Dev env L f f' ∧ Dev env L a a' ∧ X = .app f' a') ∨
      (∃ (A b b' a' : Expr), f = .lam A b ∧ Dev env (.cons .none L) b b' ∧ Dev env L a a' ∧ X = Expr.inst b' a') ∨
      (∃ (c k : Nat) (ls ls' : List Level) (ci : ConstInfo) (ri : RecInfo) (rule : RecRule)
        (args args2 cargs cargs2 : List Expr),
        f = Expr.apps (.const c ls) args ∧ a = Expr.apps (.const k ls') cargs ∧
        Env.find env c = .some ci ∧ ci.kind = .recursor ri ∧ List.length ls = ci.lparams ∧
        List.length args = ri.nparams + ri.nmotives + ri.nminors + ri.nindices ∧
        findRule ri.rules k = .some rule ∧ List.length cargs = rule.nparams + rule.nfields ∧
        Dev env L (Expr.apps (.const c ls) args) (Expr.apps (.const c ls) args2) ∧
        Dev env L (Expr.apps (.const k ls') cargs) (Expr.apps (.const k ls') cargs2) ∧
        X = Expr.apps (Expr.instL ls rule.rhs) (iotaArgs ri rule.nparams args2 cargs2)) ∨
      (∃ (ls ls' : List Level) (α r β g h α' r' x α2 r2 β2 g2 h2 α3 r3 x3 : Expr),
        quotOn env = true ∧ f = Expr.apps (.const WK.quotLift ls) [α, r, β, g, h] ∧
        a = Expr.apps (.const WK.quotMk ls') [α', r', x] ∧
        Dev env L (Expr.apps (.const WK.quotLift ls) [α, r, β, g, h])
          (Expr.apps (.const WK.quotLift ls) [α2, r2, β2, g2, h2]) ∧
        Dev env L (Expr.apps (.const WK.quotMk ls') [α', r', x]) (Expr.apps (.const WK.quotMk ls') [α3, r3, x3]) ∧
        X = .app g2 x3) ∨
      (∃ (ls ls' : List Level) (α r β h α' r' x α2 r2 β2 h2 α3 r3 x3 : Expr),
        quotOn env = true ∧ f = Expr.apps (.const WK.quotInd ls) [α, r, β, h] ∧
        a = Expr.apps (.const WK.quotMk ls') [α', r', x] ∧
        Dev env L (Expr.apps (.const WK.quotInd ls) [α, r, β, h])
          (Expr.apps (.const WK.quotInd ls) [α2, r2, β2, h2]) ∧
        Dev env L (Expr.apps (.const WK.quotMk ls') [α', r', x]) (Expr.apps (.const WK.quotMk ls') [α3, r3, x3]) ∧
        X = .app h2 x3)
  | .lam A b, X => ∃ (A' b' : Expr), Dev env L A A' ∧ Dev env (.cons .none L) b b' ∧ X = .lam A' b'
  | .pi A b, X => ∃ (A' b' : Expr), Dev env L A A' ∧ Dev env (.cons .none L) b b' ∧ X = .pi A' b'
  | .letE _ v b, X => ∃ (v' b' : Expr), Dev env L v v' ∧ Dev env (.cons .none L) b b' ∧ X = Expr.inst b' v'
  | .lit n, X => (natStd env = false ∧ X = .lit n) ∨ (natStd env = true ∧ n = 0 ∧ X = .const WK.natZero .nil) ∨
      ∃ (m : Nat), natStd env = true ∧ n = m + 1 ∧ X = .app (.const WK.natSucc .nil) (.lit m)
  | .str s, X => X = strExpand s
  | .proj S i e, X => (¬ProjRedex env S i e ∧ ∃ (e' : Expr), Dev env L e e' ∧ X = .proj S i e') ∨
      ∃ (c np nf : Nat) (ls : List Level) (args args2 : List Expr),
        e = Expr.apps (.const c ls) args ∧ Env.ctorOf env c = .some (S, (np, nf)) ∧
        List.length args = np + nf ∧
        Dev env L (Expr.apps (.const c ls) args) (Expr.apps (.const c ls) args2) ∧ List.get? args2 (np + i) = .some X

theorem Dev.inv {L : LCtx} {a X : Expr} (h : Dev env L a X) : DevInv env L a X := by
  induction h with
  | bvar h => exact Or.inl ⟨h, rfl⟩
  | zetaDelta hi => exact Or.inr ⟨_, hi, rfl⟩
  | sort => rfl
  | const h => exact Or.inl ⟨h, rfl⟩
  | delta h1 h2 h3 => exact Or.inr ⟨_, _, h1, h2, h3, rfl⟩
  | app hr h1 h2 _ _ => exact Or.inl ⟨hr, _, _, h1, h2, rfl⟩
  | beta h1 h2 _ _ => exact Or.inr (Or.inl ⟨_, _, _, _, rfl, h1, h2, rfl⟩)
  | iota h1 h2 h3 h4 h5 h6 h7 h8 _ _ =>
    exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩))
  | quotLift hq h1 h2 _ _ =>
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq, rfl, rfl,
      h1, h2, rfl⟩)))
  | quotInd hq h1 h2 _ _ =>
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq, rfl, rfl,
      h1, h2, rfl⟩)))
  | lam h1 h2 _ _ => exact ⟨_, _, h1, h2, rfl⟩
  | pi h1 h2 _ _ => exact ⟨_, _, h1, h2, rfl⟩
  | letE h1 h2 _ _ => exact ⟨_, _, h1, h2, rfl⟩
  | lit h => exact Or.inl ⟨h, rfl⟩
  | litZero h => exact Or.inr (Or.inl ⟨h, rfl, rfl⟩)
  | litSucc h => exact Or.inr (Or.inr ⟨_, h, rfl, rfl⟩)
  | str => rfl
  | proj hr h _ => exact Or.inl ⟨hr, _, h, rfl⟩
  | projIota h1 h2 h3 h4 _ => exact Or.inr ⟨_, _, _, _, _, _, rfl, h1, h2, h3, h4⟩

/-- The complete development of an inert spine develops the arguments. -/
theorem Dev.spine {L : LCtx} : (n c : Nat) → (ls : List Level) → (args : List Expr) → (X : Expr) →
    List.length args = n → SpineInert env c n → Dev env L (Expr.apps (.const c ls) args) X →
    ∃ (args' : List Expr), X = Expr.apps (.const c ls) args' ∧ Devs env L args args' := by
  intro n
  induction n with
  | zero =>
    intro c ls args X hl hs h
    cases args with
    | cons _ _ => cases hl
    | nil =>
      cases Dev.inv h with
      | inl h1 => exact ⟨.nil, h1.2, Devs.nil⟩
      | inr h1 =>
        obtain ⟨ci, v, hf, hv, _, _⟩ := h1
        rw [hs.1 ci hf] at hv
        cases hv
  | succ n ih =>
    intro c ls args X hl hs h
    obtain ⟨init, y, e, hn⟩ := exists_snoc n args hl
    rw [e, apps_snoc] at h
    rw [e]
    cases Dev.inv h with
    | inl h1 =>
      obtain ⟨_, f', a', hf, ha, eX⟩ := h1
      obtain ⟨init', ef, hps⟩ := ih c ls init f' hn hs.pred hf
      rw [ef] at eX
      exact ⟨init' ++ .cons a' .nil, by rw [eX, apps_snoc], Devs.append hps _ _ (Devs.cons ha Devs.nil)⟩
    | inr h1 =>
      cases h1 with
      | inl h2 => obtain ⟨A, b, _, _, ef, _⟩ := h2; exact absurd ef (fun e => apps_const_ne_lam e)
      | inr h2 =>
        cases h2 with
        | inl h3 =>
          obtain ⟨c2, k, ls0, ls', ci, ri, rule, args0, args2, cargs, cargs2, ef, _, hf, hk, _, hl0, _⟩ := h3
          obtain ⟨ec, _, ea⟩ := apps_const_inj ef
          rw [← ec] at hf
          have := hs.2.1 ci ri hf hk
          rw [← ea, hn] at hl0
          exfalso; omega
        | inr h3 =>
          cases h3 with
          | inl h4 =>
            obtain ⟨ls0, _, α, r, β, g, hh, _, _, _, _, _, _, _, _, _, _, _, hq, ef, _⟩ := h4
            obtain ⟨ec, _, ea⟩ := apps_const_inj ef
            have := hs.2.2.1 hq ec
            rw [ea] at hn
            have hn' : 5 = n := hn
            exfalso; omega
          | inr h4 =>
            obtain ⟨ls0, _, α, r, β, hh, _, _, _, _, _, _, _, _, _, _, hq, ef, _⟩ := h4
            obtain ⟨ec, _, ea⟩ := apps_const_inj ef
            have := hs.2.2.2 hq ec
            rw [ea] at hn
            have hn' : 4 = n := hn
            exfalso; omega

theorem spineAux_eq' : (e : Expr) → (as : List Expr) →
    Expr.apps (Expr.spineAux e as).1 (Expr.spineAux e as).2 = Expr.apps e as := by
  intro e
  induction e with
  | app f a ihf iha => intro as; exact ihf (.cons a as)
  | _ => intro as; rfl

theorem spine_eq' (e : Expr) : Expr.apps (Expr.spine e).1 (Expr.spine e).2 = e := spineAux_eq' e .nil

theorem apps_const_or (e : Expr) :
    (∃ (c : Nat) (ls : List Level) (args : List Expr), e = Expr.apps (.const c ls) args) ∨
    ∀ (c : Nat) (ls : List Level) (args : List Expr), e ≠ Expr.apps (.const c ls) args := by
  cases h : (Expr.spine e).1 with
  | const c ls =>
    left
    have := spine_eq' e
    rw [h] at this
    exact ⟨c, ls, _, this.symm⟩
  | _ =>
    right
    intro c ls args he
    have e3 : (Expr.spine e).1 = (Expr.spine (Expr.apps (.const c ls) args)).1 := by rw [he]
    rw [spine_apps_const] at e3
    rw [h] at e3
    cases e3

theorem apps_const_dec (e : Expr) (P : Nat → List Level → List Expr → Prop)
    (hP : ∀ (c : Nat) (ls : List Level) (args : List Expr), P c ls args ∨ ¬P c ls args) :
    (∃ (c : Nat) (ls : List Level) (args : List Expr), e = Expr.apps (.const c ls) args ∧ P c ls args) ∨
    ¬∃ (c : Nat) (ls : List Level) (args : List Expr), e = Expr.apps (.const c ls) args ∧ P c ls args := by
  cases apps_const_or e with
  | inl h =>
    obtain ⟨c, ls, args, he⟩ := h
    cases hP c ls args with
    | inl hp => exact Or.inl ⟨c, ls, args, he, hp⟩
    | inr hp =>
      right
      intro h2
      obtain ⟨c', ls', args', he', hp'⟩ := h2
      rw [he] at he'
      obtain ⟨e1, e2, e3⟩ := apps_const_inj he'
      rw [e1, e2, e3] at hp
      exact hp hp'
  | inr h =>
    right
    intro h2
    obtain ⟨c', ls', args', he', _⟩ := h2
    exact h c' ls' args' he'

theorem nat_dec (a b : Nat) : a = b ∨ a ≠ b := by
  by_cases h : a = b
  · exact Or.inl h
  · exact Or.inr h

theorem IotaOK.dec (env : Env) (c : Nat) (ls : List Level) (args : List Expr) (k : Nat) (cargs : List Expr) :
    IotaOK env c ls args k cargs ∨ ¬IotaOK env c ls args k cargs := by
  cases h1 : Env.find env c with
  | none => right; intro h; obtain ⟨ci, _, _, h', _⟩ := h; rw [h1] at h'; cases h'
  | some ci =>
    cases h2 : ci.kind with
    | recursor ri =>
      cases h5 : findRule ri.rules k with
      | none =>
        right; intro h; obtain ⟨ci', ri', rule, h', h2', _, _, h5', _⟩ := h
        rw [h1] at h'; cases h'; rw [h2] at h2'; cases h2'; rw [h5] at h5'; cases h5'
      | some rule =>
        cases nat_dec (List.length ls) ci.lparams with
        | inr h3 =>
          right; intro h; obtain ⟨ci', _, _, h', _, h3', _⟩ := h
          rw [h1] at h'; cases h'; exact h3 h3'
        | inl h3 =>
          cases nat_dec (List.length args) (ri.nparams + ri.nmotives + ri.nminors + ri.nindices) with
          | inr h4 =>
            right; intro h; obtain ⟨ci', ri', _, h', h2', _, h4', _⟩ := h
            rw [h1] at h'; cases h'; rw [h2] at h2'; cases h2'; exact h4 h4'
          | inl h4 =>
            cases nat_dec (List.length cargs) (rule.nparams + rule.nfields) with
            | inr h6 =>
              right; intro h; obtain ⟨ci', ri', rule', h', h2', _, _, h5', h6'⟩ := h
              rw [h1] at h'; cases h'; rw [h2] at h2'; cases h2'; rw [h5] at h5'; cases h5'; exact h6 h6'
            | inl h6 => exact Or.inl ⟨ci, ri, rule, h1, h2, h3, h4, h5, h6⟩
    | _ =>
      right; intro h; obtain ⟨ci', _, _, h', h2', _⟩ := h
      rw [h1] at h'; cases h'; rw [h2] at h2'; cases h2'

theorem QuotRedOK.dec (env : Env) (c : Nat) (args : List Expr) (k : Nat) (cargs : List Expr) :
    QuotRedOK env c args k cargs ∨ ¬QuotRedOK env c args k cargs := by
  cases hq : quotOn env with
  | false => right; intro h; have h' := h.1; rw [hq] at h'; cases h'
  | true =>
    cases nat_dec k WK.quotMk with
    | inr hk => right; intro h; exact hk h.2.1
    | inl hk =>
      cases nat_dec (List.length cargs) 3 with
      | inr hc => right; intro h; exact hc h.2.2.1
      | inl hc =>
        cases nat_dec c WK.quotLift with
        | inl e1 =>
          cases nat_dec (List.length args) 5 with
          | inl e2 => exact Or.inl ⟨hq, hk, hc, Or.inl ⟨e1, e2⟩⟩
          | inr e2 =>
            right; intro h
            cases h.2.2.2 with
            | inl h' => exact e2 h'.2
            | inr h' => rw [e1] at h'; exact absurd h'.1 (by decide)
        | inr e1 =>
          cases nat_dec c WK.quotInd with
          | inl e3 =>
            cases nat_dec (List.length args) 4 with
            | inl e2 => exact Or.inl ⟨hq, hk, hc, Or.inr ⟨e3, e2⟩⟩
            | inr e2 =>
              right; intro h
              cases h.2.2.2 with
              | inl h' => exact e1 h'.1
              | inr h' => exact e2 h'.2
          | inr e3 =>
            right; intro h
            cases h.2.2.2 with
            | inl h' => exact e1 h'.1
            | inr h' => exact e3 h'.1

theorem AppRedex.dec (env : Env) (f a : Expr) : AppRedex env f a ∨ ¬AppRedex env f a := by
  have d1 : (∃ (A b : Expr), f = .lam A b) ∨ ¬∃ (A b : Expr), f = .lam A b := by
    cases f with
    | lam A b => exact Or.inl ⟨A, b, rfl⟩
    | _ => right; intro h; obtain ⟨A, b, h⟩ := h; cases h
  have d2 := apps_const_dec f _ (fun c ls args => apps_const_dec a _ (fun k ls' cargs => IotaOK.dec env c ls args k cargs))
  have d3 := apps_const_dec f _ (fun c ls args => apps_const_dec a _ (fun k ls' cargs => QuotRedOK.dec env c args k cargs))
  cases d1 with
  | inl h => exact Or.inl (Or.inl h)
  | inr n1 =>
    cases d2 with
    | inl h => exact Or.inl (Or.inr (Or.inl h))
    | inr n2 =>
      cases d3 with
      | inl h => exact Or.inl (Or.inr (Or.inr h))
      | inr n3 =>
        right; intro h
        cases h with
        | inl h => exact n1 h
        | inr h =>
          cases h with
          | inl h => exact n2 h
          | inr h => exact n3 h

theorem ProjOK.dec (env : Env) (S i c : Nat) (args : List Expr) : ProjOK env S i c args ∨ ¬ProjOK env S i c args := by
  cases h1 : Env.ctorOf env c with
  | none => right; intro h; obtain ⟨_, _, _, h', _⟩ := h; rw [h1] at h'; cases h'
  | some p =>
    obtain ⟨S', np, nf⟩ := p
    cases nat_dec S' S with
    | inr hS => right; intro h; obtain ⟨_, _, _, h', _⟩ := h; rw [h1] at h'; cases h'; exact hS rfl
    | inl hS =>
      cases nat_dec (List.length args) (np + nf) with
      | inr hl =>
        right; intro h; obtain ⟨np', nf', _, h', hl', _⟩ := h; rw [h1] at h'; cases h'; exact hl hl'
      | inl hl =>
        cases hx : List.get? args (np + i) with
        | none =>
          right; intro h; obtain ⟨np', nf', _, h', _, hx'⟩ := h; rw [h1] at h'; cases h'; rw [hx] at hx'; cases hx'
        | some x => rw [hS] at h1; exact Or.inl ⟨np, nf, x, h1, hl, hx⟩

theorem ProjRedex.dec (env : Env) (S i : Nat) (e : Expr) : ProjRedex env S i e ∨ ¬ProjRedex env S i e :=
  apps_const_dec e _ (fun c _ args => ProjOK.dec env S i c args)

theorem DeltaRedex.dec (env : Env) (c : Nat) (ls : List Level) : DeltaRedex env c ls ∨ ¬DeltaRedex env c ls := by
  cases h1 : Env.find env c with
  | none => right; intro h; obtain ⟨_, _, h', _⟩ := h; rw [h1] at h'; cases h'
  | some ci =>
    cases h2 : ci.value with
    | none => right; intro h; obtain ⟨_, _, h', h2', _⟩ := h; rw [h1] at h'; cases h'; rw [h2] at h2'; cases h2'
    | some v =>
      cases nat_dec (List.length ls) ci.lparams with
      | inl h3 => exact Or.inl ⟨ci, v, h1, h2, h3⟩
      | inr h3 => right; intro h; obtain ⟨_, _, h', _, h3'⟩ := h; rw [h1] at h'; cases h'; exact h3 h3'

theorem list_cons_of {α : Type} {xs : List α} {n : Nat} (h : List.length xs = n + 1) :
    ∃ (a : α) (ys : List α), xs = a :: ys ∧ List.length ys = n := by
  cases xs with
  | nil => cases h
  | cons a ys => exact ⟨a, ys, rfl, Nat.succ.inj h⟩

theorem list_nil_of {α : Type} {xs : List α} (h : List.length xs = 0) : xs = .nil := by
  cases xs with
  | nil => rfl
  | cons a ys => cases h

theorem list_three {α : Type} {xs : List α} (h : List.length xs = 3) : ∃ (a b c : α), xs = [a, b, c] := by
  obtain ⟨a, x1, e1, h1⟩ := list_cons_of h
  obtain ⟨b, x2, e2, h2⟩ := list_cons_of h1
  obtain ⟨c, x3, e3, h3⟩ := list_cons_of h2
  rw [e1, e2, e3, list_nil_of h3]
  exact ⟨a, b, c, rfl⟩

theorem list_four {α : Type} {xs : List α} (h : List.length xs = 4) : ∃ (a b c d : α), xs = [a, b, c, d] := by
  obtain ⟨a, x1, e1, h1⟩ := list_cons_of h
  obtain ⟨b, c, d, e2⟩ := list_three h1
  rw [e1, e2]
  exact ⟨a, b, c, d, rfl⟩

theorem list_five {α : Type} {xs : List α} (h : List.length xs = 5) : ∃ (a b c d e : α), xs = [a, b, c, d, e] := by
  obtain ⟨a, x1, e1, h1⟩ := list_cons_of h
  obtain ⟨b, c, d, e, e2⟩ := list_four h1
  rw [e1, e2]
  exact ⟨a, b, c, d, e, rfl⟩

theorem Devs.cons_inv {L : LCtx} {a : Expr} {as ys : List Expr} (h : Devs env L (a :: as) ys) :
    ∃ (b : Expr) (bs : List Expr), ys = b :: bs ∧ Dev env L a b ∧ Devs env L as bs := by
  cases h with
  | cons h1 h2 => exact ⟨_, _, rfl, h1, h2⟩

theorem Devs.nil_inv {L : LCtx} {ys : List Expr} (h : Devs env L .nil ys) : ys = .nil := by
  cases h
  rfl

theorem Devs.five {L : LCtx} {a1 a2 a3 a4 a5 : Expr} {ys : List Expr} (h : Devs env L [a1, a2, a3, a4, a5] ys) :
    ∃ (b1 b2 b3 b4 b5 : Expr), ys = [b1, b2, b3, b4, b5] ∧ Dev env L a4 b4 := by
  obtain ⟨b1, ys1, e1, _, h1⟩ := Devs.cons_inv h
  obtain ⟨b2, ys2, e2, _, h2⟩ := Devs.cons_inv h1
  obtain ⟨b3, ys3, e3, _, h3⟩ := Devs.cons_inv h2
  obtain ⟨b4, ys4, e4, d4, h4⟩ := Devs.cons_inv h3
  obtain ⟨b5, ys5, e5, _, h5⟩ := Devs.cons_inv h4
  rw [Devs.nil_inv h5] at e5
  rw [e1, e2, e3, e4, e5]
  exact ⟨b1, b2, b3, b4, b5, rfl, d4⟩

theorem Devs.four {L : LCtx} {a1 a2 a3 a4 : Expr} {ys : List Expr} (h : Devs env L [a1, a2, a3, a4] ys) :
    ∃ (b1 b2 b3 b4 : Expr), ys = [b1, b2, b3, b4] := by
  obtain ⟨b1, ys1, e1, _, h1⟩ := Devs.cons_inv h
  obtain ⟨b2, ys2, e2, _, h2⟩ := Devs.cons_inv h1
  obtain ⟨b3, ys3, e3, _, h3⟩ := Devs.cons_inv h2
  obtain ⟨b4, ys4, e4, _, h4⟩ := Devs.cons_inv h3
  rw [Devs.nil_inv h4] at e4
  rw [e1, e2, e3, e4]
  exact ⟨b1, b2, b3, b4, rfl⟩

theorem Devs.three {L : LCtx} {a1 a2 a3 : Expr} {ys : List Expr} (h : Devs env L [a1, a2, a3] ys) :
    ∃ (b1 b2 b3 : Expr), ys = [b1, b2, b3] := by
  obtain ⟨b1, ys1, e1, _, h1⟩ := Devs.cons_inv h
  obtain ⟨b2, ys2, e2, _, h2⟩ := Devs.cons_inv h1
  obtain ⟨b3, ys3, e3, _, h3⟩ := Devs.cons_inv h2
  rw [Devs.nil_inv h3] at e3
  rw [e1, e2, e3]
  exact ⟨b1, b2, b3, rfl⟩

/-- Every term has a complete development. -/
theorem Dev.exists (ho : Env.Ortho env) : (e : Expr) → (L : LCtx) → ∃ (X : Expr), Dev env L e X := by
  intro e
  induction e with
  | bvar i =>
    intro L
    cases hv : List.get? L i with
    | none => exact ⟨_, Dev.bvar (fun v h => by rw [hv] at h; cases h)⟩
    | some o =>
      cases o with
      | none => exact ⟨_, Dev.bvar (fun v h => by rw [hv] at h; cases h)⟩
      | some v => exact ⟨_, Dev.zetaDelta hv⟩
  | sort l => intro L; exact ⟨_, Dev.sort⟩
  | const c ls =>
    intro L
    cases DeltaRedex.dec env c ls with
    | inl h => obtain ⟨ci, v, h1, h2, h3⟩ := h; exact ⟨_, Dev.delta h1 h2 h3⟩
    | inr h => exact ⟨_, Dev.const h⟩
  | app f a ihf iha =>
    intro L
    obtain ⟨f', hf⟩ := ihf L
    obtain ⟨a', ha⟩ := iha L
    cases AppRedex.dec env f a with
    | inr hr => exact ⟨_, Dev.app hr hf ha⟩
    | inl hr =>
      cases hr with
      | inl h =>
        obtain ⟨A, b, ef⟩ := h
        rw [ef] at hf
        obtain ⟨A', b', _, hb, _⟩ := Dev.inv hf
        rw [ef]
        exact ⟨_, Dev.beta hb ha⟩
      | inr h =>
        cases h with
        | inl h =>
          obtain ⟨c, ls, args, ef, k, ls', cargs, ea, ci, ri, rule, h1, h2, h3, h4, h5, h6⟩ := h
          rw [ef] at hf
          rw [ea] at ha
          obtain ⟨args2, e2, _⟩ := Dev.spine _ c ls args f' h4 (Env.Ortho.spine_rec ho h1 h2) hf
          obtain ⟨cargs2, e3, _⟩ := Dev.spine _ k ls' cargs a' rfl ((ho.ruleCtor c ci ri k rule h1 h2 h5).spine _) ha
          rw [e2] at hf
          rw [e3] at ha
          rw [ef, ea]
          exact ⟨_, Dev.iota h1 h2 h3 h4 h5 h6 hf ha⟩
        | inr h =>
          obtain ⟨c, ls, args, ef, k, ls', cargs, ea, hq, hk, hl3, hc⟩ := h
          rw [hk] at ea
          obtain ⟨α', r', x, e5⟩ := list_three hl3
          rw [e5] at ea
          rw [ea] at ha
          obtain ⟨cargs2, e3, d3⟩ := Dev.spine 3 WK.quotMk ls' _ a' rfl (((ho.quot hq).2.2).spine 3) ha
          obtain ⟨c1, c2, c3, e6⟩ := Devs.three d3
          rw [e3, e6] at ha
          cases hc with
          | inl hc =>
            obtain ⟨ec, hl5⟩ := hc
            obtain ⟨α, r, β, g, hh, e4⟩ := list_five hl5
            rw [ef, ec, e4] at hf
            obtain ⟨args2, e2, d2⟩ := Dev.spine 5 WK.quotLift ls _ f' rfl (Env.Ortho.spine_quotLift ho hq) hf
            obtain ⟨b1, b2, b3, b4, b5, e7, _⟩ := Devs.five d2
            rw [e2, e7] at hf
            rw [ef, ec, e4, ea]
            exact ⟨_, Dev.quotLift hq hf ha⟩
          | inr hc =>
            obtain ⟨ec, hl4⟩ := hc
            obtain ⟨α, r, β, hh, e4⟩ := list_four hl4
            rw [ef, ec, e4] at hf
            obtain ⟨args2, e2, d2⟩ := Dev.spine 4 WK.quotInd ls _ f' rfl (Env.Ortho.spine_quotInd ho hq) hf
            obtain ⟨b1, b2, b3, b4, e7⟩ := Devs.four d2
            rw [e2, e7] at hf
            rw [ef, ec, e4, ea]
            exact ⟨_, Dev.quotInd hq hf ha⟩
  | lam A b ihA ihb =>
    intro L
    obtain ⟨A', hA⟩ := ihA L
    obtain ⟨b', hb⟩ := ihb (.cons .none L)
    exact ⟨_, Dev.lam hA hb⟩
  | pi A b ihA ihb =>
    intro L
    obtain ⟨A', hA⟩ := ihA L
    obtain ⟨b', hb⟩ := ihb (.cons .none L)
    exact ⟨_, Dev.pi hA hb⟩
  | letE T v b _ ihv ihb =>
    intro L
    obtain ⟨v', hv⟩ := ihv L
    obtain ⟨b', hb⟩ := ihb (.cons .none L)
    exact ⟨_, Dev.letE hv hb⟩
  | lit n =>
    intro L
    cases hn : natStd env with
    | false => exact ⟨_, Dev.lit hn⟩
    | true =>
      cases n with
      | zero => exact ⟨_, Dev.litZero hn⟩
      | succ m => exact ⟨_, Dev.litSucc hn⟩
  | str s => intro L; exact ⟨_, Dev.str⟩
  | proj S i e ih =>
    intro L
    obtain ⟨e', he⟩ := ih L
    cases ProjRedex.dec env S i e with
    | inl hr =>
      obtain ⟨c, ls, args, ee, np, nf, x, hc, hl, hx⟩ := hr
      rw [ee] at he
      obtain ⟨args2, e2, d2⟩ := Dev.spine _ c ls args e' rfl ((ho.ctor c S np nf hc).spine _) he
      rw [e2] at he
      obtain ⟨x', hx', _⟩ := Devs.get d2 (np + i) x hx
      rw [ee]
      exact ⟨_, Dev.projIota hc hl he hx'⟩
    | inr hr => exact ⟨_, Dev.proj hr he⟩

/-! ## The triangle -/

theorem PReds.at {L : LCtx} {as as' : List Expr} (h : PReds env L as as') (i : Nat) {a a' : Expr}
    (ha : List.get? as i = .some a) (ha' : List.get? as' i = .some a') : PRed env L a a' := by
  obtain ⟨b, hb, p⟩ := PReds.get h i a ha
  rw [ha'] at hb
  cases hb
  exact p

theorem PRed.spine_eq {L : LCtx} {n c c' : Nat} {ls ls' : List Level} {args args' : List Expr}
    (hn : List.length args = n) (hs : SpineInert env c n)
    (h : PRed env L (Expr.apps (.const c ls) args) (Expr.apps (.const c' ls') args')) :
    c = c' ∧ Level.Equivs ls ls' ∧ PReds env L args args' := by
  obtain ⟨ls2, args2, e, hl, hp⟩ := PRed.spine n c ls args _ hn hs h
  obtain ⟨e1, e2, e3⟩ := apps_const_inj e
  rw [e1, e2, e3]
  exact ⟨rfl, hl, hp⟩

theorem Dev.spine_eq {L : LCtx} {n c c' : Nat} {ls ls' : List Level} {args args' : List Expr}
    (hn : List.length args = n) (hs : SpineInert env c n)
    (h : Dev env L (Expr.apps (.const c ls) args) (Expr.apps (.const c' ls') args')) :
    c = c' ∧ ls = ls' ∧ Devs env L args args' := by
  obtain ⟨args2, e, hd⟩ := Dev.spine n c ls args _ hn hs h
  obtain ⟨e1, e2, e3⟩ := apps_const_inj e
  rw [e1, e2, e3]
  exact ⟨rfl, rfl, hd⟩

/-- Takahashi's triangle: every parallel reduct of `a` reduces in one
step to the complete development of `a`. -/
theorem PRed.triangle (hc : Env.Closed env) (ho : Env.Ortho env) {L : LCtx} {a b : Expr} (h : PRed env L a b) :
    ∀ (X : Expr), Dev env L a X → PRed env L b X := by
  induction h with
  | bvar =>
    intro X hd
    cases Dev.inv hd with
    | inl h1 => rw [h1.2]; exact PRed.bvar
    | inr h1 => obtain ⟨v, hv, e⟩ := h1; rw [e]; exact PRed.zetaDelta hv
  | zetaDelta hi =>
    intro X hd
    cases Dev.inv hd with
    | inl h1 => exact False.elim (h1.1 _ hi)
    | inr h1 =>
      obtain ⟨v, hv, e⟩ := h1
      rw [hi] at hv
      cases hv
      rw [e]
      exact PRed.refl _ _
  | sort h =>
    intro X hd
    have e : X = Expr.sort _ := Dev.inv hd
    rw [e]
    exact PRed.sort (Level.equiv_symm h)
  | const h =>
    intro X hd
    cases Dev.inv hd with
    | inl h1 => rw [h1.2]; exact PRed.const (Level.equivs_symm h)
    | inr h1 =>
      obtain ⟨ci, v, h2, h3, h4, e⟩ := h1
      rw [e]
      exact PRed.delta h2 h3 (by rw [← Level.equivs_length h]; exact h4) (Level.equivs_symm h)
  | app hf ha ihf iha =>
    intro X hd
    cases Dev.inv hd with
    | inl h1 =>
      obtain ⟨_, f2, a2, df, da, e⟩ := h1
      rw [e]
      exact PRed.app (ihf _ df) (iha _ da)
    | inr h1 =>
      cases h1 with
      | inl h2 =>
        obtain ⟨A, b, b2, a2, ef, db, da, e⟩ := h2
        rw [ef] at hf
        rw [ef] at ihf
        obtain ⟨A3, hA3⟩ := Dev.exists ho A _
        obtain ⟨A', b', _, hb, ef'⟩ := PRed.inv hf
        have r := ihf _ (Dev.lam hA3 db)
        rw [ef'] at r
        obtain ⟨_, b4, _, hb4, e4⟩ := PRed.inv r
        cases e4
        rw [e, ef']
        exact PRed.beta hb4 (iha _ da)
      | inr h2 =>
        cases h2 with
        | inl h3 =>
          obtain ⟨c, k, ls, ls', ci, ri, rule, args, args2, cargs, cargs2, ef, ea, h4, h5, h6, h7, h8, h9, d1, d2, e⟩ := h3
          rw [ef] at hf
          rw [ef] at ihf
          rw [ea] at ha
          rw [ea] at iha
          have s1 := Env.Ortho.spine_rec ho h4 h5
          have s2 := (ho.ruleCtor c ci ri k rule h4 h5 h8).spine (List.length cargs)
          obtain ⟨lsF, argsF, eF, qF, pF⟩ := PRed.spine _ c ls args _ h7 s1 hf
          obtain ⟨lsA, argsA, eA, qA, pA⟩ := PRed.spine _ k ls' cargs _ rfl s2 ha
          have r1 := ihf _ d1
          have r2 := iha _ d2
          rw [eF] at r1
          rw [eA] at r2
          obtain ⟨_, _, dd1⟩ := Dev.spine_eq h7 s1 d1
          obtain ⟨_, _, dd2⟩ := Dev.spine_eq rfl s2 d2
          rw [e, eF, eA]
          exact PRed.iota h4 h5 (by rw [← Level.equivs_length qF]; exact h6) (by rw [← PReds.length pF]; exact h7) h8
            (by rw [← PReds.length pA]; exact h9) r1 (by rw [← Devs.length dd1, PReds.length pF]) r2
            (by rw [← Devs.length dd2, PReds.length pA])
        | inr h3 =>
          cases h3 with
          | inl h4 =>
            obtain ⟨ls, ls', α, r, β, g, hh, α', r', x, α2, r2, β2, g2, hh2, α3, r3, x3, hq, ef, ea, d1, d2, e⟩ := h4
            rw [ef] at hf
            rw [ef] at ihf
            rw [ea] at ha
            rw [ea] at iha
            obtain ⟨lsF, argsF, eF, qF, pF⟩ := PRed.spine 5 _ ls _ _ rfl (Env.Ortho.spine_quotLift ho hq) hf
            obtain ⟨lsA, argsA, eA, qA, pA⟩ := PRed.spine 3 _ ls' _ _ rfl (((ho.quot hq).2.2).spine 3) ha
            obtain ⟨y1, y2, y3, y4, y5, eY⟩ := list_five (Eq.symm (PReds.length pF))
            obtain ⟨z1, z2, z3, eZ⟩ := list_three (Eq.symm (PReds.length pA))
            have q1 := ihf _ d1
            have q2 := iha _ d2
            rw [eF, eY] at q1
            rw [eA, eZ] at q2
            rw [e, eF, eY, eA, eZ]
            exact PRed.quotLift hq q1 q2
          | inr h4 =>
            obtain ⟨ls, ls', α, r, β, hh, α', r', x, α2, r2, β2, hh2, α3, r3, x3, hq, ef, ea, d1, d2, e⟩ := h4
            rw [ef] at hf
            rw [ef] at ihf
            rw [ea] at ha
            rw [ea] at iha
            obtain ⟨lsF, argsF, eF, qF, pF⟩ := PRed.spine 4 _ ls _ _ rfl (Env.Ortho.spine_quotInd ho hq) hf
            obtain ⟨lsA, argsA, eA, qA, pA⟩ := PRed.spine 3 _ ls' _ _ rfl (((ho.quot hq).2.2).spine 3) ha
            obtain ⟨y1, y2, y3, y4, eY⟩ := list_four (Eq.symm (PReds.length pF))
            obtain ⟨z1, z2, z3, eZ⟩ := list_three (Eq.symm (PReds.length pA))
            have q1 := ihf _ d1
            have q2 := iha _ d2
            rw [eF, eY] at q1
            rw [eA, eZ] at q2
            rw [e, eF, eY, eA, eZ]
            exact PRed.quotInd hq q1 q2
  | lam hA hb ihA ihb =>
    intro X hd
    obtain ⟨A2, b2, dA, db, e⟩ := Dev.inv hd
    rw [e]
    exact PRed.lam (ihA _ dA) (ihb _ db)
  | pi hA hb ihA ihb =>
    intro X hd
    obtain ⟨A2, b2, dA, db, e⟩ := Dev.inv hd
    rw [e]
    exact PRed.pi (ihA _ dA) (ihb _ db)
  | letE hT hv hb ihT ihv ihb =>
    intro X hd
    obtain ⟨v2, b2, dv, db, e⟩ := Dev.inv hd
    rw [e]
    exact PRed.zeta (ihv _ dv) (ihb _ db)
  | lit =>
    intro X hd
    cases Dev.inv hd with
    | inl h1 => rw [h1.2]; exact PRed.lit
    | inr h1 =>
      cases h1 with
      | inl h2 => obtain ⟨hn, e0, e⟩ := h2; rw [e, e0]; exact PRed.litZero hn
      | inr h2 => obtain ⟨m, hn, e0, e⟩ := h2; rw [e, e0]; exact PRed.litSucc hn
  | str =>
    intro X hd
    have e : X = strExpand _ := Dev.inv hd
    rw [e]
    exact PRed.strLit
  | proj he ihe =>
    intro X hd
    cases Dev.inv hd with
    | inl h1 => obtain ⟨_, e2, de, e⟩ := h1; rw [e]; exact PRed.proj (ihe _ de)
    | inr h1 =>
      obtain ⟨c, np, nf, ls, args, args2, ee, hc', hl, de, hx⟩ := h1
      rw [ee] at he
      rw [ee] at ihe
      have s1 := (ho.ctor c _ np nf hc').spine (List.length args)
      obtain ⟨lsF, argsF, eF, qF, pF⟩ := PRed.spine _ c ls args _ rfl s1 he
      have r1 := ihe _ de
      rw [eF] at r1
      obtain ⟨_, _, dd⟩ := Dev.spine_eq rfl s1 de
      rw [eF]
      exact PRed.projIota hc' (by rw [← PReds.length pF]; exact hl) r1 (by rw [← Devs.length dd, PReds.length pF]) hx
  | beta hb ha ihb iha =>
    intro X hd
    cases Dev.inv hd with
    | inl h1 => exact False.elim (h1.1 (Or.inl ⟨_, _, rfl⟩))
    | inr h1 =>
      cases h1 with
      | inl h2 =>
        obtain ⟨A, b, b2, a2, ef, db, da, e⟩ := h2
        cases ef
        rw [e]
        exact PRed.inst hc (ihb _ db) (iha _ da)
      | inr h2 =>
        cases h2 with
        | inl h3 =>
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ef, _⟩ := h3
          exact False.elim (apps_const_ne_lam ef.symm)
        | inr h3 =>
          cases h3 with
          | inl h4 =>
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ef, _⟩ := h4
            exact False.elim (apps_const_ne_lam ef.symm)
          | inr h4 =>
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ef, _⟩ := h4
            exact False.elim (apps_const_ne_lam ef.symm)
  | zeta hv hb ihv ihb =>
    intro X hd
    obtain ⟨v2, b2, dv, db, e⟩ := Dev.inv hd
    rw [e]
    exact PRed.inst hc (ihb _ db) (ihv _ dv)
  | delta h1 h2 h3 h4 =>
    intro X hd
    cases Dev.inv hd with
    | inl h5 => exact False.elim (h5.1 ⟨_, _, h1, h2, h3⟩)
    | inr h5 =>
      obtain ⟨ci, v, h6, h7, _, e⟩ := h5
      rw [h1] at h6
      cases h6
      rw [h2] at h7
      cases h7
      rw [e]
      exact PRed.instL_equiv (Level.equivs_symm h4) _ _
  | iota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih1 ih2 =>
    intro X hd
    cases Dev.inv hd with
    | inl h11 => exact False.elim (h11.1 (Or.inr (Or.inl ⟨_, _, _, rfl, _, _, _, rfl, _, _, _, h1, h2, h3, h4, h5, h6⟩)))
    | inr h11 =>
      cases h11 with
      | inl h12 => obtain ⟨_, _, _, _, ef, _⟩ := h12; exact False.elim (apps_const_ne_lam ef)
      | inr h12 =>
        cases h12 with
        | inl h13 =>
          obtain ⟨c', k', lsD, lsD', ci', ri', rule', argsD, argsD2, cargsD, cargsD2, ef, ea, h1', h2', _, _, h5', _,
            d1, d2, e⟩ := h13
          obtain ⟨ec, el, eargs⟩ := apps_const_inj ef
          obtain ⟨ek, el', ecargs⟩ := apps_const_inj ea
          rw [← ec] at h1'
          rw [h1] at h1'
          cases h1'
          rw [h2] at h2'
          cases h2'
          rw [← ek, h5] at h5'
          cases h5'
          rw [← ec, ← el, ← eargs] at d1
          rw [← ek, ← el', ← ecargs] at d2
          rw [← el] at e
          have r1 := ih1 _ d1
          have r2 := ih2 _ d2
          obtain ⟨_, q1, p1⟩ := PRed.spine_eq (by rw [h8]; exact h4) (Env.Ortho.spine_rec ho h1 h2) r1
          obtain ⟨_, q2, p2⟩ := PRed.spine_eq rfl ((ho.ruleCtor _ _ _ _ _ h1 h2 h5).spine _) r2
          rw [e]
          exact PRed.apps (PReds.iotaArgs _ _ p1 p2) _ _ (PRed.instL_equiv q1 _ _)
        | inr h13 =>
          cases h13 with
          | inl h14 =>
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq, ef, _⟩ := h14
            obtain ⟨ec, _, _⟩ := apps_const_inj ef
            rw [ec] at h1
            exact False.elim ((ho.recQuot hq _ _ _ h1 h2).1 rfl)
          | inr h14 =>
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq, ef, _⟩ := h14
            obtain ⟨ec, _, _⟩ := apps_const_inj ef
            rw [ec] at h1
            exact False.elim ((ho.recQuot hq _ _ _ h1 h2).2 rfl)
  | projIota h1 h2 h3 h4 h5 ih =>
    intro X hd
    obtain ⟨_, _, p0⟩ := PRed.spine_eq rfl ((ho.ctor _ _ _ _ h1).spine _) h3
    cases Dev.inv hd with
    | inl h6 =>
      obtain ⟨a0, ha0, _⟩ := PReds.get' p0 _ _ h5
      exact False.elim (h6.1 ⟨_, _, _, rfl, _, _, _, h1, h2, ha0⟩)
    | inr h6 =>
      obtain ⟨c', np', nf', lsD, argsD, argsD2, ee, hc', hl', d1, hx⟩ := h6
      obtain ⟨ec, el, eargs⟩ := apps_const_inj ee
      rw [← ec, h1] at hc'
      cases hc'
      rw [← ec, ← el, ← eargs] at d1
      have r1 := ih _ d1
      obtain ⟨_, _, p1⟩ := PRed.spine_eq rfl ((ho.ctor _ _ _ _ h1).spine _) r1
      exact PReds.at p1 _ h5 hx
  | litZero hn =>
    intro X hd
    cases Dev.inv hd with
    | inl h1 => have h2 := h1.1; rw [hn] at h2; cases h2
    | inr h1 =>
      cases h1 with
      | inl h2 => rw [h2.2.2]; exact PRed.refl _ _
      | inr h2 => obtain ⟨m, _, e0, _⟩ := h2; exfalso; omega
  | litSucc hn =>
    intro X hd
    cases Dev.inv hd with
    | inl h1 => have h2 := h1.1; rw [hn] at h2; cases h2
    | inr h1 =>
      cases h1 with
      | inl h2 => obtain ⟨_, e0, _⟩ := h2; exfalso; omega
      | inr h2 =>
        obtain ⟨m, _, e0, e⟩ := h2
        rw [e, ← Nat.succ.inj e0]
        exact PRed.refl _ _
  | strLit =>
    intro X hd
    have e : X = strExpand _ := Dev.inv hd
    rw [e]
    exact PRed.refl _ _
  | quotLift hq h1 h2 ih1 ih2 =>
    intro X hd
    cases Dev.inv hd with
    | inl h3 => exact False.elim (h3.1 (Or.inr (Or.inr ⟨_, _, _, rfl, _, _, _, rfl, hq, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩)))
    | inr h3 =>
      cases h3 with
      | inl h4 => obtain ⟨_, _, _, _, ef, _⟩ := h4; exact False.elim (apps_const_ne_lam ef)
      | inr h4 =>
        cases h4 with
        | inl h5 =>
          obtain ⟨c, _, _, _, ci, ri, _, _, _, _, _, ef, _, hf, hk, _⟩ := h5
          obtain ⟨ec, _, _⟩ := apps_const_inj ef
          rw [← ec] at hf
          exact False.elim ((ho.recQuot hq _ ci ri hf hk).1 rfl)
        | inr h5 =>
          cases h5 with
          | inl h6 =>
            obtain ⟨lsD, lsD', α, r, β, g, hh, α', r', x, α2, r2, β2, g2, hh2, α3, r3, x3, _, ef, ea, d1, d2, e⟩ := h6
            obtain ⟨_, el, eargs⟩ := apps_const_inj ef
            obtain ⟨_, el', ecargs⟩ := apps_const_inj ea
            rw [← el, ← eargs] at d1
            rw [← el', ← ecargs] at d2
            have q1 := ih1 _ d1
            have q2 := ih2 _ d2
            obtain ⟨_, _, p1⟩ := PRed.spine_eq rfl (Env.Ortho.spine_quotLift ho hq) q1
            obtain ⟨_, _, p2⟩ := PRed.spine_eq rfl (((ho.quot hq).2.2).spine 3) q2
            rw [e]
            exact PRed.app (PReds.at p1 3 rfl rfl) (PReds.at p2 2 rfl rfl)
          | inr h6 =>
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ef, _⟩ := h6
            obtain ⟨ec, _, _⟩ := apps_const_inj ef
            exact absurd ec (by decide)
  | quotInd hq h1 h2 ih1 ih2 =>
    intro X hd
    cases Dev.inv hd with
    | inl h3 => exact False.elim (h3.1 (Or.inr (Or.inr ⟨_, _, _, rfl, _, _, _, rfl, hq, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩)))
    | inr h3 =>
      cases h3 with
      | inl h4 => obtain ⟨_, _, _, _, ef, _⟩ := h4; exact False.elim (apps_const_ne_lam ef)
      | inr h4 =>
        cases h4 with
        | inl h5 =>
          obtain ⟨c, _, _, _, ci, ri, _, _, _, _, _, ef, _, hf, hk, _⟩ := h5
          obtain ⟨ec, _, _⟩ := apps_const_inj ef
          rw [← ec] at hf
          exact False.elim ((ho.recQuot hq _ ci ri hf hk).2 rfl)
        | inr h5 =>
          cases h5 with
          | inl h6 =>
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ef, _⟩ := h6
            obtain ⟨ec, _, _⟩ := apps_const_inj ef
            exact absurd ec (by decide)
          | inr h6 =>
            obtain ⟨lsD, lsD', α, r, β, hh, α', r', x, α2, r2, β2, hh2, α3, r3, x3, _, ef, ea, d1, d2, e⟩ := h6
            obtain ⟨_, el, eargs⟩ := apps_const_inj ef
            obtain ⟨_, el', ecargs⟩ := apps_const_inj ea
            rw [← el, ← eargs] at d1
            rw [← el', ← ecargs] at d2
            have q1 := ih1 _ d1
            have q2 := ih2 _ d2
            obtain ⟨_, _, p1⟩ := PRed.spine_eq rfl (Env.Ortho.spine_quotInd ho hq) q1
            obtain ⟨_, _, p2⟩ := PRed.spine_eq rfl (((ho.quot hq).2.2).spine 3) q2
            rw [e]
            exact PRed.app (PReds.at p1 3 rfl rfl) (PReds.at p2 2 rfl rfl)

/-! ## Diamond and Church–Rosser -/

/-- Parallel reduction has the diamond property. -/
theorem PRed.diamond (hc : Env.Closed env) (ho : Env.Ortho env) {L : LCtx} {a b c : Expr}
    (h1 : PRed env L a b) (h2 : PRed env L a c) : ∃ (d : Expr), PRed env L b d ∧ PRed env L c d := by
  obtain ⟨d, hd⟩ := Dev.exists ho a L
  exact ⟨d, PRed.triangle hc ho h1 d hd, PRed.triangle hc ho h2 d hd⟩

end

/-- The reflexive transitive closure of parallel reduction. -/
inductive PRedStar (env : Env) (L : LCtx) : Expr → Expr → Prop where
  | refl (a : Expr) : PRedStar env L a a
  | tail {a b c : Expr} : PRedStar env L a b → PRed env L b c → PRedStar env L a c

/-- The equivalence generated by parallel reduction. -/
inductive PConv (env : Env) (L : LCtx) : Expr → Expr → Prop where
  | red {a b : Expr} : PRed env L a b → PConv env L a b
  | symm {a b : Expr} : PConv env L a b → PConv env L b a
  | trans {a b c : Expr} : PConv env L a b → PConv env L b c → PConv env L a c

section
variable {env : Env}

theorem PRedStar.single {L : LCtx} {a b : Expr} (h : PRed env L a b) : PRedStar env L a b :=
  PRedStar.tail (PRedStar.refl a) h

theorem PRedStar.trans {L : LCtx} {a b c : Expr} (h1 : PRedStar env L a b) (h2 : PRedStar env L b c) :
    PRedStar env L a c := by
  induction h2 with
  | refl => exact h1
  | tail _ h ih => exact PRedStar.tail ih h

theorem PRedStar.conv {L : LCtx} {a b : Expr} (h : PRedStar env L a b) : PConv env L a b := by
  induction h with
  | refl a => exact PConv.red (PRed.refl a L)
  | tail _ h ih => exact PConv.trans ih (PConv.red h)

/-- One parallel step against many. -/
theorem PRedStar.strip (hc : Env.Closed env) (ho : Env.Ortho env) {L : LCtx} {a c : Expr}
    (h2 : PRedStar env L a c) : ∀ (b : Expr), PRed env L a b → ∃ (d : Expr), PRedStar env L b d ∧ PRed env L c d := by
  induction h2 with
  | refl => intro b h1; exact ⟨b, PRedStar.refl b, h1⟩
  | tail _ h ih =>
    intro b h1
    obtain ⟨d0, hb, hc0⟩ := ih b h1
    obtain ⟨e, he1, he2⟩ := PRed.diamond hc ho hc0 h
    exact ⟨e, PRedStar.tail hb he1, he2⟩

/-- Confluence of `⇛*`. -/
theorem PRedStar.confluent (hc : Env.Closed env) (ho : Env.Ortho env) {L : LCtx} {a b : Expr}
    (h1 : PRedStar env L a b) : ∀ (c : Expr), PRedStar env L a c →
      ∃ (d : Expr), PRedStar env L b d ∧ PRedStar env L c d := by
  induction h1 with
  | refl => intro c h2; exact ⟨c, h2, PRedStar.refl c⟩
  | tail _ h ih =>
    intro c h2
    obtain ⟨d0, hb0, hc0⟩ := ih c h2
    obtain ⟨e, hb, hd0⟩ := PRedStar.strip hc ho hb0 _ h
    exact ⟨e, hb, PRedStar.tail hc0 hd0⟩

/-- Church–Rosser: convertible terms have a common reduct. -/
theorem PConv.church_rosser (hc : Env.Closed env) (ho : Env.Ortho env) {L : LCtx} {a b : Expr}
    (h : PConv env L a b) : ∃ (d : Expr), PRedStar env L a d ∧ PRedStar env L b d := by
  induction h with
  | red h => exact ⟨_, PRedStar.single h, PRedStar.refl _⟩
  | symm _ ih => obtain ⟨d, h1, h2⟩ := ih; exact ⟨d, h2, h1⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨d1, ha, hb1⟩ := ih1
    obtain ⟨d2, hb2, hc2⟩ := ih2
    obtain ⟨e, h1, h2⟩ := PRedStar.confluent hc ho hb1 _ hb2
    exact ⟨e, PRedStar.trans ha h1, PRedStar.trans hc2 h2⟩

/-! ## Injectivity -/

theorem PRedStar.pi_inv {L : LCtx} {A b X : Expr} (h : PRedStar env L (.pi A b) X) :
    ∃ (A' b' : Expr), X = .pi A' b' ∧ PRedStar env L A A' ∧ PRedStar env (.cons .none L) b b' := by
  induction h with
  | refl => exact ⟨A, b, rfl, PRedStar.refl A, PRedStar.refl b⟩
  | tail _ h ih =>
    obtain ⟨A0, b0, e, hA, hb⟩ := ih
    rw [e] at h
    obtain ⟨A1, b1, hA1, hb1, e1⟩ := PRed.inv h
    exact ⟨A1, b1, e1, PRedStar.tail hA hA1, PRedStar.tail hb hb1⟩

theorem PRedStar.sort_inv {L : LCtx} {l : Level} {X : Expr} (h : PRedStar env L (.sort l) X) :
    ∃ (l' : Level), X = .sort l' ∧ Level.Equiv l l' := by
  induction h with
  | refl => exact ⟨l, rfl, Level.equiv_refl l⟩
  | tail _ h ih =>
    obtain ⟨l0, e, hl⟩ := ih
    rw [e] at h
    obtain ⟨l1, hl1, e1⟩ := PRed.inv h
    exact ⟨l1, e1, Level.equiv_trans hl hl1⟩

/-- Π-injectivity for the equivalence generated by parallel reduction. -/
theorem PConv.pi_inj (hc : Env.Closed env) (ho : Env.Ortho env) {L : LCtx} {A b A' b' : Expr}
    (h : PConv env L (.pi A b) (.pi A' b')) : PConv env L A A' ∧ PConv env (.cons .none L) b b' := by
  obtain ⟨d, h1, h2⟩ := PConv.church_rosser hc ho h
  obtain ⟨A1, b1, e1, hA1, hb1⟩ := PRedStar.pi_inv h1
  obtain ⟨A2, b2, e2, hA2, hb2⟩ := PRedStar.pi_inv h2
  rw [e1] at e2
  cases e2
  exact ⟨PConv.trans (PRedStar.conv hA1) (PConv.symm (PRedStar.conv hA2)),
    PConv.trans (PRedStar.conv hb1) (PConv.symm (PRedStar.conv hb2))⟩

/-- Sort injectivity, up to level equivalence. -/
theorem PConv.sort_inj (hc : Env.Closed env) (ho : Env.Ortho env) {L : LCtx} {l l' : Level}
    (h : PConv env L (.sort l) (.sort l')) : Level.Equiv l l' := by
  obtain ⟨d, h1, h2⟩ := PConv.church_rosser hc ho h
  obtain ⟨l1, e1, hl1⟩ := PRedStar.sort_inv h1
  obtain ⟨l2, e2, hl2⟩ := PRedStar.sort_inv h2
  rw [e1] at e2
  cases e2
  exact Level.equiv_trans hl1 (Level.equiv_symm hl2)

/-- A sort is not convertible to a function type. -/
theorem PConv.sort_ne_pi (hc : Env.Closed env) (ho : Env.Ortho env) {L : LCtx} {l : Level} {A b : Expr}
    (h : PConv env L (.sort l) (.pi A b)) : False := by
  obtain ⟨d, h1, h2⟩ := PConv.church_rosser hc ho h
  obtain ⟨l1, e1, _⟩ := PRedStar.sort_inv h1
  obtain ⟨A2, b2, e2, _, _⟩ := PRedStar.pi_inv h2
  rw [e1] at e2
  cases e2

end

end Selfcheck
