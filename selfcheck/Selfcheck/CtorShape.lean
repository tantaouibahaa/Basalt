/-!
# Constructor types in replayed environments end in a constant

`Env.StructShape` (`InstSeq.lean`) asks that a structure is inert and that
its constructor's type is a Π-telescope that does not end in a variable.
Replay establishes it (`Replays.structShape`) through an invariant,
`Env.ShapeInv`: the constructors an inductive type lists are found, and
their types do not end in a variable.

* An ordinary block's constructor types are `Π params, Π fields, I params
  idx` (`CtorOK.shape`), whose end is an application of a constant.
* A nested block's constructor types are such types restored
  (`restore`), and restoration keeps an application of a constant one:
  a constant becomes a constant or, for an auxiliary type, its template
  `J'.{ls} Ds` with the parameters instantiated (`restoreHead`).
* The inductive types a nested block adds are the line's: an auxiliary
  type is dropped by restoration since its name is in the table, which
  needs the names of the eliminated block (`elimNested_names`: the line's
  names, then the auxiliary types' names), the analogue of
  `elimNested_sigs` for names.
-/

import Selfcheck.InstSeq

namespace Selfcheck

/-! ## Terms that end in a constant -/

/-- An application or a constant: neither a variable nor a Π-type, and
kept so by substitution. -/
def Expr.appConst : Expr → Bool
  | .app _ _ => true
  | .const _ _ => true
  | _ => false

theorem appConst_good : (e : Expr) → Expr.appConst e = true → Expr.isBVar (Expr.telEnd e) = false := by
  intro e h
  cases e <;> first | rfl | cases h

theorem appConst_apps : (xs : List Expr) → (f : Expr) → Expr.appConst f = true →
    Expr.appConst (Expr.apps f xs) = true := by
  intro xs
  induction xs with
  | nil => intro f h; exact h
  | cons x xs ih => intro f _; exact ih (.app f x) rfl

theorem telEnd_pis : (xs : List Expr) → (e : Expr) → Expr.telEnd (Expr.pis xs e) = Expr.telEnd e := by
  intro xs
  induction xs with
  | nil => intro e; rfl
  | cons x xs ih => intro e; exact ih e

theorem pis_apps_good {T : Expr} {I : Nat} {ls : List Level} {xs args : List Expr}
    (h : T = Expr.pis xs (Expr.apps (.const I ls) args)) : Expr.isBVar (Expr.telEnd T) = false := by
  rw [h, telEnd_pis]
  exact appConst_good _ (appConst_apps args _ rfl)

theorem appConst_instN (s : Expr) (k : Nat) : (e : Expr) → Expr.appConst e = true →
    Expr.appConst (Expr.instN s k e) = true := by
  intro e h
  cases e <;> first | rfl | cases h

theorem appConst_instL (ls : List Level) : (e : Expr) → Expr.appConst e = true →
    Expr.appConst (Expr.instL ls e) = true := by
  intro e h
  cases e <;> first | rfl | cases h

theorem appConst_instRev : (ps : List Expr) → (e : Expr) → Expr.appConst e = true →
    Expr.appConst (Expr.instRev ps e) = true := by
  intro ps
  induction ps with
  | nil => intro e h; exact h
  | cons p ps ih => intro e h; exact ih _ (appConst_instN p _ e h)

/-! ## Restoration keeps the end of a constructor type -/

theorem restoreSp_apps (R : Restorer) : (xs : List Expr) → (f : Expr) → (ys : List Expr) →
    restoreSp R (Expr.apps f xs) ys = restoreSp R f (List.map (restore R) xs ++ ys) := by
  intro xs
  induction xs with
  | nil => intro f ys; rfl
  | cons x xs ih =>
    intro f ys
    show restoreSp R (Expr.apps (.app f x) xs) ys = _
    rw [ih]
    rfl

/-- Every template of the table is an application of a constant. -/
def TableApps (R : Restorer) : Prop :=
  ∀ (c : Nat) (x : AuxName), lookupAux c R.table = .some x → Expr.appConst x.tpl = true

theorem tableApps_of (E : Elim) (rs : List Nat) (np : Nat) : TableApps (restorerOf E rs np) := by
  intro c x h
  obtain ⟨j, hj⟩ := lookupAux_get _ h
  obtain ⟨k, a, _, hx⟩ := auxTable_get E.aux j x hj
  cases hx with
  | inl h1 => rw [h1.1]; exact appConst_apps a.ds _ rfl
  | inr h2 => obtain ⟨q, i, _, e, _⟩ := h2; rw [e]; exact appConst_apps a.ds _ rfl

theorem restoreHead_appConst {R : Restorer} (hR : TableApps R) (c : Nat) (ls : List Level) (args : List Expr) :
    Expr.appConst (restoreHead R c ls args) = true := by
  unfold restoreHead
  cases hl : lookupAux c R.table with
  | none => exact appConst_apps args _ rfl
  | some a =>
    try dsimp only
    by_cases hb : Nat.ble R.np (List.length args) = true
    · rw [if_pos hb]
      exact appConst_apps _ _ (appConst_instRev _ _ (appConst_instL _ _ (hR c a hl)))
    · rw [if_neg hb]; exact appConst_apps args _ rfl

theorem restore_pis (R : Restorer) : (xs : List Expr) → (e : Expr) →
    Expr.telEnd (restore R (Expr.pis xs e)) = Expr.telEnd (restore R e) := by
  intro xs
  induction xs with
  | nil => intro e; rfl
  | cons x xs ih => intro e; exact ih e

theorem restore_good {R : Restorer} (hR : TableApps R) {T : Expr} {I : Nat} {ls : List Level} {xs args : List Expr}
    (h : T = Expr.pis xs (Expr.apps (.const I ls) args)) : Expr.isBVar (Expr.telEnd (restore R T)) = false := by
  rw [h, restore_pis]
  apply appConst_good
  show Expr.appConst (restoreSp R (Expr.apps (.const I ls) args) .nil) = true
  rw [restoreSp_apps]
  exact restoreHead_appConst hR I ls _

/-! ## The names of the eliminated block -/

/-- `Grows` (`Ortho.lean`) with the types' names: a step of the elimination
appends one type to the queue per auxiliary type, named alike. -/
structure GrowsN (st st' : ElimSt) : Prop where
  done : st'.done = st.done
  more : ∃ (new : List IndType) (na : List AuxD), st'.todo = st.todo ++ new ∧ st'.aux = st.aux ++ na ∧
    List.map IndType.name new = List.map AuxD.name na

theorem GrowsN.refl (st : ElimSt) : GrowsN st st :=
  ⟨rfl, .nil, .nil, (List.append_nil _).symm, (List.append_nil _).symm, rfl⟩

theorem GrowsN.trans {st1 st2 st3 : ElimSt} (h1 : GrowsN st1 st2) (h2 : GrowsN st2 st3) : GrowsN st1 st3 := by
  obtain ⟨d1, n1, a1, t1, x1, s1⟩ := h1
  obtain ⟨d2, n2, a2, t2, x2, s2⟩ := h2
  refine ⟨by rw [d2, d1], n1 ++ n2, a1 ++ a2, ?_, ?_, ?_⟩
  · rw [t2, t1, List.append_assoc]
  · rw [x2, x1, List.append_assoc]
  · rw [List.map_append, List.map_append, s1, s2]


theorem addAux_growsN {env : Env} {ls : List Level} {jnp nlp : Nat} {ds pbs : List Expr} {st st' : ElimSt}
    {j : Nat} (h : addAux env ls jnp nlp ds pbs st j = .some st') : GrowsN st st' := by
  unfold addAux at h
  by_cases hm : Nat.ble maxAux (List.length st.aux) = true
  · rw [if_pos hm] at h; cases h
  · rw [if_neg hm] at h
    cases hf : Env.find env j with
    | none => rw [hf] at h; cases h
    | some cj =>
      rw [hf] at h
      try dsimp only at h
      cases hk : cj.kind with
      | induct jnp' ni all jcs r pr =>
        rw [hk] at h
        try dsimp only at h
        by_cases hb : (Nat.beq jnp' jnp && Nat.beq cj.lparams nlp) = true
        · rw [if_pos hb] at h
          cases hi : instParams (Expr.instL ls cj.type) ds with
          | none => rw [hi] at h; cases h
          | some ty =>
            cases hc : copyCtors env ls ds pbs jcs with
            | none => rw [hi, hc] at h; cases h
            | some ctys =>
              rw [hi, hc] at h
              cases h
              exact ⟨rfl, _, _, rfl, rfl, rfl⟩
        · rw [if_neg hb] at h; cases h
      | ax => rw [hk] at h; cases h
      | defn => rw [hk] at h; cases h
      | thm => rw [hk] at h; cases h
      | opq => rw [hk] at h; cases h
      | ctor _ _ _ _ => rw [hk] at h; cases h
      | recursor _ => rw [hk] at h; cases h
      | quot _ => rw [hk] at h; cases h

theorem addAuxs_growsN {env : Env} {ls : List Level} {jnp nlp : Nat} {ds pbs : List Expr} :
    (js : List Nat) → (st st' : ElimSt) → addAuxs env ls jnp nlp ds pbs js st = .some st' → GrowsN st st' := by
  intro js
  induction js with
  | nil => intro st st' h; cases h; exact GrowsN.refl _
  | cons j js ih =>
    intro st st' h
    unfold addAuxs at h
    cases ha : addAux env ls jnp nlp ds pbs st j with
    | none => rw [ha] at h; cases h
    | some st1 =>
      rw [ha] at h
      exact GrowsN.trans (addAux_growsN ha) (ih st1 st' h)

theorem occAt_growsN {env : Env} {ns : List Nat} {np : Nat} {lv : List Level} {pbs : List Expr} {d : Nat} {e : Expr}
    {st : ElimSt} {p : Prod Expr ElimSt}
    (h : occAt env ns np lv pbs d e st = .some (.some p)) : GrowsN st p.2 := by
  unfold occAt at h
  revert h
  split
  all_goals (try (intro h; cases h; done))
  split
  all_goals (try (intro h; cases h; done))
  split
  all_goals (try (intro h; cases h; done))
  split
  all_goals (try (intro h; cases h; done))
  split
  all_goals (try (intro h; cases h; done))
  split
  all_goals (try (intro h; cases h; done))
  case some => intro h; cases h; exact GrowsN.refl _
  split
  all_goals (try (intro h; cases h; done))
  split
  all_goals (try (intro h; cases h; done))
  intro h
  cases h
  rename_i hadd _ _
  exact addAuxs_growsN _ _ _ hadd

theorem repl_growsN {env : Env} {ns : List Nat} {np : Nat} {lv : List Level} {pbs : List Expr} :
    (e : Expr) → (d : Nat) → (st : ElimSt) → (p : Prod Expr ElimSt) →
    repl env ns np lv pbs d e st = .some p → GrowsN st p.2 := by
  intro e
  induction e with
  | app f a ihf iha =>
    intro d st p h
    unfold repl at h
    revert h
    split
    · intro h; cases h
    · split
      · intro h; cases h
      · rename_i q hf
        split
        · intro h; cases h
        · rename_i r ha
          intro h; cases h
          exact GrowsN.trans (ihf _ _ _ hf) (iha _ _ _ ha)
    · rename_i q ho
      intro h; cases h
      exact occAt_growsN ho
  | lam A b ihA ihb =>
    intro d st p h
    unfold repl at h
    revert h
    split
    · intro h; cases h
    · rename_i q hA
      split
      · intro h; cases h
      · rename_i r hb
        intro h; cases h
        exact GrowsN.trans (ihA _ _ _ hA) (ihb _ _ _ hb)
  | pi A b ihA ihb =>
    intro d st p h
    unfold repl at h
    revert h
    split
    · intro h; cases h
    · rename_i q hA
      split
      · intro h; cases h
      · rename_i r hb
        intro h; cases h
        exact GrowsN.trans (ihA _ _ _ hA) (ihb _ _ _ hb)
  | letE T v b ihT ihv ihb =>
    intro d st p h
    unfold repl at h
    revert h
    split
    · intro h; cases h
    · rename_i q hT
      split
      · intro h; cases h
      · rename_i r hv
        split
        · intro h; cases h
        · rename_i w hb
          intro h; cases h
          exact GrowsN.trans (ihT _ _ _ hT) (GrowsN.trans (ihv _ _ _ hv) (ihb _ _ _ hb))
  | proj s i e ih =>
    intro d st p h
    unfold repl at h
    revert h
    split
    · intro h; cases h
    · rename_i q he
      intro h; cases h
      exact ih _ _ _ he
  | bvar _ => intro d st p h; cases h; exact GrowsN.refl _
  | sort _ => intro d st p h; cases h; exact GrowsN.refl _
  | const _ _ => intro d st p h; cases h; exact GrowsN.refl _
  | lit _ => intro d st p h; cases h; exact GrowsN.refl _
  | str _ => intro d st p h; cases h; exact GrowsN.refl _

theorem elimCtors_growsN {env : Env} {ns : List Nat} {np : Nat} {lv : List Level} :
    (cs : List (Prod Nat Expr)) → (st : ElimSt) → (r : Prod (List (Prod Nat Expr)) ElimSt) →
    elimCtors env ns np lv cs st = .some r → GrowsN st r.2 ∧ List.map Prod.fst r.1 = List.map Prod.fst cs := by
  intro cs
  induction cs with
  | nil => intro st r h; cases h; exact ⟨GrowsN.refl _, rfl⟩
  | cons c cs ih =>
    intro st r h
    unfold elimCtors at h
    revert h
    split
    · intro h; cases h
    · rename_i p hp
      split
      · intro h; cases h
      · rename_i q hq
        split
        · intro h; cases h
        · rename_i w hw
          intro h; cases h
          obtain ⟨g, e⟩ := ih _ _ hw
          refine ⟨GrowsN.trans (repl_growsN _ _ _ _ hq) g, ?_⟩
          show List.cons c.1 (List.map Prod.fst w.1) = List.cons c.1 (List.map Prod.fst cs)
          rw [e]


theorem elimLoop_names {env : Env} {ns : List Nat} {np : Nat} {lv : List Level} (X : List Nat) :
    (fuel : Nat) → (st st' : ElimSt) → elimLoop env ns np lv fuel st = .some st' →
    List.map IndType.name (st.done ++ st.todo) = X ++ List.map AuxD.name st.aux →
    List.map IndType.name st'.done = X ++ List.map AuxD.name st'.aux := by
  intro fuel
  induction fuel with
  | zero => intro st st' h _; cases h
  | succ fuel ih =>
    intro st st' h hs
    unfold elimLoop at h
    cases ht : st.todo with
    | nil =>
      rw [ht] at h
      cases h
      rw [ht, List.append_nil] at hs
      exact hs
    | cons t rest =>
      rw [ht] at h
      try dsimp only at h
      cases hp : elimCtors env ns np lv t.ctors (ElimSt.mk st.done rest st.aux st.next) with
      | none => rw [hp] at h; cases h
      | some p =>
        rw [hp] at h
        try dsimp only at h
        apply ih _ _ h
        obtain ⟨⟨_, new, na, et, ea, es⟩, _⟩ := elimCtors_growsN _ _ _ hp
        show List.map IndType.name ((st.done ++ List.cons (IndType.mk t.name t.type p.1 t.recName) List.nil) ++ p.2.todo) =
          X ++ List.map AuxD.name p.2.aux
        rw [ht] at hs
        rw [et, ea]
        show List.map IndType.name ((st.done ++ List.cons (IndType.mk t.name t.type p.1 t.recName) List.nil) ++ (rest ++ new)) =
          X ++ List.map AuxD.name (st.aux ++ na)
        rw [List.append_assoc, List.map_append, List.map_append, List.map_append, List.map_append, es,
          ← List.append_assoc X, ← hs, List.map_append]
        show List.map IndType.name st.done ++ (List.cons t.name List.nil ++
            (List.map IndType.name rest ++ List.map AuxD.name na)) =
          List.map IndType.name st.done ++ List.cons t.name (List.map IndType.name rest) ++ List.map AuxD.name na
        rw [List.append_assoc]
        rfl

/-- The eliminated block's types are named as the line's types, then as
the auxiliary types. -/
theorem elimNested_names {env : Env} {L np : Nat} {ts : List IndType} {E : Elim}
    (h : elimNested env L np ts = .some E) :
    List.map IndType.name E.types = List.map IndType.name ts ++ List.map AuxD.name E.aux := by
  unfold elimNested at h
  revert h
  split
  · intro h; cases h
  · rename_i st hst
    intro h; cases h
    exact elimLoop_names (List.map IndType.name ts) _ _ _ hst
      (by show List.map IndType.name ts = List.map IndType.name ts ++ List.nil; rw [List.append_nil])

/-! ## Names of a block -/

theorem nodup_append_left : (xs ys : List Nat) → nodupNat (xs ++ ys) = true → nodupNat xs = true := by
  intro xs
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih =>
    intro ys h
    obtain ⟨h1, h2⟩ := band_true' h
    have h1' : (!memNat x (xs ++ ys)) = true := h1
    show (!memNat x xs && nodupNat xs) = true
    cases hm : memNat x xs with
    | true => rw [memNat_left ys hm] at h1'; cases h1'
    | false => rw [ih ys h2]; rfl

theorem nodup_append_right : (xs ys : List Nat) → nodupNat (xs ++ ys) = true → nodupNat ys = true := by
  intro xs
  induction xs with
  | nil => intro ys h; exact h
  | cons x xs ih => intro ys h; exact ih ys (band_true' h).2

theorem name_ctor_ne {b : BlockD} (hn : nodupNat (BlockD.allNames b) = true) {x : Nat}
    (h1 : memNat x (BlockD.names b) = true) (h2 : memNat x (BlockD.allCtorNames b.types) = true) : False :=
  nodup_disj _ _ (nodup_append_left _ _ hn) h1 h2

theorem ctorNames_all {x : Nat} : (ts : List TypeD) → (i : Nat) → (t : TypeD) → List.get? ts i = .some t →
    memNat x (BlockD.ctorNamesOf t) = true → memNat x (BlockD.allCtorNames ts) = true := by
  intro ts
  induction ts with
  | nil => intro i t h; cases h
  | cons t0 ts ih =>
    intro i t ht hx
    cases i with
    | zero => cases ht; exact memNat_left _ hx
    | succ i => exact memNat_right _ (ih i t ht hx)

/-- A constructor name belongs to one type of the block. -/
theorem ctorNames_unique {x : Nat} : (ts : List TypeD) → nodupNat (BlockD.allCtorNames ts) = true →
    (i j : Nat) → (t t' : TypeD) → List.get? ts i = .some t → List.get? ts j = .some t' →
    memNat x (BlockD.ctorNamesOf t) = true → memNat x (BlockD.ctorNamesOf t') = true → i = j := by
  intro ts
  induction ts with
  | nil => intro _ i j t t' h; cases h
  | cons t0 ts ih =>
    intro hn i j t t' hi hj hx hx'
    have hn' : nodupNat (BlockD.ctorNamesOf t0 ++ BlockD.allCtorNames ts) = true := hn
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        cases hi
        exact False.elim (nodup_disj _ _ hn' hx (ctorNames_all ts j t' hj hx'))
    | succ i =>
      cases j with
      | zero =>
        cases hj
        exact False.elim (nodup_disj _ _ hn' hx' (ctorNames_all ts i t hi hx))
      | succ j => exact congrArg (fun (n : Nat) => n + 1) (ih (nodup_append_right _ _ hn') i j t t' hi hj hx hx')

/-! ## The constants of a block -/

theorem typeConsts_cases {b : BlockD} {L j : Nat} {p : Prod Nat ConstInfo}
    (h : List.get? (BlockD.typeConsts b L) j = .some p) :
    ∃ (t : TypeD), List.get? b.types j = .some t ∧ p.1 = t.name ∧
      ∀ (np ni : Nat) (all cs : List Nat) (r pr : Bool), p.2.kind = .induct np ni all cs r pr →
        cs = BlockD.ctorNamesOf t := by
  obtain ⟨t, ht, e⟩ := get?_map_inv h
  refine ⟨t, ht, by rw [e], fun np ni all cs r pr hk => ?_⟩
  rw [e] at hk
  cases hk
  rfl

theorem ctorConstsOf_cases (b : BlockD) (L I : Nat) : (cs : List CtorD) → (k0 j : Nat) → (p : Prod Nat ConstInfo) →
    List.get? (BlockD.ctorConstsOf b L I k0 cs) j = .some p →
    ∃ (k : Nat) (c : CtorD), List.get? cs k = .some c ∧ p.1 = c.name ∧ p.2.type = c.type ∧
      ∀ (np ni : Nat) (all ccs : List Nat) (r pr : Bool), p.2.kind ≠ .induct np ni all ccs r pr := by
  intro cs
  induction cs with
  | nil => intro k0 j p h; cases h
  | cons c cs ih =>
    intro k0 j p h
    cases j with
    | zero => cases h; exact ⟨0, c, rfl, rfl, rfl, fun _ _ _ _ _ _ e => by cases e⟩
    | succ j =>
      obtain ⟨k, c', hk, e1, e2, e3⟩ := ih (k0 + 1) j p h
      exact ⟨k + 1, c', hk, e1, e2, e3⟩

theorem ctorConsts_cases (b : BlockD) (L : Nat) : (ts : List TypeD) → (j : Nat) → (p : Prod Nat ConstInfo) →
    List.get? (BlockD.ctorConsts b L ts) j = .some p →
    ∃ (i : Nat) (t : TypeD) (k : Nat) (c : CtorD), List.get? ts i = .some t ∧ List.get? t.ctors k = .some c ∧
      p.1 = c.name ∧ p.2.type = c.type ∧
      ∀ (np ni : Nat) (all ccs : List Nat) (r pr : Bool), p.2.kind ≠ .induct np ni all ccs r pr := by
  intro ts
  induction ts with
  | nil => intro j p h; cases h
  | cons t ts ih =>
    intro j p h
    cases get?_append_inv _ _ j p h with
    | inl h1 =>
      obtain ⟨k, c, hk, e1, e2, e3⟩ := ctorConstsOf_cases b L t.name t.ctors 0 j p h1
      exact ⟨0, t, k, c, rfl, hk, e1, e2, e3⟩
    | inr h2 =>
      obtain ⟨i, _, hi⟩ := h2
      obtain ⟨i', t', k, c, ht, hk, e1, e2, e3⟩ := ih i p hi
      exact ⟨i' + 1, t', k, c, ht, hk, e1, e2, e3⟩

/-- A constant of a block is a type (whose constructors are the type's),
a constructor (with its declared type), or a recursor. -/
theorem blockConsts_cases {b : BlockD} {L j : Nat} {p : Prod Nat ConstInfo}
    (h : List.get? (blockConsts b L) j = .some p) :
    (∃ (i : Nat) (t : TypeD), List.get? b.types i = .some t ∧ p.1 = t.name ∧
      ∀ (np ni : Nat) (all cs : List Nat) (r pr : Bool), p.2.kind = .induct np ni all cs r pr →
        cs = BlockD.ctorNamesOf t) ∨
    (∃ (i : Nat) (t : TypeD) (k : Nat) (c : CtorD), List.get? b.types i = .some t ∧ List.get? t.ctors k = .some c ∧
      p.1 = c.name ∧ p.2.type = c.type ∧
      ∀ (np ni : Nat) (all ccs : List Nat) (r pr : Bool), p.2.kind ≠ .induct np ni all ccs r pr) ∨
    (∃ (dj : Nat) (t : TypeD), List.get? b.types dj = .some t ∧ p.1 = t.recName ∧
      ∃ (ri : RecInfo), p.2.kind = .recursor ri) := by
  cases get?_append_inv _ _ j p h with
  | inl h1 =>
    cases get?_append_inv _ _ j p h1 with
    | inl h2 =>
      obtain ⟨t, ht, e1, e2⟩ := typeConsts_cases h2
      exact Or.inl ⟨j, t, ht, e1, e2⟩
    | inr h2 =>
      obtain ⟨i, _, hi⟩ := h2
      exact Or.inr (Or.inl (ctorConsts_cases b L b.types i p hi))
  | inr h1 =>
    obtain ⟨i, _, hi⟩ := h1
    obtain ⟨dj, t, ht, e⟩ := recConstsFrom_entry b L b.types 0 i p hi
    rw [Nat.zero_add] at e
    rw [e]
    exact Or.inr (Or.inr ⟨dj, t, ht, rfl, _, rfl⟩)

/-! ## The invariant -/

/-- The constructors an inductive type lists are found, and their types do
not end in a variable. -/
def Env.ShapeInv (env : Env) : Prop :=
  ∀ (S : Nat) (ci : ConstInfo) (np ni : Nat) (all cs : List Nat) (r p : Bool) (j c : Nat),
    Env.find env S = .some ci → ci.kind = .induct np ni all cs r p → List.get? cs j = .some c →
    ∃ (ck : ConstInfo), Env.find env c = .some ck ∧ Expr.isBVar (Expr.telEnd ck.type) = false

theorem Env.ShapeInv.nil : Env.ShapeInv .nil := fun _ _ _ _ _ _ _ _ _ _ h => by cases h

/-- What the constants a declaration adds must satisfy. -/
def NewShape (env : Env) (ps : List (Prod Nat ConstInfo)) : Prop :=
  ∀ (i : Nat) (q : Prod Nat ConstInfo) (np ni : Nat) (all cs : List Nat) (r p : Bool) (j c : Nat),
    List.get? ps i = .some q → q.2.kind = .induct np ni all cs r p → List.get? cs j = .some c →
    ∃ (ck : ConstInfo), Env.find (BlockD.pushAll env ps) c = .some ck ∧ Expr.isBVar (Expr.telEnd ck.type) = false

theorem Env.ShapeInv.pushAll {env : Env} {ps : List (Prod Nat ConstInfo)} (hI : Env.ShapeInv env)
    (hx : Env.Extends env (BlockD.pushAll env ps)) (hn : NewShape env ps) : Env.ShapeInv (BlockD.pushAll env ps) := by
  intro S ci np ni all cs r p j c hf hk hj
  cases find_pushAll_inv ps env hf with
  | inl h1 => obtain ⟨i, hi⟩ := h1; exact hn i _ np ni all cs r p j c hi hk hj
  | inr h2 =>
    obtain ⟨ck, hc, hg⟩ := hI S ci np ni all cs r p j c h2 hk hj
    exact ⟨ck, hx _ _ hc, hg⟩

theorem single_newShape {env : Env} {c : Nat} {ci : ConstInfo}
    (hk : ∀ (np ni : Nat) (all cs : List Nat) (r p : Bool), ci.kind ≠ .induct np ni all cs r p) :
    NewShape env (.cons (c, ci) .nil) := by
  intro i q np ni all cs r p j c' hi hq _
  cases i with
  | zero => cases hi; exact absurd hq (hk np ni all cs r p)
  | succ i => cases hi

theorem quot_newShape (env : Env) : NewShape env quotConsts := by
  intro i q np ni all cs r p j c hi hq _
  cases i with
  | zero => cases hi; cases hq
  | succ i =>
    cases i with
    | zero => cases hi; cases hq
    | succ i =>
      cases i with
      | zero => cases hi; cases hq
      | succ i =>
        cases i with
        | zero => cases hi; cases hq
        | succ i => cases hi

/-- An ordinary block's new types list its constructors, whose types end
in a constant. -/
theorem block_newShape {env : Env} {b : BlockD} {L : Nat} (hn : nodupNat (BlockD.allNames b) = true)
    (hg : ∀ (i k : Nat) (t : TypeD) (c : CtorD), List.get? b.types i = .some t → List.get? t.ctors k = .some c →
      Expr.isBVar (Expr.telEnd c.type) = false) :
    NewShape env (blockConsts b L) := by
  intro i q np ni all cs r pr j c hq hk hj
  cases blockConsts_cases hq with
  | inl h1 =>
    obtain ⟨i0, t, ht, _, hcs⟩ := h1
    rw [hcs np ni all cs r pr hk] at hj
    have hj' : List.get? (List.map CtorD.name t.ctors) j = .some c := hj
    obtain ⟨c', hc', e⟩ := get?_map_inv hj'
    rw [e]
    have hx : memNat c'.name (BlockD.allCtorNames b.types) = true := allCtorNames_mem b.types i0 j t c' ht hc'
    refine @find_pushAll_named c'.name (fun (ck : ConstInfo) => Expr.isBVar (Expr.telEnd ck.type) = false)
      (blockConsts b L) env ?_ ?_
    · rw [blockConsts_names]
      exact memNat_left _ (memNat_right _ hx)
    · intro j' p' hj' e'
      cases blockConsts_cases hj' with
      | inl h2 =>
        obtain ⟨i2, t2, ht2, e2, _⟩ := h2
        exfalso
        rw [e2] at e'
        rw [← e'] at hx
        exact name_ctor_ne hn (memNat_map_get ht2) hx
      | inr h2 =>
        cases h2 with
        | inl h3 =>
          obtain ⟨i3, t3, k3, c3, ht3, hk3, _, e3, _⟩ := h3
          show Expr.isBVar (Expr.telEnd p'.2.type) = false
          rw [e3]
          exact hg i3 k3 t3 c3 ht3 hk3
        | inr h3 =>
          obtain ⟨dj, t3, ht3, e3, _⟩ := h3
          exfalso
          rw [e3] at e'
          rw [← e'] at hx
          exact rec_ctor_ne hn hx (memNat_map_get ht3)
  | inr h1 =>
    cases h1 with
    | inl h2 => obtain ⟨_, _, _, _, _, _, _, _, hne⟩ := h2; exact absurd hk (hne np ni all cs r pr)
    | inr h2 => obtain ⟨_, _, _, _, ri, hr⟩ := h2; rw [hr] at hk; cases hk

theorem IndOK.newShape {env : Env} {L np : Nat} {ts : List IndType} {b : BlockD} (h : IndOK env L np ts b) :
    NewShape env (blockConsts b L) :=
  block_newShape (band_true' h.fresh).1
    (fun i k t c ht hk => pis_apps_good ((h.types i t ht).ctors k c hk).shape)

/-! ## Nested blocks -/

theorem lookupAux_name {c : Nat} : (tbl : List AuxName) → {x : AuxName} → lookupAux c tbl = .some x → x.name = c := by
  intro tbl
  induction tbl with
  | nil => intro x h; cases h
  | cons a tbl ih =>
    intro x h
    unfold lookupAux at h
    by_cases hb : Nat.beq a.name c = true
    · rw [if_pos hb] at h; cases h; exact Nat.eq_of_beq_eq_true _ _ hb
    · rw [if_neg hb] at h; exact ih h

/-- An entry of the table is named after an auxiliary type or one of its
constructors. -/
theorem auxTable_names : (as : List AuxD) → (j : Nat) → (x : AuxName) → List.get? (auxTable as) j = .some x →
    ∃ (k : Nat) (a : AuxD), List.get? as k = .some a ∧
      (x.name = a.name ∨ memNat x.name (List.map Prod.fst a.ctors) = true) := by
  intro as
  induction as with
  | nil => intro j x h; cases h
  | cons a as ih =>
    intro j x h
    cases j with
    | zero => cases h; exact ⟨0, a, rfl, Or.inl rfl⟩
    | succ j =>
      cases get?_append_inv _ _ j x h with
      | inl h1 =>
        obtain ⟨q, hq, e⟩ := get?_map_inv h1
        rw [e]
        exact ⟨0, a, rfl, Or.inr (memNat_map_get hq)⟩
      | inr h2 =>
        obtain ⟨i, _, hi⟩ := h2
        obtain ⟨k, a', hk, hx⟩ := ih i x hi
        exact ⟨k + 1, a', hk, hx⟩

/-- Every auxiliary type has an entry in the table. -/
theorem auxTable_type_entry : (as : List AuxD) → (k : Nat) → (a : AuxD) → List.get? as k = .some a →
    ∃ (i : Nat) (e : AuxName), List.get? (auxTable as) i = .some e ∧ e.name = a.name := by
  intro as
  induction as with
  | nil => intro k a h; cases h
  | cons a0 as ih =>
    intro k a ha
    cases k with
    | zero => cases ha; exact ⟨0, AuxName.mk a0.name a0.occ a0.induct (List.length a0.ds) a0.prop, rfl, rfl⟩
    | succ k =>
      obtain ⟨i, e, hi, he⟩ := ih k a ha
      have h' := get?_append_length (List.map (fun (p : Prod Nat Nat) =>
          AuxName.mk p.1 (Expr.apps (.const p.2 a0.lvls) a0.ds) p.2 (List.length a0.ds) a0.prop) a0.ctors) (auxTable as) i
      rw [hi] at h'
      exact ⟨i + List.length (List.map (fun (p : Prod Nat Nat) =>
          AuxName.mk p.1 (Expr.apps (.const p.2 a0.lvls) a0.ds) p.2 (List.length a0.ds) a0.prop) a0.ctors) + 1, e, h', he⟩

theorem restoreKind_induct {R : Restorer} {orig : List Nat} {k : ConstKind} {np ni : Nat} {all cs : List Nat}
    {r p : Bool} (h : restoreKind R orig k = .induct np ni all cs r p) :
    ∃ (all0 : List Nat), k = .induct np ni all0 cs r p := by
  cases k with
  | induct np0 ni0 all0 cs0 r0 p0 => cases h; exact ⟨all0, rfl⟩
  | recursor _ => cases h
  | ax => cases h
  | defn => cases h
  | thm => cases h
  | opq => cases h
  | ctor _ _ _ _ => cases h
  | quot _ => cases h

/-- The `k`-th auxiliary type is the type `k + |ts|` of the eliminated
block, with its name and constructor names. -/
theorem nested_aux_type {env : Env} {L np : Nat} {ts : List IndType} {rs : List Nat} {E : Elim} {b : BlockD}
    (hN : NestedOK env L np ts rs E b) {k : Nat} {a : AuxD} (ha : List.get? E.aux k = .some a) :
    ∃ (t : TypeD), List.get? b.types (k + List.length ts) = .some t ∧ t.name = a.name ∧
      BlockD.ctorNamesOf t = List.map Prod.fst a.ctors := by
  have hs := elimNested_sigs hN.elim
  have hm := elimNested_names hN.elim
  rw [← hN.block.input] at hs
  rw [← hN.block.input] at hm
  have h1 := get?_append_length (List.map IndType.name ts) (List.map AuxD.name E.aux) k
  rw [List.length_map, List.get?_map, ha, ← hm] at h1
  have h1' : List.get? (List.map IndType.name (List.map BlockD.typeInput b.types)) (k + List.length ts) =
      .some a.name := h1
  obtain ⟨it, h2, e⟩ := get?_map_inv h1'
  obtain ⟨t, ht, e2⟩ := get?_map_inv h2
  have h3 := get?_append_length (List.map tySig ts) (List.map auxSig E.aux) k
  rw [List.length_map, List.get?_map, ha, ← hs] at h3
  have h3' : List.get? (List.map tySig (List.map BlockD.typeInput b.types)) (k + List.length ts) =
      .some (auxSig a) := h3
  rw [List.get?_map, h2] at h3'
  refine ⟨t, ht, ?_, ?_⟩
  · rw [e, e2]; rfl
  · have e3 : tySig it = auxSig a := congrArg (fun (o : Option (Prod Nat (List Nat))) => Option.getD o (auxSig a)) h3'
    rw [e2] at e3
    have e5 : List.map Prod.fst (List.map BlockD.ctorInput t.ctors) = List.map Prod.fst a.ctors := congrArg Prod.snd e3
    rw [map_fst_ctorInput] at e5
    exact e5

/-- A nested block's new types are the line's; their constructors are
found, with restored types that end in a constant. -/
theorem nested_newShape {env : Env} {L np : Nat} {ts : List IndType} {rs : List Nat} {E : Elim} {b : BlockD}
    (hN : NestedOK env L np ts rs E b) : NewShape env (nestedConsts ts rs E b L) := by
  have hn := (band_true' hN.block.fresh).1
  have hnc : nodupNat (BlockD.allCtorNames b.types) = true :=
    nodup_append_right _ _ (nodup_append_left _ _ hn)
  intro i q np' ni all cs r pr j c hq hk hj
  obtain ⟨i0, p0, hp0, hl0, e0⟩ := restoreConsts_get _ _ _ i q hq
  have hk' : restoreKind (restorerOf E rs (List.length b.params)) (List.map IndType.name ts) p0.2.kind =
      .induct np' ni all cs r pr := by rw [e0] at hk; exact hk
  obtain ⟨all0, hk0⟩ := restoreKind_induct hk'
  cases blockConsts_cases hp0 with
  | inr h1 =>
    cases h1 with
    | inl h2 => obtain ⟨_, _, _, _, _, _, _, _, hne⟩ := h2; exact absurd hk0 (hne _ _ _ _ _ _)
    | inr h2 => obtain ⟨_, _, _, _, ri, hr⟩ := h2; rw [hr] at hk0; cases hk0
  | inl h1 =>
    obtain ⟨i1, t, ht, en, hcs⟩ := h1
    rw [hcs _ _ _ _ _ _ hk0] at hj
    have hj' : List.get? (List.map CtorD.name t.ctors) j = .some c := hj
    obtain ⟨c', hc', e⟩ := get?_map_inv hj'
    rw [e]
    have hxt : memNat c'.name (BlockD.ctorNamesOf t) = true := memNat_map_get hc'
    have hx : memNat c'.name (BlockD.allCtorNames b.types) = true := allCtorNames_mem b.types i1 j t c' ht hc'
    have hl0' : lookupAux t.name (auxTable E.aux) = .none := by rw [← en]; exact hl0
    have hl : lookupAux c'.name (auxTable E.aux) = .none := by
      cases hla : lookupAux c'.name (auxTable E.aux) with
      | none => rfl
      | some x =>
        exfalso
        obtain ⟨m, hm⟩ := lookupAux_get _ hla
        have ex := lookupAux_name _ hla
        obtain ⟨k, a, ha, hxa⟩ := auxTable_names E.aux m x hm
        obtain ⟨t2, ht2, en2, ec2⟩ := nested_aux_type hN ha
        cases hxa with
        | inl h3 =>
          apply name_ctor_ne hn _ hx
          rw [← ex, h3, ← en2]
          exact memNat_map_get ht2
        | inr h3 =>
          rw [ex, ← ec2] at h3
          have eidx := ctorNames_unique b.types hnc i1 _ t t2 ht ht2 hxt h3
          rw [eidx, ht2] at ht
          cases ht
          obtain ⟨i5, e5, hi5, he5⟩ := auxTable_type_entry E.aux k a ha
          exact lookupAux_none_ne _ hl0' i5 e5 hi5 (by rw [he5, en2])
    have hline := own_ctor_line hN ht hc' hl
    have hfix : renameRec c'.name (recTable E.aux rs) = c'.name := by
      apply renameRec_fix
      intro i' pr' hpr e'
      obtain ⟨a, ha, e''⟩ := recTable_get E.aux rs i' pr' hpr
      have hr := aux_rec_mem hN ha
      rw [← e'', e'] at hr
      exact rec_ctor_ne hn hx hr
    refine @find_pushAll_named c'.name (fun (ck : ConstInfo) => Expr.isBVar (Expr.telEnd ck.type) = false)
      (nestedConsts ts rs E b L) env ?_ ?_
    · have hm : memNat c'.name (List.map Prod.fst (blockConsts b L)) = true := by
        rw [blockConsts_names]
        exact memNat_left _ (memNat_right _ hx)
      obtain ⟨i2, hi2⟩ := memNat_get _ _ hm
      obtain ⟨p2, hp2, e2⟩ := get?_map_inv hi2
      have hk0 := restoreConsts_keep (restorerOf E rs (List.length b.params)) (List.map IndType.name ts)
        (blockConsts b L) i2 p2 hp2 (by rw [← e2]; exact hl)
      have hk1 : memNat (renameRec c'.name (recTable E.aux rs))
          (List.map Prod.fst (nestedConsts ts rs E b L)) = true := by
        rw [e2]
        exact hk0
      rw [hfix] at hk1
      exact hk1
    · intro j' p' hj' e'
      obtain ⟨i3, p1, hp1, _, e1⟩ := restoreConsts_get _ _ _ j' p' hj'
      show Expr.isBVar (Expr.telEnd p'.2.type) = false
      rw [e1]
      show Expr.isBVar (Expr.telEnd (restore (restorerOf E rs (List.length b.params)) p1.2.type)) = false
      have e1' : renameRec p1.1 (recTable E.aux rs) = c'.name := by rw [e1] at e'; exact e'
      cases blockConsts_cases hp1 with
      | inl h2 =>
        obtain ⟨_, t2, ht2, en2, _⟩ := h2
        exfalso
        rw [en2] at e1'
        cases renameRec_mem t2.name (recTable E.aux rs) with
        | inl h3 =>
          rw [h3] at e1'
          rw [← e1'] at hx
          exact name_ctor_ne hn (memNat_map_get ht2) hx
        | inr h3 =>
          rw [e1'] at h3
          exact nodup_disj _ _ (band_true' hN.fresh).1 (memNat_left _ (memNat_right _ hline))
            (names_recTable _ E.aux rs h3)
      | inr h2 =>
        cases h2 with
        | inl h3 =>
          obtain ⟨i4, t4, k4, c4, ht4, hk4, _, e4, _⟩ := h3
          rw [e4]
          exact restore_good (tableApps_of E rs _) ((hN.block.types i4 t4 ht4).ctors k4 c4 hk4).shape
        | inr h3 =>
          obtain ⟨dj, t4, ht4, e4, _⟩ := h3
          exfalso
          rw [e4] at e1'
          cases renameRec_mem t4.recName (recTable E.aux rs) with
          | inl h5 =>
            rw [h5] at e1'
            rw [← e1'] at hx
            exact rec_ctor_ne hn hx (memNat_map_get ht4)
          | inr h5 =>
            rw [e1'] at h5
            exact nodup_disj _ _ (band_true' hN.fresh).1 (memNat_left _ (memNat_right _ hline))
              (names_recTable _ E.aux rs h5)

/-! ## Replay -/

theorem DeclOK.shapeInv {env env' : Env} {d : Decl} (h : DeclOK env d env') (hI : Env.ShapeInv env) :
    Env.ShapeInv env' := by
  have hx := DeclOK.extends h
  cases h with
  | ax _ _ => exact Env.ShapeInv.pushAll hI hx (single_newShape (fun _ _ _ _ _ _ e => by cases e))
  | defn _ _ _ => exact Env.ShapeInv.pushAll hI hx (single_newShape (fun _ _ _ _ _ _ e => by cases e))
  | thm _ _ _ => exact Env.ShapeInv.pushAll hI hx (single_newShape (fun _ _ _ _ _ _ e => by cases e))
  | opq _ _ _ => exact Env.ShapeInv.pushAll hI hx (single_newShape (fun _ _ _ _ _ _ e => by cases e))
  | ind hi => exact Env.ShapeInv.pushAll hI hx hi.newShape
  | nindMutual _ _ hi => exact Env.ShapeInv.pushAll hI hx hi.newShape
  | nind hn => exact Env.ShapeInv.pushAll hI hx (nested_newShape hn)
  | quot _ => exact Env.ShapeInv.pushAll hI hx (quot_newShape env)

theorem Replays.shapeInv {env env' : Env} {ds : List Decl} (h : Replays env ds env') (hI : Env.ShapeInv env) :
    Env.ShapeInv env' := by
  induction h with
  | nil => exact hI
  | cons hd _ ih => exact ih (DeclOK.shapeInv hd hI)

/-- A structure is an inductive type whose only constructor is `c`. -/
theorem structInfo_find {env : Env} {S np c : Nat} {r : Bool} (h : Env.structInfo env S = .some (np, (c, r))) :
    ∃ (ci : ConstInfo) (ni : Nat) (all : List Nat) (pr : Bool), Env.find env S = .some ci ∧
      ci.kind = .induct np ni all (.cons c .nil) r pr := by
  unfold Env.structInfo at h
  cases hf : Env.find env S with
  | none => rw [hf] at h; cases h
  | some ci =>
    rw [hf] at h
    try dsimp only at h
    cases hk : ci.kind with
    | induct np0 ni all cs r0 pr =>
      rw [hk] at h
      try dsimp only at h
      cases all with
      | nil => cases h
      | cons a as =>
        cases as with
        | cons _ _ => cases cs with
          | nil => cases h
          | cons _ _ => cases h
        | nil =>
          cases cs with
          | nil => cases h
          | cons c0 cs' =>
            cases cs' with
            | cons _ _ => cases h
            | nil =>
              try dsimp only at h
              by_cases hb : (Nat.beq a S && Nat.beq ni 0) = true
              · rw [if_pos hb] at h
                cases h
                exact ⟨ci, ni, .cons a .nil, pr, rfl, hk⟩
              · rw [if_neg hb] at h; cases h
    | ax => rw [hk] at h; cases h
    | defn => rw [hk] at h; cases h
    | thm => rw [hk] at h; cases h
    | opq => rw [hk] at h; cases h
    | ctor _ _ _ _ => rw [hk] at h; cases h
    | recursor _ => rw [hk] at h; cases h
    | quot _ => rw [hk] at h; cases h

/-- In a replayed environment, structures are inert and their
constructors' types do not end in a variable. -/
theorem Replays.structShape {env : Env} {ds : List Decl} (hr : Replays .nil ds env) : Env.StructShape env := by
  intro S np c r ci hs hc
  obtain ⟨si, ni, all, pr, hf, hk⟩ := structInfo_find hs
  refine ⟨Replays.inert hr hf (by rw [hk]; rfl), ?_⟩
  obtain ⟨ck, hck, hg⟩ := Replays.shapeInv hr Env.ShapeInv.nil S si np ni all (.cons c .nil) r pr 0 c hf hk rfl
  rw [hc] at hck
  cases hck
  exact hg

/-! # Structures' constructors

`Env.StructCtor` (`InstSeq.lean`): a structure has exactly one
constructor, with the structure's parameters, whose type is `Π params,
Π fields, S.{lv} params`. Replay establishes it through `Env.CtorInv`:
every constructor records an inductive type that lists it, with the same
parameter count, and the constructor's type is that type's telescope
ending in `I.{lv} params idx`; every constructor an inductive type lists
records it. -/

/-! ## Names of a block, again -/

theorem nodup_get_unique : (l : List Nat) → nodupNat l = true → (i j x : Nat) →
    List.get? l i = .some x → List.get? l j = .some x → i = j := by
  intro l
  induction l with
  | nil => intro _ i j x h; cases h
  | cons y l ih =>
    intro hn i j x hi hj
    obtain ⟨h1, h2⟩ := band_true' hn
    have h1' : (!memNat y l) = true := h1
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        cases hi
        rw [memNat_of_get l j y hj] at h1'
        cases h1'
    | succ i =>
      cases j with
      | zero =>
        cases hj
        rw [memNat_of_get l i y hi] at h1'
        cases h1'
      | succ j => exact congrArg (fun (n : Nat) => n + 1) (ih h2 i j x hi hj)

theorem type_names_unique {b : BlockD} (hn : nodupNat (BlockD.allNames b) = true) {i j : Nat} {t t2 : TypeD}
    (ht : List.get? b.types i = .some t) (ht2 : List.get? b.types j = .some t2) (e : t2.name = t.name) : t2 = t := by
  have hnn : nodupNat (List.map TypeD.name b.types) = true := nodup_append_left _ _ (nodup_append_left _ _ hn)
  have g1 : List.get? (List.map TypeD.name b.types) i = .some t.name := by rw [List.get?_map, ht]; rfl
  have g2 : List.get? (List.map TypeD.name b.types) j = .some t.name := by
    rw [List.get?_map, ht2]
    show Option.some t2.name = _
    rw [e]
  have eij := nodup_get_unique _ hnn i j t.name g1 g2
  rw [eij, ht2] at ht
  cases ht
  rfl

theorem name_rec_ne {b : BlockD} (hn : nodupNat (BlockD.allNames b) = true) {x : Nat}
    (h1 : memNat x (BlockD.names b) = true) (h2 : memNat x (BlockD.recNames b) = true) : False :=
  nodup_disj _ _ hn (memNat_left _ h1) h2

/-- A constant of a block, exactly. -/
theorem ctorConstsOf_exact (b : BlockD) (L I : Nat) : (cs : List CtorD) → (k0 j : Nat) → (p : Prod Nat ConstInfo) →
    List.get? (BlockD.ctorConstsOf b L I k0 cs) j = .some p →
    ∃ (k : Nat) (c : CtorD) (k' : Nat), List.get? cs k = .some c ∧
      p = (c.name, ConstInfo.mk L c.type .none (.ctor I k' (List.length b.params) (List.length c.fields))) := by
  intro cs
  induction cs with
  | nil => intro k0 j p h; cases h
  | cons c cs ih =>
    intro k0 j p h
    cases j with
    | zero => cases h; exact ⟨0, c, k0, rfl, rfl⟩
    | succ j =>
      obtain ⟨k, c', k', hk, e⟩ := ih (k0 + 1) j p h
      exact ⟨k + 1, c', k', hk, e⟩

theorem ctorConsts_exact (b : BlockD) (L : Nat) : (ts : List TypeD) → (j : Nat) → (p : Prod Nat ConstInfo) →
    List.get? (BlockD.ctorConsts b L ts) j = .some p →
    ∃ (i : Nat) (t : TypeD) (k : Nat) (c : CtorD) (k' : Nat), List.get? ts i = .some t ∧
      List.get? t.ctors k = .some c ∧
      p = (c.name, ConstInfo.mk L c.type .none (.ctor t.name k' (List.length b.params) (List.length c.fields))) := by
  intro ts
  induction ts with
  | nil => intro j p h; cases h
  | cons t ts ih =>
    intro j p h
    cases get?_append_inv _ _ j p h with
    | inl h1 =>
      obtain ⟨k, c, k', hk, e⟩ := ctorConstsOf_exact b L t.name t.ctors 0 j p h1
      exact ⟨0, t, k, c, k', rfl, hk, e⟩
    | inr h2 =>
      obtain ⟨i, _, hi⟩ := h2
      obtain ⟨i', t', k, c, k', ht, hk, e⟩ := ih i p hi
      exact ⟨i' + 1, t', k, c, k', ht, hk, e⟩

theorem blockConsts_exact {b : BlockD} {L j : Nat} {p : Prod Nat ConstInfo}
    (h : List.get? (blockConsts b L) j = .some p) :
    (∃ (i : Nat) (t : TypeD), List.get? b.types i = .some t ∧
      p = (t.name, ConstInfo.mk L t.type .none (.induct (List.length b.params) (List.length t.indices)
        (BlockD.names b) (BlockD.ctorNamesOf t) (BlockD.isRec b) (BlockD.prop b)))) ∨
    (∃ (i : Nat) (t : TypeD) (k : Nat) (c : CtorD) (k' : Nat), List.get? b.types i = .some t ∧
      List.get? t.ctors k = .some c ∧
      p = (c.name, ConstInfo.mk L c.type .none (.ctor t.name k' (List.length b.params) (List.length c.fields)))) ∨
    (∃ (dj : Nat) (t : TypeD) (ri : RecInfo), List.get? b.types dj = .some t ∧ p.1 = t.recName ∧
      p.2.kind = .recursor ri) := by
  cases get?_append_inv _ _ j p h with
  | inl h1 =>
    cases get?_append_inv _ _ j p h1 with
    | inl h2 =>
      obtain ⟨t, ht, e⟩ := get?_map_inv h2
      exact Or.inl ⟨j, t, ht, e⟩
    | inr h2 =>
      obtain ⟨i, _, hi⟩ := h2
      exact Or.inr (Or.inl (ctorConsts_exact b L b.types i p hi))
  | inr h1 =>
    obtain ⟨i, _, hi⟩ := h1
    obtain ⟨dj, t, ht, e⟩ := recConstsFrom_entry b L b.types 0 i p hi
    rw [Nat.zero_add] at e
    rw [e]
    exact Or.inr (Or.inr ⟨dj, t, _, ht, rfl, rfl⟩)

/-! ## The invariant -/

structure Env.CtorInv (env : Env) : Prop where
  /-- A constructor records an inductive type that lists it, with the same
  parameter count; its type is a telescope ending in `I.{lv} params idx`. -/
  ctor : ∀ (c : Nat) (ci : ConstInfo) (I k np nf : Nat), Env.find env c = .some ci → ci.kind = .ctor I k np nf →
    ∃ (ciI : ConstInfo) (ni : Nat) (all cs : List Nat) (r p : Bool), Env.find env I = .some ciI ∧
      ciI.kind = .induct np ni all cs r p ∧ memNat c cs = true ∧
      ∃ (doms idx : List Expr), List.length doms = np + nf ∧ List.length idx = ni ∧
        ci.type = Expr.pis doms (Expr.apps (.const I (BlockD.lv ci.lparams)) (Expr.vars np nf ++ idx))
  /-- The constructors an inductive type lists record it. -/
  induct : ∀ (S : Nat) (ci : ConstInfo) (np ni : Nat) (all cs : List Nat) (r p : Bool) (j c : Nat),
    Env.find env S = .some ci → ci.kind = .induct np ni all cs r p → List.get? cs j = .some c →
    ∃ (ck : ConstInfo) (k nf : Nat), Env.find env c = .some ck ∧ ck.kind = .ctor S k np nf

theorem Env.CtorInv.nil : Env.CtorInv .nil :=
  ⟨fun _ _ _ _ _ _ h => by cases h, fun _ _ _ _ _ _ _ _ _ _ h => by cases h⟩

/-- What the constants a declaration adds must satisfy. -/
structure NewCtor (env : Env) (ps : List (Prod Nat ConstInfo)) : Prop where
  ctor : ∀ (i : Nat) (q : Prod Nat ConstInfo) (I k np nf : Nat), List.get? ps i = .some q →
    q.2.kind = .ctor I k np nf →
    ∃ (ciI : ConstInfo) (ni : Nat) (all cs : List Nat) (r p : Bool),
      Env.find (BlockD.pushAll env ps) I = .some ciI ∧
      ciI.kind = .induct np ni all cs r p ∧ memNat q.1 cs = true ∧
      ∃ (doms idx : List Expr), List.length doms = np + nf ∧ List.length idx = ni ∧
        q.2.type = Expr.pis doms (Expr.apps (.const I (BlockD.lv q.2.lparams)) (Expr.vars np nf ++ idx))
  induct : ∀ (i : Nat) (q : Prod Nat ConstInfo) (np ni : Nat) (all cs : List Nat) (r p : Bool) (j c : Nat),
    List.get? ps i = .some q → q.2.kind = .induct np ni all cs r p → List.get? cs j = .some c →
    ∃ (ck : ConstInfo) (k nf : Nat), Env.find (BlockD.pushAll env ps) c = .some ck ∧ ck.kind = .ctor q.1 k np nf

theorem Env.CtorInv.pushAll {env : Env} {ps : List (Prod Nat ConstInfo)} (hI : Env.CtorInv env)
    (hx : Env.Extends env (BlockD.pushAll env ps)) (hn : NewCtor env ps) : Env.CtorInv (BlockD.pushAll env ps) := by
  refine ⟨fun c ci I k np nf hf hk => ?_, fun S ci np ni all cs r p j c hf hk hj => ?_⟩
  · cases find_pushAll_inv ps env hf with
    | inl h1 => obtain ⟨i, hi⟩ := h1; exact hn.ctor i _ I k np nf hi hk
    | inr h2 =>
      obtain ⟨ciI, ni, all, cs, r, p, hfI, hkI, hm, rest⟩ := hI.ctor c ci I k np nf h2 hk
      exact ⟨ciI, ni, all, cs, r, p, hx _ _ hfI, hkI, hm, rest⟩
  · cases find_pushAll_inv ps env hf with
    | inl h1 => obtain ⟨i, hi⟩ := h1; exact hn.induct i _ np ni all cs r p j c hi hk hj
    | inr h2 =>
      obtain ⟨ck, k, nf, hc, hkc⟩ := hI.induct S ci np ni all cs r p j c h2 hk hj
      exact ⟨ck, k, nf, hx _ _ hc, hkc⟩

theorem single_newCtor {env : Env} {c : Nat} {ci : ConstInfo}
    (hk : ∀ (np ni : Nat) (all cs : List Nat) (r p : Bool), ci.kind ≠ .induct np ni all cs r p)
    (hc : ∀ (I k np nf : Nat), ci.kind ≠ .ctor I k np nf) :
    NewCtor env (.cons (c, ci) .nil) := by
  refine ⟨fun i q I k np nf hi hq => ?_, fun i q np ni all cs r p j c' hi hq _ => ?_⟩
  · cases i with
    | zero => cases hi; exact absurd hq (hc I k np nf)
    | succ i => cases hi
  · cases i with
    | zero => cases hi; exact absurd hq (hk np ni all cs r p)
    | succ i => cases hi

theorem quot_kind {j : Nat} {p : Prod Nat ConstInfo} (h : List.get? quotConsts j = .some p) :
    ∃ (qk : QuotKind), p.2.kind = .quot qk := by
  cases j with
  | zero => cases h; exact ⟨_, rfl⟩
  | succ j =>
    cases j with
    | zero => cases h; exact ⟨_, rfl⟩
    | succ j =>
      cases j with
      | zero => cases h; exact ⟨_, rfl⟩
      | succ j =>
        cases j with
        | zero => cases h; exact ⟨_, rfl⟩
        | succ j => cases h

theorem quot_newCtor (env : Env) : NewCtor env quotConsts := by
  refine ⟨fun i q I k np nf hi hq => ?_, fun i q np ni all cs r p j c hi hq _ => ?_⟩
  · obtain ⟨qk, e⟩ := quot_kind hi; rw [e] at hq; cases hq
  · obtain ⟨qk, e⟩ := quot_kind hi; rw [e] at hq; cases hq

/-! ## Ordinary blocks -/

theorem block_newCtor {env : Env} {L np0 : Nat} {ts : List IndType} {b : BlockD} (h : IndOK env L np0 ts b) :
    NewCtor env (blockConsts b L) := by
  have hn := (band_true' h.fresh).1
  refine ⟨fun i q I k np nf hq hk => ?_, fun i q np ni all cs r pr j c hq hk hj => ?_⟩
  · cases blockConsts_exact hq with
    | inl h1 => obtain ⟨_, _, _, e⟩ := h1; rw [e] at hk; cases hk
    | inr h1 =>
      cases h1 with
      | inr h2 => obtain ⟨_, _, ri, _, _, hr⟩ := h2; rw [hr] at hk; cases hk
      | inl h2 =>
        obtain ⟨i1, t, k1, c', k', ht, hc', e⟩ := h2
        subst e
        cases hk
        have hco := (h.types i1 t ht).ctors k1 c' hc'
        have hfind : Env.find (BlockD.pushAll env (blockConsts b L)) t.name = .some (ConstInfo.mk L t.type .none
            (.induct (List.length b.params) (List.length t.indices) (BlockD.names b) (BlockD.ctorNamesOf t)
              (BlockD.isRec b) (BlockD.prop b))) := by
          have hmem : memNat t.name (List.map Prod.fst (blockConsts b L)) = true := by
            rw [blockConsts_names]
            have hm0 : memNat t.name (BlockD.names b) = true := memNat_map_get ht
            show memNat t.name (BlockD.names b ++ BlockD.allCtorNames b.types ++ BlockD.recNames b) = true
            exact memNat_left _ (memNat_left _ hm0)
          have hent : ∀ (j' : Nat) (p' : Prod Nat ConstInfo), List.get? (blockConsts b L) j' = .some p' →
              p'.1 = t.name → p'.2 = ConstInfo.mk L t.type .none
                (.induct (List.length b.params) (List.length t.indices) (BlockD.names b) (BlockD.ctorNamesOf t)
                  (BlockD.isRec b) (BlockD.prop b)) := by
            intro j' p' hj' e'
            cases blockConsts_exact hj' with
            | inl h3 =>
              obtain ⟨i2, t2, ht2, e2⟩ := h3
              subst e2
              have et : t2 = t := type_names_unique hn ht ht2 e'
              subst et
              rfl
            | inr h3 =>
              exfalso
              cases h3 with
              | inl h4 =>
                obtain ⟨i4, t4, k4, c4, _, ht4, hc4, e4⟩ := h4
                subst e4
                have hx : memNat c4.name (BlockD.allCtorNames b.types) = true := allCtorNames_mem b.types i4 k4 t4 c4 ht4 hc4
                have e5 : c4.name = t.name := e'
                rw [e5] at hx
                exact name_ctor_ne hn (memNat_map_get ht) hx
              | inr h4 =>
                obtain ⟨dj, t4, _, ht4, e4, _⟩ := h4
                rw [e4] at e'
                have hr : memNat t4.recName (BlockD.recNames b) = true := memNat_map_get ht4
                rw [e'] at hr
                exact name_rec_ne hn (memNat_map_get ht) hr
          obtain ⟨ci0, h0, e0⟩ := @find_pushAll_named t.name (fun (ci : ConstInfo) => ci = ConstInfo.mk L t.type .none
            (.induct (List.length b.params) (List.length t.indices) (BlockD.names b) (BlockD.ctorNamesOf t)
              (BlockD.isRec b) (BlockD.prop b))) (blockConsts b L) env hmem hent
          rw [e0] at h0
          exact h0
        refine ⟨ConstInfo.mk L t.type .none (.induct (List.length b.params) (List.length t.indices)
          (BlockD.names b) (BlockD.ctorNamesOf t) (BlockD.isRec b) (BlockD.prop b)),
          List.length t.indices, BlockD.names b, BlockD.ctorNamesOf t, BlockD.isRec b, BlockD.prop b,
          hfind, rfl, memNat_map_get hc', c'.params ++ BlockD.fieldTypes c', c'.idx, ?_, hco.nidx, hco.shape⟩
        · show List.length (c'.params ++ List.map FieldD.type c'.fields) = List.length b.params + List.length c'.fields
          rw [List.length_append, List.length_map, TeleDefEq.length hco.paramsOK]
  · cases blockConsts_exact hq with
    | inr h1 =>
      cases h1 with
      | inl h2 => obtain ⟨_, _, _, _, _, _, _, e⟩ := h2; rw [e] at hk; cases hk
      | inr h2 => obtain ⟨_, _, ri, _, _, hr⟩ := h2; rw [hr] at hk; cases hk
    | inl h1 =>
      obtain ⟨i1, t, ht, e⟩ := h1
      subst e
      cases hk
      have hj' : List.get? (List.map CtorD.name t.ctors) j = .some c := hj
      obtain ⟨c', hc', ec⟩ := get?_map_inv hj'
      subst ec
      have hx : memNat c'.name (BlockD.allCtorNames b.types) = true := allCtorNames_mem b.types i1 j t c' ht hc'
      have hnc : nodupNat (BlockD.allCtorNames b.types) = true :=
        nodup_append_right _ _ (nodup_append_left _ _ hn)
      obtain ⟨ck, hck, kk, nff, hkk⟩ := @find_pushAll_named c'.name
        (fun (ci : ConstInfo) => ∃ (k nf : Nat), ci.kind = .ctor t.name k (List.length b.params) nf)
        (blockConsts b L) env (by rw [blockConsts_names]; exact memNat_left _ (memNat_right _ hx)) (by
          intro j' p' hj' e'
          cases blockConsts_exact hj' with
          | inl h3 =>
            obtain ⟨i2, t2, ht2, e2⟩ := h3
            subst e2
            exfalso
            have e5 : t2.name = c'.name := e'
            rw [← e5] at hx
            exact name_ctor_ne hn (memNat_map_get ht2) hx
          | inr h3 =>
            cases h3 with
            | inl h4 =>
              obtain ⟨i4, t4, k4, c4, k', ht4, hc4, e4⟩ := h4
              subst e4
              have e5 : c4.name = c'.name := e'
              have hx4 : memNat c'.name (BlockD.ctorNamesOf t4) = true := by
                rw [← e5]; exact memNat_map_get hc4
              have eidx := ctorNames_unique b.types hnc i1 i4 t t4 ht ht4 (memNat_map_get hc') hx4
              rw [eidx, ht4] at ht
              cases ht
              exact ⟨k', _, rfl⟩
            | inr h4 =>
              obtain ⟨dj, t4, _, ht4, e4, _⟩ := h4
              exfalso
              rw [e4] at e'
              rw [← e'] at hx
              exact rec_ctor_ne hn hx (memNat_map_get ht4))
      exact ⟨ck, kk, nff, hck, hkk⟩

/-! ## Nested blocks -/

theorem restoreKind_ctor {R : Restorer} {orig : List Nat} {k : ConstKind} {I k' np nf : Nat}
    (h : restoreKind R orig k = .ctor I k' np nf) : k = .ctor I k' np nf := by
  cases k with
  | ctor _ _ _ _ => exact h
  | induct _ _ _ _ _ _ => cases h
  | recursor _ => cases h
  | ax => cases h
  | defn => cases h
  | thm => cases h
  | opq => cases h
  | quot _ => cases h

/-- Restoration renames only the auxiliary recursors, which are recursors
of the eliminated block. -/
theorem renameRec_nonrec {env : Env} {L np : Nat} {ts : List IndType} {rs : List Nat} {E : Elim} {b : BlockD}
    (hN : NestedOK env L np ts rs E b) {x : Nat} (h : memNat x (BlockD.recNames b) = true → False) :
    renameRec x (recTable E.aux rs) = x := by
  apply renameRec_fix
  intro i pr hpr e
  obtain ⟨a, ha, e'⟩ := recTable_get E.aux rs i pr hpr
  have hr := aux_rec_mem hN ha
  rw [← e', e] at hr
  exact h hr

/-- The new recursor names are not the line's type or constructor names. -/
theorem nested_new_rec_ne {env : Env} {L np : Nat} {ts : List IndType} {rs : List Nat} {E : Elim} {b : BlockD}
    (hN : NestedOK env L np ts rs E b) {x : Nat} (hx : memNat x (List.map IndType.name ts ++ lineCtorNames ts) = true)
    (h : memNat x (List.map Prod.snd (recTable E.aux rs)) = true) : False :=
  nodup_disj _ _ (band_true' hN.fresh).1 (memNat_left _ hx) (names_recTable _ E.aux rs h)

/-- A type of the eliminated block that is not auxiliary is one of the line's. -/
theorem nested_line_type {env : Env} {L np : Nat} {ts : List IndType} {rs : List Nat} {E : Elim} {b : BlockD}
    (hN : NestedOK env L np ts rs E b) {i : Nat} {t : TypeD} (ht : List.get? b.types i = .some t)
    (hl : lookupAux t.name (auxTable E.aux) = .none) : memNat t.name (List.map IndType.name ts) = true := by
  have hm := elimNested_names hN.elim
  rw [← hN.block.input] at hm
  have g : List.get? (List.map IndType.name (BlockD.input b)) i = .some t.name := by
    show List.get? (List.map IndType.name (List.map BlockD.typeInput b.types)) i = _
    rw [List.get?_map, List.get?_map, ht]
    rfl
  rw [hm] at g
  cases get?_append_inv _ _ i _ g with
  | inl h1 => exact memNat_of_get _ i _ h1
  | inr h2 =>
    exfalso
    obtain ⟨k, _, hk⟩ := h2
    obtain ⟨a, ha, ea⟩ := get?_map_inv hk
    obtain ⟨i5, e5, hi5, he5⟩ := auxTable_type_entry E.aux k a ha
    exact lookupAux_none_ne _ hl i5 e5 hi5 (by rw [he5, ← ea])

/-- The type of a constructor that is not auxiliary is not auxiliary. -/
theorem nested_type_not_aux {env : Env} {L np : Nat} {ts : List IndType} {rs : List Nat} {E : Elim} {b : BlockD}
    (hN : NestedOK env L np ts rs E b) {i j : Nat} {t : TypeD} {c' : CtorD} (ht : List.get? b.types i = .some t)
    (hc' : List.get? t.ctors j = .some c') (hl : lookupAux c'.name (auxTable E.aux) = .none) :
    lookupAux t.name (auxTable E.aux) = .none := by
  have hn := (band_true' hN.block.fresh).1
  cases hla : lookupAux t.name (auxTable E.aux) with
  | none => rfl
  | some x =>
    exfalso
    obtain ⟨m, hm⟩ := lookupAux_get _ hla
    have ex := lookupAux_name _ hla
    obtain ⟨k, a, ha, hxa⟩ := auxTable_names E.aux m x hm
    obtain ⟨t2, ht2, en2, ec2⟩ := nested_aux_type hN ha
    cases hxa with
    | inl h3 =>
      have e3 : t2.name = t.name := by rw [en2, ← h3, ex]
      have et := type_names_unique hn ht ht2 e3
      have hm' : memNat c'.name (List.map Prod.fst a.ctors) = true := by
        rw [← ec2, et]
        exact memNat_map_get hc'
      obtain ⟨m', hm''⟩ := memNat_get _ _ hm'
      obtain ⟨qq, hqq, eq⟩ := get?_map_inv hm''
      obtain ⟨i5, e5, hi5, he5⟩ := auxTable_ctor_entry E.aux k a ha m' qq hqq
      exact lookupAux_none_ne _ hl i5 e5 hi5 (by rw [he5, ← eq])
    | inr h3 =>
      rw [ex, ← ec2] at h3
      exact name_ctor_ne hn (memNat_map_get ht) (ctorNames_all b.types _ t2 ht2 h3)

/-- The constructors of a type that is not auxiliary are not auxiliary. -/
theorem nested_ctor_not_aux {env : Env} {L np : Nat} {ts : List IndType} {rs : List Nat} {E : Elim} {b : BlockD}
    (hN : NestedOK env L np ts rs E b) {i1 j : Nat} {t : TypeD} {c' : CtorD} (ht : List.get? b.types i1 = .some t)
    (hc' : List.get? t.ctors j = .some c') (hl0' : lookupAux t.name (auxTable E.aux) = .none) :
    lookupAux c'.name (auxTable E.aux) = .none := by
  have hn := (band_true' hN.block.fresh).1
  have hnc : nodupNat (BlockD.allCtorNames b.types) = true :=
    nodup_append_right _ _ (nodup_append_left _ _ hn)
  have hxt : memNat c'.name (BlockD.ctorNamesOf t) = true := memNat_map_get hc'
  have hx : memNat c'.name (BlockD.allCtorNames b.types) = true := allCtorNames_mem b.types i1 j t c' ht hc'
  cases hla : lookupAux c'.name (auxTable E.aux) with
  | none => rfl
  | some x =>
    exfalso
    obtain ⟨m, hm⟩ := lookupAux_get _ hla
    have ex := lookupAux_name _ hla
    obtain ⟨k, a, ha, hxa⟩ := auxTable_names E.aux m x hm
    obtain ⟨t2, ht2, en2, ec2⟩ := nested_aux_type hN ha
    cases hxa with
    | inl h3 =>
      apply name_ctor_ne hn _ hx
      rw [← ex, h3, ← en2]
      exact memNat_map_get ht2
    | inr h3 =>
      rw [ex, ← ec2] at h3
      have eidx := ctorNames_unique b.types hnc i1 _ t t2 ht ht2 hxt h3
      rw [eidx, ht2] at ht
      cases ht
      obtain ⟨i5, e5, hi5, he5⟩ := auxTable_type_entry E.aux k a ha
      exact lookupAux_none_ne _ hl0' i5 e5 hi5 (by rw [he5, en2])

theorem restore_pis_eq (R : Restorer) : (xs : List Expr) → (e : Expr) →
    restore R (Expr.pis xs e) = Expr.pis (List.map (restore R) xs) (restore R e) := by
  intro xs
  induction xs with
  | nil => intro e; rfl
  | cons x xs ih =>
    intro e
    show Expr.pi (restore R x) (restore R (Expr.pis xs e)) = _
    rw [ih]
    rfl

theorem map_restore_vars (R : Restorer) (k : Nat) : (n : Nat) →
    List.map (restore R) (Expr.vars n k) = Expr.vars n k := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show List.cons (restore R (Expr.bvar (k + n))) (List.map (restore R) (Expr.vars n k)) = _
    rw [ih]
    rfl

/-- Restoring a constructor type of a type that is not auxiliary keeps its
end. -/
theorem restore_ctor_type (R : Restorer) {I : Nat} {ls : List Level} {xs args : List Expr}
    (hl : lookupAux I R.table = .none) (hfix : renameRec I R.recs = I) :
    restore R (Expr.pis xs (Expr.apps (.const I ls) args)) =
      Expr.pis (List.map (restore R) xs) (Expr.apps (.const I ls) (List.map (restore R) args)) := by
  rw [restore_pis_eq]
  show Expr.pis _ (restoreSp R (Expr.apps (.const I ls) args) .nil) = _
  rw [restoreSp_apps, List.append_nil]
  show Expr.pis _ (restoreHead R I ls _) = _
  unfold restoreHead
  rw [hl]
  try dsimp only
  rw [hfix]

theorem nested_newCtor {env : Env} {L np0 : Nat} {ts : List IndType} {rs : List Nat} {E : Elim} {b : BlockD}
    (hN : NestedOK env L np0 ts rs E b) : NewCtor env (nestedConsts ts rs E b L) := by
  have hn := (band_true' hN.block.fresh).1
  have hnc : nodupNat (BlockD.allCtorNames b.types) = true :=
    nodup_append_right _ _ (nodup_append_left _ _ hn)
  have hfindT : ∀ (i1 : Nat) (t : TypeD), List.get? b.types i1 = .some t →
      lookupAux t.name (auxTable E.aux) = .none →
      Env.find (BlockD.pushAll env (nestedConsts ts rs E b L)) t.name = .some (ConstInfo.mk L
        (restore (restorerOf E rs (List.length b.params)) t.type) .none
        (.induct (List.length b.params) (List.length t.indices) (List.map IndType.name ts) (BlockD.ctorNamesOf t)
          (BlockD.isRec b) (BlockD.prop b))) := by
    intro i1 t ht hlt
    have hline := nested_line_type hN ht hlt
    have hfix := renameRec_nonrec hN (fun hr => name_rec_ne hn (memNat_map_get ht) hr)
    have hmem : memNat t.name (List.map Prod.fst (nestedConsts ts rs E b L)) = true := by
      have hm : memNat t.name (List.map Prod.fst (blockConsts b L)) = true := by
        rw [blockConsts_names]
        have hm0 : memNat t.name (BlockD.names b) = true := memNat_map_get ht
        show memNat t.name (BlockD.names b ++ BlockD.allCtorNames b.types ++ BlockD.recNames b) = true
        exact memNat_left _ (memNat_left _ hm0)
      obtain ⟨i2, hi2⟩ := memNat_get _ _ hm
      obtain ⟨p2, hp2, e2⟩ := get?_map_inv hi2
      have hk0 := restoreConsts_keep (restorerOf E rs (List.length b.params)) (List.map IndType.name ts)
        (blockConsts b L) i2 p2 hp2 (by rw [← e2]; exact hlt)
      have hk1 : memNat (renameRec t.name (recTable E.aux rs))
          (List.map Prod.fst (nestedConsts ts rs E b L)) = true := by
        rw [e2]; exact hk0
      rw [hfix] at hk1
      exact hk1
    have hent : ∀ (j' : Nat) (p' : Prod Nat ConstInfo), List.get? (nestedConsts ts rs E b L) j' = .some p' →
        p'.1 = t.name → p'.2 = ConstInfo.mk L (restore (restorerOf E rs (List.length b.params)) t.type) .none
          (.induct (List.length b.params) (List.length t.indices) (List.map IndType.name ts) (BlockD.ctorNamesOf t)
            (BlockD.isRec b) (BlockD.prop b)) := by
      intro j' p' hj' e'
      obtain ⟨i3, p1, hp1, _, e1⟩ := restoreConsts_get _ _ _ j' p' hj'
      subst e1
      cases blockConsts_exact hp1 with
      | inl h2 =>
        obtain ⟨_, t2, ht2, e2⟩ := h2
        subst e2
        have ex : renameRec t2.name (recTable E.aux rs) = t.name := e'
        cases renameRec_mem t2.name (recTable E.aux rs) with
        | inl h3 =>
          rw [h3] at ex
          have et := type_names_unique hn ht ht2 ex
          subst et
          rfl
        | inr h3 =>
          exfalso
          rw [ex] at h3
          exact nested_new_rec_ne hN (memNat_left _ hline) h3
      | inr h2 =>
        exfalso
        cases h2 with
        | inl h3 =>
          obtain ⟨i4, t4, k4, c4, _, ht4, hc4, e4⟩ := h3
          subst e4
          have ex : renameRec c4.name (recTable E.aux rs) = t.name := e'
          have hx : memNat c4.name (BlockD.allCtorNames b.types) = true :=
            allCtorNames_mem b.types i4 k4 t4 c4 ht4 hc4
          cases renameRec_mem c4.name (recTable E.aux rs) with
          | inl h5 =>
            rw [h5] at ex
            rw [ex] at hx
            exact name_ctor_ne hn (memNat_map_get ht) hx
          | inr h5 =>
            rw [ex] at h5
            exact nested_new_rec_ne hN (memNat_left _ hline) h5
        | inr h3 =>
          obtain ⟨dj, t4, _, ht4, e4, _⟩ := h3
          have ex : renameRec p1.1 (recTable E.aux rs) = t.name := e'
          rw [e4] at ex
          cases renameRec_mem t4.recName (recTable E.aux rs) with
          | inl h5 =>
            rw [h5] at ex
            have hr : memNat t4.recName (BlockD.recNames b) = true := memNat_map_get ht4
            rw [ex] at hr
            exact name_rec_ne hn (memNat_map_get ht) hr
          | inr h5 =>
            rw [ex] at h5
            exact nested_new_rec_ne hN (memNat_left _ hline) h5
    obtain ⟨ci0, h0, e0⟩ := @find_pushAll_named t.name (fun (ci : ConstInfo) => ci = ConstInfo.mk L
        (restore (restorerOf E rs (List.length b.params)) t.type) .none
        (.induct (List.length b.params) (List.length t.indices) (List.map IndType.name ts) (BlockD.ctorNamesOf t)
          (BlockD.isRec b) (BlockD.prop b))) (nestedConsts ts rs E b L) env hmem hent
    rw [e0] at h0
    exact h0
  refine ⟨fun i q I k np nf hq hk => ?_, fun i q np ni all cs r pr j c hq hk hj => ?_⟩
  · obtain ⟨i0, p1, hp1, hl1, e1⟩ := restoreConsts_get _ _ _ i q hq
    subst e1
    have hk1 : p1.2.kind = .ctor I k np nf := restoreKind_ctor hk
    cases blockConsts_exact hp1 with
    | inl h2 => obtain ⟨_, _, _, e⟩ := h2; rw [e] at hk1; cases hk1
    | inr h2 =>
      cases h2 with
      | inr h3 => obtain ⟨_, _, ri, _, _, hr⟩ := h3; rw [hr] at hk1; cases hk1
      | inl h3 =>
        obtain ⟨i1, t, k1, c', k', ht, hc', e⟩ := h3
        subst e
        cases hk1
        have hl : lookupAux c'.name (auxTable E.aux) = .none := hl1
        have hlt := nested_type_not_aux hN ht hc' hl
        have hco := (hN.block.types i1 t ht).ctors k1 c' hc'
        have hx : memNat c'.name (BlockD.allCtorNames b.types) = true := allCtorNames_mem b.types i1 k1 t c' ht hc'
        have hfixC := renameRec_nonrec hN (fun hr => rec_ctor_ne hn hx hr)
        have hfixT := renameRec_nonrec hN (fun hr => name_rec_ne hn (memNat_map_get ht) hr)
        refine ⟨_, List.length t.indices, List.map IndType.name ts, BlockD.ctorNamesOf t, BlockD.isRec b,
          BlockD.prop b, hfindT i1 t ht hlt, rfl, ?_,
          List.map (restore (restorerOf E rs (List.length b.params))) (c'.params ++ BlockD.fieldTypes c'),
          List.map (restore (restorerOf E rs (List.length b.params))) c'.idx, ?_, ?_, ?_⟩
        · show memNat (renameRec c'.name (recTable E.aux rs)) (BlockD.ctorNamesOf t) = true
          rw [hfixC]
          exact memNat_map_get hc'
        · rw [List.length_map]
          show List.length (c'.params ++ List.map FieldD.type c'.fields) = List.length b.params + List.length c'.fields
          rw [List.length_append, List.length_map, TeleDefEq.length hco.paramsOK]
        · rw [List.length_map]
          exact hco.nidx
        · show restore (restorerOf E rs (List.length b.params)) c'.type = _
          rw [hco.shape, restore_ctor_type (restorerOf E rs (List.length b.params)) hlt hfixT, List.map_append,
            List.map_append, map_restore_vars]
  · obtain ⟨i0, p1, hp1, hl1, e1⟩ := restoreConsts_get _ _ _ i q hq
    subst e1
    have hk1' : restoreKind (restorerOf E rs (List.length b.params)) (List.map IndType.name ts) p1.2.kind =
        .induct np ni all cs r pr := hk
    obtain ⟨all0, hk1⟩ := restoreKind_induct hk1'
    cases blockConsts_exact hp1 with
    | inr h2 =>
      cases h2 with
      | inl h3 => obtain ⟨_, _, _, _, _, _, _, e⟩ := h3; rw [e] at hk1; cases hk1
      | inr h3 => obtain ⟨_, _, ri, _, _, hr⟩ := h3; rw [hr] at hk1; cases hk1
    | inl h2 =>
      obtain ⟨i1, t, ht, e⟩ := h2
      subst e
      cases hk1
      have hlt : lookupAux t.name (auxTable E.aux) = .none := hl1
      have hfixT := renameRec_nonrec hN (fun hr => name_rec_ne hn (memNat_map_get ht) hr)
      have hj' : List.get? (List.map CtorD.name t.ctors) j = .some c := hj
      obtain ⟨c', hc', ec⟩ := get?_map_inv hj'
      subst ec
      have hl := nested_ctor_not_aux hN ht hc' hlt
      have hx : memNat c'.name (BlockD.allCtorNames b.types) = true := allCtorNames_mem b.types i1 j t c' ht hc'
      have hline := own_ctor_line hN ht hc' hl
      have hfixC := renameRec_nonrec hN (fun hr => rec_ctor_ne hn hx hr)
      have hmem : memNat c'.name (List.map Prod.fst (nestedConsts ts rs E b L)) = true := by
        have hm : memNat c'.name (List.map Prod.fst (blockConsts b L)) = true := by
          rw [blockConsts_names]
          exact memNat_left _ (memNat_right _ hx)
        obtain ⟨i2, hi2⟩ := memNat_get _ _ hm
        obtain ⟨p2, hp2, e2⟩ := get?_map_inv hi2
        have hk0 := restoreConsts_keep (restorerOf E rs (List.length b.params)) (List.map IndType.name ts)
          (blockConsts b L) i2 p2 hp2 (by rw [← e2]; exact hl)
        have hk2 : memNat (renameRec c'.name (recTable E.aux rs))
            (List.map Prod.fst (nestedConsts ts rs E b L)) = true := by
          rw [e2]; exact hk0
        rw [hfixC] at hk2
        exact hk2
      have hent : ∀ (j' : Nat) (p' : Prod Nat ConstInfo), List.get? (nestedConsts ts rs E b L) j' = .some p' →
          p'.1 = c'.name → ∃ (k nf : Nat), p'.2.kind = .ctor t.name k (List.length b.params) nf := by
        intro j' p' hj' e'
        obtain ⟨i3, p2, hp2, _, e2⟩ := restoreConsts_get _ _ _ j' p' hj'
        subst e2
        cases blockConsts_exact hp2 with
        | inl h3 =>
          obtain ⟨_, t2, ht2, e3⟩ := h3
          subst e3
          exfalso
          have ex : renameRec t2.name (recTable E.aux rs) = c'.name := e'
          cases renameRec_mem t2.name (recTable E.aux rs) with
          | inl h5 =>
            rw [h5] at ex
            rw [← ex] at hx
            exact name_ctor_ne hn (memNat_map_get ht2) hx
          | inr h5 =>
            rw [ex] at h5
            exact nested_new_rec_ne hN (memNat_right _ hline) h5
        | inr h3 =>
          cases h3 with
          | inl h4 =>
            obtain ⟨i4, t4, k4, c4, k', ht4, hc4, e4⟩ := h4
            subst e4
            have ex : renameRec c4.name (recTable E.aux rs) = c'.name := e'
            cases renameRec_mem c4.name (recTable E.aux rs) with
            | inl h5 =>
              rw [h5] at ex
              have hx4 : memNat c'.name (BlockD.ctorNamesOf t4) = true := by
                rw [← ex]
                exact memNat_map_get hc4
              have eidx := ctorNames_unique b.types hnc i1 i4 t t4 ht ht4 (memNat_map_get hc') hx4
              rw [eidx, ht4] at ht
              cases ht
              exact ⟨k', _, rfl⟩
            | inr h5 =>
              exfalso
              rw [ex] at h5
              exact nested_new_rec_ne hN (memNat_right _ hline) h5
          | inr h4 =>
            obtain ⟨dj, t4, _, ht4, e4, _⟩ := h4
            exfalso
            have ex : renameRec p2.1 (recTable E.aux rs) = c'.name := e'
            rw [e4] at ex
            cases renameRec_mem t4.recName (recTable E.aux rs) with
            | inl h5 =>
              rw [h5] at ex
              rw [← ex] at hx
              exact rec_ctor_ne hn hx (memNat_map_get ht4)
            | inr h5 =>
              rw [ex] at h5
              exact nested_new_rec_ne hN (memNat_right _ hline) h5
      obtain ⟨ck, hck, kk, nff, hkk⟩ := @find_pushAll_named c'.name
        (fun (ci : ConstInfo) => ∃ (k nf : Nat), ci.kind = .ctor t.name k (List.length b.params) nf)
        (nestedConsts ts rs E b L) env hmem hent
      refine ⟨ck, kk, nff, hck, ?_⟩
      show ck.kind = .ctor (renameRec t.name (recTable E.aux rs)) kk (List.length b.params) nff
      rw [hfixT]
      exact hkk

/-! ## Replay -/

theorem DeclOK.ctorInv {env env' : Env} {d : Decl} (h : DeclOK env d env') (hI : Env.CtorInv env) :
    Env.CtorInv env' := by
  have hx := DeclOK.extends h
  cases h with
  | ax _ _ =>
    exact Env.CtorInv.pushAll hI hx (single_newCtor (fun _ _ _ _ _ _ e => by cases e) (fun _ _ _ _ e => by cases e))
  | defn _ _ _ =>
    exact Env.CtorInv.pushAll hI hx (single_newCtor (fun _ _ _ _ _ _ e => by cases e) (fun _ _ _ _ e => by cases e))
  | thm _ _ _ =>
    exact Env.CtorInv.pushAll hI hx (single_newCtor (fun _ _ _ _ _ _ e => by cases e) (fun _ _ _ _ e => by cases e))
  | opq _ _ _ =>
    exact Env.CtorInv.pushAll hI hx (single_newCtor (fun _ _ _ _ _ _ e => by cases e) (fun _ _ _ _ e => by cases e))
  | ind hi => exact Env.CtorInv.pushAll hI hx (block_newCtor hi)
  | nindMutual _ _ hi => exact Env.CtorInv.pushAll hI hx (block_newCtor hi)
  | nind hn => exact Env.CtorInv.pushAll hI hx (nested_newCtor hn)
  | quot _ => exact Env.CtorInv.pushAll hI hx (quot_newCtor env)

theorem Replays.ctorInv {env env' : Env} {ds : List Decl} (h : Replays env ds env') (hI : Env.CtorInv env) :
    Env.CtorInv env' := by
  induction h with
  | nil => exact hI
  | cons hd _ ih => exact ih (DeclOK.ctorInv hd hI)

theorem ctorOf_kind {env : Env} {c I np nf : Nat} (h : Env.ctorOf env c = .some (I, (np, nf))) :
    ∃ (ci : ConstInfo) (k : Nat), Env.find env c = .some ci ∧ ci.kind = .ctor I k np nf := by
  unfold Env.ctorOf at h
  cases hf : Env.find env c with
  | none => rw [hf] at h; cases h
  | some ci =>
    rw [hf] at h
    try dsimp only at h
    cases hk : ci.kind with
    | ctor I0 k np0 nf0 =>
      rw [hk] at h
      try dsimp only at h
      cases h
      exact ⟨ci, k, rfl, hk⟩
    | ax => rw [hk] at h; cases h
    | defn => rw [hk] at h; cases h
    | thm => rw [hk] at h; cases h
    | opq => rw [hk] at h; cases h
    | induct _ _ _ _ _ _ => rw [hk] at h; cases h
    | recursor _ => rw [hk] at h; cases h
    | quot _ => rw [hk] at h; cases h

/-- A structure is an inductive type without indices whose only
constructor is `c`. -/
theorem structInfo_find0 {env : Env} {S np c : Nat} {r : Bool} (h : Env.structInfo env S = .some (np, (c, r))) :
    ∃ (ci : ConstInfo) (ni : Nat) (all : List Nat) (pr : Bool), Env.find env S = .some ci ∧
      ci.kind = .induct np ni all (.cons c .nil) r pr ∧ ni = 0 := by
  unfold Env.structInfo at h
  cases hf : Env.find env S with
  | none => rw [hf] at h; cases h
  | some ci =>
    rw [hf] at h
    try dsimp only at h
    cases hk : ci.kind with
    | induct np0 ni all cs r0 pr =>
      rw [hk] at h
      try dsimp only at h
      cases all with
      | nil => cases h
      | cons a as =>
        cases as with
        | cons _ _ => cases cs with
          | nil => cases h
          | cons _ _ => cases h
        | nil =>
          cases cs with
          | nil => cases h
          | cons c0 cs' =>
            cases cs' with
            | cons _ _ => cases h
            | nil =>
              try dsimp only at h
              by_cases hb : (Nat.beq a S && Nat.beq ni 0) = true
              · rw [if_pos hb] at h
                cases h
                exact ⟨ci, ni, .cons a .nil, pr, rfl, hk, Nat.eq_of_beq_eq_true _ _ (band_true' hb).2⟩
              · rw [if_neg hb] at h; cases h
    | ax => rw [hk] at h; cases h
    | defn => rw [hk] at h; cases h
    | thm => rw [hk] at h; cases h
    | opq => rw [hk] at h; cases h
    | ctor _ _ _ _ => rw [hk] at h; cases h
    | recursor _ => rw [hk] at h; cases h
    | quot _ => rw [hk] at h; cases h

/-- In a replayed environment a structure has one constructor, with the
structure's parameters, of type `Π params, Π fields, S.{lv} params`. -/
theorem Replays.structCtor {env : Env} {ds : List Decl} (hr : Replays .nil ds env) : Env.StructCtor env := by
  intro S np c r ci hs hc
  obtain ⟨si, ni, all, pr, hf, hk, hni⟩ := structInfo_find0 hs
  have hI := Replays.ctorInv hr Env.CtorInv.nil
  obtain ⟨ck, k, nf, hck, hkk⟩ := hI.induct S si np ni all (.cons c .nil) r pr 0 c hf hk rfl
  rw [hc] at hck
  have eck : ci = ck := congrArg (fun (o : Option ConstInfo) => Option.getD o ci) hck
  rw [← eck] at hkk
  refine ⟨fun c2 np2 nf2 h2 => ?_, ?_⟩
  · obtain ⟨ci2, k2, hf2, hk2⟩ := ctorOf_kind h2
    obtain ⟨ciI, ni', all', cs', r', p', hfI, hkI, hm, _⟩ := hI.ctor c2 ci2 S k2 np2 nf2 hf2 hk2
    rw [hf] at hfI
    have e := congrArg (fun (o : Option ConstInfo) => Option.getD o si) hfI
    have e' : si = ciI := e
    rw [← e', hk] at hkI
    cases hkI
    refine ⟨?_, rfl⟩
    cases memNat_cons_or hm with
    | inl e2 => exact e2
    | inr h' => cases h'
  · obtain ⟨ciI, ni', all', cs', r', p', hfI, hkI, _, doms, idx, hd, hidx, hty⟩ := hI.ctor c ci S k np nf hc hkk
    rw [hf] at hfI
    have e := congrArg (fun (o : Option ConstInfo) => Option.getD o si) hfI
    have e' : si = ciI := e
    rw [← e', hk] at hkI
    cases hkI
    rw [hni] at hidx
    cases idx with
    | cons _ _ => cases hidx
    | nil =>
      rw [List.append_nil] at hty
      exact ⟨k, nf, doms, hkk, hd, hty⟩

end Selfcheck
