/-!
# Replayed environments are orthogonal

Confluence (`Confluence.lean`) assumes `Env.Ortho`: recursors, the
constructors iota rules fire on and the quotient constants have no value
and are not other redexes' heads. This file proves it for every
environment replay builds (`Replays.ortho`).

`Env.Ortho` itself is not preserved by replay: it says nothing about a
constant an iota rule names but the environment does not contain, and a
later declaration may define that name (`ortho_not_preserved`). Replay
never builds such a rule, so the proof carries a stronger invariant,
`Env.OrthoInv`: only definitions and theorems have values, `QUOT` adds
`Quot.lift` and `Quot.ind` with their kinds, and every iota rule names a
constant of the environment that is an inductive type or a constructor.

The nested case is the one that needs work. The restored auxiliary
recursors `T.rec_k` have rules for the constructors `J.c` of another
block, so their iota redexes fire on constants they did not declare.
They still do not overlap: each `T.rec_k` is its own redex head, and
`J.c` is a constructor of the environment (`AuxOK`, recorded by the
elimination). The rules for the block's own constructors need the
elimination's bookkeeping: the eliminated block's types are the line's
types followed by one type per auxiliary type, with the same recursor
and constructor names (`elimNested_sigs`), so a constructor that is not
auxiliary is one of the line's, and no restored constant renames or
shadows it.
-/

import Selfcheck.Injectivity

namespace Selfcheck

/-! ## The invariant -/

/-- Kinds that never carry a value and are no redex head. -/
def ConstKind.inert : ConstKind → Bool
  | .induct _ _ _ _ _ _ => true
  | .ctor _ _ _ _ => true
  | _ => false

/-- What replay maintains, and what gives `Env.Ortho`. -/
structure Env.OrthoInv (env : Env) : Prop where
  /-- Only definitions and theorems have values. -/
  value : ∀ (c : Nat) (ci : ConstInfo) (v : Expr), Env.find env c = .some ci → ci.value = .some v →
    ci.kind = .defn ∨ ci.kind = .thm
  /-- Once `QUOT` is declared, `Quot.lift` and `Quot.ind` are there with their kinds. -/
  quot : quotOn env = true →
    (∃ (ci : ConstInfo), Env.find env WK.quotLift = .some ci ∧ ci.kind = .quot .lift) ∧
    (∃ (ci : ConstInfo), Env.find env WK.quotInd = .some ci ∧ ci.kind = .quot .ind)
  /-- Every iota rule names an inductive type or constructor of the environment. -/
  rules : ∀ (c : Nat) (ci : ConstInfo) (ri : RecInfo) (j : Nat) (rule : RecRule), Env.find env c = .some ci →
    ci.kind = .recursor ri → List.get? ri.rules j = .some rule →
    ∃ (ck : ConstInfo), Env.find env rule.ctor = .some ck ∧ ConstKind.inert ck.kind = true

theorem Env.OrthoInv.nil : Env.OrthoInv .nil :=
  ⟨fun _ _ _ h => by cases h, fun h => by cases h, fun _ _ _ _ _ h => by cases h⟩

theorem findRule_ctor : (rs : List RecRule) → (k : Nat) → (rule : RecRule) → findRule rs k = .some rule →
    rule.ctor = k ∧ ∃ j, List.get? rs j = .some rule := by
  intro rs
  induction rs with
  | nil => intro k rule h; cases h
  | cons r rs ih =>
    intro k rule h
    unfold findRule at h
    by_cases hb : Nat.beq r.ctor k = true
    · rw [if_pos hb] at h
      cases h
      exact ⟨Nat.eq_of_beq_eq_true _ _ hb, 0, rfl⟩
    · rw [if_neg hb] at h
      obtain ⟨e, j, hj⟩ := ih k rule h
      exact ⟨e, j + 1, hj⟩

theorem quotOn_find {env : Env} (h : quotOn env = true) :
    ∃ (ci : ConstInfo), Env.find env WK.quotMk = .some ci ∧ ci.kind = .quot .mk := by
  unfold quotOn at h
  cases hf : Env.find env WK.quotMk with
  | none => rw [hf] at h; cases h
  | some ci =>
    rw [hf] at h
    try dsimp only at h
    refine ⟨ci, rfl, ?_⟩
    cases hk : ci.kind with
    | quot q => cases q <;> first | rfl | (rw [hk] at h; cases h) | cases h
    | ax => rw [hk] at h; cases h
    | defn => rw [hk] at h; cases h
    | thm => rw [hk] at h; cases h
    | opq => rw [hk] at h; cases h
    | induct _ _ _ _ _ _ => rw [hk] at h; cases h
    | ctor _ _ _ _ => rw [hk] at h; cases h
    | recursor _ => rw [hk] at h; cases h

theorem find_quotOn {env : Env} {ci : ConstInfo} (hf : Env.find env WK.quotMk = .some ci) (hk : ci.kind = .quot .mk) :
    quotOn env = true := by
  unfold quotOn
  rw [hf]
  dsimp only
  rw [hk]

section
variable {env : Env}

theorem Env.OrthoInv.value_none (hI : Env.OrthoInv env) {c : Nat} {ci : ConstInfo} (hc : Env.find env c = .some ci)
    (h1 : ci.kind ≠ .defn) (h2 : ci.kind ≠ .thm) : ci.value = .none := by
  cases hv : ci.value with
  | none => rfl
  | some v =>
    cases hI.value c ci v hc hv with
    | inl e => exact absurd e h1
    | inr e => exact absurd e h2

theorem Env.OrthoInv.inert (hI : Env.OrthoInv env) {c : Nat} {ck : ConstInfo} (hc : Env.find env c = .some ck)
    (hk : ConstKind.inert ck.kind = true) : Inert env c := by
  refine ⟨fun ci h => ?_, fun hq => ?_⟩
  · rw [hc] at h
    cases h
    refine ⟨hI.value_none hc (fun e => ?_) (fun e => ?_), fun ri e => ?_⟩
    · rw [e] at hk; cases hk
    · rw [e] at hk; cases hk
    · rw [e] at hk; cases hk
  · obtain ⟨⟨cl, hl, hlk⟩, ⟨cn, hn, hnk⟩⟩ := hI.quot hq
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [e, hl] at hc
      cases hc
      rw [hlk] at hk
      cases hk
    · rw [e, hn] at hc
      cases hc
      rw [hnk] at hk
      cases hk

theorem ctorOf_find {c : Nat} {x : Prod Nat (Prod Nat Nat)} (h : Env.ctorOf env c = .some x) :
    ∃ (ci : ConstInfo), Env.find env c = .some ci ∧ ConstKind.inert ci.kind = true := by
  unfold Env.ctorOf at h
  cases hf : Env.find env c with
  | none => rw [hf] at h; cases h
  | some ci =>
    rw [hf] at h
    try dsimp only at h
    refine ⟨ci, rfl, ?_⟩
    cases hk : ci.kind with
    | ctor _ _ _ _ => rfl
    | quot _ => rw [hk] at h; cases h
    | ax => rw [hk] at h; cases h
    | defn => rw [hk] at h; cases h
    | thm => rw [hk] at h; cases h
    | opq => rw [hk] at h; cases h
    | induct _ _ _ _ _ _ => rfl
    | recursor _ => rw [hk] at h; cases h

theorem Env.OrthoInv.quotConst (hI : Env.OrthoInv env) {c : Nat} {ci : ConstInfo} {qk : QuotKind}
    (hc : Env.find env c = .some ci) (hk : ci.kind = .quot qk) :
    ci.value = .none ∧ ∀ (ri : RecInfo), ci.kind ≠ .recursor ri :=
  ⟨hI.value_none hc (fun e => by rw [hk] at e; cases e) (fun e => by rw [hk] at e; cases e),
    fun ri e => by rw [hk] at e; cases e⟩

/-- The invariant gives orthogonality. -/
theorem Env.OrthoInv.ortho (hI : Env.OrthoInv env) : Env.Ortho env := by
  refine ⟨fun c ci ri h1 h2 => ?_, fun hq c ci ri h1 h2 => ?_, fun c ci ri k rule h1 h2 h3 => ?_,
    fun c S np nf h => ?_, fun hq => ?_⟩
  · exact hI.value_none h1 (fun e => by rw [h2] at e; cases e) (fun e => by rw [h2] at e; cases e)
  · obtain ⟨⟨cl, hl, hlk⟩, ⟨cn, hn, hnk⟩⟩ := hI.quot hq
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [e, hl] at h1
      cases h1
      rw [hlk] at h2
      cases h2
    · rw [e, hn] at h1
      cases h1
      rw [hnk] at h2
      cases h2
  · obtain ⟨e, j, hj⟩ := findRule_ctor ri.rules k rule h3
    obtain ⟨ck, hck, hk⟩ := hI.rules c ci ri j rule h1 h2 hj
    rw [e] at hck
    exact hI.inert hck hk
  · obtain ⟨ci, hf, hk⟩ := ctorOf_find h
    exact hI.inert hf hk
  · obtain ⟨⟨cl, hl, hlk⟩, ⟨cn, hn, hnk⟩⟩ := hI.quot hq
    obtain ⟨cm, hm, hmk⟩ := quotOn_find hq
    refine ⟨fun ci h => ?_, fun ci h => ?_, ⟨fun ci h => ?_, fun _ => ⟨fun e => by cases e, fun e => by cases e⟩⟩⟩
    · rw [hl] at h; cases h; exact hI.quotConst hl hlk
    · rw [hn] at h; cases h; exact hI.quotConst hn hnk
    · rw [hm] at h; cases h; exact hI.quotConst hm hmk

end

/-! ## Lists of names -/

theorem memNat_of_get : (l : List Nat) → (i x : Nat) → List.get? l i = .some x → memNat x l = true := by
  intro l
  induction l with
  | nil => intro i x h; cases h
  | cons y l ih =>
    intro i x h
    cases i with
    | zero => cases h; exact memNat_eq rfl
    | succ i => exact memNat_cons_right (ih i x h)

theorem memNat_get : (l : List Nat) → (x : Nat) → memNat x l = true → ∃ i, List.get? l i = .some x := by
  intro l
  induction l with
  | nil => intro x h; cases h
  | cons y l ih =>
    intro x h
    cases memNat_cons_or h with
    | inl e => rw [e]; exact ⟨0, rfl⟩
    | inr h' => obtain ⟨i, hi⟩ := ih x h'; exact ⟨i + 1, hi⟩

theorem memNat_left {x : Nat} {xs : List Nat} (ys : List Nat) (h : memNat x xs = true) : memNat x (xs ++ ys) = true := by
  rw [memNat_append, h]
  rfl

theorem memNat_right {x : Nat} (xs : List Nat) {ys : List Nat} (h : memNat x ys = true) : memNat x (xs ++ ys) = true := by
  rw [memNat_append, h]
  cases memNat x xs <;> rfl

theorem nodup_disj {x : Nat} : (xs ys : List Nat) → nodupNat (xs ++ ys) = true → memNat x xs = true →
    memNat x ys = true → False := by
  intro xs
  induction xs with
  | nil => intro ys _ h; cases h
  | cons y xs ih =>
    intro ys hn hx hy
    obtain ⟨h1, h2⟩ := band_true' hn
    cases memNat_cons_or hx with
    | inl e =>
      rw [e] at hy
      have h1' : (!memNat y (xs ++ ys)) = true := h1
      rw [memNat_right xs hy] at h1'
      cases h1'
    | inr h' => exact ih ys h2 h' hy

theorem memNat_map_get {α : Type} {f : α → Nat} {l : List α} {i : Nat} {a : α} (h : List.get? l i = .some a) :
    memNat (f a) (List.map f l) = true := by
  apply memNat_of_get _ i
  rw [List.get?_map, h]
  rfl

/-! ## Pushing constants -/

theorem find_pushAll_inv {c : Nat} {ci : ConstInfo} : (ps : List (Prod Nat ConstInfo)) → (env : Env) →
    Env.find (BlockD.pushAll env ps) c = .some ci →
    (∃ (j : Nat), List.get? ps j = .some (c, ci)) ∨ Env.find env c = .some ci := by
  intro ps
  induction ps with
  | nil => intro env h; exact Or.inr h
  | cons p ps ih =>
    intro env h
    cases ih (.cons p env) h with
    | inl h1 => obtain ⟨j, hj⟩ := h1; exact Or.inl ⟨j + 1, hj⟩
    | inr h2 =>
      have h2' : (if Nat.beq p.1 c then Option.some p.2 else Env.find env c) = .some ci := h2
      by_cases hb : Nat.beq p.1 c = true
      · rw [if_pos hb] at h2'
        cases h2'
        left
        refine ⟨0, ?_⟩
        rw [← Nat.eq_of_beq_eq_true _ _ hb]
        rfl
      · rw [if_neg hb] at h2'
        exact Or.inr h2'

/-- If some constant of `ps` is named `n`, and all of those satisfy `P`,
then `n` is found after pushing `ps`, satisfying `P`. -/
theorem find_pushAll_named {n : Nat} {P : ConstInfo → Prop} : (ps : List (Prod Nat ConstInfo)) → (env : Env) →
    memNat n (List.map Prod.fst ps) = true →
    (∀ (j : Nat) (p : Prod Nat ConstInfo), List.get? ps j = .some p → p.1 = n → P p.2) →
    ∃ (ci : ConstInfo), Env.find (BlockD.pushAll env ps) n = .some ci ∧ P ci := by
  intro ps
  induction ps with
  | nil => intro env h; cases h
  | cons p ps ih =>
    intro env hm hP
    cases hr : memNat n (List.map Prod.fst ps) with
    | true => exact ih (.cons p env) hr (fun j q hq e => hP (j + 1) q hq e)
    | false =>
      have e : n = p.1 := by
        cases memNat_cons_or hm with
        | inl e => exact e
        | inr h' =>
          have h'' : memNat n (List.map Prod.fst ps) = true := h'
          rw [hr] at h''
          cases h''
      refine ⟨p.2, ?_, hP 0 p rfl e.symm⟩
      show Env.find (BlockD.pushAll (.cons p env) ps) n = _
      rw [find_pushAll ps hr]
      show (if Nat.beq p.1 n then Option.some p.2 else Env.find env n) = _
      rw [e, Nat.beq_refl']
      rfl

/-- What the constants a declaration adds must satisfy. -/
structure NewOK (env : Env) (ps : List (Prod Nat ConstInfo)) : Prop where
  value : ∀ (j : Nat) (p : Prod Nat ConstInfo) (v : Expr), List.get? ps j = .some p → p.2.value = .some v →
    p.2.kind = .defn ∨ p.2.kind = .thm
  quot : quotOn (BlockD.pushAll env ps) = true → quotOn env = true ∨
    ((∃ (ci : ConstInfo), Env.find (BlockD.pushAll env ps) WK.quotLift = .some ci ∧ ci.kind = .quot .lift) ∧
     (∃ (ci : ConstInfo), Env.find (BlockD.pushAll env ps) WK.quotInd = .some ci ∧ ci.kind = .quot .ind))
  rules : ∀ (j : Nat) (p : Prod Nat ConstInfo) (ri : RecInfo) (i : Nat) (rule : RecRule), List.get? ps j = .some p →
    p.2.kind = .recursor ri → List.get? ri.rules i = .some rule →
    ∃ (ck : ConstInfo), Env.find (BlockD.pushAll env ps) rule.ctor = .some ck ∧ ConstKind.inert ck.kind = true

theorem Env.OrthoInv.pushAll {env : Env} {ps : List (Prod Nat ConstInfo)} (hI : Env.OrthoInv env)
    (hx : Env.Extends env (BlockD.pushAll env ps)) (hn : NewOK env ps) : Env.OrthoInv (BlockD.pushAll env ps) := by
  refine ⟨fun c ci v h hv => ?_, fun hq => ?_, fun c ci ri j rule h hk hj => ?_⟩
  · cases find_pushAll_inv ps env h with
    | inl h1 => obtain ⟨i, hi⟩ := h1; exact hn.value i _ v hi hv
    | inr h2 => exact hI.value c ci v h2 hv
  · cases hn.quot hq with
    | inl h1 =>
      obtain ⟨⟨cl, hl, hlk⟩, ⟨cn, hn', hnk⟩⟩ := hI.quot h1
      exact ⟨⟨cl, hx _ _ hl, hlk⟩, ⟨cn, hx _ _ hn', hnk⟩⟩
    | inr h2 => exact h2
  · cases find_pushAll_inv ps env h with
    | inl h1 => obtain ⟨i, hi⟩ := h1; exact hn.rules i _ ri j rule hi hk hj
    | inr h2 =>
      obtain ⟨ck, hck, hk'⟩ := hI.rules c ci ri j rule h2 hk hj
      exact ⟨ck, hx _ _ hck, hk'⟩

/-- Constants of other kinds than `quot` leave `quotOn` as it was. -/
theorem NewOK.quot_of {env : Env} {ps : List (Prod Nat ConstInfo)}
    (h : ∀ (j : Nat) (p : Prod Nat ConstInfo) (q : QuotKind), List.get? ps j = .some p → p.2.kind ≠ .quot q)
    (hq : quotOn (BlockD.pushAll env ps) = true) : quotOn env = true := by
  obtain ⟨ci, hf, hk⟩ := quotOn_find hq
  cases find_pushAll_inv ps env hf with
  | inl h1 => obtain ⟨j, hj⟩ := h1; exact absurd hk (h j _ .mk hj)
  | inr h2 => exact find_quotOn h2 hk

/-! ## The constants of an inductive block -/

/-- A constant of a block is an inductive type or a constructor, or the
recursor of one of its types; none has a value. -/
def BlockEntry (b : BlockD) (L : Nat) (p : Prod Nat ConstInfo) : Prop :=
  p.2.value = .none ∧
    (ConstKind.inert p.2.kind = true ∨
      ∃ (dj : Nat) (t : TypeD), List.get? b.types dj = .some t ∧
        p = (t.recName, ConstInfo.mk (BlockD.recL b L) (BlockD.recType b L dj t) .none
          (.recursor (BlockD.recInfoOf b L dj t))))

theorem ctorConstsOf_entry (b : BlockD) (L I : Nat) : (cs : List CtorD) → (k0 j : Nat) → (p : Prod Nat ConstInfo) →
    List.get? (BlockD.ctorConstsOf b L I k0 cs) j = .some p → BlockEntry b L p := by
  intro cs
  induction cs with
  | nil => intro k0 j p h; cases h
  | cons c cs ih =>
    intro k0 j p h
    cases j with
    | zero => cases h; exact ⟨rfl, Or.inl rfl⟩
    | succ j => exact ih (k0 + 1) j p h

theorem ctorConsts_entry (b : BlockD) (L : Nat) : (ts : List TypeD) → (j : Nat) → (p : Prod Nat ConstInfo) →
    List.get? (BlockD.ctorConsts b L ts) j = .some p → BlockEntry b L p := by
  intro ts
  induction ts with
  | nil => intro j p h; cases h
  | cons t ts ih =>
    intro j p h
    cases get?_append_inv _ _ j p h with
    | inl h1 => exact ctorConstsOf_entry b L t.name t.ctors 0 j p h1
    | inr h2 => obtain ⟨i, _, hi⟩ := h2; exact ih i p hi

theorem recConstsFrom_entry (b : BlockD) (L : Nat) : (ts : List TypeD) → (dj0 j : Nat) → (p : Prod Nat ConstInfo) →
    List.get? (BlockD.recConstsFrom b L dj0 ts) j = .some p →
    ∃ (i : Nat) (t : TypeD), List.get? ts i = .some t ∧
      p = (t.recName, ConstInfo.mk (BlockD.recL b L) (BlockD.recType b L (dj0 + i) t) .none
        (.recursor (BlockD.recInfoOf b L (dj0 + i) t))) := by
  intro ts
  induction ts with
  | nil => intro dj0 j p h; cases h
  | cons t ts ih =>
    intro dj0 j p h
    cases j with
    | zero => cases h; exact ⟨0, t, rfl, rfl⟩
    | succ j =>
      obtain ⟨i, t', hi, e⟩ := ih (dj0 + 1) j p h
      refine ⟨i + 1, t', hi, ?_⟩
      rw [e, show dj0 + 1 + i = dj0 + (i + 1) by omega]

theorem blockConsts_entry {b : BlockD} {L j : Nat} {p : Prod Nat ConstInfo}
    (h : List.get? (blockConsts b L) j = .some p) : BlockEntry b L p := by
  cases get?_append_inv _ _ j p h with
  | inl h1 =>
    cases get?_append_inv _ _ j p h1 with
    | inl h2 =>
      obtain ⟨t, _, e⟩ := get?_map_inv h2
      rw [e]
      exact ⟨rfl, Or.inl rfl⟩
    | inr h2 => obtain ⟨i, _, hi⟩ := h2; exact ctorConsts_entry b L b.types i p hi
  | inr h1 =>
    obtain ⟨i, _, hi⟩ := h1
    obtain ⟨dj, t, ht, e⟩ := recConstsFrom_entry b L b.types 0 i p hi
    rw [Nat.zero_add] at e
    rw [e]
    exact ⟨rfl, Or.inr ⟨dj, t, ht, rfl⟩⟩

theorem allCtorNames_mem : (ts : List TypeD) → (i k : Nat) → (t : TypeD) → (c : CtorD) →
    List.get? ts i = .some t → List.get? t.ctors k = .some c → memNat c.name (BlockD.allCtorNames ts) = true := by
  intro ts
  induction ts with
  | nil => intro i k t c h; cases h
  | cons t0 ts ih =>
    intro i k t c ht hc
    cases i with
    | zero => cases ht; exact memNat_left _ (memNat_map_get hc)
    | succ i => exact memNat_right _ (ih i k t c ht hc)

theorem ctors_name_mem {b : BlockD} {q : Nat} {p : Prod Nat CtorD} (h : List.get? (BlockD.ctors b) q = .some p) :
    memNat p.2.name (BlockD.allCtorNames b.types) = true := by
  obtain ⟨i, t, k, _, ht, hk⟩ := BlockD.flatCtors_get b.types 0 q p h
  exact allCtorNames_mem b.types i k t p.2 ht hk

theorem rec_ctor_ne {b : BlockD} {x : Nat} (hn : nodupNat (BlockD.allNames b) = true)
    (hx : memNat x (BlockD.allCtorNames b.types) = true) (hr : memNat x (BlockD.recNames b) = true) : False :=
  nodup_disj _ _ hn (memNat_right _ hx) hr

/-- A constant of a block named after one of its constructors is inert. -/
theorem blockConsts_named {b : BlockD} {L j : Nat} {p : Prod Nat ConstInfo} (hn : nodupNat (BlockD.allNames b) = true)
    (h : List.get? (blockConsts b L) j = .some p) (hx : memNat p.1 (BlockD.allCtorNames b.types) = true) :
    ConstKind.inert p.2.kind = true := by
  obtain ⟨_, hk⟩ := blockConsts_entry h
  cases hk with
  | inl h1 => exact h1
  | inr h2 =>
    obtain ⟨dj, t, ht, e⟩ := h2
    rw [e] at hx
    exact absurd (rec_ctor_ne hn hx (memNat_map_get ht)) (fun f => f)

theorem blockConsts_names (b : BlockD) (L : Nat) : List.map Prod.fst (blockConsts b L) = BlockD.allNames b :=
  BlockD.names_blockConsts b L

/-- In the environment after a block, its constructors are found, inert. -/
theorem block_ctor_found {env : Env} {b : BlockD} {L q : Nat} {p : Prod Nat CtorD}
    (hn : nodupNat (BlockD.allNames b) = true) (h : List.get? (BlockD.ctors b) q = .some p) :
    ∃ (ck : ConstInfo), Env.find (BlockD.blockEnv b L env) p.2.name = .some ck ∧ ConstKind.inert ck.kind = true := by
  have hx := ctors_name_mem h
  apply find_pushAll_named (blockConsts b L) env
  · rw [blockConsts_names]
    exact memNat_left _ (memNat_right _ hx)
  · intro j p' hj e
    rw [← e] at hx
    exact blockConsts_named hn hj hx

theorem ruleOf_ctor (b : BlockD) (L q : Nat) (c : CtorD) : (BlockD.ruleOf b L q c).ctor = c.name := rfl

/-- The rules of a block's recursors name its constructors. -/
theorem recInfoOf_rule {b : BlockD} {L dj i : Nat} {t : TypeD} {rule : RecRule}
    (h : List.get? (BlockD.recInfoOf b L dj t).rules i = .some rule) :
    ∃ (q : Nat) (p : Prod Nat CtorD), List.get? (BlockD.ctors b) q = .some p ∧ rule.ctor = p.2.name := by
  obtain ⟨q, p, hq, _, e⟩ := BlockD.rulesFor_get b L dj (BlockD.ctors b) 0 i rule h
  rw [e]
  exact ⟨q, p, hq, rfl⟩

theorem IndOK.newOK {env : Env} {L np : Nat} {ts : List IndType} {b : BlockD} (h : IndOK env L np ts b) :
    NewOK env (blockConsts b L) := by
  have hn := (band_true' h.fresh).1
  refine ⟨fun j p v hj hv => ?_, fun hq => Or.inl (NewOK.quot_of (fun j p qk hj e => ?_) hq),
    fun j p ri i rule hj hk hi => ?_⟩
  · rw [(blockConsts_entry hj).1] at hv; cases hv
  · cases (blockConsts_entry hj).2 with
    | inl h1 => rw [e] at h1; cases h1
    | inr h2 => obtain ⟨_, _, _, e'⟩ := h2; rw [e'] at e; cases e
  · cases (blockConsts_entry hj).2 with
    | inl h1 => rw [hk] at h1; cases h1
    | inr h2 =>
      obtain ⟨dj, t, _, e'⟩ := h2
      rw [e'] at hk
      cases hk
      obtain ⟨q, p', hq, e''⟩ := recInfoOf_rule hi
      rw [e'']
      exact block_ctor_found hn hq

/-! ## What the elimination records about names -/

/-- A type's recursor name and constructor names. -/
def tySig (t : IndType) : Prod Nat (List Nat) := (t.recName, List.map Prod.fst t.ctors)

/-- An auxiliary type's recursor name and constructor names. -/
def auxSig (a : AuxD) : Prod Nat (List Nat) := (a.recName, List.map Prod.fst a.ctors)

/-- A step of the elimination only appends types to the queue, one per
auxiliary type it appends, with the same names. -/
structure Grows (st st' : ElimSt) : Prop where
  done : st'.done = st.done
  more : ∃ (new : List IndType) (na : List AuxD), st'.todo = st.todo ++ new ∧ st'.aux = st.aux ++ na ∧
    List.map tySig new = List.map auxSig na

theorem Grows.refl (st : ElimSt) : Grows st st :=
  ⟨rfl, .nil, .nil, (List.append_nil _).symm, (List.append_nil _).symm, rfl⟩

theorem Grows.trans {st1 st2 st3 : ElimSt} (h1 : Grows st1 st2) (h2 : Grows st2 st3) : Grows st1 st3 := by
  obtain ⟨d1, n1, a1, t1, x1, s1⟩ := h1
  obtain ⟨d2, n2, a2, t2, x2, s2⟩ := h2
  refine ⟨by rw [d2, d1], n1 ++ n2, a1 ++ a2, ?_, ?_, ?_⟩
  · rw [t2, t1, List.append_assoc]
  · rw [x2, x1, List.append_assoc]
  · rw [List.map_append, List.map_append, s1, s2]

theorem length_copyCtors {env : Env} {ls : List Level} {ds pbs : List Expr} : (jcs : List Nat) → (ctys : List Expr) →
    copyCtors env ls ds pbs jcs = .some ctys → List.length ctys = List.length jcs := by
  intro jcs
  induction jcs with
  | nil => intro ctys h; cases h; rfl
  | cons c cs ih =>
    intro ctys h
    unfold copyCtors at h
    cases hf : Env.find env c with
    | none => rw [hf] at h; cases h
    | some cc =>
      rw [hf] at h
      try dsimp only at h
      cases hk : cc.kind with
      | ctor I idx cnp nf =>
        rw [hk] at h
        try dsimp only at h
        by_cases hb : Nat.beq (List.length ls) cc.lparams = true
        · rw [if_pos hb] at h
          cases hi : instParams (Expr.instL ls cc.type) ds with
          | none => rw [hi] at h; cases h
          | some t =>
            cases hr : copyCtors env ls ds pbs cs with
            | none => rw [hi, hr] at h; cases h
            | some r =>
              rw [hi, hr] at h
              cases h
              show List.length r + 1 = List.length cs + 1
              rw [ih r hr]
        · rw [if_neg hb] at h; cases h
      | ax => rw [hk] at h; cases h
      | defn => rw [hk] at h; cases h
      | thm => rw [hk] at h; cases h
      | opq => rw [hk] at h; cases h
      | induct _ _ _ _ _ _ => rw [hk] at h; cases h
      | recursor _ => rw [hk] at h; cases h
      | quot _ => rw [hk] at h; cases h

theorem length_numberFrom : (cs : List Nat) → (base : Nat) → List.length (numberFrom base cs) = List.length cs := by
  intro cs
  induction cs with
  | nil => intro _; rfl
  | cons c cs ih => intro base; show List.length (numberFrom (base + 1) cs) + 1 = List.length cs + 1; rw [ih]

theorem map_fst_zipWith' {β : Type} : (xs : List Nat) → (ys : List β) → List.length xs ≤ List.length ys →
    List.map Prod.fst (zipWith' xs ys) = xs := by
  intro xs
  induction xs with
  | nil => intro ys _; cases ys <;> rfl
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => exact absurd h (by show ¬(List.length xs + 1 ≤ 0); omega)
    | cons y ys =>
      show List.cons x (List.map Prod.fst (zipWith' xs ys)) = List.cons x xs
      rw [ih ys (by have : List.length xs + 1 ≤ List.length ys + 1 := h; omega)]

theorem addAux_grows {env : Env} {ls : List Level} {jnp nlp : Nat} {ds pbs : List Expr} {st st' : ElimSt}
    {j : Nat} (h : addAux env ls jnp nlp ds pbs st j = .some st') : Grows st st' := by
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
              refine ⟨rfl, _, _, rfl, rfl, ?_⟩
              show List.cons (tySig _) List.nil = List.cons (auxSig _) List.nil
              unfold tySig auxSig
              rw [map_fst_zipWith' _ _ (by rw [List.length_map, length_numberFrom, length_copyCtors jcs ctys hc])]
        · rw [if_neg hb] at h; cases h
      | ax => rw [hk] at h; cases h
      | defn => rw [hk] at h; cases h
      | thm => rw [hk] at h; cases h
      | opq => rw [hk] at h; cases h
      | ctor _ _ _ _ => rw [hk] at h; cases h
      | recursor _ => rw [hk] at h; cases h
      | quot _ => rw [hk] at h; cases h

theorem addAuxs_grows {env : Env} {ls : List Level} {jnp nlp : Nat} {ds pbs : List Expr} :
    (js : List Nat) → (st st' : ElimSt) → addAuxs env ls jnp nlp ds pbs js st = .some st' → Grows st st' := by
  intro js
  induction js with
  | nil => intro st st' h; cases h; exact Grows.refl _
  | cons j js ih =>
    intro st st' h
    unfold addAuxs at h
    cases ha : addAux env ls jnp nlp ds pbs st j with
    | none => rw [ha] at h; cases h
    | some st1 =>
      rw [ha] at h
      exact Grows.trans (addAux_grows ha) (ih st1 st' h)

theorem occAt_grows {env : Env} {ns : List Nat} {np : Nat} {lv : List Level} {pbs : List Expr} {d : Nat} {e : Expr}
    {st : ElimSt} {p : Prod Expr ElimSt}
    (h : occAt env ns np lv pbs d e st = .some (.some p)) : Grows st p.2 := by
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
  case some => intro h; cases h; exact Grows.refl _
  split
  all_goals (try (intro h; cases h; done))
  split
  all_goals (try (intro h; cases h; done))
  intro h
  cases h
  rename_i hadd _ _
  exact addAuxs_grows _ _ _ hadd

theorem repl_grows {env : Env} {ns : List Nat} {np : Nat} {lv : List Level} {pbs : List Expr} :
    (e : Expr) → (d : Nat) → (st : ElimSt) → (p : Prod Expr ElimSt) →
    repl env ns np lv pbs d e st = .some p → Grows st p.2 := by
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
          exact Grows.trans (ihf _ _ _ hf) (iha _ _ _ ha)
    · rename_i q ho
      intro h; cases h
      exact occAt_grows ho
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
        exact Grows.trans (ihA _ _ _ hA) (ihb _ _ _ hb)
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
        exact Grows.trans (ihA _ _ _ hA) (ihb _ _ _ hb)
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
          exact Grows.trans (ihT _ _ _ hT) (Grows.trans (ihv _ _ _ hv) (ihb _ _ _ hb))
  | proj s i e ih =>
    intro d st p h
    unfold repl at h
    revert h
    split
    · intro h; cases h
    · rename_i q he
      intro h; cases h
      exact ih _ _ _ he
  | bvar _ => intro d st p h; cases h; exact Grows.refl _
  | sort _ => intro d st p h; cases h; exact Grows.refl _
  | const _ _ => intro d st p h; cases h; exact Grows.refl _
  | lit _ => intro d st p h; cases h; exact Grows.refl _
  | str _ => intro d st p h; cases h; exact Grows.refl _

theorem elimCtors_grows {env : Env} {ns : List Nat} {np : Nat} {lv : List Level} :
    (cs : List (Prod Nat Expr)) → (st : ElimSt) → (r : Prod (List (Prod Nat Expr)) ElimSt) →
    elimCtors env ns np lv cs st = .some r → Grows st r.2 ∧ List.map Prod.fst r.1 = List.map Prod.fst cs := by
  intro cs
  induction cs with
  | nil => intro st r h; cases h; exact ⟨Grows.refl _, rfl⟩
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
          refine ⟨Grows.trans (repl_grows _ _ _ _ hq) g, ?_⟩
          show List.cons c.1 (List.map Prod.fst w.1) = List.cons c.1 (List.map Prod.fst cs)
          rw [e]

theorem elimLoop_sigs {env : Env} {ns : List Nat} {np : Nat} {lv : List Level} (X : List (Prod Nat (List Nat))) :
    (fuel : Nat) → (st st' : ElimSt) → elimLoop env ns np lv fuel st = .some st' →
    List.map tySig (st.done ++ st.todo) = X ++ List.map auxSig st.aux →
    List.map tySig st'.done = X ++ List.map auxSig st'.aux := by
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
        obtain ⟨⟨_, new, na, et, ea, es⟩, en⟩ := elimCtors_grows _ _ _ hp
        show List.map tySig ((st.done ++ List.cons (IndType.mk t.name t.type p.1 t.recName) List.nil) ++ p.2.todo) =
          X ++ List.map auxSig p.2.aux
        have e1 : tySig (IndType.mk t.name t.type p.1 t.recName) = tySig t := by
          unfold tySig
          show (t.recName, List.map Prod.fst p.1) = (t.recName, List.map Prod.fst t.ctors)
          rw [en]
        rw [ht] at hs
        rw [et, ea]
        show List.map tySig ((st.done ++ List.cons (IndType.mk t.name t.type p.1 t.recName) List.nil) ++ (rest ++ new)) =
          X ++ List.map auxSig (st.aux ++ na)
        rw [List.append_assoc, List.map_append, List.map_append, List.map_append, List.map_append, es,
          ← List.append_assoc X, ← hs, List.map_append]
        show List.map tySig st.done ++ (List.cons (tySig (IndType.mk t.name t.type p.1 t.recName)) List.nil ++
            (List.map tySig rest ++ List.map auxSig na)) =
          List.map tySig st.done ++ List.cons (tySig t) (List.map tySig rest) ++ List.map auxSig na
        rw [e1, List.append_assoc]
        rfl

/-- The eliminated block is the line's types followed by one type per
auxiliary type, with the same recursor and constructor names. -/
theorem elimNested_sigs {env : Env} {L np : Nat} {ts : List IndType} {E : Elim}
    (h : elimNested env L np ts = .some E) :
    List.map tySig E.types = List.map tySig ts ++ List.map auxSig E.aux := by
  unfold elimNested at h
  revert h
  split
  · intro h; cases h
  · rename_i st hst
    intro h; cases h
    exact elimLoop_sigs (List.map tySig ts) _ _ _ hst (by show List.map tySig ts = List.map tySig ts ++ List.nil; rw [List.append_nil])

/-! ## The constants of a nested block -/

theorem lineCtorNames_mem {x : Nat} : (ts : List IndType) → (i : Nat) → (t : IndType) → List.get? ts i = .some t →
    memNat x (List.map Prod.fst t.ctors) = true → memNat x (lineCtorNames ts) = true := by
  intro ts
  induction ts with
  | nil => intro i t h; cases h
  | cons t0 ts ih =>
    intro i t ht hx
    cases i with
    | zero => cases ht; exact memNat_left _ hx
    | succ i => exact memNat_right _ (ih i t ht hx)

theorem lookupAux_none_ne {x : Nat} : (tbl : List AuxName) → lookupAux x tbl = .none → (i : Nat) → (e : AuxName) →
    List.get? tbl i = .some e → e.name ≠ x := by
  intro tbl
  induction tbl with
  | nil => intro _ i e h; cases h
  | cons a tbl ih =>
    intro hl i e he
    unfold lookupAux at hl
    by_cases hb : Nat.beq a.name x = true
    · rw [if_pos hb] at hl; cases hl
    · rw [if_neg hb] at hl
      cases i with
      | zero => cases he; exact fun e' => hb (by rw [e']; exact Nat.beq_refl' _)
      | succ i => exact ih hl i e he

theorem auxTable_ctor_entry : (as : List AuxD) → (j : Nat) → (a : AuxD) → List.get? as j = .some a →
    (m : Nat) → (q : Prod Nat Nat) → List.get? a.ctors m = .some q →
    ∃ (i : Nat) (e : AuxName), List.get? (auxTable as) i = .some e ∧ e.name = q.1 := by
  intro as
  induction as with
  | nil => intro j a h; cases h
  | cons a0 as ih =>
    intro j a ha m q hq
    cases j with
    | zero =>
      cases ha
      refine ⟨m + 1, AuxName.mk q.1 (Expr.apps (.const q.2 a0.lvls) a0.ds) q.2 (List.length a0.ds) a0.prop,
        get?_append_left _ _ m _ (by rw [List.get?_map, hq]; rfl), rfl⟩
    | succ j =>
      obtain ⟨i, e, hi, he⟩ := ih j a ha m q hq
      have h' := get?_append_length (List.map (fun (p : Prod Nat Nat) =>
          AuxName.mk p.1 (Expr.apps (.const p.2 a0.lvls) a0.ds) p.2 (List.length a0.ds) a0.prop) a0.ctors) (auxTable as) i
      rw [hi] at h'
      exact ⟨i + List.length (List.map (fun (p : Prod Nat Nat) =>
          AuxName.mk p.1 (Expr.apps (.const p.2 a0.lvls) a0.ds) p.2 (List.length a0.ds) a0.prop) a0.ctors) + 1, e, h', he⟩

theorem map_fst_ctorInput : (cs : List CtorD) →
    List.map Prod.fst (List.map BlockD.ctorInput cs) = List.map CtorD.name cs := by
  intro cs
  induction cs with
  | nil => rfl
  | cons c cs ih => exact congrArg (List.cons c.name) ih

theorem nested_sig_at {env : Env} {L np : Nat} {ts : List IndType} {rs : List Nat} {E : Elim} {b : BlockD}
    (hN : NestedOK env L np ts rs E b) {i : Nat} {t : TypeD} (ht : List.get? b.types i = .some t) :
    List.get? (List.map tySig ts ++ List.map auxSig E.aux) i = .some (t.recName, BlockD.ctorNamesOf t) := by
  rw [← elimNested_sigs hN.elim, ← hN.block.input]
  show List.get? (List.map tySig (List.map BlockD.typeInput b.types)) i = _
  rw [List.get?_map, List.get?_map, ht]
  show Option.some (t.recName, List.map Prod.fst (List.map BlockD.ctorInput t.ctors)) = _
  rw [map_fst_ctorInput]
  rfl

/-- A constructor of the eliminated block that is not auxiliary is one of the line's. -/
theorem own_ctor_line {env : Env} {L np : Nat} {ts : List IndType} {rs : List Nat} {E : Elim} {b : BlockD}
    (hN : NestedOK env L np ts rs E b) {i k : Nat} {t : TypeD} {c : CtorD} (ht : List.get? b.types i = .some t)
    (hc : List.get? t.ctors k = .some c) (hl : lookupAux c.name (auxTable E.aux) = .none) :
    memNat c.name (lineCtorNames ts) = true := by
  have hx : memNat c.name (BlockD.ctorNamesOf t) = true := memNat_map_get hc
  cases get?_append_inv _ _ i _ (nested_sig_at hN ht) with
  | inl h1 =>
    obtain ⟨t0, h0, e⟩ := get?_map_inv h1
    have e' := congrArg Prod.snd e
    have hx' : memNat c.name (List.map Prod.fst t0.ctors) = true := by
      have e'' : BlockD.ctorNamesOf t = List.map Prod.fst t0.ctors := e'
      rw [← e'']
      exact hx
    exact lineCtorNames_mem ts i t0 h0 hx'
  | inr h2 =>
    obtain ⟨j, _, hj⟩ := h2
    obtain ⟨a, ha, e⟩ := get?_map_inv hj
    have e' : BlockD.ctorNamesOf t = List.map Prod.fst a.ctors := congrArg Prod.snd e
    rw [e'] at hx
    obtain ⟨m, hm⟩ := memNat_get _ _ hx
    obtain ⟨q, hq, eq⟩ := get?_map_inv hm
    obtain ⟨i', en, hen, hname⟩ := auxTable_ctor_entry E.aux j a ha m q hq
    exact absurd (by rw [hname, ← eq]) (lookupAux_none_ne _ hl i' en hen)

/-- The recursors of the auxiliary types are recursors of the eliminated block. -/
theorem aux_rec_mem {env : Env} {L np : Nat} {ts : List IndType} {rs : List Nat} {E : Elim} {b : BlockD}
    (hN : NestedOK env L np ts rs E b) {j : Nat} {a : AuxD} (ha : List.get? E.aux j = .some a) :
    memNat a.recName (BlockD.recNames b) = true := by
  have hs := elimNested_sigs hN.elim
  rw [← hN.block.input] at hs
  have h1 : List.get? (List.map tySig ts ++ List.map auxSig E.aux) (j + List.length (List.map tySig ts)) =
      .some (auxSig a) := by
    rw [get?_append_length, List.get?_map, ha]
    rfl
  rw [← hs] at h1
  obtain ⟨it, h2, e⟩ := get?_map_inv h1
  obtain ⟨t, ht, e2⟩ := get?_map_inv h2
  have e3 : a.recName = t.recName := by
    have := congrArg Prod.fst e
    rw [e2] at this
    exact this
  rw [e3]
  exact memNat_map_get ht

theorem recTable_get : (as : List AuxD) → (rs : List Nat) → (i : Nat) → (pr : Prod Nat Nat) →
    List.get? (recTable as rs) i = .some pr → ∃ (a : AuxD), List.get? as i = .some a ∧ pr.1 = a.recName := by
  intro as
  induction as with
  | nil => intro rs i pr h; cases rs <;> cases h
  | cons a as ih =>
    intro rs i pr h
    cases rs with
    | nil => cases h
    | cons r rs =>
      cases i with
      | zero => cases h; exact ⟨a, rfl, rfl⟩
      | succ i => exact ih rs i pr h

theorem renameRec_fix {x : Nat} : (recs : List (Prod Nat Nat)) →
    (∀ (i : Nat) (pr : Prod Nat Nat), List.get? recs i = .some pr → pr.1 ≠ x) → renameRec x recs = x := by
  intro recs
  induction recs with
  | nil => intro _; rfl
  | cons pr recs ih =>
    intro h
    show (if Nat.beq pr.1 x then pr.2 else renameRec x recs) = x
    rw [Nat.beq_eq_false_of_ne' _ _ (h 0 pr rfl)]
    exact ih (fun i q hq => h (i + 1) q hq)

theorem restoreConsts_get (R : Restorer) (orig : List Nat) : (ps : List (Prod Nat ConstInfo)) → (j : Nat) →
    (p' : Prod Nat ConstInfo) → List.get? (restoreConsts R orig ps) j = .some p' →
    ∃ (i : Nat) (p : Prod Nat ConstInfo), List.get? ps i = .some p ∧ lookupAux p.1 R.table = .none ∧
      p' = (renameRec p.1 R.recs,
        ConstInfo.mk p.2.lparams (restore R p.2.type) p.2.value (restoreKind R orig p.2.kind)) := by
  intro ps
  induction ps with
  | nil => intro j p' h; cases h
  | cons p ps ih =>
    intro j p' h
    unfold restoreConsts at h
    cases hl : lookupAux p.1 R.table with
    | some a =>
      rw [hl] at h
      obtain ⟨i, q, hq, hq', e⟩ := ih j p' h
      exact ⟨i + 1, q, hq, hq', e⟩
    | none =>
      rw [hl] at h
      cases j with
      | zero => cases h; exact ⟨0, p, rfl, hl, rfl⟩
      | succ j =>
        obtain ⟨i, q, hq, hq', e⟩ := ih j p' h
        exact ⟨i + 1, q, hq, hq', e⟩

theorem restoreConsts_keep (R : Restorer) (orig : List Nat) : (ps : List (Prod Nat ConstInfo)) → (i : Nat) →
    (p : Prod Nat ConstInfo) → List.get? ps i = .some p → lookupAux p.1 R.table = .none →
    memNat (renameRec p.1 R.recs) (List.map Prod.fst (restoreConsts R orig ps)) = true := by
  intro ps
  induction ps with
  | nil => intro i p h; cases h
  | cons p0 ps ih =>
    intro i p hp hl
    unfold restoreConsts
    cases hl0 : lookupAux p0.1 R.table with
    | some a =>
      cases i with
      | zero => cases hp; rw [hl] at hl0; cases hl0
      | succ i => exact ih i p hp hl
    | none =>
      cases i with
      | zero => cases hp; exact memNat_eq rfl
      | succ i => exact memNat_cons_right (ih i p hp hl)

theorem restoreKind_inert (R : Restorer) (orig : List Nat) {k : ConstKind} (h : ConstKind.inert k = true) :
    ConstKind.inert (restoreKind R orig k) = true := by
  cases k <;> first | rfl | cases h

theorem restoreKind_rec {R : Restorer} {orig : List Nat} {k : ConstKind} {ri : RecInfo}
    (h : restoreKind R orig k = .recursor ri) :
    ∃ (ri0 : RecInfo), k = .recursor ri0 ∧ ri.rules = List.map (restoreRule R) ri0.rules := by
  cases k with
  | recursor ri0 => cases h; exact ⟨ri0, rfl, rfl⟩
  | induct _ _ _ _ _ _ => cases h
  | ax => cases h
  | defn => cases h
  | thm => cases h
  | opq => cases h
  | ctor _ _ _ _ => cases h
  | quot _ => cases h

/-- After a nested block, its own (not auxiliary) constructors are found, inert. -/
theorem nested_own_found {env : Env} {L np : Nat} {ts : List IndType} {rs : List Nat} {E : Elim} {b : BlockD}
    (hN : NestedOK env L np ts rs E b) {q : Nat} {p : Prod Nat CtorD} (hq : List.get? (BlockD.ctors b) q = .some p)
    (hl : lookupAux p.2.name (auxTable E.aux) = .none) :
    ∃ (ck : ConstInfo), Env.find (nestedEnv ts rs E b L env) p.2.name = .some ck ∧ ConstKind.inert ck.kind = true := by
  have hn := (band_true' hN.block.fresh).1
  have hx := ctors_name_mem hq
  obtain ⟨i, t, k, _, ht, hk⟩ := BlockD.flatCtors_get b.types 0 q p hq
  have hline := own_ctor_line hN ht hk hl
  have hfix : renameRec p.2.name (recTable E.aux rs) = p.2.name := by
    apply renameRec_fix
    intro i' pr hpr e
    obtain ⟨a, ha, e'⟩ := recTable_get E.aux rs i' pr hpr
    have hr := aux_rec_mem hN ha
    rw [← e', e] at hr
    exact rec_ctor_ne hn hx hr
  apply find_pushAll_named
  · have hm : memNat p.2.name (List.map Prod.fst (blockConsts b L)) = true := by
      rw [blockConsts_names]
      exact memNat_left _ (memNat_right _ hx)
    obtain ⟨i0, hi0⟩ := memNat_get _ _ hm
    obtain ⟨p0, hp0, e0⟩ := get?_map_inv hi0
    have hk0 := restoreConsts_keep (restorerOf E rs (List.length b.params)) (List.map IndType.name ts)
      (blockConsts b L) i0 p0 hp0 (by rw [← e0]; exact hl)
    have hk1 : memNat (renameRec p.2.name (recTable E.aux rs))
        (List.map Prod.fst (nestedConsts ts rs E b L)) = true := by
      rw [e0]
      exact hk0
    rw [hfix] at hk1
    exact hk1
  · intro j p' hj e
    obtain ⟨i0, p0, hp0, _, e0⟩ := restoreConsts_get _ _ _ j p' hj
    rw [e0]
    obtain ⟨_, hk0⟩ := blockConsts_entry hp0
    cases hk0 with
    | inl h1 => exact restoreKind_inert _ _ h1
    | inr h2 =>
      obtain ⟨dj, t', ht', e'⟩ := h2
      have e2 : renameRec t'.recName (recTable E.aux rs) = p.2.name := by
        rw [e0, e'] at e
        exact e
      exfalso
      cases renameRec_mem t'.recName (recTable E.aux rs) with
      | inl h3 =>
        rw [h3] at e2
        rw [← e2] at hx
        exact rec_ctor_ne hn hx (memNat_map_get ht')
      | inr h3 =>
        rw [e2] at h3
        have h4 := names_recTable _ E.aux rs h3
        exact nodup_disj _ _ (band_true' hN.fresh).1 (memNat_left _ (memNat_right _ hline)) h4

theorem NestedOK.newOK {env : Env} {L np : Nat} {ts : List IndType} {rs : List Nat} {E : Elim} {b : BlockD}
    (hN : NestedOK env L np ts rs E b) : NewOK env (nestedConsts ts rs E b L) := by
  refine ⟨fun j p v hj hv => ?_, fun hq => Or.inl (NewOK.quot_of (fun j p qk hj e => ?_) hq),
    fun j p ri i rule hj hk hi => ?_⟩
  · obtain ⟨i0, p0, hp0, _, e0⟩ := restoreConsts_get _ _ _ j p hj
    have hv' : p0.2.value = .some v := by rw [e0] at hv; exact hv
    rw [(blockConsts_entry hp0).1] at hv'
    cases hv'
  · obtain ⟨i0, p0, hp0, _, e0⟩ := restoreConsts_get _ _ _ j p hj
    have e' : restoreKind (restorerOf E rs (List.length b.params)) (List.map IndType.name ts) p0.2.kind = .quot qk := by
      rw [e0] at e; exact e
    cases (blockConsts_entry hp0).2 with
    | inl h1 =>
      have h2 := restoreKind_inert (restorerOf E rs (List.length b.params)) (List.map IndType.name ts) h1
      rw [e'] at h2
      cases h2
    | inr h2 =>
      obtain ⟨_, _, _, e''⟩ := h2
      rw [e''] at e'
      cases e'
  · obtain ⟨i0, p0, hp0, _, e0⟩ := restoreConsts_get _ _ _ j p hj
    have hk' : restoreKind (restorerOf E rs (List.length b.params)) (List.map IndType.name ts) p0.2.kind = .recursor ri := by
      rw [e0] at hk; exact hk
    obtain ⟨ri0, hri0, erules⟩ := restoreKind_rec hk'
    rw [erules] at hi
    obtain ⟨r0, hr0, erule⟩ := get?_map_inv hi
    cases (blockConsts_entry hp0).2 with
    | inl h1 => rw [hri0] at h1; cases h1
    | inr h2 =>
      obtain ⟨dj, t, _, e''⟩ := h2
      rw [e''] at hri0
      cases hri0
      obtain ⟨q, pc, hq, ector⟩ := recInfoOf_rule hr0
      rw [erule]
      unfold restoreRule
      cases hl : lookupAux r0.ctor (restorerOf E rs (List.length b.params)).table with
      | some a =>
        obtain ⟨m, hm⟩ := lookupAux_get _ hl
        obtain ⟨k, a0, hk0, hxa⟩ := auxTable_get E.aux m a hm
        obtain ⟨_, ⟨cj, hf, jnp, ni, all, cs, r, pr, hkind⟩, hctors⟩ := elimNested_auxOK hN.elim k a0 hk0
        have hx := extends_nestedEnv hN
        cases hxa with
        | inl h3 =>
          refine ⟨cj, ?_, by rw [hkind]; rfl⟩
          show Env.find _ a.target = _
          rw [h3.2]
          exact hx _ _ hf
        | inr h3 =>
          obtain ⟨q', i', hq', _, et⟩ := h3
          obtain ⟨cc, hcf, I, idx, cnp, nf, hck⟩ := hctors i' q' hq'
          refine ⟨cc, ?_, by rw [hck]; rfl⟩
          show Env.find _ a.target = _
          rw [et]
          exact hx _ _ hcf
      | none =>
        show ∃ (ck : ConstInfo), Env.find _ r0.ctor = _ ∧ _
        rw [ector]
        rw [ector] at hl
        exact nested_own_found hN hq hl

/-! ## Replay -/

theorem single_newOK {env : Env} {c : Nat} {ci : ConstInfo}
    (hv : ∀ (v : Expr), ci.value = .some v → ci.kind = .defn ∨ ci.kind = .thm)
    (hq : ∀ (qk : QuotKind), ci.kind ≠ .quot qk) (hr : ∀ (ri : RecInfo), ci.kind ≠ .recursor ri) :
    NewOK env (.cons (c, ci) .nil) := by
  refine ⟨fun j p v hj hv' => ?_, fun h => Or.inl (NewOK.quot_of (fun j p qk hj => ?_) h),
    fun j p ri i rule hj hk _ => ?_⟩
  · cases j with
    | zero => cases hj; exact hv v hv'
    | succ j => cases hj
  · cases j with
    | zero => cases hj; exact hq qk
    | succ j => cases hj
  · cases j with
    | zero => cases hj; exact absurd hk (hr ri)
    | succ j => cases hj

theorem quotConsts_entry : (j : Nat) → (p : Prod Nat ConstInfo) → List.get? quotConsts j = .some p →
    p.2.value = .none ∧ ∀ (ri : RecInfo), p.2.kind ≠ .recursor ri := by
  intro j p h
  cases j with
  | zero => cases h; exact ⟨rfl, fun _ e => by cases e⟩
  | succ j =>
    cases j with
    | zero => cases h; exact ⟨rfl, fun _ e => by cases e⟩
    | succ j =>
      cases j with
      | zero => cases h; exact ⟨rfl, fun _ e => by cases e⟩
      | succ j =>
        cases j with
        | zero => cases h; exact ⟨rfl, fun _ e => by cases e⟩
        | succ j => cases h

theorem quot_newOK (env : Env) : NewOK env quotConsts := by
  refine ⟨fun j p v hj hv => ?_, fun _ => Or.inr ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩, fun j p ri i rule hj hk _ => ?_⟩
  · rw [(quotConsts_entry j p hj).1] at hv; cases hv
  · exact absurd hk ((quotConsts_entry j p hj).2 ri)

/-- Each declaration replay accepts keeps the invariant. -/
theorem DeclOK.orthoInv {env env' : Env} {d : Decl} (h : DeclOK env d env') (hI : Env.OrthoInv env) :
    Env.OrthoInv env' := by
  have hx := DeclOK.extends h
  cases h with
  | ax _ _ =>
    exact Env.OrthoInv.pushAll hI hx (single_newOK (fun _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e))
  | defn _ _ _ =>
    exact Env.OrthoInv.pushAll hI hx (single_newOK (fun _ _ => Or.inl rfl) (fun _ e => by cases e) (fun _ e => by cases e))
  | thm _ _ _ =>
    exact Env.OrthoInv.pushAll hI hx (single_newOK (fun _ _ => Or.inr rfl) (fun _ e => by cases e) (fun _ e => by cases e))
  | opq _ _ _ =>
    exact Env.OrthoInv.pushAll hI hx (single_newOK (fun _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e))
  | ind hi => exact Env.OrthoInv.pushAll hI hx hi.newOK
  | nindMutual _ _ hi => exact Env.OrthoInv.pushAll hI hx hi.newOK
  | nind hn => exact Env.OrthoInv.pushAll hI hx hn.newOK
  | quot _ => exact Env.OrthoInv.pushAll hI hx (quot_newOK env)

/-- Replay keeps the invariant. -/
theorem Replays.orthoInv {env env' : Env} {ds : List Decl} (h : Replays env ds env') (hI : Env.OrthoInv env) :
    Env.OrthoInv env' := by
  induction h with
  | nil => exact hI
  | cons hd _ ih => exact ih (DeclOK.orthoInv hd hI)

/-- Every environment replayed from one satisfying the invariant is orthogonal. -/
theorem Replays.ortho {env env' : Env} {ds : List Decl} (h : Replays env ds env') (hI : Env.OrthoInv env) :
    Env.Ortho env' :=
  (Replays.orthoInv h hI).ortho

/-- Every environment replayed from the empty one is orthogonal, so
parallel reduction is confluent in it unconditionally. -/
theorem Replays.ortho_nil {env' : Env} {ds : List Decl} (h : Replays .nil ds env') : Env.Ortho env' :=
  Replays.ortho h Env.OrthoInv.nil

theorem Env.Ortho.nil : Env.Ortho .nil := Env.OrthoInv.nil.ortho

/-! ## `Env.Ortho` alone is not preserved -/

/-- A recursor (number 40) whose only rule names a constant (41) the
environment does not contain. -/
def orthoCex : Env :=
  .cons (40, ConstInfo.mk 0 (.sort .zero) .none
    (.recursor (RecInfo.mk 0 0 0 0 0 false false (.cons (RecRule.mk 41 0 0 (.sort .zero)) .nil)))) .nil

theorem orthoCex_find {c : Nat} {ci : ConstInfo} (h : Env.find orthoCex c = .some ci) :
    c = 40 ∧ ci = ConstInfo.mk 0 (.sort .zero) .none
      (.recursor (RecInfo.mk 0 0 0 0 0 false false (.cons (RecRule.mk 41 0 0 (.sort .zero)) .nil))) := by
  have h' : (if Nat.beq 40 c then Option.some _ else Env.find .nil c) = .some ci := h
  by_cases hb : Nat.beq 40 c = true
  · rw [if_pos hb] at h'
    cases h'
    exact ⟨(Nat.eq_of_beq_eq_true _ _ hb).symm, rfl⟩
  · rw [if_neg hb] at h'
    cases h'

/-- `Env.Ortho env` does not survive a declaration: in `orthoCex`, the
rule of recursor 40 for the absent constant 41 is vacuously inert, and
`DEF 41` then gives it a value. Replay never builds such a rule
(`Env.OrthoInv.rules`). -/
theorem ortho_not_preserved : ∃ (env : Env) (d : Decl) (env' : Env),
    DeclOK env d env' ∧ Env.Ortho env ∧ ¬ Env.Ortho env' := by
  refine ⟨orthoCex, .defn 41 0 (.sort (.succ .zero)) (.sort .zero), _,
    DeclOK.defn rfl (HasType.sort rfl) (HasType.sort rfl), ?_, fun ho => ?_⟩
  · refine ⟨fun c ci ri h1 _ => ?_, fun hq => by cases hq, fun c ci ri k rule h1 h2 h3 => ?_,
      fun c S np nf h => ?_, fun hq => by cases hq⟩
    · rw [(orthoCex_find h1).2]
    · refine ⟨fun ci' h => ?_, fun hq => by cases hq⟩
      obtain ⟨e, j, hj⟩ := findRule_ctor _ k rule h3
      rw [(orthoCex_find h1).2] at h2
      cases h2
      cases j with
      | zero =>
        cases hj
        rw [← e] at h
        cases h
      | succ j => cases hj
    · obtain ⟨ci, hf, hk⟩ := ctorOf_find h
      rw [(orthoCex_find hf).2] at hk
      cases hk
  · have h := (ho.ruleCtor 40 _ _ 41 _ rfl rfl rfl).1 _ rfl
    cases h.1

end Selfcheck
