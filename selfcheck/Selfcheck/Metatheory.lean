/-!
# Metatheory: replay only extends the environment

The first metatheory milestone (see `selfcheck/README.md`):

* `Subst.lean`: the de Bruijn algebra of lifting, instantiation and
  universe instantiation;
* `Weakening.lean`: context weakening (`HasType.weaken`) and environment
  weakening (`HasType.extend`);
* `Substitution.lean`: substitution (`HasType.subst`) and universe
  instantiation (`HasType.instL`);
* `CtxConv.lean`: context conversion (`HasType.ctxConv`);
* `Inversion.lean`: inversion (`HasType.gen`), subject reduction for zeta
  (`HasType.zeta_sr`) and, given Π-injectivity, for beta
  (`HasType.beta_sr`);
* this file: each declaration replay checks only adds constants with
  fresh names (`DeclOK.extends`), so replaying a list extends the
  environment (`Replays.extends`) and everything derivable before a
  declaration stays derivable after it (`Replays.hasType`,
  `Replays.isDefEq`).
-/

import Selfcheck.Inversion
import Selfcheck.CtxConv
import Selfcheck.Nested

namespace Selfcheck

/-! ## Names -/

theorem memNat_append (x : Nat) : (xs ys : List Nat) → memNat x (xs ++ ys) = (memNat x xs || memNat x ys) := by
  intro xs
  induction xs with
  | nil => intro ys; rfl
  | cons y xs ih =>
    intro ys
    show (Nat.beq x y || memNat x (xs ++ ys)) = ((Nat.beq x y || memNat x xs) || memNat x ys)
    rw [ih ys]
    cases Nat.beq x y <;> rfl

theorem memNat_or {x : Nat} {xs ys : List Nat} (h : memNat x (xs ++ ys) = false) :
    memNat x xs = false ∧ memNat x ys = false := by
  rw [memNat_append] at h
  cases h1 : memNat x xs with
  | true => rw [h1] at h; cases h
  | false => rw [h1] at h; exact ⟨rfl, h⟩

theorem lall_fresh_not_mem {env : Env} {c : Nat} {ci : ConstInfo} (hc : Env.find env c = .some ci) :
    (ns : List Nat) → lall (fun (n : Nat) => match Env.find env n with
      | .some _ => false
      | .none => true) ns = true → memNat c ns = false := by
  intro ns
  induction ns with
  | nil => intro _; rfl
  | cons n ns ih =>
    intro hl
    obtain ⟨h1, h2⟩ := band_true' hl
    show (Nat.beq c n || memNat c ns) = false
    rw [ih h2]
    cases hb : Nat.beq c n with
    | false => rfl
    | true =>
      rw [← Nat.eq_of_beq_eq_true c n hb] at h1
      rw [hc] at h1
      cases h1

/-- A name `env` finds is not among fresh names. -/
theorem fresh_not_mem {env : Env} {ns : List Nat} (hf : freshNames env ns = true) {c : Nat} {ci : ConstInfo}
    (hc : Env.find env c = .some ci) : memNat c ns = false :=
  lall_fresh_not_mem hc ns (band_true' hf).2

/-! ## Pushing constants -/

theorem find_cons_ne {env : Env} {c c' : Nat} {ci : ConstInfo} (h : Nat.beq c c' = false) :
    Env.find (.cons (c, ci) env) c' = Env.find env c' := by
  show (if Nat.beq c c' then Option.some ci else Env.find env c') = _
  rw [h]
  rfl

theorem find_pushAll {env : Env} {c : Nat} : (ps : List (Prod Nat ConstInfo)) →
    memNat c (List.map Prod.fst ps) = false → Env.find (BlockD.pushAll env ps) c = Env.find env c := by
  intro ps
  induction ps generalizing env with
  | nil => intro _; rfl
  | cons p ps ih =>
    intro h
    have h' : (Nat.beq c p.1 || memNat c (List.map Prod.fst ps)) = false := h
    cases hb : Nat.beq c p.1 with
    | true => rw [hb] at h'; cases h'
    | false =>
      rw [hb] at h'
      show Env.find (BlockD.pushAll (.cons p env) ps) c = _
      rw [ih h']
      show (if Nat.beq p.1 c then Option.some p.2 else Env.find env c) = _
      rw [Nat.beq_eq_false_of_ne' p.1 c (fun e => by rw [e] at hb; rw [Nat.beq_refl'] at hb; cases hb)]
      rfl

/-- Pushing constants whose names `env` does not find extends `env`. -/
theorem extends_pushAll {env : Env} {ps : List (Prod Nat ConstInfo)}
    (h : ∀ (c : Nat) (ci : ConstInfo), Env.find env c = .some ci → memNat c (List.map Prod.fst ps) = false) :
    Env.Extends env (BlockD.pushAll env ps) := by
  intro c ci hc
  rw [find_pushAll ps (h c ci hc)]
  exact hc

theorem extends_cons {env : Env} {c : Nat} {ci : ConstInfo} (h : Env.find env c = .none) :
    Env.Extends env (.cons (c, ci) env) := by
  intro c' ci' hc
  rw [find_cons_ne (Nat.beq_eq_false_of_ne' c c' (fun e => by rw [e, hc] at h; cases h))]
  exact hc

/-! ## The names an inductive block adds -/

namespace BlockD

theorem names_typeConsts (b : BlockD) (L : Nat) : (ts : List TypeD) →
    List.map Prod.fst (List.map (fun (t : TypeD) => (t.name, ConstInfo.mk L t.type .none
      (.induct (List.length b.params) (List.length t.indices) (names b) (ctorNamesOf t) (isRec b) (prop b)))) ts) =
      List.map TypeD.name ts := by
  intro ts
  induction ts with
  | nil => rfl
  | cons t ts ih => exact congrArg (List.cons t.name) ih

theorem names_ctorConstsOf (b : BlockD) (L I : Nat) : (k : Nat) → (cs : List CtorD) →
    List.map Prod.fst (ctorConstsOf b L I k cs) = List.map CtorD.name cs := by
  intro k cs
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih => exact congrArg (List.cons c.name) (ih (k + 1))

theorem names_ctorConsts (b : BlockD) (L : Nat) : (ts : List TypeD) →
    List.map Prod.fst (ctorConsts b L ts) = allCtorNames ts := by
  intro ts
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    show List.map Prod.fst (ctorConstsOf b L t.name 0 t.ctors ++ ctorConsts b L ts) = ctorNamesOf t ++ allCtorNames ts
    rw [List.map_append, names_ctorConstsOf, ih]
    rfl

theorem names_recConstsFrom (b : BlockD) (L : Nat) : (dj : Nat) → (ts : List TypeD) →
    List.map Prod.fst (recConstsFrom b L dj ts) = List.map TypeD.recName ts := by
  intro dj ts
  induction ts generalizing dj with
  | nil => rfl
  | cons t ts ih => exact congrArg (List.cons t.recName) (ih (dj + 1))

/-- The constants of a block are named by `allNames`. -/
theorem names_blockConsts (b : BlockD) (L : Nat) :
    List.map Prod.fst (typeConsts b L ++ ctorConsts b L b.types ++ recConstsFrom b L 0 b.types) = allNames b := by
  rw [List.map_append, List.map_append, names_ctorConsts, names_recConstsFrom]
  show List.map Prod.fst (List.map _ b.types) ++ _ ++ _ = _
  rw [names_typeConsts]
  rfl

end BlockD

theorem extends_blockEnv {env : Env} {b : BlockD} {L : Nat} (hf : freshNames env (BlockD.allNames b) = true) :
    Env.Extends env (BlockD.blockEnv b L env) := by
  apply extends_pushAll
  intro c ci hc
  rw [BlockD.names_blockConsts]
  exact fresh_not_mem hf hc

/-! ## The names a nested block adds -/

theorem renameRec_mem (c : Nat) : (recs : List (Prod Nat Nat)) →
    renameRec c recs = c ∨ memNat (renameRec c recs) (List.map Prod.snd recs) = true := by
  intro recs
  induction recs with
  | nil => exact Or.inl rfl
  | cons p ps ih =>
    show (if Nat.beq p.1 c then p.2 else renameRec c ps) = c ∨
      memNat (if Nat.beq p.1 c then p.2 else renameRec c ps) (List.cons p.2 (List.map Prod.snd ps)) = true
    cases hb : Nat.beq p.1 c with
    | true =>
      right
      show (Nat.beq p.2 p.2 || _) = true
      rw [Nat.beq_refl']
      rfl
    | false =>
      cases ih with
      | inl h => exact Or.inl h
      | inr h =>
        right
        show (Nat.beq (renameRec c ps) p.2 || memNat (renameRec c ps) (List.map Prod.snd ps)) = true
        rw [h]
        cases Nat.beq (renameRec c ps) p.2 <;> rfl

theorem memNat_eq {x y : Nat} {ys : List Nat} (h : x = y) : memNat x (List.cons y ys) = true := by
  rw [h]
  show (Nat.beq y y || memNat y ys) = true
  rw [Nat.beq_refl']
  rfl

theorem memNat_cons_or {x y : Nat} {ys : List Nat} (h : memNat x (List.cons y ys) = true) :
    x = y ∨ memNat x ys = true := by
  cases hb : Nat.beq x y with
  | true => exact Or.inl (Nat.eq_of_beq_eq_true x y hb)
  | false =>
    have h' : (Nat.beq x y || memNat x ys) = true := h
    rw [hb] at h'
    exact Or.inr h'

theorem memNat_cons_right {x y : Nat} {ys : List Nat} (h : memNat x ys = true) : memNat x (List.cons y ys) = true := by
  show (Nat.beq x y || memNat x ys) = true
  rw [h]
  cases Nat.beq x y <;> rfl

theorem names_restoreConsts (R : Restorer) (orig : List Nat) (x : Nat) : (ps : List (Prod Nat ConstInfo)) →
    memNat x (List.map Prod.fst (restoreConsts R orig ps)) = true →
    memNat x (List.map Prod.fst ps) = true ∨ memNat x (List.map Prod.snd R.recs) = true := by
  intro ps
  induction ps with
  | nil => intro h; cases h
  | cons p ps ih =>
    intro h
    unfold restoreConsts at h
    cases hl : lookupAux p.1 R.table with
    | some a =>
      rw [hl] at h
      cases ih h with
      | inl h1 => exact Or.inl (memNat_cons_right h1)
      | inr h2 => exact Or.inr h2
    | none =>
      rw [hl] at h
      cases memNat_cons_or h with
      | inl he0 =>
        have he : x = renameRec p.1 R.recs := he0
        cases renameRec_mem p.1 R.recs with
        | inl hr => rw [hr] at he; exact Or.inl (memNat_eq he)
        | inr hr => rw [← he] at hr; exact Or.inr hr
      | inr h' =>
        cases ih h' with
        | inl h1 => exact Or.inl (memNat_cons_right h1)
        | inr h2 => exact Or.inr h2

theorem names_recTable (x : Nat) : (as : List AuxD) → (rs : List Nat) →
    memNat x (List.map Prod.snd (recTable as rs)) = true → memNat x (ltake (List.length as) rs) = true := by
  intro as
  induction as with
  | nil => intro rs h; cases rs <;> cases h
  | cons a as ih =>
    intro rs h
    cases rs with
    | nil => cases h
    | cons r rs =>
      cases memNat_cons_or h with
      | inl he => exact memNat_eq he
      | inr h' => exact memNat_cons_right (ih rs h')

theorem extends_nestedEnv {env : Env} {L np : Nat} {ts : List IndType} {rs : List Nat} {E : Elim} {b : BlockD}
    (h : NestedOK env L np ts rs E b) : Env.Extends env (nestedEnv ts rs E b L env) := by
  apply extends_pushAll
  intro c ci hc
  cases hm : memNat c (List.map Prod.fst (nestedConsts ts rs E b L)) with
  | false => rfl
  | true =>
    cases names_restoreConsts _ _ c _ hm with
    | inl h1 =>
      have h1' : memNat c (List.map Prod.fst (BlockD.typeConsts b L ++ BlockD.ctorConsts b L b.types ++
          BlockD.recConstsFrom b L 0 b.types)) = true := h1
      rw [BlockD.names_blockConsts, fresh_not_mem h.block.fresh hc] at h1'
      cases h1'
    | inr h2 =>
      have h3 := names_recTable c E.aux rs h2
      have h4 := fresh_not_mem h.fresh hc
      unfold nestedNames at h4
      rw [(memNat_or h4).2] at h3
      cases h3

/-! ## Replay extends the environment -/

theorem DeclOK.extends {env env' : Env} {d : Decl} (h : DeclOK env d env') : Env.Extends env env' := by
  cases h with
  | ax hc _ => exact extends_cons hc
  | defn hc _ _ => exact extends_cons hc
  | thm hc _ _ => exact extends_cons hc
  | opq hc _ _ => exact extends_cons hc
  | ind hi => exact extends_blockEnv hi.fresh
  | nindMutual _ _ hi => exact extends_blockEnv hi.fresh
  | nind hn => exact extends_nestedEnv hn
  | quot hq =>
    apply extends_pushAll
    intro c ci hc
    exact fresh_not_mem hq.fresh hc

theorem Replays.extends {env env' : Env} {ds : List Decl} (h : Replays env ds env') : Env.Extends env env' := by
  induction h with
  | nil => exact Env.Extends.refl _
  | cons hd _ ih => exact Env.Extends.trans (DeclOK.extends hd) ih

/-- What is derivable before a replay stays derivable after it. -/
theorem Replays.hasType {env env' : Env} {ds : List Decl} (h : Replays env ds env') {U : Nat} {Γ : Ctx}
    {e T : Expr} (ht : HasType env U Γ e T) : HasType env' U Γ e T :=
  HasType.extend (Replays.extends h) ht

theorem Replays.isDefEq {env env' : Env} {ds : List Decl} (h : Replays env ds env') {U : Nat} {Γ : Ctx}
    {a b : Expr} (ht : IsDefEq env U Γ a b) : IsDefEq env' U Γ a b :=
  IsDefEq.extend (Replays.extends h) ht

end Selfcheck
