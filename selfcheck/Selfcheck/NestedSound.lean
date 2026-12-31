/-!
# Restoration preserves the iota rules

The judgment for a nested block (`NestedOK`, `Nested.lean`) is the mutual
judgment of its elimination plus the restoration: the constants the block
adds are the eliminated block's, translated by `restore`. Typing of the
translated constants is checked in the final environment (`NestedGenOK`,
as the kernel's defense in depth does). What makes the translation the
right one for computation is proved here:

```lean
theorem Selfcheck.restore_iota ... :
    IsDefEq env' U Γ (restore R (rec.{ls} args (c.{ls'} cargs)))
                     (restore R (rule.rhs[ls] (iotaArgs ri rule.nparams args cargs)))
```

an iota step of the eliminated block (a recursor of the block applied to a
constructor application, and the rule's reduct), translated, is an iota
step of the final environment with the translated rule (`restoreRule`): a
rule for an auxiliary constructor `aux.c` becomes the rule for `J.c`, and
`aux.c As fields` becomes `J.c Ds[As] fields`, which has `J`'s number of
parameters. The proof is syntactic: `restore` commutes with application
spines and with universe instantiation (`restoreSp_instL`).
-/

import Selfcheck.Sound
import Selfcheck.Subst

namespace Selfcheck

/-! ## Universe instantiation (the commutation lemmas are in `Subst.lean`) -/

namespace Expr

theorem instL_instRev (ls : List Level) : (ps : List Expr) → (e : Expr) →
    instL ls (instRev ps e) = instRev (List.map (instL ls) ps) (instL ls e) := by
  intro ps
  induction ps with
  | nil => intro e; rfl
  | cons p ps ih =>
    intro e
    show instL ls (instRev ps (instN p (List.length ps) e)) =
      instRev (List.map (instL ls) ps) (instN (instL ls p) (List.length (List.map (instL ls) ps)) (instL ls e))
    rw [ih, instL_instN, List.length_map]

theorem instRev_apps : (ps : List Expr) → (f : Expr) → (xs : List Expr) →
    instRev ps (apps f xs) = apps (instRev ps f) (List.map (instRev ps) xs) := by
  intro ps
  induction ps with
  | nil => intro f xs; show apps f xs = apps f (List.map (instRev .nil) xs); rw [map_id' xs]
  | cons p ps ih =>
    intro f xs
    show instRev ps (instN p (List.length ps) (apps f xs)) = _
    rw [instN_apps, ih, map_map]
    rfl
where
  map_id' : (xs : List Expr) → List.map (instRev .nil) xs = xs
    | .nil => rfl
    | .cons x xs => congrArg (List.cons x) (map_id' xs)

theorem instRev_const (c : Nat) (us : List Level) : (ps : List Expr) → instRev ps (const c us) = const c us := by
  intro ps
  induction ps with
  | nil => rfl
  | cons p ps ih => exact ih

end Expr

/-! ## Restoration commutes with spines and universe instantiation -/

section
variable (R : Restorer)

theorem restoreSp_apps : (f : Expr) → (xs ys : List Expr) →
    restoreSp R (Expr.apps f xs) ys = restoreSp R f (List.map (restore R) xs ++ ys) := by
  intro f xs
  induction xs generalizing f with
  | nil => intro ys; rfl
  | cons x xs ih => intro ys; exact ih (.app f x) ys

theorem restoreHead_instL (ls : List Level) (c : Nat) (us : List Level) (args : List Expr) :
    restoreHead R c (List.map (Level.inst ls) us) (List.map (Expr.instL ls) args) =
      Expr.instL ls (restoreHead R c us args) := by
  unfold restoreHead
  cases lookupAux c R.table with
  | none =>
    show Expr.apps (.const (renameRec c R.recs) (List.map (Level.inst ls) us)) (List.map (Expr.instL ls) args) =
      Expr.instL ls (Expr.apps (.const (renameRec c R.recs) us) args)
    rw [Expr.instL_apps]
    rfl
  | some a =>
    show (if Nat.ble R.np (List.length (List.map (Expr.instL ls) args)) then
        Expr.apps (Expr.instRev (ltake R.np (List.map (Expr.instL ls) args))
          (Expr.instL (List.map (Level.inst ls) us) a.tpl)) (ldrop R.np (List.map (Expr.instL ls) args))
      else Expr.apps (.const c (List.map (Level.inst ls) us)) (List.map (Expr.instL ls) args)) =
      Expr.instL ls (if Nat.ble R.np (List.length args) then
        Expr.apps (Expr.instRev (ltake R.np args) (Expr.instL us a.tpl)) (ldrop R.np args)
      else Expr.apps (.const c us) args)
    rw [List.length_map]
    by_cases h : Nat.ble R.np (List.length args) = true
    · rw [if_pos h, if_pos h, Expr.instL_apps, Expr.instL_instRev, Expr.instL_instL, ltake_map, ldrop_map]
    · rw [if_neg h, if_neg h, Expr.instL_apps]
      rfl

/-- `restore` commutes with universe instantiation. -/
theorem restoreSp_instL (ls : List Level) : (e : Expr) → (args : List Expr) →
    restoreSp R (Expr.instL ls e) (List.map (Expr.instL ls) args) = Expr.instL ls (restoreSp R e args) := by
  intro e
  induction e with
  | bvar i => intro args; show Expr.apps (.bvar i) _ = _; rw [Expr.instL_apps]; rfl
  | sort l => intro args; show Expr.apps (.sort (Level.inst ls l)) _ = _; rw [Expr.instL_apps]; rfl
  | const c us => intro args; exact restoreHead_instL R ls c us args
  | app f a ihf iha =>
    intro args
    show restoreSp R (Expr.instL ls f) (.cons (restoreSp R (Expr.instL ls a) (List.map (Expr.instL ls) .nil))
        (List.map (Expr.instL ls) args)) = Expr.instL ls (restoreSp R f (.cons (restoreSp R a .nil) args))
    rw [iha .nil]
    exact ihf (.cons (restoreSp R a .nil) args)
  | lam A b ihA ihb =>
    intro args
    show Expr.apps (.lam (restoreSp R (Expr.instL ls A) (List.map (Expr.instL ls) .nil))
        (restoreSp R (Expr.instL ls b) (List.map (Expr.instL ls) .nil))) (List.map (Expr.instL ls) args) =
      Expr.instL ls (Expr.apps (.lam (restoreSp R A .nil) (restoreSp R b .nil)) args)
    rw [ihA, ihb, Expr.instL_apps]
    rfl
  | pi A b ihA ihb =>
    intro args
    show Expr.apps (.pi (restoreSp R (Expr.instL ls A) (List.map (Expr.instL ls) .nil))
        (restoreSp R (Expr.instL ls b) (List.map (Expr.instL ls) .nil))) (List.map (Expr.instL ls) args) =
      Expr.instL ls (Expr.apps (.pi (restoreSp R A .nil) (restoreSp R b .nil)) args)
    rw [ihA, ihb, Expr.instL_apps]
    rfl
  | letE T v b ihT ihv ihb =>
    intro args
    show Expr.apps (.letE (restoreSp R (Expr.instL ls T) (List.map (Expr.instL ls) .nil))
        (restoreSp R (Expr.instL ls v) (List.map (Expr.instL ls) .nil))
        (restoreSp R (Expr.instL ls b) (List.map (Expr.instL ls) .nil))) (List.map (Expr.instL ls) args) =
      Expr.instL ls (Expr.apps (.letE (restoreSp R T .nil) (restoreSp R v .nil) (restoreSp R b .nil)) args)
    rw [ihT, ihv, ihb, Expr.instL_apps]
    rfl
  | lit n => intro args; show Expr.apps (.lit n) _ = _; rw [Expr.instL_apps]; rfl
  | str t => intro args; show Expr.apps (.str t) _ = _; rw [Expr.instL_apps]; rfl
  | proj s i e ih =>
    intro args
    show Expr.apps (.proj s i (restoreSp R (Expr.instL ls e) (List.map (Expr.instL ls) .nil)))
        (List.map (Expr.instL ls) args) =
      Expr.instL ls (Expr.apps (.proj s i (restoreSp R e .nil)) args)
    rw [ih, Expr.instL_apps]
    rfl

theorem restore_instL (ls : List Level) (e : Expr) :
    restore R (Expr.instL ls e) = Expr.instL ls (restore R e) :=
  restoreSp_instL R ls e .nil

end

/-! ## The auxiliary table -/

theorem lookupAux_cons {c : Nat} {a : AuxName} {as : List AuxName} {x : AuxName}
    (h : lookupAux c (.cons a as) = .some x) : x = a ∨ lookupAux c as = .some x := by
  unfold lookupAux at h
  by_cases hc : Nat.beq a.name c = true
  · rw [if_pos hc] at h; exact Or.inl (Eq.symm (some_inj h))
  · rw [if_neg hc] at h; exact Or.inr h

theorem lookupAux_append {c : Nat} : (as bs : List AuxName) → {x : AuxName} →
    lookupAux c (as ++ bs) = .some x → (∃ k, List.get? as k = .some x) ∨ lookupAux c bs = .some x := by
  intro as
  induction as with
  | nil => intro bs x h; exact Or.inr h
  | cons a as ih =>
    intro bs x h
    cases lookupAux_cons h with
    | inl e => exact Or.inl ⟨0, by rw [e]; rfl⟩
    | inr h' =>
      cases ih bs h' with
      | inl hk => obtain ⟨k, hk⟩ := hk; exact Or.inl ⟨k + 1, hk⟩
      | inr hb => exact Or.inr hb

/-- An entry for constructor copies, `(name, J'.c)` of `ctors`. -/
theorem get?_ctorEntries (a : AuxD) : (cs : List (Prod Nat Nat)) → (k : Nat) → {x : AuxName} →
    List.get? (List.map (fun (p : Prod Nat Nat) =>
        AuxName.mk p.1 (Expr.apps (.const p.2 a.lvls) a.ds) p.2 (List.length a.ds) a.prop) cs) k = .some x →
    x.tpl = Expr.apps (.const x.target a.lvls) a.ds ∧ x.jnp = List.length a.ds := by
  intro cs k x h
  rw [List.get?_map] at h
  cases hk : List.get? cs k with
  | none => rw [hk] at h; cases h
  | some p => rw [hk] at h; cases h; exact ⟨rfl, rfl⟩

/-- Every template of the table is `target.{lvls} ds` with `jnp` arguments. -/
theorem lookupAux_auxTable {c : Nat} : (as : List AuxD) → {x : AuxName} → lookupAux c (auxTable as) = .some x →
    ∃ (lvls : List Level) (ds : List Expr), x.tpl = Expr.apps (.const x.target lvls) ds ∧ x.jnp = List.length ds := by
  intro as
  induction as with
  | nil => intro x h; cases h
  | cons a as ih =>
    intro x h
    cases lookupAux_cons h with
    | inl e => rw [e]; exact ⟨a.lvls, a.ds, rfl, rfl⟩
    | inr h' =>
      cases lookupAux_append _ _ h' with
      | inl hk =>
        obtain ⟨k, hk⟩ := hk
        obtain ⟨e1, e2⟩ := get?_ctorEntries a a.ctors k hk
        exact ⟨a.lvls, a.ds, e1, e2⟩
      | inr hb => exact ih hb

/-- The checker's restorer satisfies `restore_iota`'s table premise. -/
theorem restorerOf_table (E : Elim) (rs : List Nat) (np : Nat) (k : Nat) (x : AuxName)
    (h : lookupAux k (restorerOf E rs np).table = .some x) :
    ∃ (lvls : List Level) (ds : List Expr), x.tpl = Expr.apps (.const x.target lvls) ds ∧ x.jnp = List.length ds :=
  lookupAux_auxTable E.aux h

/-! ## Iota -/

/-- The translation of a recursor's data (as `restoreKind` does). -/
def restoreRecInfo (R : Restorer) (ri : RecInfo) : RecInfo :=
  RecInfo.mk
    (match lookupAux ri.induct R.table with
     | .some a => a.target
     | .none => ri.induct)
    ri.nparams ri.nmotives ri.nminors ri.nindices ri.k (ri.prop || auxProp R ri.induct)
    (List.map (restoreRule R) ri.rules)

theorem restoreKind_recursor (R : Restorer) (orig : List Nat) (ri : RecInfo) :
    restoreKind R orig (.recursor ri) = .recursor (restoreRecInfo R ri) := rfl

/-- The translation of a constructor application `k.{ls'} cargs` with the
block's parameters and `nf` fields: `J.c Ds[params] fields` for an
auxiliary constructor (with `J`'s parameters), `k params fields` for
another constructor (`k` is not renamed). Its fields are the translated
fields. -/
theorem restore_ctorApp (R : Restorer) {k : Nat} {ls' : List Level} {cargs : List Expr} {nf : Nat}
    (hlen : List.length cargs = R.np + nf) (hk : lookupAux k R.table = .none → renameRec k R.recs = k)
    (htab : ∀ x, lookupAux k R.table = .some x →
      ∃ (lvls : List Level) (ds : List Expr), x.tpl = Expr.apps (.const x.target lvls) ds ∧ x.jnp = List.length ds) :
    ∃ (k' : Nat) (ls'' : List Level) (cargs' : List Expr),
      restore R (Expr.apps (.const k ls') cargs) = Expr.apps (.const k' ls'') cargs' ∧
      List.length cargs' = (restoreRule R (RecRule.mk k R.np nf (.bvar 0))).nparams + nf ∧
      (restoreRule R (RecRule.mk k R.np nf (.bvar 0))).ctor = k' ∧
      ldrop (restoreRule R (RecRule.mk k R.np nf (.bvar 0))).nparams cargs' =
        List.map (restore R) (ldrop R.np cargs) := by
  have e0 : restore R (Expr.apps (.const k ls') cargs) = restoreHead R k ls' (List.map (restore R) cargs) := by
    unfold restore
    rw [restoreSp_apps, List.append_nil]
    rfl
  rw [e0]
  unfold restoreHead restoreRule
  cases hx : lookupAux k R.table with
  | none =>
    refine ⟨k, ls', List.map (restore R) cargs, ?_, ?_, rfl, ?_⟩
    · show Expr.apps (.const (renameRec k R.recs) ls') _ = _
      rw [hk hx]
    · show List.length (List.map (restore R) cargs) = R.np + nf
      rw [List.length_map, hlen]
    · show ldrop R.np (List.map (restore R) cargs) = _
      rw [ldrop_map]
  | some x =>
    obtain ⟨lvls, ds, htpl, hjnp⟩ := htab x hx
    have hle : Nat.ble R.np (List.length (List.map (restore R) cargs)) = true := by
      rw [List.length_map, hlen]
      exact Nat.ble_eq_true_of_le _ _ (Nat.le_add_right R.np nf)
    refine ⟨x.target, List.map (Level.inst ls') lvls,
      List.map (Expr.instRev (ltake R.np (List.map (restore R) cargs)))
        (List.map (Expr.instL ls') ds) ++ ldrop R.np (List.map (restore R) cargs), ?_, ?_, rfl, ?_⟩
    · show (if Nat.ble R.np (List.length (List.map (restore R) cargs)) then
          Expr.apps (Expr.instRev (ltake R.np (List.map (restore R) cargs)) (Expr.instL ls' x.tpl))
            (ldrop R.np (List.map (restore R) cargs))
        else Expr.apps (.const k ls') (List.map (restore R) cargs)) = _
      rw [if_pos hle, htpl, Expr.instL_apps, Expr.instRev_apps, Expr.instRev_const, Expr.apps_append]
    · show List.length (List.map (Expr.instRev (ltake R.np (List.map (restore R) cargs)))
          (List.map (Expr.instL ls') ds) ++ ldrop R.np (List.map (restore R) cargs)) = x.jnp + nf
      rw [List.length_append, List.length_map, List.length_map, length_ldrop, List.length_map, hlen, hjnp]
      omega
    · show ldrop x.jnp (List.map (Expr.instRev (ltake R.np (List.map (restore R) cargs)))
          (List.map (Expr.instL ls') ds) ++ ldrop R.np (List.map (restore R) cargs)) = _
      have e : x.jnp = List.length (List.map (Expr.instRev (ltake R.np (List.map (restore R) cargs)))
          (List.map (Expr.instL ls') ds)) := by
        rw [List.length_map, List.length_map, hjnp]
      rw [e, ldrop_append, ldrop_map]

/-- **Restoration preserves the iota rules.** Take an iota redex of the
eliminated block: the recursor `c` (a recursor of the block, so not an
auxiliary type or constructor), with data `ri`, applied to `args` and to a
constructor application `k.{ls'} cargs` with the block's parameters and
the rule's fields, `rule` being `ri`'s rule for `k` (its right-hand side
an abstraction, as `ruleOf` builds). Suppose the final environment has the
translated recursor (`renameRec c`, with `restoreRecInfo R ri`), whose
rule for the translated constructor is `restoreRule R rule` (the rules of
one recursor are keyed by distinct constructors). Then the translated
redex and the translated reduct are related by the final environment's
iota rule, given that the arguments of the translated recursor and
constructor have their declared types, as the rule requires. -/
theorem restore_iota {env' : Env} {U : Nat} {Γ : Ctx} (R : Restorer) {c k : Nat} {ls ls' : List Level}
    {ri : RecInfo} {rule : RecRule} {args cargs : List Expr} {ci' : ConstInfo}
    (hc : lookupAux c R.table = .none)
    (hk : lookupAux k R.table = .none → renameRec k R.recs = k)
    (htab : ∀ x, lookupAux k R.table = .some x →
      ∃ (lvls : List Level) (ds : List Expr), x.tpl = Expr.apps (.const x.target lvls) ds ∧ x.jnp = List.length ds)
    (hctor : rule.ctor = k) (hnp : rule.nparams = R.np) (hlam : ∃ A B, rule.rhs = .lam A B)
    (hargs : List.length args = ri.nparams + ri.nmotives + ri.nminors + ri.nindices)
    (hcargs : List.length cargs = rule.nparams + rule.nfields)
    (hfind : Env.find env' (renameRec c R.recs) = .some ci') (hkind : ci'.kind = .recursor (restoreRecInfo R ri))
    (hls : List.length ls = ci'.lparams)
    (hrule : ∀ k', (restoreRule R rule).ctor = k' →
      findRule (restoreRecInfo R ri).rules k' = .some (restoreRule R rule))
    (htyped : ∀ (k' : Nat) (ls'' : List Level) (cargs' : List Expr),
      restore R (Expr.apps (.const k ls') cargs) = Expr.apps (.const k' ls'') cargs' →
      ∃ ts ts', declTypes env' (renameRec c R.recs) ls (List.map (restore R) args ++ .cons (Expr.apps (.const k' ls'') cargs') .nil) =
          .some ts ∧ declTypes env' k' ls'' cargs' = .some ts' ∧
        ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → HasType env' U Γ p.1 p.2) :
    IsDefEq env' U Γ (restore R (.app (Expr.apps (.const c ls) args) (Expr.apps (.const k ls') cargs)))
      (restore R (Expr.apps (Expr.instL ls rule.rhs) (iotaArgs ri rule.nparams args cargs))) := by
  cases rule with
  | mk rc rnp rnf rhs =>
    cases hctor
    have hnp' : rnp = R.np := hnp
    subst hnp'
    obtain ⟨A, B, hrhs⟩ := hlam
    have hrhs' : rhs = .lam A B := hrhs
    subst hrhs'
    obtain ⟨k', ls'', cargs', hmaj, hlen', hk', hdrop⟩ := restore_ctorApp R hcargs hk htab
    -- The redex.
    have elhs : restore R (.app (Expr.apps (.const c ls) args) (Expr.apps (.const rc ls') cargs)) =
        .app (Expr.apps (.const (renameRec c R.recs) ls) (List.map (restore R) args))
          (Expr.apps (.const k' ls'') cargs') := by
      have e1 : Expr.app (Expr.apps (.const c ls) args) (Expr.apps (.const rc ls') cargs) =
          Expr.apps (.const c ls) (args ++ .cons (Expr.apps (.const rc ls') cargs) .nil) := by
        rw [Expr.apps_append]
        rfl
      rw [e1]
      unfold restore
      rw [restoreSp_apps, List.append_nil, List.map_append]
      show restoreHead R c ls (List.map (restore R) args ++ .cons (restore R (Expr.apps (.const rc ls') cargs)) .nil) = _
      unfold restoreHead
      rw [hc]
      show Expr.apps (.const (renameRec c R.recs) ls)
          (List.map (restore R) args ++ .cons (restore R (Expr.apps (.const rc ls') cargs)) .nil) = _
      rw [hmaj, Expr.apps_append]
      rfl
    -- The reduct.
    have erhs : restore R (Expr.apps (Expr.instL ls (.lam A B)) (iotaArgs ri R.np args cargs)) =
        Expr.apps (Expr.instL ls (restoreRule R (RecRule.mk rc R.np rnf (.lam A B))).rhs)
          (iotaArgs (restoreRecInfo R ri) (restoreRule R (RecRule.mk rc R.np rnf (.lam A B))).nparams
            (List.map (restore R) args) cargs') := by
      unfold restore
      rw [restoreSp_apps, List.append_nil]
      have er : (restoreRule R (RecRule.mk rc R.np rnf (.lam A B))).rhs = restore R (.lam A B) := by
        unfold restoreRule
        cases lookupAux rc R.table with
        | none => rfl
        | some _ => rfl
      have enp : (restoreRule R (RecRule.mk rc R.np rnf (.lam A B))).nparams =
          (restoreRule R (RecRule.mk rc R.np rnf (.bvar 0))).nparams := by
        unfold restoreRule
        cases lookupAux rc R.table with
        | none => rfl
        | some _ => rfl
      rw [er, enp, ← restore_instL]
      show Expr.apps (.lam (restoreSp R (Expr.instL ls A) .nil) (restoreSp R (Expr.instL ls B) .nil))
          (List.map (restore R) (iotaArgs ri R.np args cargs)) =
        Expr.apps (restoreSp R (.lam (Expr.instL ls A) (Expr.instL ls B)) .nil) _
      unfold iotaArgs
      rw [List.map_append, ← hdrop, ltake_map]
      rfl
    rw [elhs, erhs]
    have hlen'' : List.length cargs' =
        (restoreRule R (RecRule.mk rc R.np rnf (.lam A B))).nparams + (restoreRule R (RecRule.mk rc R.np rnf (.lam A B))).nfields := by
      have e1 : (restoreRule R (RecRule.mk rc R.np rnf (.lam A B))).nparams =
          (restoreRule R (RecRule.mk rc R.np rnf (.bvar 0))).nparams := by
        unfold restoreRule
        cases lookupAux rc R.table with
        | none => rfl
        | some _ => rfl
      have e2 : (restoreRule R (RecRule.mk rc R.np rnf (.lam A B))).nfields = rnf := by
        unfold restoreRule
        cases lookupAux rc R.table with
        | none => rfl
        | some _ => rfl
      rw [e1, e2]
      exact hlen'
    have hctor' : (restoreRule R (RecRule.mk rc R.np rnf (.lam A B))).ctor = k' := by
      rw [← hk']
      unfold restoreRule
      cases lookupAux rc R.table with
      | none => rfl
      | some _ => rfl
    obtain ⟨ts, ts', hts, hts', hall⟩ := htyped k' ls'' cargs' hmaj
    refine IsDefEq.iota hfind hkind hls ?_ (hrule k' hctor') hlen'' hts hts' hall
    show List.length (List.map (restore R) args) = ri.nparams + ri.nmotives + ri.nminors + ri.nindices
    rw [List.length_map, hargs]

end Selfcheck
