/-!
# Injectivity, fragment 2: proof irrelevance, and why the reduction must type beta

`DefEqP` is `DefEqT` (`DefEqT.lean`) plus proof irrelevance: `IsDefEq`
without function eta and structure eta. It is the second fragment of the
plan in `selfcheck/README.md` ("Injectivity fragment by fragment"), and a
fragment of `IsDefEq` (`DefEqP.isDefEq`) containing the first
(`DefEqT.defEqP`).

The plan for it was Church–Rosser modulo proof irrelevance: `a ≡ b` gives
`a ⇛ₜ* a'`, `b ⇛ₜ* b'` with `a'`, `b'` equal up to proofs of common
propositions, for a reduction `⇛ₜ` that keeps the typing premises of
iota and projection reduction and is untyped otherwise. `Obstruction.lean` showed that iota must be typed there. This
file shows that beta must be typed too, in every environment, with no
constant at all: under `P : Prop`, the functions
`fun x : (Type → P) => x Prop` and `fun x => x (Prop → Prop)` are equal
(their bodies are proofs of `P`), so by congruence they are equal applied
to the identity on `Type`, which does not have the binder's type; untyped
beta takes the two sides to `Prop` and to `Prop → Prop`
(`defEqP_untypedBeta`). So no equivalence that contains untyped beta and
`DefEqP` keeps sorts apart from Π-types, the reduction of a
Church–Rosser argument has to type every consuming step, beta included,
and its own confluence then needs subject reduction for every term, not
only for proofs (`selfcheck/README.md`, "F2: the route").
-/

import Selfcheck.DefEqT

namespace Selfcheck

/-- `IsDefEq` without `eta` and `structEta`: `DefEqT` and proof irrelevance. -/
inductive DefEqP (env : Env) (U : Nat) : Ctx → Expr → Expr → Prop where
  | refl {Γ : Ctx} (e : Expr) : DefEqP env U Γ e e
  | symm {Γ : Ctx} {a b : Expr} : DefEqP env U Γ a b → DefEqP env U Γ b a
  | trans {Γ : Ctx} {a b c : Expr} : DefEqP env U Γ a b → DefEqP env U Γ b c → DefEqP env U Γ a c
  | sort {Γ : Ctx} {l l' : Level} : Level.Equiv l l' → DefEqP env U Γ (.sort l) (.sort l')
  | const {Γ : Ctx} {c : Nat} {ls ls' : List Level} :
      Level.Equivs ls ls' → DefEqP env U Γ (.const c ls) (.const c ls')
  | app {Γ : Ctx} {f g a b : Expr} :
      DefEqP env U Γ f g → DefEqP env U Γ a b → DefEqP env U Γ (.app f a) (.app g b)
  | lam {Γ : Ctx} {A A' b b' : Expr} :
      DefEqP env U Γ A A' → DefEqP env U (LocalDecl.mk A .none :: Γ) b b' →
      DefEqP env U Γ (.lam A b) (.lam A' b')
  | pi {Γ : Ctx} {A A' B B' : Expr} :
      DefEqP env U Γ A A' → DefEqP env U (LocalDecl.mk A .none :: Γ) B B' →
      DefEqP env U Γ (.pi A B) (.pi A' B')
  | beta {Γ : Ctx} {A b a : Expr} :
      HasType env U Γ a A → DefEqP env U Γ (.app (.lam A b) a) (Expr.inst b a)
  | zeta {Γ : Ctx} {T v b : Expr} : DefEqP env U Γ (.letE T v b) (Expr.inst b v)
  | zetaDelta {Γ : Ctx} {i : Nat} {T v : Expr} :
      List.get? Γ i = .some (LocalDecl.mk T (.some v)) → DefEqP env U Γ (.bvar i) (Expr.liftN (i + 1) 0 v)
  | delta {Γ : Ctx} {c : Nat} {ls : List Level} {ci : ConstInfo} {v : Expr} :
      Env.find env c = .some ci → ci.value = .some v → List.length ls = ci.lparams →
      DefEqP env U Γ (.const c ls) (Expr.instL ls v)
  | proofIrrel {Γ : Ctx} {p h h' : Expr} :
      HasType env U Γ p (.sort .zero) → HasType env U Γ h p → HasType env U Γ h' p →
      DefEqP env U Γ h h'
  | proj {Γ : Ctx} {s i : Nat} {e e' : Expr} :
      DefEqP env U Γ e e' → DefEqP env U Γ (.proj s i e) (.proj s i e')
  | iota {Γ : Ctx} {c k : Nat} {ls ls' : List Level} {ci : ConstInfo} {ri : RecInfo} {rule : RecRule}
      {args cargs : List Expr} {ts ts' : List (Prod Expr Expr)} :
      Env.find env c = .some ci → ci.kind = .recursor ri → List.length ls = ci.lparams →
      List.length args = ri.nparams + ri.nmotives + ri.nminors + ri.nindices →
      findRule ri.rules k = .some rule → List.length cargs = rule.nparams + rule.nfields →
      declTypes env c ls (args ++ .cons (Expr.apps (.const k ls') cargs) .nil) = .some ts →
      declTypes env k ls' cargs = .some ts' →
      (∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → HasType env U Γ p.1 p.2) →
      DefEqP env U Γ (.app (Expr.apps (.const c ls) args) (Expr.apps (.const k ls') cargs))
        (Expr.apps (Expr.instL ls rule.rhs) (iotaArgs ri rule.nparams args cargs))
  | projIota {Γ : Ctx} {S i c np nf : Nat} {ls : List Level} {args : List Expr} {a : Expr} {ts : List (Prod Expr Expr)} {l : Level} :
      Env.ctorOf env c = .some (S, (np, nf)) → List.length args = np + nf →
      List.get? args (np + i) = .some a →
      declTypes env c ls args = .some ts →
      (∀ (i : Nat) (p : Prod Expr Expr), List.get? ts i = .some p → HasType env U Γ p.1 p.2) →
      HasType env U Γ (Expr.apps (.const S ls) (ltake np args)) (.sort l) →
      (Level.alwaysZero l = true → ∀ (p : Prod Expr Expr), List.get? ts (np + i) = .some p → HasType env U Γ p.2 (.sort .zero)) →
      DefEqP env U Γ (.proj S i (Expr.apps (.const c ls) args)) a
  | litZero {Γ : Ctx} : natStd env = true → DefEqP env U Γ (.lit 0) (.const WK.natZero .nil)
  | litSucc {Γ : Ctx} {n : Nat} :
      natStd env = true → DefEqP env U Γ (.lit (n + 1)) (.app (.const WK.natSucc .nil) (.lit n))
  | strLit {Γ : Ctx} {s : List Nat} : DefEqP env U Γ (.str s) (strExpand s)
  | quotLift {Γ : Ctx} {ls ls' : List Level} {α r β f h α' r' a : Expr} {ts ts' : List (Prod Expr Expr)} :
      quotOn env = true →
      declTypes env WK.quotLift ls
          (.cons α (.cons r (.cons β (.cons f (.cons h
            (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons a .nil)))) .nil)))))) = .some ts →
      declTypes env WK.quotMk ls' (.cons α' (.cons r' (.cons a .nil))) = .some ts' →
      (∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → HasType env U Γ p.1 p.2) →
      DefEqP env U Γ
        (Expr.apps (.const WK.quotLift ls)
          (.cons α (.cons r (.cons β (.cons f (.cons h
            (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons a .nil)))) .nil)))))))
        (.app f a)
  | quotInd {Γ : Ctx} {ls ls' : List Level} {α r β h α' r' a : Expr} {ts ts' : List (Prod Expr Expr)} :
      quotOn env = true →
      declTypes env WK.quotInd ls
          (.cons α (.cons r (.cons β (.cons h
            (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons a .nil)))) .nil))))) = .some ts →
      declTypes env WK.quotMk ls' (.cons α' (.cons r' (.cons a .nil))) = .some ts' →
      (∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → HasType env U Γ p.1 p.2) →
      DefEqP env U Γ
        (Expr.apps (.const WK.quotInd ls)
          (.cons α (.cons r (.cons β (.cons h
            (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons a .nil)))) .nil))))))
        (.app h a)

section
variable {env : Env} {U : Nat}

/-- `DefEqP` is a fragment of `IsDefEq`. -/
theorem DefEqP.isDefEq {Γ : Ctx} {a b : Expr} (h : DefEqP env U Γ a b) : IsDefEq env U Γ a b := by
  induction h with
  | refl e => exact IsDefEq.refl e
  | symm _ ih => exact IsDefEq.symm ih
  | trans _ _ ih1 ih2 => exact IsDefEq.trans ih1 ih2
  | sort h => exact IsDefEq.sort h
  | const h => exact IsDefEq.const h
  | app _ _ ih1 ih2 => exact IsDefEq.app ih1 ih2
  | lam _ _ ih1 ih2 => exact IsDefEq.lam ih1 ih2
  | pi _ _ ih1 ih2 => exact IsDefEq.pi ih1 ih2
  | beta h => exact IsDefEq.beta h
  | zeta => exact IsDefEq.zeta
  | zetaDelta h => exact IsDefEq.zetaDelta h
  | delta h1 h2 h3 => exact IsDefEq.delta h1 h2 h3
  | proofIrrel h1 h2 h3 => exact IsDefEq.proofIrrel h1 h2 h3
  | proj _ ih => exact IsDefEq.proj ih
  | iota h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact IsDefEq.iota h1 h2 h3 h4 h5 h6 h7 h8 h9
  | projIota h1 h2 h3 h4 h5 h6 h7 => exact IsDefEq.projIota h1 h2 h3 h4 h5 h6 h7
  | litZero h => exact IsDefEq.litZero h
  | litSucc h => exact IsDefEq.litSucc h
  | strLit => exact IsDefEq.strLit
  | quotLift h h1 h2 h3 => exact IsDefEq.quotLift h h1 h2 h3
  | quotInd h h1 h2 h3 => exact IsDefEq.quotInd h h1 h2 h3

/-- The first fragment is contained in the second. -/
theorem DefEqT.defEqP {Γ : Ctx} {a b : Expr} (h : DefEqT env U Γ a b) : DefEqP env U Γ a b := by
  induction h with
  | refl e => exact DefEqP.refl e
  | symm _ ih => exact DefEqP.symm ih
  | trans _ _ ih1 ih2 => exact DefEqP.trans ih1 ih2
  | sort h => exact DefEqP.sort h
  | const h => exact DefEqP.const h
  | app _ _ ih1 ih2 => exact DefEqP.app ih1 ih2
  | lam _ _ ih1 ih2 => exact DefEqP.lam ih1 ih2
  | pi _ _ ih1 ih2 => exact DefEqP.pi ih1 ih2
  | beta h => exact DefEqP.beta h
  | zeta => exact DefEqP.zeta
  | zetaDelta h => exact DefEqP.zetaDelta h
  | delta h1 h2 h3 => exact DefEqP.delta h1 h2 h3
  | proj _ ih => exact DefEqP.proj ih
  | iota h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact DefEqP.iota h1 h2 h3 h4 h5 h6 h7 h8 h9
  | projIota h1 h2 h3 h4 h5 h6 h7 => exact DefEqP.projIota h1 h2 h3 h4 h5 h6 h7
  | litZero h => exact DefEqP.litZero h
  | litSucc h => exact DefEqP.litSucc h
  | strLit => exact DefEqP.strLit
  | quotLift h h1 h2 h3 => exact DefEqP.quotLift h h1 h2 h3
  | quotInd h h1 h2 h3 => exact DefEqP.quotInd h h1 h2 h3

/-! ## Untyped beta and proof irrelevance -/

/-- `P : Prop`. -/
def ctxP : Ctx := [LocalDecl.mk (.sort .zero) .none]

/-- `Type → P`, under `P : Prop`. -/
def domP : Expr := .pi (.sort (.succ .zero)) (.bvar 1)

/-- `Prop → Prop`. -/
def propToProp : Expr := .pi (.sort .zero) (.sort .zero)

/-- `fun x : (Type → P) => x u`. -/
def probeP (u : Expr) : Expr := .lam domP (.app (.bvar 0) u)

/-- The identity on `Type`: a function, but not of type `Type → P`. -/
def idType : Expr := .lam (.sort (.succ .zero)) (.bvar 0)

theorem ctxP_wf : CtxWF env U ctxP :=
  CtxWF.cons CtxWF.nil (HasType.sort rfl) (fun _ h => by cases h)

/-- Under `P : Prop, x : Type → P`, `x u : P` for `u : Type`. -/
theorem probe_body_ty {u : Expr} (hu : HasType env U (LocalDecl.mk domP .none :: ctxP) u (.sort (.succ .zero))) :
    HasType env U (LocalDecl.mk domP .none :: ctxP) (.app (.bvar 0) u) (.bvar 1) := by
  have hx : HasType env U (LocalDecl.mk domP .none :: ctxP) (.bvar 0) (.pi (.sort (.succ .zero)) (.bvar 2)) :=
    HasType.bvar rfl
  exact HasType.app hx hu

/-- `Prop → Prop : Type` (its sort `imax 1 1` is equivalent to `1`). -/
theorem propToProp_ty {Γ : Ctx} : HasType env U Γ propToProp (.sort (.succ .zero)) := by
  have h : HasType env U Γ propToProp (.sort (.imax (.succ .zero) (.succ .zero))) :=
    HasType.pi (HasType.sort rfl) (HasType.sort rfl)
  exact HasType.conv h (IsDefEq.sort (fun _ => rfl))

/-- The two probes are equal by proof irrelevance under the binder, and
so are their applications to `idType`, by congruence. Every step is a
step of `DefEqP`, in the well-formed context `ctxP`. -/
theorem probes_defEqP :
    DefEqP env U ctxP (.app (probeP (.sort .zero)) idType) (.app (probeP propToProp) idType) := by
  have hp : HasType env U (LocalDecl.mk domP .none :: ctxP) (.bvar 1) (.sort .zero) := HasType.bvar rfl
  have h1 := probe_body_ty (env := env) (U := U) (u := .sort .zero) (HasType.sort rfl)
  have h2 := probe_body_ty (env := env) (U := U) (u := propToProp) propToProp_ty
  exact DefEqP.app (DefEqP.lam (DefEqP.refl domP) (DefEqP.proofIrrel hp h1 h2)) (DefEqP.refl idType)

/-- Untyped beta, twice: the probe applied to `idType` reduces to `u`. -/
theorem probe_red (L : LCtx) (u : Expr) (hu : Expr.liftN 0 0 (Expr.instN idType 0 u) = u) :
    PRedStar env L (.app (probeP u) idType) u := by
  have s1 : PRed env L (.app (probeP u) idType) (.app idType (Expr.instN idType 0 u)) :=
    PRed.beta (PRed.refl _ _) (PRed.refl _ _)
  have s2 : PRed env L (.app idType (Expr.instN idType 0 u)) (Expr.liftN 0 0 (Expr.instN idType 0 u)) :=
    PRed.beta (PRed.refl _ _) (PRed.refl _ _)
  have r := PRedStar.tail (PRedStar.tail (PRedStar.refl _) s1) s2
  rw [hu] at r
  exact r

/-- Beta has to be typed in the reduction of a Church–Rosser argument for
proof irrelevance, as iota does (`isDefEq_not_pconv`): in every closed,
orthogonal environment (no constant is used), a well-formed context has
two terms that `DefEqP` (hence `IsDefEq`) equates and that untyped beta
takes to `Prop` and to `Prop → Prop`. So they are not convertible by
parallel reduction, and no equivalence containing untyped beta and
`DefEqP` keeps sorts apart from Π-types. -/
theorem defEqP_untypedBeta (hc : Env.Closed env) (ho : Env.Ortho env) :
    ∃ (Γ : Ctx) (a b : Expr), CtxWF env U Γ ∧ DefEqP env U Γ a b ∧ ¬ PConv env (lctx Γ) a b ∧
      PRedStar env (lctx Γ) a (.sort .zero) ∧ PRedStar env (lctx Γ) b propToProp := by
  have r1 : PRedStar env (lctx ctxP) (.app (probeP (.sort .zero)) idType) (.sort .zero) :=
    probe_red _ (.sort .zero) rfl
  have r2 : PRedStar env (lctx ctxP) (.app (probeP propToProp) idType) propToProp :=
    probe_red _ propToProp rfl
  refine ⟨ctxP, _, _, ctxP_wf, probes_defEqP, fun hp => ?_, r1, r2⟩
  exact PConv.sort_ne_pi hc ho
    (PConv.trans (PConv.symm (PRedStar.conv r1)) (PConv.trans hp (PRedStar.conv r2)))

/-- The same in the full judgment. -/
theorem isDefEq_untypedBeta (hc : Env.Closed env) (ho : Env.Ortho env) :
    ∃ (Γ : Ctx) (a b : Expr), CtxWF env U Γ ∧ IsDefEq env U Γ a b ∧ ¬ PConv env (lctx Γ) a b ∧
      PRedStar env (lctx Γ) a (.sort .zero) ∧ PRedStar env (lctx Γ) b propToProp := by
  obtain ⟨Γ, a, b, hΓ, h, hn, r1, r2⟩ := defEqP_untypedBeta (U := U) hc ho
  exact ⟨Γ, a, b, hΓ, DefEqP.isDefEq h, hn, r1, r2⟩

end

end Selfcheck
