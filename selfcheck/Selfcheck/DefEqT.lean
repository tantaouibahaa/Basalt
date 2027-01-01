/-!
# Injectivity, fragment 1: the judgment without eta and proof irrelevance

`DefEqT` is `IsDefEq` without its three rules that are not reductions:
function eta, proof irrelevance and structure eta. Every other rule is
kept as `IsDefEq` states it, typing premises included: beta asks for
the argument to have the binder's type, and iota, projection and
quotient reduction ask for arguments of the declared types. So `DefEqT`
is a fragment of `IsDefEq` (`DefEqT.isDefEq`),
and it is the first fragment of the plan in `selfcheck/README.md`
("Injectivity fragment by fragment").

Forgetting the typing premises maps it into the untyped fragment
(`DefEqT.defEqU`), which is the convertibility of parallel reduction,
so Church–Rosser gives the injectivity statements of `InjWF` for it, in
every context (well-formed or not), with `DefEqU` conclusions:
`DefEqT.pi_inj`, `DefEqT.sort_inj`, `DefEqT.sort_ne_pi`,
`DefEqT.spine_inj`, `DefEqT.spine_ne_pi`, and, in replayed environments,
without hypotheses (`Replays.defEqT_pi_inj`, …). The conclusions of
`sort_inj`, `sort_ne_pi` and `spine_ne_pi`, and the head and levels of
`spine_inj`, are exactly those of `InjWF`; the arguments of `pi_inj` and
`spine_inj` come out as `DefEqU`, not `IsDefEq`, since untyped beta and
iota are not steps of `IsDefEq`.
-/

import Selfcheck.InjReplay

namespace Selfcheck

/-- `IsDefEq` without `eta`, `proofIrrel` and `structEta`. -/
inductive DefEqT (env : Env) (U : Nat) : Ctx → Expr → Expr → Prop where
  | refl {Γ : Ctx} (e : Expr) : DefEqT env U Γ e e
  | symm {Γ : Ctx} {a b : Expr} : DefEqT env U Γ a b → DefEqT env U Γ b a
  | trans {Γ : Ctx} {a b c : Expr} : DefEqT env U Γ a b → DefEqT env U Γ b c → DefEqT env U Γ a c
  | sort {Γ : Ctx} {l l' : Level} : Level.Equiv l l' → DefEqT env U Γ (.sort l) (.sort l')
  | const {Γ : Ctx} {c : Nat} {ls ls' : List Level} :
      Level.Equivs ls ls' → DefEqT env U Γ (.const c ls) (.const c ls')
  | app {Γ : Ctx} {f g a b : Expr} :
      DefEqT env U Γ f g → DefEqT env U Γ a b → DefEqT env U Γ (.app f a) (.app g b)
  | lam {Γ : Ctx} {A A' b b' : Expr} :
      DefEqT env U Γ A A' → DefEqT env U (LocalDecl.mk A .none :: Γ) b b' →
      DefEqT env U Γ (.lam A b) (.lam A' b')
  | pi {Γ : Ctx} {A A' B B' : Expr} :
      DefEqT env U Γ A A' → DefEqT env U (LocalDecl.mk A .none :: Γ) B B' →
      DefEqT env U Γ (.pi A B) (.pi A' B')
  | beta {Γ : Ctx} {A b a : Expr} :
      HasType env U Γ a A → DefEqT env U Γ (.app (.lam A b) a) (Expr.inst b a)
  | zeta {Γ : Ctx} {T v b : Expr} : DefEqT env U Γ (.letE T v b) (Expr.inst b v)
  | zetaDelta {Γ : Ctx} {i : Nat} {T v : Expr} :
      List.get? Γ i = .some (LocalDecl.mk T (.some v)) → DefEqT env U Γ (.bvar i) (Expr.liftN (i + 1) 0 v)
  | delta {Γ : Ctx} {c : Nat} {ls : List Level} {ci : ConstInfo} {v : Expr} :
      Env.find env c = .some ci → ci.value = .some v → List.length ls = ci.lparams →
      DefEqT env U Γ (.const c ls) (Expr.instL ls v)
  | proj {Γ : Ctx} {s i : Nat} {e e' : Expr} :
      DefEqT env U Γ e e' → DefEqT env U Γ (.proj s i e) (.proj s i e')
  | iota {Γ : Ctx} {c k : Nat} {ls ls' : List Level} {ci : ConstInfo} {ri : RecInfo} {rule : RecRule}
      {args cargs : List Expr} {ts ts' : List (Prod Expr Expr)} :
      Env.find env c = .some ci → ci.kind = .recursor ri → List.length ls = ci.lparams →
      List.length args = ri.nparams + ri.nmotives + ri.nminors + ri.nindices →
      findRule ri.rules k = .some rule → List.length cargs = rule.nparams + rule.nfields →
      declTypes env c ls (args ++ .cons (Expr.apps (.const k ls') cargs) .nil) = .some ts →
      declTypes env k ls' cargs = .some ts' →
      (∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → HasType env U Γ p.1 p.2) →
      DefEqT env U Γ (.app (Expr.apps (.const c ls) args) (Expr.apps (.const k ls') cargs))
        (Expr.apps (Expr.instL ls rule.rhs) (iotaArgs ri rule.nparams args cargs))
  | projIota {Γ : Ctx} {S i c np nf : Nat} {ls : List Level} {args : List Expr} {a : Expr} {ts : List (Prod Expr Expr)} {l : Level} :
      Env.ctorOf env c = .some (S, (np, nf)) → List.length args = np + nf →
      List.get? args (np + i) = .some a →
      declTypes env c ls args = .some ts →
      (∀ (i : Nat) (p : Prod Expr Expr), List.get? ts i = .some p → HasType env U Γ p.1 p.2) →
      HasType env U Γ (Expr.apps (.const S ls) (ltake np args)) (.sort l) →
      (Level.alwaysZero l = true → ∀ (p : Prod Expr Expr), List.get? ts (np + i) = .some p → HasType env U Γ p.2 (.sort .zero)) →
      DefEqT env U Γ (.proj S i (Expr.apps (.const c ls) args)) a
  | litZero {Γ : Ctx} : natStd env = true → DefEqT env U Γ (.lit 0) (.const WK.natZero .nil)
  | litSucc {Γ : Ctx} {n : Nat} :
      natStd env = true → DefEqT env U Γ (.lit (n + 1)) (.app (.const WK.natSucc .nil) (.lit n))
  | strLit {Γ : Ctx} {s : List Nat} : DefEqT env U Γ (.str s) (strExpand s)
  | quotLift {Γ : Ctx} {ls ls' : List Level} {α r β f h α' r' a : Expr} {ts ts' : List (Prod Expr Expr)} :
      quotOn env = true →
      declTypes env WK.quotLift ls
          (.cons α (.cons r (.cons β (.cons f (.cons h
            (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons a .nil)))) .nil)))))) = .some ts →
      declTypes env WK.quotMk ls' (.cons α' (.cons r' (.cons a .nil))) = .some ts' →
      (∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → HasType env U Γ p.1 p.2) →
      DefEqT env U Γ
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
      DefEqT env U Γ
        (Expr.apps (.const WK.quotInd ls)
          (.cons α (.cons r (.cons β (.cons h
            (.cons (Expr.apps (.const WK.quotMk ls') (.cons α' (.cons r' (.cons a .nil)))) .nil))))))
        (.app h a)

section
variable {env : Env} {U : Nat}

/-- `DefEqT` is a fragment of `IsDefEq`. -/
theorem DefEqT.isDefEq {Γ : Ctx} {a b : Expr} (h : DefEqT env U Γ a b) : IsDefEq env U Γ a b := by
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
  | proj _ ih => exact IsDefEq.proj ih
  | iota h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact IsDefEq.iota h1 h2 h3 h4 h5 h6 h7 h8 h9
  | projIota h1 h2 h3 h4 h5 h6 h7 => exact IsDefEq.projIota h1 h2 h3 h4 h5 h6 h7
  | litZero h => exact IsDefEq.litZero h
  | litSucc h => exact IsDefEq.litSucc h
  | strLit => exact IsDefEq.strLit
  | quotLift h h1 h2 h3 => exact IsDefEq.quotLift h h1 h2 h3
  | quotInd h h1 h2 h3 => exact IsDefEq.quotInd h h1 h2 h3

/-- Forgetting the typing premises: `DefEqT` is contained in the untyped
fragment, over the `let` values of the context. -/
theorem DefEqT.defEqU {Γ : Ctx} {a b : Expr} (h : DefEqT env U Γ a b) : DefEqU env (lctx Γ) a b := by
  induction h with
  | refl e => exact DefEqU.refl e
  | symm _ ih => exact DefEqU.symm ih
  | trans _ _ ih1 ih2 => exact DefEqU.trans ih1 ih2
  | sort h => exact DefEqU.sort h
  | const h => exact DefEqU.const h
  | app _ _ ih1 ih2 => exact DefEqU.app ih1 ih2
  | lam _ _ ih1 ih2 => exact DefEqU.lam ih1 ih2
  | pi _ _ ih1 ih2 => exact DefEqU.pi ih1 ih2
  | beta _ => exact DefEqU.beta
  | zeta => exact DefEqU.zeta
  | zetaDelta h => exact DefEqU.zetaDelta (get?_lctx _ _ _ h)
  | delta h1 h2 h3 => exact DefEqU.delta h1 h2 h3
  | proj _ ih => exact DefEqU.proj ih
  | iota h1 h2 h3 h4 h5 h6 _ _ _ => exact DefEqU.iota h1 h2 h3 h4 h5 h6
  | projIota h1 h2 h3 _ _ _ _ => exact DefEqU.projIota h1 h2 h3
  | litZero h => exact DefEqU.litZero h
  | litSucc h => exact DefEqU.litSucc h
  | strLit => exact DefEqU.strLit
  | quotLift h _ _ _ => exact DefEqU.quotLift h
  | quotInd h _ _ _ => exact DefEqU.quotInd h

/-- `DefEqT` is contained in the convertibility of parallel reduction. -/
theorem DefEqT.pconv {Γ : Ctx} {a b : Expr} (h : DefEqT env U Γ a b) : PConv env (lctx Γ) a b :=
  DefEqU.pconv (DefEqT.defEqU h)

/-- Church–Rosser for `DefEqT`: both sides reduce to a common term. -/
theorem DefEqT.church_rosser (hc : Env.Closed env) (ho : Env.Ortho env) {Γ : Ctx} {a b : Expr}
    (h : DefEqT env U Γ a b) : ∃ (d : Expr), PRedStar env (lctx Γ) a d ∧ PRedStar env (lctx Γ) b d :=
  PConv.church_rosser hc ho (DefEqT.pconv h)

/-- Π-injectivity of `DefEqT`, in every context. -/
theorem DefEqT.pi_inj (hc : Env.Closed env) (ho : Env.Ortho env) {Γ : Ctx} {A B A' B' : Expr}
    (h : DefEqT env U Γ (.pi A B) (.pi A' B')) :
    DefEqU env (lctx Γ) A A' ∧ DefEqU env (lctx (LocalDecl.mk A .none :: Γ)) B B' :=
  DefEqU.pi_inj hc ho (DefEqT.defEqU h)

/-- Sort injectivity of `DefEqT`, in every context. -/
theorem DefEqT.sort_inj (hc : Env.Closed env) (ho : Env.Ortho env) {Γ : Ctx} {l l' : Level}
    (h : DefEqT env U Γ (.sort l) (.sort l')) : Level.Equiv l l' :=
  DefEqU.sort_inj hc ho (DefEqT.defEqU h)

/-- `DefEqT` does not equate a sort with a Π-type. -/
theorem DefEqT.sort_ne_pi (hc : Env.Closed env) (ho : Env.Ortho env) {Γ : Ctx} {l : Level} {A B : Expr}
    (h : DefEqT env U Γ (.sort l) (.pi A B)) : False :=
  DefEqU.sort_ne_pi hc ho (DefEqT.defEqU h)

/-- Injectivity of inert spines (inductive types and constructors) for
`DefEqT`. Unlike `IsDefEq`, `DefEqT` has no proof irrelevance, so it
holds for constructors too. -/
theorem DefEqT.spine_inj (hc : Env.Closed env) (ho : Env.Ortho env) {Γ : Ctx} {c c' : Nat}
    (hi : Inert env c) (hi' : Inert env c') {ls ls' : List Level} {xs ys : List Expr}
    (h : DefEqT env U Γ (Expr.apps (.const c ls) xs) (Expr.apps (.const c' ls') ys)) :
    c = c' ∧ Level.Equivs ls ls' ∧ List.length xs = List.length ys ∧
      ∀ (i : Nat) (x y : Expr), List.get? xs i = .some x → List.get? ys i = .some y →
        DefEqU env (lctx Γ) x y :=
  DefEqU.spine_inj hc ho hi hi' (DefEqT.defEqU h)

/-- An inert spine is not `DefEqT` to a Π-type. -/
theorem DefEqT.spine_ne_pi (hc : Env.Closed env) (ho : Env.Ortho env) {Γ : Ctx} {c : Nat}
    (hi : Inert env c) {ls : List Level} {xs : List Expr} {A B : Expr}
    (h : DefEqT env U Γ (Expr.apps (.const c ls) xs) (.pi A B)) : False :=
  DefEqU.spine_ne_pi hc ho hi (DefEqT.defEqU h)

end

/-! ## In replayed environments, without hypotheses -/

section
variable {env : Env} {ds : List Decl} {U : Nat}

/-- In a replayed environment, an inductive type is an inert head. -/
theorem Replays.indHead_inert (hr : Replays .nil ds env) {c : Nat} (h : IndHead env c) : Inert env c := by
  obtain ⟨ci, np, ni, all, cs, r, p, hf, hk⟩ := h
  exact Replays.inert hr hf (by rw [hk]; rfl)

theorem Replays.defEqT_pi_inj (hr : Replays .nil ds env) {Γ : Ctx} {A B A' B' : Expr}
    (h : DefEqT env U Γ (.pi A B) (.pi A' B')) :
    DefEqU env (lctx Γ) A A' ∧ DefEqU env (lctx (LocalDecl.mk A .none :: Γ)) B B' :=
  DefEqT.pi_inj (Replays.closed_nil hr) (Replays.ortho_nil hr) h

theorem Replays.defEqT_sort_inj (hr : Replays .nil ds env) {Γ : Ctx} {l l' : Level}
    (h : DefEqT env U Γ (.sort l) (.sort l')) : Level.Equiv l l' :=
  DefEqT.sort_inj (Replays.closed_nil hr) (Replays.ortho_nil hr) h

theorem Replays.defEqT_sort_ne_pi (hr : Replays .nil ds env) {Γ : Ctx} {l : Level} {A B : Expr}
    (h : DefEqT env U Γ (.sort l) (.pi A B)) : False :=
  DefEqT.sort_ne_pi (Replays.closed_nil hr) (Replays.ortho_nil hr) h

/-- Spine injectivity for inductive types, as `InjWF.spine` states it,
with `DefEqU` arguments. -/
theorem Replays.defEqT_spine_inj (hr : Replays .nil ds env) {Γ : Ctx} {c c' : Nat}
    (hi : IndHead env c) (hi' : IndHead env c') {ls ls' : List Level} {xs ys : List Expr}
    (h : DefEqT env U Γ (Expr.apps (.const c ls) xs) (Expr.apps (.const c' ls') ys)) :
    c = c' ∧ Level.Equivs ls ls' ∧ List.length xs = List.length ys ∧
      ∀ (i : Nat) (x y : Expr), List.get? xs i = .some x → List.get? ys i = .some y →
        DefEqU env (lctx Γ) x y :=
  DefEqT.spine_inj (Replays.closed_nil hr) (Replays.ortho_nil hr)
    (Replays.indHead_inert hr hi) (Replays.indHead_inert hr hi') h

theorem Replays.defEqT_spine_ne_pi (hr : Replays .nil ds env) {Γ : Ctx} {c : Nat}
    (hi : IndHead env c) {ls : List Level} {xs : List Expr} {A B : Expr}
    (h : DefEqT env U Γ (Expr.apps (.const c ls) xs) (.pi A B)) : False :=
  DefEqT.spine_ne_pi (Replays.closed_nil hr) (Replays.ortho_nil hr) (Replays.indHead_inert hr hi) h

end

end Selfcheck
