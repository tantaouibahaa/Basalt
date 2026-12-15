/-!
# The typing judgment

Environments, local contexts, and the two judgments of Basalt's core type
theory as mutually inductive relations:

* `HasType env U Γ e T`: in environment `env`, with `U` universe
  parameters in scope, under the local context `Γ`, the term `e` has type
  `T`;
* `IsDefEq env U Γ a b`: `a` and `b` are definitionally equal.

Each rule names the place in DESIGN.md it formalizes. See
`selfcheck/README.md` for how this presentation relates to the kernel and
to Lean's and MetaCoq's presentations; the main choices are:

* **Conversion is untyped, as in MetaCoq**, except for the rules that need
  types in the kernel too (function eta, proof irrelevance): `IsDefEq`
  relates terms, not terms at a type. Beta, zeta and delta are stated for
  any terms, which is what the kernel's `whnf` does (DESIGN.md §7: it
  reduces without looking at types).
* **The conversion rule has no premise that the new type is a type.** The
  kernel never checks that the result of `whnf` on a type is a type: it
  relies on subject reduction. The rule `HasType.conv` records exactly that
  reliance; it is part of what a model (Phase 3) has to justify.
-/

import Selfcheck.Syntax

namespace Selfcheck

/-! ## Local contexts -/

/-- A local: its type, and its value if it is `let`-bound (DESIGN.md §6,
`Let`: the body is checked "with `x` as a let-bound local"). -/
structure LocalDecl where
  type : Expr
  val : Option Expr

/-- Index 0 is the innermost local, matching `bvar 0`. -/
abbrev Ctx := List LocalDecl

/-! ## Environments (DESIGN.md §5) -/

/-- What the type theory needs to know about a constant: its number of
universe parameters, its type, and its value if delta may unfold it
(definitions and theorems; not axioms or opaque constants, DESIGN.md §5). -/
structure ConstInfo where
  lparams : Nat
  type : Expr
  value : Option Expr

/-- An environment: constants by number, the most recent first. -/
abbrev Env := List (Prod Nat ConstInfo)

def Env.find : Env → Nat → Option ConstInfo
  | .nil, _ => .none
  | .cons p env, c => if Nat.beq p.1 c then .some p.2 else Env.find env c

/-! ## The judgments -/

mutual

inductive HasType (env : Env) (U : Nat) : Ctx → Expr → Expr → Prop where
  /-- A local's type, lifted over the locals introduced after it
  (DESIGN.md §4, locally nameless: the kernel's fvars). -/
  | bvar {Γ : Ctx} {i : Nat} {d : LocalDecl} :
      nth? Γ i = .some d → HasType env U Γ (.bvar i) (Expr.liftN (i + 1) 0 d.type)
  /-- `Sort l : Sort (l+1)`, for a level whose parameters are declared
  (DESIGN.md §3 non-cumulativity, §6). -/
  | sort {Γ : Ctx} {l : Level} :
      Level.wf U l = true → HasType env U Γ (.sort l) (.sort (.succ l))
  /-- A constant applied to as many well-formed levels as it has
  parameters has its type with the parameters instantiated (DESIGN.md §6,
  `Const`). -/
  | const {Γ : Ctx} {c : Nat} {ls : List Level} {ci : ConstInfo} :
      Env.find env c = .some ci → List.length ls = ci.lparams →
      Level.allWf U ls = true →
      HasType env U Γ (.const c ls) (Expr.instL ls ci.type)
  /-- Application (DESIGN.md §6, `App`). -/
  | app {Γ : Ctx} {f a A B : Expr} :
      HasType env U Γ f (.pi A B) → HasType env U Γ a A → HasType env U Γ (.app f a) (Expr.inst B a)
  /-- Abstraction: the domain is a type (DESIGN.md §6, `Lam`). -/
  | lam {Γ : Ctx} {A b B : Expr} {u : Level} :
      HasType env U Γ A (.sort u) → HasType env U (LocalDecl.mk A .none :: Γ) b B →
      HasType env U Γ (.lam A b) (.pi A B)
  /-- Function types, impredicative through `imax` (DESIGN.md §3, §6 `Pi`). -/
  | pi {Γ : Ctx} {A B : Expr} {u v : Level} :
      HasType env U Γ A (.sort u) → HasType env U (LocalDecl.mk A .none :: Γ) B (.sort v) →
      HasType env U Γ (.pi A B) (.sort (.imax u v))
  /-- `let`: the body is typed with a let-bound local, and the value is
  substituted into its type (DESIGN.md §6, `Let`). -/
  | letE {Γ : Ctx} {T v b B : Expr} {u : Level} :
      HasType env U Γ T (.sort u) → HasType env U Γ v T →
      HasType env U (LocalDecl.mk T (.some v) :: Γ) b B →
      HasType env U Γ (.letE T v b) (Expr.inst B v)
  /-- Conversion (DESIGN.md §6: "`a : A'` with `A' ≡ A`"). -/
  | conv {Γ : Ctx} {e A B : Expr} :
      HasType env U Γ e A → IsDefEq env U Γ A B → HasType env U Γ e B

inductive IsDefEq (env : Env) (U : Nat) : Ctx → Expr → Expr → Prop where
  /-- Alpha-equality (DESIGN.md §8 step 1). -/
  | refl {Γ : Ctx} (e : Expr) : IsDefEq env U Γ e e
  | symm {Γ : Ctx} {a b : Expr} : IsDefEq env U Γ a b → IsDefEq env U Γ b a
  | trans {Γ : Ctx} {a b c : Expr} :
      IsDefEq env U Γ a b → IsDefEq env U Γ b c → IsDefEq env U Γ a c
  /-- Sorts are equal when their levels are equivalent (DESIGN.md §3, §8
  step 1). -/
  | sort {Γ : Ctx} {l l' : Level} : Level.Equiv l l' → IsDefEq env U Γ (.sort l) (.sort l')
  /-- The same constant with equivalent levels (DESIGN.md §8 step 5). -/
  | const {Γ : Ctx} {c : Nat} {ls ls' : List Level} :
      Level.Equivs ls ls' →
      IsDefEq env U Γ (.const c ls) (.const c ls')
  /-- Application congruence (DESIGN.md §8 step 6). -/
  | app {Γ : Ctx} {f g a b : Expr} :
      IsDefEq env U Γ f g → IsDefEq env U Γ a b → IsDefEq env U Γ (.app f a) (.app g b)
  /-- Binder congruence, bodies compared under one local (DESIGN.md §8
  step 1). -/
  | lam {Γ : Ctx} {A A' b b' : Expr} :
      IsDefEq env U Γ A A' → IsDefEq env U (LocalDecl.mk A .none :: Γ) b b' →
      IsDefEq env U Γ (.lam A b) (.lam A' b')
  | pi {Γ : Ctx} {A A' B B' : Expr} :
      IsDefEq env U Γ A A' → IsDefEq env U (LocalDecl.mk A .none :: Γ) B B' →
      IsDefEq env U Γ (.pi A B) (.pi A' B')
  /-- Beta (DESIGN.md §7, `whnf_core`). -/
  | beta {Γ : Ctx} {A b a : Expr} : IsDefEq env U Γ (.app (.lam A b) a) (Expr.inst b a)
  /-- Zeta: `let` is its body with the value substituted (DESIGN.md §7). -/
  | zeta {Γ : Ctx} {T v b : Expr} : IsDefEq env U Γ (.letE T v b) (Expr.inst b v)
  /-- Zeta-delta: a let-bound local is its value (DESIGN.md §7). -/
  | zetaDelta {Γ : Ctx} {i : Nat} {T v : Expr} :
      nth? Γ i = .some (LocalDecl.mk T (.some v)) → IsDefEq env U Γ (.bvar i) (Expr.liftN (i + 1) 0 v)
  /-- Delta: a definition or theorem is its value, with the universe
  parameters instantiated; the level count must match (DESIGN.md §5, §7). -/
  | delta {Γ : Ctx} {c : Nat} {ls : List Level} {ci : ConstInfo} {v : Expr} :
      Env.find env c = .some ci → ci.value = .some v → List.length ls = ci.lparams →
      IsDefEq env U Γ (.const c ls) (Expr.instL ls v)
  /-- Function eta: `fun x => f x ≡ f` for `f` of a function type with
  that domain (DESIGN.md §8 step 7). -/
  | eta {Γ : Ctx} {f A B : Expr} :
      HasType env U Γ f (.pi A B) →
      IsDefEq env U Γ (.lam A (.app (Expr.liftN 1 0 f) (.bvar 0))) f
  /-- Proof irrelevance: two proofs of the same proposition are equal
  (DESIGN.md §8 step 2). -/
  | proofIrrel {Γ : Ctx} {p h h' : Expr} :
      HasType env U Γ p (.sort .zero) → HasType env U Γ h p → HasType env U Γ h' p →
      IsDefEq env U Γ h h'

end

/-! ## Declarations (EXPORT.md §5) and well-formed environments -/

/-- A declaration line: `AX`, `DEF`, `THM`, `OPQ`, with its name, number of
universe parameters, type and value. -/
inductive Decl where
  | ax (c U : Nat) (T : Expr) : Decl
  | defn (c U : Nat) (T v : Expr) : Decl
  | thm (c U : Nat) (T v : Expr) : Decl
  | opq (c U : Nat) (T v : Expr) : Decl

/-- The constant a declaration adds (DESIGN.md §5: theorems unfold, opaque
constants never do). -/
def Decl.add (env : Env) : Decl → Env
  | .ax c U T => (c, ConstInfo.mk U T .none) :: env
  | .defn c U T v => (c, ConstInfo.mk U T (.some v)) :: env
  | .thm c U T v => (c, ConstInfo.mk U T (.some v)) :: env
  | .opq c U T _ => (c, ConstInfo.mk U T .none) :: env

/-- What replay checks for each declaration (DESIGN.md §5, per-declaration
checks): the name is fresh, the type is a type, the value has the type, and
a theorem's type is a proposition. (Distinct universe parameters are
automatic: parameters are positions.) -/
inductive DeclOK (env : Env) : Decl → Prop where
  | ax {c U : Nat} {T : Expr} {u : Level} :
      Env.find env c = .none → HasType env U .nil T (.sort u) → DeclOK env (.ax c U T)
  | defn {c U : Nat} {T v : Expr} {u : Level} :
      Env.find env c = .none → HasType env U .nil T (.sort u) → HasType env U .nil v T →
      DeclOK env (.defn c U T v)
  | thm {c U : Nat} {T v : Expr} :
      Env.find env c = .none → HasType env U .nil T (.sort .zero) → HasType env U .nil v T →
      DeclOK env (.thm c U T v)
  | opq {c U : Nat} {T v : Expr} {u : Level} :
      Env.find env c = .none → HasType env U .nil T (.sort u) → HasType env U .nil v T →
      DeclOK env (.opq c U T v)

/-- Replaying a list of declarations, in order, from `env`: every
declaration is checked in the environment built by the ones before it. -/
inductive Replays : Env → List Decl → Env → Prop where
  | nil {env : Env} : Replays env .nil env
  | cons {env env' : Env} {d : Decl} {ds : List Decl} :
      DeclOK env d → Replays (Decl.add env d) ds env' → Replays env (d :: ds) env'

end Selfcheck
