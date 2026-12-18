/-!
# Checking a long file in parts

The corpus decides `accepts n .nil decls = true` by evaluation (`decide`),
and the kernel re-checks that evaluation as one declaration, within its
memory budget (DESIGN.md §7a). For a long file (the Prelude) the test
splits the declarations into parts `p₀ ++ (p₁ ++ …)` and decides each part
in the environment the parts before it build, as a separate theorem:

```lean
theorem part1 : Option.isSome (checkDecls n (envAfter n .nil p₀) p₁) = true := by decide
```

`envAfter` rebuilds that environment *without checking* the axioms,
definitions and theorems before (it only re-runs the checks of inductive
blocks and `QUOT`, whose witnesses the environment records), so no part
evaluates the proofs of the parts before it. `accepts_append` then joins
the parts into `accepts n .nil decls = true`, and `checkDecls_valid` gives
`Replays` as for any other file. Nothing here is trusted: the parts are
decided by the same checker, and `checkDecls_env` shows that `envAfter`
is the environment the checker builds.
-/

import Selfcheck.NestedSound

namespace Selfcheck

/-- The environment one declaration adds, as `checkDecl` builds it when it
accepts, without the checks for `AX`…`OPQ`. -/
def declEnv (n : Nat) (env : Env) : Decl → Env
  | .ax c U T => .cons (c, ConstInfo.mk U T .none .ax) env
  | .defn c U T v => .cons (c, ConstInfo.mk U T (.some v) .defn) env
  | .thm c U T v => .cons (c, ConstInfo.mk U T (.some v) .thm) env
  | .opq c U T _ => .cons (c, ConstInfo.mk U T .none .opq) env
  | .ind L np ts => Option.getD (checkDecl n env (.ind L np ts)) env
  | .nind L np ts rs => Option.getD (checkDecl n env (.nind L np ts rs)) env
  | .quot => Option.getD (checkDecl n env .quot) env

/-- The environment a list of declarations builds (`declEnv` in turn). -/
def envAfter (n : Nat) : Env → List Decl → Env
  | env, .nil => env
  | env, .cons d ds => envAfter n (declEnv n env d) ds

theorem checkDecl_env {n : Nat} {env env' : Env} {d : Decl} (h : checkDecl n env d = .some env') :
    env' = declEnv n env d := by
  cases d with
  | ax c U T =>
    unfold checkDecl at h
    obtain ⟨_, h⟩ := oguard_some h
    cases h
    rfl
  | defn c U T v =>
    unfold checkDecl at h
    obtain ⟨_, h⟩ := oguard_some h
    cases h
    rfl
  | thm c U T v =>
    unfold checkDecl at h
    obtain ⟨_, h⟩ := oguard_some h
    cases h
    rfl
  | opq c U T v =>
    unfold checkDecl at h
    obtain ⟨_, h⟩ := oguard_some h
    cases h
    rfl
  | ind L np ts =>
    show env' = Option.getD (checkDecl n env (.ind L np ts)) env
    rw [h]
    rfl
  | nind L np ts rs =>
    show env' = Option.getD (checkDecl n env (.nind L np ts rs)) env
    rw [h]
    rfl
  | quot =>
    show env' = Option.getD (checkDecl n env .quot) env
    rw [h]
    rfl

/-- The environment the checker builds is `envAfter`'s. -/
theorem checkDecls_env (n : Nat) : (env : Env) → (ds : List Decl) → {env' : Env} →
    checkDecls n env ds = .some env' → env' = envAfter n env ds := by
  intro env ds
  induction ds generalizing env with
  | nil => intro env' h; cases h; rfl
  | cons d ds ih =>
    intro env' h
    unfold checkDecls at h
    obtain ⟨env1, h1, h2⟩ := obind_some h
    have e := checkDecl_env h1
    rw [e] at h2
    exact ih (declEnv n env d) h2

theorem checkDecls_append (n : Nat) : (env : Env) → (ds1 ds2 : List Decl) →
    checkDecls n env (ds1 ++ ds2) = obind (checkDecls n env ds1) (fun e => checkDecls n e ds2) := by
  intro env ds1
  induction ds1 generalizing env with
  | nil => intro ds2; rfl
  | cons d ds ih =>
    intro ds2
    show obind (checkDecl n env d) (fun env' => checkDecls n env' (ds ++ ds2)) =
      obind (obind (checkDecl n env d) (fun env' => checkDecls n env' ds)) (fun e => checkDecls n e ds2)
    cases checkDecl n env d with
    | none => rfl
    | some env' => exact ih env' ds2

/-- Joining two parts: the second is decided in the environment the first
builds. -/
theorem accepts_append {n : Nat} {env : Env} {ds1 ds2 : List Decl}
    (h1 : Option.isSome (checkDecls n env ds1) = true)
    (h2 : Option.isSome (checkDecls n (envAfter n env ds1) ds2) = true) :
    Option.isSome (checkDecls n env (ds1 ++ ds2)) = true := by
  rw [checkDecls_append]
  obtain ⟨e1, he1⟩ := isSome_eq h1
  rw [he1]
  rw [← checkDecls_env n env ds1 he1] at h2
  exact h2

end Selfcheck
