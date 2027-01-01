/-!
# The consequences of injectivity in replayed environments

In a replayed environment the side conditions of `Unique.lean` and
`ProjIota.lean` hold (`Env.Closed`, `Env.StructShape`, `Env.StructCtor`),
so uniqueness of types and subject reduction for beta and projection
reduction need only `InjWF`. The untyped fragment `DefEqU` has every
field of `InjWF` (`DefEqU.spine_ne_pi` completes the list).
-/

import Selfcheck.ProjIota
import Selfcheck.CtorShape

namespace Selfcheck

theorem Expr.apps_ne_pi : (xs : List Expr) → (f : Expr) → (∀ (A b : Expr), f ≠ .pi A b) →
    ∀ (A b : Expr), Expr.apps f xs ≠ .pi A b := by
  intro xs
  induction xs with
  | nil => intro f hf A b; exact hf A b
  | cons x xs ih => intro f _ A b; exact ih (.app f x) (fun A b h => by cases h) A b

/-- An inert spine is not `DefEqU` to a Π-type. -/
theorem DefEqU.spine_ne_pi {env : Env} (hc : Env.Closed env) (ho : Env.Ortho env) {L : LCtx} {c : Nat}
    (hi : Inert env c) {ls : List Level} {xs : List Expr} {A B : Expr}
    (h : DefEqU env L (Expr.apps (.const c ls) xs) (.pi A B)) : False := by
  obtain ⟨d, h1, h2⟩ := PConv.church_rosser hc ho (DefEqU.pconv h)
  obtain ⟨ls1, xs1, e1, _, _⟩ := PRedStar.spine_inv hi h1
  obtain ⟨A2, B2, e2, _, _⟩ := PRedStar.pi_inv h2
  rw [e1] at e2
  exact Expr.apps_ne_pi xs1 (.const c ls1) (fun _ _ h => by cases h) A2 B2 e2

section
variable {env : Env} {ds : List Decl} {U : Nat}

/-- Uniqueness of types in a replayed environment, given `InjWF`. -/
theorem Replays.unique (hr : Replays .nil ds env) (hI : InjWF env U) {Γ : Ctx} {e T T' : Expr}
    (hΓ : CtxWF env U Γ) (h : HasType env U Γ e T) (h' : HasType env U Γ e T') : IsDefEq env U Γ T T' :=
  HasType.unique (Replays.closed_nil hr) hI (Replays.structShape hr) hΓ h h'

/-- Beta subject reduction in a replayed environment, given `InjWF`. -/
theorem Replays.beta_sr (hr : Replays .nil ds env) (hI : InjWF env U) {Γ : Ctx} (hΓ : CtxWF env U Γ)
    {A b a T : Expr} (h : HasType env U Γ (.app (.lam A b) a) T) : HasType env U Γ (Expr.inst b a) T :=
  HasType.beta_sr_inj (Replays.closed_nil hr) hI hΓ h

/-- Subject reduction for projection reduction in a replayed environment,
given `InjWF`. -/
theorem Replays.projIota_sr (hr : Replays .nil ds env) (hI : InjWF env U) {Γ : Ctx} (hΓ : CtxWF env U Γ)
    {S i c np nf : Nat} {ls : List Level} {args : List Expr} {a T : Expr}
    (hco : Env.ctorOf env c = .some (S, (np, nf))) (hlen : List.length args = np + nf)
    (ha : List.get? args (np + i) = .some a)
    (hpr : ∀ ts, declTypes env c ls args = .some ts → ∃ l,
      HasType env U Γ (Expr.apps (.const S ls) (ltake np args)) (.sort l) ∧
        (Level.alwaysZero l = true → ∀ (k : Nat) (p : Prod Expr Expr), List.get? ts (np + k) = .some p →
          HasType env U Γ p.2 (.sort .zero)))
    (h : HasType env U Γ (.proj S i (Expr.apps (.const c ls) args)) T) : HasType env U Γ a T :=
  HasType.projIota_sr (Replays.closed_nil hr) hI (Replays.structShape hr) (Replays.structCtor hr) hΓ hco hlen ha hpr h

end

end Selfcheck
