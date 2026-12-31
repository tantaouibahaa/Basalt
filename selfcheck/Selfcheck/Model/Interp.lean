/-!
# Terms as sets

`interp M σ e ρ` is the set a term stands for, when its universe
parameters have the values `σ` and its bound variables the values `ρ`.
It is defined for every term, typed or not; `M` says what constants,
literals and projections stand for. `interp_liftN`, `interp_instN` and
`interp_instL` say that lifting and substitution of terms are the same
operations on values.
-/

import Selfcheck.Model.Sets
import Selfcheck.Subst
import Selfcheck.Lemmas

namespace Selfcheck.Model

universe u

/-- The meaning of the constants, at values for their universe
parameters, and of literals and projections. -/
structure Consts (T : SetTheory.{u}) where
  const : Nat → List Nat → T.V
  lit : Nat → T.V
  str : List Nat → T.V
  proj : Nat → Nat → T.V → T.V

section
variable {T : SetTheory.{u}}

/-- The values of the bound variables with a new innermost one. -/
def push (x : T.V) (ρ : Nat → T.V) : Nat → T.V
  | 0 => x
  | i + 1 => ρ i

def interp (M : Consts T) (σ : Nat → Nat) : Expr → (Nat → T.V) → T.V
  | .bvar i, ρ => ρ i
  | .sort l, _ => T.sort (Level.eval σ l)
  | .const c ls, _ => M.const c (List.map (Level.eval σ) ls)
  | .app f a, ρ => T.app (interp M σ f ρ) (interp M σ a ρ)
  | .lam A b, ρ => T.lam (interp M σ A ρ) (fun x => interp M σ b (push x ρ))
  | .pi A B, ρ => T.pi (interp M σ A ρ) (fun x => interp M σ B (push x ρ))
  | .letE _ v b, ρ => interp M σ b (push (interp M σ v ρ) ρ)
  | .lit n, _ => M.lit n
  | .str s, _ => M.str s
  | .proj s i e, ρ => M.proj s i (interp M σ e ρ)

/-- The values of the variables of a term, read from those of its lift. -/
def liftV (n k : Nat) (ρ : Nat → T.V) : Nat → T.V := fun i => if i < k then ρ i else ρ (i + n)

/-- The values of the variables of a term, read from those of an instance
with `v` for variable `k`. -/
def instV (v : T.V) (k : Nat) (ρ : Nat → T.V) : Nat → T.V := fun i => if i < k then ρ i else if i = k then v else ρ (i - 1)

theorem push_liftV (x : T.V) (n k : Nat) (ρ : Nat → T.V) : push x (liftV n k ρ) = liftV n (k + 1) (push x ρ) := by
  funext i
  cases i with
  | zero => exact (if_pos (show 0 < k + 1 by omega)).symm
  | succ i =>
    show (if i < k then ρ i else ρ (i + n)) = if i + 1 < k + 1 then ρ i else push x ρ (i + 1 + n)
    by_cases h : i < k
    · rw [if_pos h, if_pos (show i + 1 < k + 1 by omega)]
    · rw [if_neg h, if_neg (show ¬i + 1 < k + 1 by omega), Nat.add_right_comm]
      rfl

theorem push_instV (x v : T.V) (k : Nat) (ρ : Nat → T.V) : push x (instV v k ρ) = instV v (k + 1) (push x ρ) := by
  funext i
  cases i with
  | zero => exact (if_pos (show 0 < k + 1 by omega)).symm
  | succ i =>
    show (if i < k then ρ i else if i = k then v else ρ (i - 1)) =
      if i + 1 < k + 1 then ρ i else if i + 1 = k + 1 then v else push x ρ i
    by_cases h : i < k
    · rw [if_pos h, if_pos (show i + 1 < k + 1 by omega)]
    · rw [if_neg h, if_neg (show ¬i + 1 < k + 1 by omega)]
      by_cases e : i = k
      · rw [if_pos e, if_pos (congrArg Nat.succ e)]
      · rw [if_neg e, if_neg (fun e' => e (Nat.succ.inj e'))]
        cases i with
        | zero => exact absurd (show 0 < k by omega) h
        | succ j => rfl

theorem interp_liftN (M : Consts T) (σ : Nat → Nat) (n : Nat) (e : Expr) :
    ∀ (k : Nat) (ρ : Nat → T.V), interp M σ (Expr.liftN n k e) ρ = interp M σ e (liftV n k ρ) := by
  induction e with
  | bvar i =>
    intro k ρ
    show interp M σ (if i < k then .bvar i else .bvar (i + n)) ρ = if i < k then ρ i else ρ (i + n)
    by_cases h : i < k
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h]; rfl
  | sort l => intro k ρ; rfl
  | const c ls => intro k ρ; rfl
  | app f a ihf iha =>
    intro k ρ
    show T.app (interp M σ (Expr.liftN n k f) ρ) (interp M σ (Expr.liftN n k a) ρ) = _
    rw [ihf, iha]
    rfl
  | lam A b ihA ihb =>
    intro k ρ
    show T.lam (interp M σ (Expr.liftN n k A) ρ) (fun x => interp M σ (Expr.liftN n (k + 1) b) (push x ρ)) = _
    rw [ihA, show (fun x => interp M σ (Expr.liftN n (k + 1) b) (push x ρ)) = fun x => interp M σ b (push x (liftV n k ρ)) from
      funext (fun x => by rw [ihb, push_liftV])]
    rfl
  | pi A b ihA ihb =>
    intro k ρ
    show T.pi (interp M σ (Expr.liftN n k A) ρ) (fun x => interp M σ (Expr.liftN n (k + 1) b) (push x ρ)) = _
    rw [ihA, show (fun x => interp M σ (Expr.liftN n (k + 1) b) (push x ρ)) = fun x => interp M σ b (push x (liftV n k ρ)) from
      funext (fun x => by rw [ihb, push_liftV])]
    rfl
  | letE A v b _ ihv ihb =>
    intro k ρ
    show interp M σ (Expr.liftN n (k + 1) b) (push (interp M σ (Expr.liftN n k v) ρ) ρ) = _
    rw [ihb, ihv, ← push_liftV]
    rfl
  | lit m => intro k ρ; rfl
  | str s => intro k ρ; rfl
  | proj s i e ih =>
    intro k ρ
    show M.proj s i (interp M σ (Expr.liftN n k e) ρ) = _
    rw [ih]
    rfl

theorem liftV_zero (n : Nat) (ρ : Nat → T.V) : liftV n 0 ρ = fun i => ρ (i + n) :=
  funext (fun i => if_neg (fun h => absurd h (Nat.not_succ_le_zero i)))

theorem interp_instN (M : Consts T) (σ : Nat → Nat) (s : Expr) (e : Expr) :
    ∀ (k : Nat) (ρ : Nat → T.V), interp M σ (Expr.instN s k e) ρ = interp M σ e (instV (interp M σ s (fun j => ρ (j + k))) k ρ) := by
  induction e with
  | bvar i =>
    intro k ρ
    show interp M σ (if i < k then .bvar i else if i = k then Expr.liftN k 0 s else .bvar (i - 1)) ρ =
      if i < k then ρ i else if i = k then interp M σ s (fun j => ρ (j + k)) else ρ (i - 1)
    by_cases h : i < k
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h]
      by_cases e : i = k
      · rw [if_pos e, if_pos e, interp_liftN, liftV_zero]
      · rw [if_neg e, if_neg e]; rfl
  | sort l => intro k ρ; rfl
  | const c ls => intro k ρ; rfl
  | app f a ihf iha =>
    intro k ρ
    show T.app (interp M σ (Expr.instN s k f) ρ) (interp M σ (Expr.instN s k a) ρ) = _
    rw [ihf, iha]
    rfl
  | lam A b ihA ihb =>
    intro k ρ
    show T.lam (interp M σ (Expr.instN s k A) ρ) (fun x => interp M σ (Expr.instN s (k + 1) b) (push x ρ)) = _
    rw [ihA, show (fun x => interp M σ (Expr.instN s (k + 1) b) (push x ρ)) =
      fun x => interp M σ b (push x (instV (interp M σ s (fun j => ρ (j + k))) k ρ)) from
      funext (fun x => by rw [ihb, push_instV]; rfl)]
    rfl
  | pi A b ihA ihb =>
    intro k ρ
    show T.pi (interp M σ (Expr.instN s k A) ρ) (fun x => interp M σ (Expr.instN s (k + 1) b) (push x ρ)) = _
    rw [ihA, show (fun x => interp M σ (Expr.instN s (k + 1) b) (push x ρ)) =
      fun x => interp M σ b (push x (instV (interp M σ s (fun j => ρ (j + k))) k ρ)) from
      funext (fun x => by rw [ihb, push_instV]; rfl)]
    rfl
  | letE A v b _ ihv ihb =>
    intro k ρ
    show interp M σ (Expr.instN s (k + 1) b) (push (interp M σ (Expr.instN s k v) ρ) ρ) = _
    rw [ihb, ihv]
    show _ = interp M σ b (push _ (instV (interp M σ s (fun j => ρ (j + k))) k ρ))
    rw [push_instV]
    rfl
  | lit m => intro k ρ; rfl
  | str s => intro k ρ; rfl
  | proj p i e ih =>
    intro k ρ
    show M.proj p i (interp M σ (Expr.instN s k e) ρ) = _
    rw [ih]
    rfl

/-- The body of a binder at `s` is the body with `s`'s value pushed. -/
theorem interp_inst (M : Consts T) (σ : Nat → Nat) (b s : Expr) (ρ : Nat → T.V) :
    interp M σ (Expr.inst b s) ρ = interp M σ b (push (interp M σ s ρ) ρ) := by
  refine (interp_instN M σ s b 0 ρ).trans (congrArg (interp M σ b) (funext (fun i => ?_)))
  cases i with
  | zero => rfl
  | succ i => rfl

/-- The value of universe parameter `i` of a constant used at levels with
values `ls`. -/
def lv (ls : List Nat) (i : Nat) : Nat := (List.get? ls i).getD 0

theorem lv_map (σ : Nat → Nat) (ls : List Level) :
    lv (List.map (Level.eval σ) ls) = fun i => Level.eval σ ((List.get? ls i).getD .zero) := by
  funext i
  unfold lv
  rw [List.get?_map]
  cases List.get? ls i with
  | none => rfl
  | some l => rfl

theorem interp_instL (M : Consts T) (σ : Nat → Nat) (ls : List Level) (e : Expr) :
    ∀ ρ : Nat → T.V, interp M σ (Expr.instL ls e) ρ = interp M (lv (List.map (Level.eval σ) ls)) e ρ := by
  have hl : ∀ l, Level.eval σ (Level.inst ls l) = Level.eval (lv (List.map (Level.eval σ) ls)) l := fun l => by
    rw [lv_map]
    exact Level.eval_inst σ ls l
  induction e with
  | bvar i => intro ρ; rfl
  | sort l => intro ρ; exact congrArg T.sort (hl l)
  | const c us =>
    intro ρ
    show M.const c (List.map (Level.eval σ) (List.map (Level.inst ls) us)) = _
    rw [map_map]
    exact congrArg (M.const c) (congrArg (fun f => List.map f us) (funext hl))
  | app f a ihf iha =>
    intro ρ
    show T.app (interp M σ (Expr.instL ls f) ρ) (interp M σ (Expr.instL ls a) ρ) = _
    rw [ihf, iha]
    rfl
  | lam A b ihA ihb =>
    intro ρ
    show T.lam (interp M σ (Expr.instL ls A) ρ) (fun x => interp M σ (Expr.instL ls b) (push x ρ)) = _
    rw [ihA, show (fun x => interp M σ (Expr.instL ls b) (push x ρ)) = fun x => interp M _ b (push x ρ) from funext (fun x => ihb _)]
    rfl
  | pi A b ihA ihb =>
    intro ρ
    show T.pi (interp M σ (Expr.instL ls A) ρ) (fun x => interp M σ (Expr.instL ls b) (push x ρ)) = _
    rw [ihA, show (fun x => interp M σ (Expr.instL ls b) (push x ρ)) = fun x => interp M _ b (push x ρ) from funext (fun x => ihb _)]
    rfl
  | letE A v b _ ihv ihb =>
    intro ρ
    show interp M σ (Expr.instL ls b) (push (interp M σ (Expr.instL ls v) ρ) ρ) = _
    rw [ihb, ihv]
    rfl
  | lit m => intro ρ; rfl
  | str s => intro ρ; rfl
  | proj p i e ih =>
    intro ρ
    show M.proj p i (interp M σ (Expr.instL ls e) ρ) = _
    rw [ih]
    rfl

theorem eval_equivs (σ : Nat → Nat) {ls ls' : List Level} (h : Level.Equivs ls ls') :
    List.map (Level.eval σ) ls = List.map (Level.eval σ) ls' := by
  induction h with
  | nil => rfl
  | cons ha _ ih => exact (congrArg (fun x => x :: _) (ha σ)).trans (congrArg (List.cons _) ih)

end

end Selfcheck.Model
