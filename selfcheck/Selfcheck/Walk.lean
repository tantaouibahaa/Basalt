/-!
# Walking a constructor type is an instantiation of a part of it

When a Π-telescope `Z` does not end in a variable, instantiating its
variables (`Expr.instSeqAt`) and its universe parameters (`Expr.instL`)
never creates a Π-binder, so `instParams` and `projWalk` walk exactly the
binders of `Z`: what they return is the corresponding part of `Z`,
instantiated by the parameters and projections they substituted
(`instParams_seq`, `projWalk_seq`).
-/

import Selfcheck.InstSeq

namespace Selfcheck

namespace Expr

/-- Whether a term is a Π-type. -/
def isPi : Expr → Bool
  | .pi _ _ => true
  | _ => false

theorem instSeqAt_pi_seq : (as : List Expr) → (d : Nat) → (A b : Expr) →
    instSeqAt d as (.pi A b) = .pi (instSeqAt d as A) (instSeqAt (d + 1) as b) := by
  intro as
  induction as with
  | nil => intro d A b; rfl
  | cons a as ih =>
    intro d A b
    show instSeqAt d as (.pi (instN a (d + List.length as) A) (instN a (d + List.length as + 1) b)) =
      .pi (instSeqAt d as (instN a (d + List.length as) A)) (instSeqAt (d + 1) as (instN a (d + 1 + List.length as) b))
    rw [ih d]
    have e : d + List.length as + 1 = d + 1 + List.length as := by omega
    rw [e]

theorem instSeqAt_append : (as : List Expr) → (d : Nat) → (a W : Expr) →
    instSeqAt d (as ++ .cons a .nil) W = instN a d (instSeqAt (d + 1) as W) := by
  intro as
  induction as with
  | nil => intro d a W; rfl
  | cons b as ih =>
    intro d a W
    show instSeqAt d (as ++ .cons a .nil) (instN b (d + List.length (as ++ .cons a .nil)) W) =
      instN a d (instSeqAt (d + 1) as (instN b (d + 1 + List.length as) W))
    rw [ih d a, List.length_append]
    have e : d + (List.length as + List.length (List.cons a List.nil)) = d + 1 + List.length as := by
      show d + (List.length as + 1) = d + 1 + List.length as
      omega
    rw [e]

/-- A rigid term (neither a variable nor a Π-type) stays rigid under
instantiation. -/
theorem rigid_instN (a : Expr) (k : Nat) : (X : Expr) → isPi X = false → isBVar X = false →
    isPi (instN a k X) = false ∧ isBVar (instN a k X) = false := by
  intro X hp hb
  cases X with
  | bvar i => cases hb
  | pi A b => cases hp
  | _ => exact ⟨rfl, rfl⟩

theorem rigid_instL (ls : List Level) : (X : Expr) → isPi X = false → isBVar X = false →
    isPi (instL ls X) = false ∧ isBVar (instL ls X) = false := by
  intro X hp hb
  cases X with
  | bvar i => cases hb
  | pi A b => cases hp
  | _ => exact ⟨rfl, rfl⟩

theorem rigid_instSeqAt : (as : List Expr) → (d : Nat) → (X : Expr) → isPi X = false → isBVar X = false →
    isPi (instSeqAt d as X) = false := by
  intro as
  induction as with
  | nil => intro d X hp _; exact hp
  | cons a as ih =>
    intro d X hp hb
    obtain ⟨hp', hb'⟩ := rigid_instN a (d + List.length as) X hp hb
    exact ih d _ hp' hb'

/-- A term that is not a Π-type is its own telescope end. -/
theorem telEnd_of_not_pi : (Z : Expr) → isPi Z = false → telEnd Z = Z := by
  intro Z hp
  cases Z with
  | pi A b => cases hp
  | _ => rfl

/-- Instantiating a telescope that is not a Π-type and does not end in a
variable gives no Π-type. -/
theorem not_pi_seq (ls : List Level) (as : List Expr) (Z : Expr) (hp : isPi Z = false)
    (he : isBVar (telEnd Z) = false) : isPi (instSeqAt 0 as (instL ls Z)) = false := by
  rw [telEnd_of_not_pi Z hp] at he
  obtain ⟨hp', hb'⟩ := rigid_instL ls Z hp he
  exact rigid_instSeqAt as 0 _ hp' hb'

end Expr

theorem instParams_cons_none : (X : Expr) → Expr.isPi X = false → (p : Expr) → (ps : List Expr) →
    instParams X (.cons p ps) = .none := by
  intro X hp p ps
  cases X with
  | pi A b => cases hp
  | _ => rfl

theorem projWalk_none (S : Nat) (e : Expr) : (X : Expr) → Expr.isPi X = false → (j i : Nat) →
    projWalk S e j i X = .none := by
  intro X hp j i
  cases X with
  | pi A b => cases hp
  | _ => cases i <;> rfl

/-- `instParams` on an instantiated telescope that does not end in a
variable instantiates its first binders. -/
theorem instParams_seq {ls : List Level} : ∀ (ps as : List Expr) (Z t : Expr),
    Expr.isBVar (Expr.telEnd Z) = false →
    instParams (Expr.instSeqAt 0 as (Expr.instL ls Z)) ps = .some t →
    t = Expr.instSeqAt 0 (as ++ ps) (Expr.instL ls (Expr.telDrop (List.length ps) Z)) := by
  intro ps
  induction ps with
  | nil =>
    intro as Z t _ h
    rw [instParams_nil] at h
    cases h
    rw [List.append_nil]
    rfl
  | cons p ps ih =>
    intro as Z t he h
    cases hZ : Expr.isPi Z with
    | false =>
      rw [instParams_cons_none _ (Expr.not_pi_seq ls as Z hZ he)] at h
      cases h
    | true =>
      cases Z with
      | pi A b =>
        have h' : instParams (Expr.pi (Expr.instSeqAt 0 as (Expr.instL ls A))
            (Expr.instSeqAt 1 as (Expr.instL ls b))) (.cons p ps) = .some t := by
          rw [← Expr.instSeqAt_pi_seq]
          exact h
        have h2 : instParams (Expr.instN p 0 (Expr.instSeqAt 1 as (Expr.instL ls b))) ps = .some t := h'
        rw [← Expr.instSeqAt_append] at h2
        have r := ih (as ++ .cons p .nil) b t he h2
        rw [List.append_assoc] at r
        exact r
      | _ => cases hZ

/-- `projWalk` on an instantiated telescope that does not end in a
variable returns a binder's domain of the telescope, instantiated by the
parameters and the projections of the earlier fields. -/
theorem projWalk_seq {ls : List Level} (S : Nat) (e : Expr) : ∀ (i j : Nat) (as : List Expr) (Z T : Expr)
    (needs : List Expr), Expr.isBVar (Expr.telEnd Z) = false →
    projWalk S e j i (Expr.instSeqAt 0 as (Expr.instL ls Z)) = .some (T, needs) →
    ∃ (A B : Expr), Expr.telDrop i Z = .pi A B ∧
      T = Expr.instSeqAt 0 (as ++ Expr.projs S e j i) (Expr.instL ls A) := by
  intro i
  induction i with
  | zero =>
    intro j as Z T needs he h
    cases hZ : Expr.isPi Z with
    | false =>
      rw [projWalk_none S e _ (Expr.not_pi_seq ls as Z hZ he)] at h
      cases h
    | true =>
      cases Z with
      | pi A b =>
        have h' : projWalk S e j 0 (Expr.pi (Expr.instSeqAt 0 as (Expr.instL ls A))
            (Expr.instSeqAt 1 as (Expr.instL ls b))) = .some (T, needs) := by
          rw [← Expr.instSeqAt_pi_seq]
          exact h
        cases h'
        refine ⟨A, b, rfl, ?_⟩
        show _ = Expr.instSeqAt 0 (as ++ List.nil) (Expr.instL ls A)
        rw [List.append_nil]
      | _ => cases hZ
  | succ i ih =>
    intro j as Z T needs he h
    cases hZ : Expr.isPi Z with
    | false =>
      rw [projWalk_none S e _ (Expr.not_pi_seq ls as Z hZ he)] at h
      cases h
    | true =>
      cases Z with
      | pi A b =>
        have h' : projWalk S e j (i + 1) (Expr.pi (Expr.instSeqAt 0 as (Expr.instL ls A))
            (Expr.instSeqAt 1 as (Expr.instL ls b))) = .some (T, needs) := by
          rw [← Expr.instSeqAt_pi_seq]
          exact h
        have h2 : (match projWalk S e (j + 1) i
            (Expr.inst (Expr.instSeqAt 1 as (Expr.instL ls b)) (.proj S j e)) with
           | Option.some (T, ps) => Option.some (T, if Expr.looseBVar 0 (Expr.instSeqAt 1 as (Expr.instL ls b))
               then List.cons (Expr.instSeqAt 0 as (Expr.instL ls A)) ps else ps)
           | Option.none => Option.none) = Option.some (T, needs) := h'
        cases hw : projWalk S e (j + 1) i (Expr.inst (Expr.instSeqAt 1 as (Expr.instL ls b)) (.proj S j e)) with
        | none => rw [hw] at h2; cases h2
        | some q =>
          rw [hw] at h2
          cases h2
          have hw' : projWalk S e (j + 1) i (Expr.instSeqAt 0 (as ++ .cons (.proj S j e) .nil) (Expr.instL ls b)) =
              .some (q.1, q.2) := by
            rw [Expr.instSeqAt_append]
            exact hw
          obtain ⟨A', B', hd, hT⟩ := ih (j + 1) _ b q.1 q.2 he hw'
          refine ⟨A', B', hd, Eq.trans hT ?_⟩
          rw [List.append_assoc]
          rfl
      | _ => cases hZ

end Selfcheck
