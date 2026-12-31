/-!
# Lemmas about the checker's helper functions

Options, lists, application spines and telescopes.
-/

import Selfcheck.Checker

namespace Selfcheck

/-! ## Booleans and options -/

theorem Env.findC_eq : (env : Env) → (c : Nat) → Env.findC env c = Env.find env c := by
  intro env c
  induction env with
  | nil => rfl
  | cons p env ih =>
    unfold Env.findC
    unfold Env.find
    cases h : Nat.beq p.1 c with
    | true => rfl
    | false => exact ih

theorem band_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a
  · cases h
  · exact ⟨rfl, h⟩

theorem bor_true {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl

theorem bnot_true {a : Bool} (h : (!a) = true) : a = false := by
  cases a
  · rfl
  · cases h

theorem obind_some {α β : Type} {o : Option α} {f : α → Option β} {b : β} (h : obind o f = .some b) :
    ∃ a, o = .some a ∧ f a = .some b := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

theorem oguard_some {α : Type} {c : Bool} {x : Option α} {b : α} (h : oguard c x = .some b) :
    c = true ∧ x = .some b := by
  cases c
  · cases h
  · exact ⟨rfl, h⟩

theorem obool_true {α : Type} {o : Option α} {f : α → Bool} (h : obool o f = true) :
    ∃ a, o = .some a ∧ f a = true := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

theorem isSome_eq {α : Type} {o : Option α} (h : Option.isSome o = true) : ∃ a, o = .some a := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl⟩

theorem isNone_eq {α : Type} {o : Option α} (h : isNone o = true) : o = .none := by
  cases o with
  | none => rfl
  | some _ => cases h

theorem some_inj {α : Type} {a b : α} (h : Option.some a = Option.some b) : a = b := by
  cases h
  rfl

/-! ## Lists -/

/-- A property of the entries of two lists holds for their concatenation. -/
theorem all_append {α : Type} {P : α → Prop} : {xs ys : List α} → (∀ (i : Nat) (p : α), List.get? xs i = .some p → P p) →
    (∀ (i : Nat) (p : α), List.get? ys i = .some p → P p) → ∀ (i : Nat) (p : α), List.get? (xs ++ ys) i = .some p → P p
  | .nil, _, _, h2, i, p, h => h2 i p h
  | .cons _ _, _, h1, _, 0, p, h => h1 0 p h
  | .cons _ xs, _, h1, h2, i + 1, p, h => all_append (xs := xs) (fun j q hq => h1 (j + 1) q hq) h2 i p h

theorem lall_nth {α : Type} {p : α → Bool} : (l : List α) → lall p l = true →
    ∀ (k : Nat) (x : α), List.get? l k = .some x → p x = true := by
  intro l
  induction l with
  | nil => intro _ k x hk; cases hk
  | cons y ys ih =>
    intro h k x hk
    obtain ⟨h1, h2⟩ := band_true h
    cases k with
    | zero => cases hk; exact h1
    | succ k => exact ih h2 k x hk

theorem allIdx_nth {α : Type} {f : Nat → α → Bool} : (l : List α) → (k : Nat) → allIdx f k l = true →
    ∀ (q : Nat) (x : α), List.get? l q = .some x → f (k + q) x = true := by
  intro l
  induction l with
  | nil => intro _ _ q x hq; cases hq
  | cons y ys ih =>
    intro k h q x hq
    obtain ⟨h1, h2⟩ := band_true h
    cases q with
    | zero => cases hq; exact h1
    | succ q =>
      have := ih (k + 1) h2 q x hq
      rw [show k + (q + 1) = k + 1 + q by omega]
      exact this

theorem allIdx0_nth {α : Type} {f : Nat → α → Bool} {l : List α} (h : allIdx f 0 l = true) :
    ∀ (q : Nat) (x : α), List.get? l q = .some x → f q x = true := by
  intro q x hq
  have := allIdx_nth l 0 h q x hq
  rw [Nat.zero_add] at this
  exact this

theorem ltake_ldrop {α : Type} : (n : Nat) → (l : List α) → ltake n l ++ ldrop n l = l := by
  intro n
  induction n with
  | zero => intro l; rfl
  | succ n ih =>
    intro l
    cases l with
    | nil => rfl
    | cons x xs => exact congrArg (List.cons x) (ih xs)

theorem length_ltake {α : Type} : (n : Nat) → (l : List α) → n ≤ List.length l → List.length (ltake n l) = n := by
  intro n
  induction n with
  | zero => intro l _; rfl
  | succ n ih =>
    intro l h
    cases l with
    | nil => exact absurd h (fun h' => by cases h')
    | cons x xs =>
      show List.length (ltake n xs) + 1 = n + 1
      rw [ih xs (by simp at h; omega)]

theorem length_ldrop {α : Type} : (n : Nat) → (l : List α) → List.length (ldrop n l) = List.length l - n := by
  intro n
  induction n with
  | zero => intro l; show List.length l = List.length l - 0; omega
  | succ n ih =>
    intro l
    cases l with
    | nil => show 0 = 0 - (n + 1); omega
    | cons x xs =>
      show List.length (ldrop n xs) = List.length xs + 1 - (n + 1)
      rw [ih xs]
      omega

theorem map_map {α β γ : Type} (f : α → β) (g : β → γ) : (l : List α) →
    List.map g (List.map f l) = List.map (fun x => g (f x)) l := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons (g (f x))) ih

theorem indexOf_nth : (n : Nat) → (ns : List Nat) → (t : Nat) → indexOf n ns = .some t → List.get? ns t = .some n := by
  intro n ns
  induction ns with
  | nil => intro t h; cases h
  | cons m ms ih =>
    intro t h
    unfold indexOf at h
    by_cases hb : Nat.beq n m = true
    · rw [if_pos hb] at h
      cases h
      rw [Nat.eq_of_beq_eq_true n m hb]
      rfl
    · rw [if_neg hb] at h
      cases hi : indexOf n ms with
      | none => rw [hi] at h; cases h
      | some i =>
        rw [hi] at h
        cases h
        exact ih i hi

/-! ## Terms -/

namespace Level

theorem beq_eq : (a b : Level) → beq a b = true → a = b := by
  intro a
  induction a with
  | zero => intro b h; cases b <;> first | rfl | cases h
  | succ a ih =>
    intro b h
    cases b with
    | succ b => rw [ih b h]
    | _ => cases h
  | max a a' ih ih' =>
    intro b h
    cases b with
    | max b b' =>
      obtain ⟨h1, h2⟩ := band_true h
      rw [ih b h1, ih' b' h2]
    | _ => cases h
  | imax a a' ih ih' =>
    intro b h
    cases b with
    | imax b b' =>
      obtain ⟨h1, h2⟩ := band_true h
      rw [ih b h1, ih' b' h2]
    | _ => cases h
  | param i =>
    intro b h
    cases b with
    | param j => rw [Nat.eq_of_beq_eq_true i j h]
    | _ => cases h

end Level

theorem levelsBeq_eq : (as bs : List Level) → levelsBeq as bs = true → as = bs := by
  intro as
  induction as with
  | nil =>
    intro bs h
    cases bs with
    | nil => rfl
    | cons _ _ => cases h
  | cons a as ih =>
    intro bs h
    cases bs with
    | nil => cases h
    | cons b bs =>
      obtain ⟨h1, h2⟩ := band_true h
      rw [Level.beq_eq a b h1, ih bs h2]


theorem natsBeq_eq : (as bs : List Nat) → natsBeq as bs = true → as = bs := by
  intro as
  induction as with
  | nil =>
    intro bs h
    cases bs with
    | nil => rfl
    | cons _ _ => cases h
  | cons a as ih =>
    intro bs h
    cases bs with
    | nil => cases h
    | cons b bs =>
      obtain ⟨h1, h2⟩ := band_true h
      rw [Nat.eq_of_beq_eq_true a b h1, ih bs h2]

theorem Expr.beq_eq : (a b : Expr) → Expr.beq a b = true → a = b := by
  intro a
  induction a with
  | bvar i =>
    intro b h
    cases b with
    | bvar j => rw [Nat.eq_of_beq_eq_true i j h]
    | _ => cases h
  | sort l =>
    intro b h
    cases b with
    | sort l' => rw [Level.beq_eq l l' h]
    | _ => cases h
  | const c ls =>
    intro b h
    cases b with
    | const c' ls' =>
      obtain ⟨h1, h2⟩ := band_true h
      rw [Nat.eq_of_beq_eq_true c c' h1, levelsBeq_eq ls ls' h2]
    | _ => cases h
  | app f a ihf iha =>
    intro b h
    cases b with
    | app g b =>
      obtain ⟨h1, h2⟩ := band_true h
      rw [ihf g h1, iha b h2]
    | _ => cases h
  | lam A t ihA iht =>
    intro b h
    cases b with
    | lam B u =>
      obtain ⟨h1, h2⟩ := band_true h
      rw [ihA B h1, iht u h2]
    | _ => cases h
  | pi A t ihA iht =>
    intro b h
    cases b with
    | pi B u =>
      obtain ⟨h1, h2⟩ := band_true h
      rw [ihA B h1, iht u h2]
    | _ => cases h
  | letE T v t ihT ihv iht =>
    intro b h
    cases b with
    | letE T' v' u =>
      obtain ⟨h12, h3⟩ := band_true h
      obtain ⟨h1, h2⟩ := band_true h12
      rw [ihT T' h1, ihv v' h2, iht u h3]
    | _ => cases h
  | lit n =>
    intro b h
    cases b with
    | lit m => rw [Nat.eq_of_beq_eq_true n m h]
    | _ => cases h
  | str t =>
    intro b h
    cases b with
    | str t' => rw [natsBeq_eq t t' h]
    | _ => cases h
  | proj s i e ih =>
    intro b h
    cases b with
    | proj s' i' e' =>
      obtain ⟨h12, h3⟩ := band_true h
      obtain ⟨h1, h2⟩ := band_true h12
      rw [Nat.eq_of_beq_eq_true s s' h1, Nat.eq_of_beq_eq_true i i' h2, ih e' h3]
    | _ => cases h


namespace Expr

theorem apps_append (f : Expr) : (xs ys : List Expr) → apps f (xs ++ ys) = apps (apps f xs) ys := by
  intro xs
  induction xs generalizing f with
  | nil => intro ys; rfl
  | cons x xs ih => intro ys; exact ih (app f x) ys

theorem pis_append : (xs ys : List Expr) → (b : Expr) → pis (xs ++ ys) b = pis xs (pis ys b) := by
  intro xs
  induction xs with
  | nil => intro ys b; rfl
  | cons x xs ih => intro ys b; exact congrArg (pi x) (ih ys b)

theorem spineAux_eq : (e : Expr) → (as : List Expr) → apps (spineAux e as).1 (spineAux e as).2 = apps e as := by
  intro e
  induction e with
  | app f a ihf iha => intro as; exact ihf (.cons a as)
  | _ => intro as; rfl

theorem spine_eq (e : Expr) : apps (spine e).1 (spine e).2 = e := spineAux_eq e .nil

theorem asConst_some {e : Expr} {h : Prod Nat (List Level)} (hh : asConst e = .some h) : e = const h.1 h.2 := by
  cases e with
  | const c ls => cases hh; rfl
  | _ => cases hh

/-- `e` is `apps (const h.1 h.2) (spine e).2` when its head is a constant. -/
theorem spine_const {e : Expr} {h : Prod Nat (List Level)} (hh : asConst (spine e).1 = .some h) :
    e = apps (const h.1 h.2) (spine e).2 := by
  have := spine_eq e
  rw [asConst_some hh] at this
  exact Eq.symm this

theorem splitN_eq : (n : Nat) → (e : Expr) → (p : Prod (List Expr) Expr) → splitN n e = .some p →
    e = pis p.1 p.2 ∧ List.length p.1 = n := by
  intro n
  induction n with
  | zero => intro e p h; cases h; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro e p h
    cases e with
    | pi A B =>
      have h' : (match splitN n B with
         | .some p => .some (List.cons A p.1, p.2)
         | .none => .none) = Option.some p := h
      cases hs : splitN n B with
      | none => rw [hs] at h'; cases h'
      | some q =>
        rw [hs] at h'
        cases h'
        obtain ⟨h1, h2⟩ := ih B q hs
        constructor
        · show pi A B = pi A (pis q.1 q.2)
          rw [← h1]
        · show List.length q.1 + 1 = n + 1
          rw [h2]
    | _ => cases h

theorem splitAll_eq : (e : Expr) → e = pis (splitAll e).1 (splitAll e).2 := by
  intro e
  induction e with
  | pi A B ihA ihB =>
    show pi A B = pi A (pis (splitAll B).1 (splitAll B).2)
    rw [← ihB]
  | _ => rfl

end Expr

theorem exprsBeq_eq : (as bs : List Expr) → exprsBeq as bs = true → as = bs := by
  intro as
  induction as with
  | nil =>
    intro bs h
    cases bs with
    | nil => rfl
    | cons _ _ => cases h
  | cons a as ih =>
    intro bs h
    cases bs with
    | nil => cases h
    | cons b bs =>
      obtain ⟨h1, h2⟩ := band_true h
      rw [Expr.beq_eq a b h1, ih bs h2]

end Selfcheck
