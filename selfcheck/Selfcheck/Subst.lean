/-!
# Syntactic lemmas: lifting, instantiation, universe instantiation

The operations of `Syntax.lean` and how they interact, as needed by the
metatheory of the judgment (`Weakening.lean`, `Substitution.lean`):

* `liftN n k` adds `n` to the loose bound variables `≥ k`;
* `instN s k` replaces variable `k` by `s` (lifted over the `k` binders it
  moves under) and lowers the variables above it;
* `instL ls` instantiates universe parameters;
* `closedN k e`: every loose bound variable of `e` is `< k`.

The lemmas are the usual de Bruijn algebra (lift/lift, lift/inst and
inst/inst commutation, closed terms are fixed by both), each proved by
induction on the term, plus their extension to the list functions the
typing rules use (`apps`, `iotaArgs`, `projs`, `instParams`,
`projWalk`).
-/

import Selfcheck.Typing

namespace Selfcheck

/-! ## Booleans and lists -/

theorem Nat.beq_refl' : (n : Nat) → Nat.beq n n = true := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem Nat.beq_eq_false_of_ne' (n m : Nat) (h : n ≠ m) : Nat.beq n m = false := by
  cases hb : Nat.beq n m with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true n m hb) h

theorem band_true' {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a
  · cases h
  · exact ⟨rfl, h⟩

theorem ltake_map {α β : Type} (f : α → β) : (n : Nat) → (l : List α) →
    ltake n (List.map f l) = List.map f (ltake n l) := by
  intro n
  induction n with
  | zero => intro l; rfl
  | succ n ih =>
    intro l
    cases l with
    | nil => rfl
    | cons x xs => show List.cons (f x) (ltake n (List.map f xs)) = List.cons (f x) (List.map f (ltake n xs)); rw [ih xs]

theorem ldrop_map {α β : Type} (f : α → β) : (n : Nat) → (l : List α) →
    ldrop n (List.map f l) = List.map f (ldrop n l) := by
  intro n
  induction n with
  | zero => intro l; rfl
  | succ n ih =>
    intro l
    cases l with
    | nil => rfl
    | cons x xs => exact ih xs

theorem ldrop_append {α : Type} : (xs ys : List α) → ldrop (List.length xs) (xs ++ ys) = ys := by
  intro xs
  induction xs with
  | nil => intro ys; rfl
  | cons x xs ih => intro ys; exact ih ys

theorem iotaArgs_map (f : Expr → Expr) (ri : RecInfo) (cnp : Nat) (args cargs : List Expr) :
    iotaArgs ri cnp (List.map f args) (List.map f cargs) = List.map f (iotaArgs ri cnp args cargs) := by
  show ltake _ (List.map f args) ++ ldrop cnp (List.map f cargs) = List.map f (ltake _ args ++ ldrop cnp cargs)
  rw [ltake_map, ldrop_map, List.map_append]

/-- `get?` of a mapped list, as an implication. -/
theorem get?_map_some {α β : Type} (f : α → β) {l : List α} {k : Nat} {x : α} (h : List.get? l k = .some x) :
    List.get? (List.map f l) k = .some (f x) := by
  rw [List.get?_map, h]
  rfl

/-! ## Universe instantiation of levels -/

theorem Level.inst_inst (ls ls' : List Level) : (l : Level) →
    Level.inst ls (Level.inst ls' l) = Level.inst (List.map (Level.inst ls) ls') l := by
  intro l
  induction l with
  | zero => rfl
  | succ l ih =>
    show Level.succ (Level.inst ls (Level.inst ls' l)) = Level.succ (Level.inst (List.map (Level.inst ls) ls') l)
    rw [ih]
  | max a b iha ihb =>
    show Level.max (Level.inst ls (Level.inst ls' a)) (Level.inst ls (Level.inst ls' b)) =
      Level.max (Level.inst (List.map (Level.inst ls) ls') a) (Level.inst (List.map (Level.inst ls) ls') b)
    rw [iha, ihb]
  | imax a b iha ihb =>
    show Level.imax (Level.inst ls (Level.inst ls' a)) (Level.inst ls (Level.inst ls' b)) =
      Level.imax (Level.inst (List.map (Level.inst ls) ls') a) (Level.inst (List.map (Level.inst ls) ls') b)
    rw [iha, ihb]
  | param i =>
    show Level.inst ls ((List.get? ls' i).getD .zero) = (List.get? (List.map (Level.inst ls) ls') i).getD .zero
    rw [List.get?_map]
    cases List.get? ls' i with
    | none => rfl
    | some x => rfl

theorem map_inst_inst (ls ls' : List Level) : (us : List Level) →
    List.map (Level.inst ls) (List.map (Level.inst ls') us) =
      List.map (Level.inst (List.map (Level.inst ls) ls')) us := by
  intro us
  induction us with
  | nil => rfl
  | cons u us ih =>
    show List.cons (Level.inst ls (Level.inst ls' u)) (List.map (Level.inst ls) (List.map (Level.inst ls') us)) = _
    rw [Level.inst_inst, ih] <;> rfl

namespace Expr

/-! ## Closed terms -/

/-- Every loose bound variable of the term is `< k`. -/
def closedN : Nat → Expr → Bool
  | k, bvar i => Nat.ble (i + 1) k
  | _, sort _ => true
  | _, const _ _ => true
  | k, app f a => closedN k f && closedN k a
  | k, lam A b => closedN k A && closedN (k + 1) b
  | k, pi A b => closedN k A && closedN (k + 1) b
  | k, letE T v b => closedN k T && closedN k v && closedN (k + 1) b
  | _, lit _ => true
  | _, str _ => true
  | k, proj _ _ e => closedN k e

/-! ## Unfolding on variables -/

theorem liftN_bvar_lt {n k i : Nat} (h : i < k) : liftN n k (bvar i) = bvar i := by
  show (if i < k then bvar i else bvar (i + n)) = bvar i
  rw [if_pos h]

theorem liftN_bvar_ge {n k i : Nat} (h : k ≤ i) : liftN n k (bvar i) = bvar (i + n) := by
  show (if i < k then bvar i else bvar (i + n)) = bvar (i + n)
  rw [if_neg (by omega)]

theorem instN_bvar_lt {s : Expr} {k i : Nat} (h : i < k) : instN s k (bvar i) = bvar i := by
  show (if i < k then bvar i else if i = k then liftN k 0 s else bvar (i - 1)) = bvar i
  rw [if_pos h]

theorem instN_bvar_eq (s : Expr) (k : Nat) : instN s k (bvar k) = liftN k 0 s := by
  show (if k < k then bvar k else if k = k then liftN k 0 s else bvar (k - 1)) = liftN k 0 s
  rw [if_neg (by omega), if_pos rfl]

theorem instN_bvar_gt {s : Expr} {k i : Nat} (h : k < i) : instN s k (bvar i) = bvar (i - 1) := by
  show (if i < k then bvar i else if i = k then liftN k 0 s else bvar (i - 1)) = bvar (i - 1)
  rw [if_neg (by omega), if_neg (by omega)]

theorem bvar_congr {i j : Nat} (h : i = j) : bvar i = bvar j := by rw [h]

/-! ## Lifting -/

/-- Two lifts at overlapping positions merge. -/
theorem liftN_liftN (n m : Nat) : (e : Expr) → (j k : Nat) → j ≤ k → k ≤ j + m →
    liftN n k (liftN m j e) = liftN (n + m) j e := by
  intro e
  induction e with
  | bvar i =>
    intro j k h1 h2
    by_cases h : i < j
    · rw [liftN_bvar_lt h, liftN_bvar_lt (by omega), liftN_bvar_lt h]
    · rw [liftN_bvar_ge (by omega), liftN_bvar_ge (by omega), liftN_bvar_ge (by omega)]
      exact bvar_congr (by omega)
  | sort l => intro j k _ _; rfl
  | const c us => intro j k _ _; rfl
  | app f a ihf iha =>
    intro j k h1 h2
    show app (liftN n k (liftN m j f)) (liftN n k (liftN m j a)) = _
    rw [ihf j k h1 h2, iha j k h1 h2]
    rfl
  | lam A b ihA ihb =>
    intro j k h1 h2
    show lam (liftN n k (liftN m j A)) (liftN n (k + 1) (liftN m (j + 1) b)) = _
    rw [ihA j k h1 h2, ihb (j + 1) (k + 1) (by omega) (by omega)]
    rfl
  | pi A b ihA ihb =>
    intro j k h1 h2
    show pi (liftN n k (liftN m j A)) (liftN n (k + 1) (liftN m (j + 1) b)) = _
    rw [ihA j k h1 h2, ihb (j + 1) (k + 1) (by omega) (by omega)]
    rfl
  | letE T v b ihT ihv ihb =>
    intro j k h1 h2
    show letE (liftN n k (liftN m j T)) (liftN n k (liftN m j v)) (liftN n (k + 1) (liftN m (j + 1) b)) = _
    rw [ihT j k h1 h2, ihv j k h1 h2, ihb (j + 1) (k + 1) (by omega) (by omega)]
    rfl
  | lit m => intro j k _ _; rfl
  | str t => intro j k _ _; rfl
  | proj s i e ih =>
    intro j k h1 h2
    show proj s i (liftN n k (liftN m j e)) = _
    rw [ih j k h1 h2]
    rfl

/-- Lifts at separate positions commute. -/
theorem liftN_liftN_comm (n m : Nat) : (e : Expr) → (j k : Nat) → j ≤ k →
    liftN n (k + m) (liftN m j e) = liftN m j (liftN n k e) := by
  intro e
  induction e with
  | bvar i =>
    intro j k h1
    by_cases h : i < j
    · rw [liftN_bvar_lt h, liftN_bvar_lt (by omega), liftN_bvar_lt (by omega), liftN_bvar_lt h]
    · rw [liftN_bvar_ge (by omega)]
      by_cases h' : i < k
      · rw [liftN_bvar_lt (by omega), liftN_bvar_lt h', liftN_bvar_ge (by omega)]
      · rw [liftN_bvar_ge (by omega), liftN_bvar_ge (by omega), liftN_bvar_ge (by omega)]
        exact bvar_congr (by omega)
  | sort l => intro j k _; rfl
  | const c us => intro j k _; rfl
  | app f a ihf iha =>
    intro j k h1
    show app (liftN n (k + m) (liftN m j f)) (liftN n (k + m) (liftN m j a)) = _
    rw [ihf j k h1, iha j k h1]
    rfl
  | lam A b ihA ihb =>
    intro j k h1
    show lam (liftN n (k + m) (liftN m j A)) (liftN n (k + m + 1) (liftN m (j + 1) b)) = _
    rw [Nat.add_right_comm k m 1, ihA j k h1, ihb (j + 1) (k + 1) (by omega)]
    rfl
  | pi A b ihA ihb =>
    intro j k h1
    show pi (liftN n (k + m) (liftN m j A)) (liftN n (k + m + 1) (liftN m (j + 1) b)) = _
    rw [Nat.add_right_comm k m 1, ihA j k h1, ihb (j + 1) (k + 1) (by omega)]
    rfl
  | letE T v b ihT ihv ihb =>
    intro j k h1
    show letE (liftN n (k + m) (liftN m j T)) (liftN n (k + m) (liftN m j v))
      (liftN n (k + m + 1) (liftN m (j + 1) b)) = _
    rw [Nat.add_right_comm k m 1, ihT j k h1, ihv j k h1, ihb (j + 1) (k + 1) (by omega)]
    rfl
  | lit m => intro j k _; rfl
  | str t => intro j k _; rfl
  | proj s i e ih =>
    intro j k h1
    show proj s i (liftN n (k + m) (liftN m j e)) = _
    rw [ih j k h1]
    rfl

/-! ## Instantiation -/

/-- Instantiating a variable that a lift skipped cancels the lift. -/
theorem instN_lift_cancel (s : Expr) (m : Nat) : (e : Expr) → (j k : Nat) → j ≤ k → k ≤ j + m →
    instN s k (liftN (m + 1) j e) = liftN m j e := by
  intro e
  induction e with
  | bvar i =>
    intro j k h1 h2
    by_cases h : i < j
    · rw [liftN_bvar_lt h, instN_bvar_lt (by omega), liftN_bvar_lt h]
    · rw [liftN_bvar_ge (by omega), instN_bvar_gt (by omega), liftN_bvar_ge (by omega)]
      exact bvar_congr (by omega)
  | sort l => intro j k _ _; rfl
  | const c us => intro j k _ _; rfl
  | app f a ihf iha =>
    intro j k h1 h2
    show app (instN s k (liftN (m + 1) j f)) (instN s k (liftN (m + 1) j a)) = _
    rw [ihf j k h1 h2, iha j k h1 h2]
    rfl
  | lam A b ihA ihb =>
    intro j k h1 h2
    show lam (instN s k (liftN (m + 1) j A)) (instN s (k + 1) (liftN (m + 1) (j + 1) b)) = _
    rw [ihA j k h1 h2, ihb (j + 1) (k + 1) (by omega) (by omega)]
    rfl
  | pi A b ihA ihb =>
    intro j k h1 h2
    show pi (instN s k (liftN (m + 1) j A)) (instN s (k + 1) (liftN (m + 1) (j + 1) b)) = _
    rw [ihA j k h1 h2, ihb (j + 1) (k + 1) (by omega) (by omega)]
    rfl
  | letE T v b ihT ihv ihb =>
    intro j k h1 h2
    show letE (instN s k (liftN (m + 1) j T)) (instN s k (liftN (m + 1) j v))
      (instN s (k + 1) (liftN (m + 1) (j + 1) b)) = _
    rw [ihT j k h1 h2, ihv j k h1 h2, ihb (j + 1) (k + 1) (by omega) (by omega)]
    rfl
  | lit m => intro j k _ _; rfl
  | str t => intro j k _ _; rfl
  | proj p i e ih =>
    intro j k h1 h2
    show proj p i (instN s k (liftN (m + 1) j e)) = _
    rw [ih j k h1 h2]
    rfl

/-- Lifting above an instantiated variable. -/
theorem liftN_instN (n : Nat) (s : Expr) : (e : Expr) → (j k : Nat) →
    liftN n (k + j) (instN s j e) = instN (liftN n k s) j (liftN n (k + j + 1) e) := by
  intro e
  induction e with
  | bvar i =>
    intro j k
    by_cases h : i < j
    · rw [instN_bvar_lt h, liftN_bvar_lt (by omega), liftN_bvar_lt (by omega), instN_bvar_lt h]
    · by_cases he : i = j
      · rw [he, instN_bvar_eq, liftN_bvar_lt (by omega), instN_bvar_eq, liftN_liftN_comm n j s 0 k (Nat.zero_le k)]
      · rw [instN_bvar_gt (by omega)]
        by_cases h' : i < k + j + 1
        · rw [liftN_bvar_lt (by omega), liftN_bvar_lt h', instN_bvar_gt (by omega)]
        · rw [liftN_bvar_ge (by omega), liftN_bvar_ge (by omega), instN_bvar_gt (by omega)]
          exact bvar_congr (by omega)
  | sort l => intro j k; rfl
  | const c us => intro j k; rfl
  | app f a ihf iha =>
    intro j k
    show app (liftN n (k + j) (instN s j f)) (liftN n (k + j) (instN s j a)) = _
    rw [ihf j k, iha j k]
    rfl
  | lam A b ihA ihb =>
    intro j k
    show lam (liftN n (k + j) (instN s j A)) (liftN n (k + j + 1) (instN s (j + 1) b)) = _
    rw [ihA j k, show k + j + 1 = k + (j + 1) by omega, ihb (j + 1) k]
    rfl
  | pi A b ihA ihb =>
    intro j k
    show pi (liftN n (k + j) (instN s j A)) (liftN n (k + j + 1) (instN s (j + 1) b)) = _
    rw [ihA j k, show k + j + 1 = k + (j + 1) by omega, ihb (j + 1) k]
    rfl
  | letE T v b ihT ihv ihb =>
    intro j k
    show letE (liftN n (k + j) (instN s j T)) (liftN n (k + j) (instN s j v))
      (liftN n (k + j + 1) (instN s (j + 1) b)) = _
    rw [ihT j k, ihv j k, show k + j + 1 = k + (j + 1) by omega, ihb (j + 1) k]
    rfl
  | lit m => intro j k; rfl
  | str t => intro j k; rfl
  | proj p i e ih =>
    intro j k
    show proj p i (liftN n (k + j) (instN s j e)) = _
    rw [ih j k]
    rfl

/-- Instantiating above a lift. -/
theorem instN_liftN_comm (s : Expr) (m : Nat) : (e : Expr) → (j k : Nat) → j ≤ k →
    instN s (k + m) (liftN m j e) = liftN m j (instN s k e) := by
  intro e
  induction e with
  | bvar i =>
    intro j k h1
    by_cases h : i < j
    · rw [liftN_bvar_lt h, instN_bvar_lt (by omega), instN_bvar_lt (by omega), liftN_bvar_lt h]
    · rw [liftN_bvar_ge (by omega)]
      by_cases h' : i < k
      · rw [instN_bvar_lt (by omega), instN_bvar_lt h', liftN_bvar_ge (by omega)]
      · by_cases he : i = k
        · rw [he, instN_bvar_eq, instN_bvar_eq, liftN_liftN m k s 0 j (Nat.zero_le j) (by omega),
            Nat.add_comm m k]
        · rw [instN_bvar_gt (by omega), instN_bvar_gt (by omega), liftN_bvar_ge (by omega)]
          exact bvar_congr (by omega)
  | sort l => intro j k _; rfl
  | const c us => intro j k _; rfl
  | app f a ihf iha =>
    intro j k h1
    show app (instN s (k + m) (liftN m j f)) (instN s (k + m) (liftN m j a)) = _
    rw [ihf j k h1, iha j k h1]
    rfl
  | lam A b ihA ihb =>
    intro j k h1
    show lam (instN s (k + m) (liftN m j A)) (instN s (k + m + 1) (liftN m (j + 1) b)) = _
    rw [Nat.add_right_comm k m 1, ihA j k h1, ihb (j + 1) (k + 1) (by omega)]
    rfl
  | pi A b ihA ihb =>
    intro j k h1
    show pi (instN s (k + m) (liftN m j A)) (instN s (k + m + 1) (liftN m (j + 1) b)) = _
    rw [Nat.add_right_comm k m 1, ihA j k h1, ihb (j + 1) (k + 1) (by omega)]
    rfl
  | letE T v b ihT ihv ihb =>
    intro j k h1
    show letE (instN s (k + m) (liftN m j T)) (instN s (k + m) (liftN m j v))
      (instN s (k + m + 1) (liftN m (j + 1) b)) = _
    rw [Nat.add_right_comm k m 1, ihT j k h1, ihv j k h1, ihb (j + 1) (k + 1) (by omega)]
    rfl
  | lit m => intro j k _; rfl
  | str t => intro j k _; rfl
  | proj p i e ih =>
    intro j k h1
    show proj p i (instN s (k + m) (liftN m j e)) = _
    rw [ih j k h1]
    rfl

/-- Two instantiations commute (the substitution lemma of the untyped
calculus). -/
theorem instN_instN (s t : Expr) : (e : Expr) → (j k : Nat) →
    instN s (k + j) (instN t j e) = instN (instN s k t) j (instN s (k + j + 1) e) := by
  intro e
  induction e with
  | bvar i =>
    intro j k
    by_cases h : i < j
    · rw [instN_bvar_lt h, instN_bvar_lt (by omega), instN_bvar_lt (by omega), instN_bvar_lt h]
    · by_cases he : i = j
      · rw [he, instN_bvar_eq, instN_bvar_lt (by omega), instN_bvar_eq,
          instN_liftN_comm s j t 0 k (Nat.zero_le k)]
      · rw [instN_bvar_gt (by omega)]
        by_cases h' : i < k + j + 1
        · rw [instN_bvar_lt (by omega), instN_bvar_lt h', instN_bvar_gt (by omega)]
        · by_cases he' : i = k + j + 1
          · rw [he', show k + j + 1 - 1 = k + j by omega, instN_bvar_eq, instN_bvar_eq,
              instN_lift_cancel (instN s k t) (k + j) s 0 j (Nat.zero_le j) (by omega)]
          · rw [instN_bvar_gt (by omega), instN_bvar_gt (by omega), instN_bvar_gt (by omega)]
  | sort l => intro j k; rfl
  | const c us => intro j k; rfl
  | app f a ihf iha =>
    intro j k
    show app (instN s (k + j) (instN t j f)) (instN s (k + j) (instN t j a)) = _
    rw [ihf j k, iha j k]
    rfl
  | lam A b ihA ihb =>
    intro j k
    show lam (instN s (k + j) (instN t j A)) (instN s (k + j + 1) (instN t (j + 1) b)) = _
    rw [ihA j k, show k + j + 1 = k + (j + 1) by omega, ihb (j + 1) k]
    rfl
  | pi A b ihA ihb =>
    intro j k
    show pi (instN s (k + j) (instN t j A)) (instN s (k + j + 1) (instN t (j + 1) b)) = _
    rw [ihA j k, show k + j + 1 = k + (j + 1) by omega, ihb (j + 1) k]
    rfl
  | letE T v b ihT ihv ihb =>
    intro j k
    show letE (instN s (k + j) (instN t j T)) (instN s (k + j) (instN t j v))
      (instN s (k + j + 1) (instN t (j + 1) b)) = _
    rw [ihT j k, ihv j k, show k + j + 1 = k + (j + 1) by omega, ihb (j + 1) k]
    rfl
  | lit m => intro j k; rfl
  | str t => intro j k; rfl
  | proj p i e ih =>
    intro j k
    show proj p i (instN s (k + j) (instN t j e)) = _
    rw [ih j k]
    rfl

/-! ## Closed terms are fixed -/

theorem closedN_mono : (e : Expr) → (k j : Nat) → closedN k e = true → k ≤ j → closedN j e = true := by
  intro e
  induction e with
  | bvar i =>
    intro k j h hk
    exact Nat.ble_eq_true_of_le (i + 1) j (Nat.le_trans (Nat.le_of_ble_eq_true (i + 1) k h) hk)
  | sort l => intro k j _ _; rfl
  | const c us => intro k j _ _; rfl
  | app f a ihf iha =>
    intro k j h hk
    have h' : (closedN k f && closedN k a) = true := h
    obtain ⟨h1, h2⟩ := band_true' h'
    show (closedN j f && closedN j a) = true
    rw [ihf k j h1 hk, iha k j h2 hk]
    rfl
  | lam A b ihA ihb =>
    intro k j h hk
    have h' : (closedN k A && closedN (k + 1) b) = true := h
    obtain ⟨h1, h2⟩ := band_true' h'
    show (closedN j A && closedN (j + 1) b) = true
    rw [ihA k j h1 hk, ihb (k + 1) (j + 1) h2 (by omega)]
    rfl
  | pi A b ihA ihb =>
    intro k j h hk
    have h' : (closedN k A && closedN (k + 1) b) = true := h
    obtain ⟨h1, h2⟩ := band_true' h'
    show (closedN j A && closedN (j + 1) b) = true
    rw [ihA k j h1 hk, ihb (k + 1) (j + 1) h2 (by omega)]
    rfl
  | letE T v b ihT ihv ihb =>
    intro k j h hk
    have h' : (closedN k T && closedN k v && closedN (k + 1) b) = true := h
    obtain ⟨h12, h3⟩ := band_true' h'
    obtain ⟨h1, h2⟩ := band_true' h12
    show (closedN j T && closedN j v && closedN (j + 1) b) = true
    rw [ihT k j h1 hk, ihv k j h2 hk, ihb (k + 1) (j + 1) h3 (by omega)]
    rfl
  | lit m => intro k j _ _; rfl
  | str t => intro k j _ _; rfl
  | proj p i e ih => intro k j h hk; exact ih k j h hk

theorem liftN_closed (n : Nat) : (e : Expr) → (k j : Nat) → closedN k e = true → k ≤ j → liftN n j e = e := by
  intro e
  induction e with
  | bvar i =>
    intro k j h hk
    exact liftN_bvar_lt (Nat.le_trans (Nat.le_of_ble_eq_true (i + 1) k h) hk)
  | sort l => intro k j _ _; rfl
  | const c us => intro k j _ _; rfl
  | app f a ihf iha =>
    intro k j h hk
    have h' : (closedN k f && closedN k a) = true := h
    obtain ⟨h1, h2⟩ := band_true' h'
    show app (liftN n j f) (liftN n j a) = _
    rw [ihf k j h1 hk, iha k j h2 hk]
  | lam A b ihA ihb =>
    intro k j h hk
    have h' : (closedN k A && closedN (k + 1) b) = true := h
    obtain ⟨h1, h2⟩ := band_true' h'
    show lam (liftN n j A) (liftN n (j + 1) b) = _
    rw [ihA k j h1 hk, ihb (k + 1) (j + 1) h2 (by omega)]
  | pi A b ihA ihb =>
    intro k j h hk
    have h' : (closedN k A && closedN (k + 1) b) = true := h
    obtain ⟨h1, h2⟩ := band_true' h'
    show pi (liftN n j A) (liftN n (j + 1) b) = _
    rw [ihA k j h1 hk, ihb (k + 1) (j + 1) h2 (by omega)]
  | letE T v b ihT ihv ihb =>
    intro k j h hk
    have h' : (closedN k T && closedN k v && closedN (k + 1) b) = true := h
    obtain ⟨h12, h3⟩ := band_true' h'
    obtain ⟨h1, h2⟩ := band_true' h12
    show letE (liftN n j T) (liftN n j v) (liftN n (j + 1) b) = _
    rw [ihT k j h1 hk, ihv k j h2 hk, ihb (k + 1) (j + 1) h3 (by omega)]
  | lit m => intro k j _ _; rfl
  | str t => intro k j _ _; rfl
  | proj p i e ih => intro k j h hk; show proj p i (liftN n j e) = _; rw [ih k j h hk]

theorem instN_closed (s : Expr) : (e : Expr) → (k j : Nat) → closedN k e = true → k ≤ j → instN s j e = e := by
  intro e
  induction e with
  | bvar i =>
    intro k j h hk
    exact instN_bvar_lt (Nat.le_trans (Nat.le_of_ble_eq_true (i + 1) k h) hk)
  | sort l => intro k j _ _; rfl
  | const c us => intro k j _ _; rfl
  | app f a ihf iha =>
    intro k j h hk
    have h' : (closedN k f && closedN k a) = true := h
    obtain ⟨h1, h2⟩ := band_true' h'
    show app (instN s j f) (instN s j a) = _
    rw [ihf k j h1 hk, iha k j h2 hk]
  | lam A b ihA ihb =>
    intro k j h hk
    have h' : (closedN k A && closedN (k + 1) b) = true := h
    obtain ⟨h1, h2⟩ := band_true' h'
    show lam (instN s j A) (instN s (j + 1) b) = _
    rw [ihA k j h1 hk, ihb (k + 1) (j + 1) h2 (by omega)]
  | pi A b ihA ihb =>
    intro k j h hk
    have h' : (closedN k A && closedN (k + 1) b) = true := h
    obtain ⟨h1, h2⟩ := band_true' h'
    show pi (instN s j A) (instN s (j + 1) b) = _
    rw [ihA k j h1 hk, ihb (k + 1) (j + 1) h2 (by omega)]
  | letE T v b ihT ihv ihb =>
    intro k j h hk
    have h' : (closedN k T && closedN k v && closedN (k + 1) b) = true := h
    obtain ⟨h12, h3⟩ := band_true' h'
    obtain ⟨h1, h2⟩ := band_true' h12
    show letE (instN s j T) (instN s j v) (instN s (j + 1) b) = _
    rw [ihT k j h1 hk, ihv k j h2 hk, ihb (k + 1) (j + 1) h3 (by omega)]
  | lit m => intro k j _ _; rfl
  | str t => intro k j _ _; rfl
  | proj p i e ih => intro k j h hk; show proj p i (instN s j e) = _; rw [ih k j h hk]

theorem closedN_instL (ls : List Level) : (e : Expr) → (k : Nat) → closedN k (instL ls e) = closedN k e := by
  intro e
  induction e with
  | bvar i => intro k; rfl
  | sort l => intro k; rfl
  | const c us => intro k; rfl
  | app f a ihf iha => intro k; show (closedN k (instL ls f) && closedN k (instL ls a)) = _; rw [ihf, iha]; rfl
  | lam A b ihA ihb =>
    intro k; show (closedN k (instL ls A) && closedN (k + 1) (instL ls b)) = _; rw [ihA, ihb]; rfl
  | pi A b ihA ihb =>
    intro k; show (closedN k (instL ls A) && closedN (k + 1) (instL ls b)) = _; rw [ihA, ihb]; rfl
  | letE T v b ihT ihv ihb =>
    intro k
    show (closedN k (instL ls T) && closedN k (instL ls v) && closedN (k + 1) (instL ls b)) = _
    rw [ihT, ihv, ihb]
    rfl
  | lit m => intro k; rfl
  | str t => intro k; rfl
  | proj p i e ih => intro k; exact ih k

/-! ## Universe instantiation of terms -/

theorem instL_instL (ls ls' : List Level) : (e : Expr) →
    instL ls (instL ls' e) = instL (List.map (Level.inst ls) ls') e := by
  intro e
  induction e with
  | bvar i => rfl
  | sort l => show sort (Level.inst ls (Level.inst ls' l)) = _; rw [Level.inst_inst] <;> rfl
  | const c us => show const c (List.map (Level.inst ls) (List.map (Level.inst ls') us)) = _; rw [map_inst_inst] <;> rfl
  | app f a ihf iha => show app (instL ls (instL ls' f)) (instL ls (instL ls' a)) = _; rw [ihf, iha] <;> rfl
  | lam A b ihA ihb => show lam (instL ls (instL ls' A)) (instL ls (instL ls' b)) = _; rw [ihA, ihb] <;> rfl
  | pi A b ihA ihb => show pi (instL ls (instL ls' A)) (instL ls (instL ls' b)) = _; rw [ihA, ihb] <;> rfl
  | letE T v b ihT ihv ihb =>
    show letE (instL ls (instL ls' T)) (instL ls (instL ls' v)) (instL ls (instL ls' b)) = _
    rw [ihT, ihv, ihb] <;> rfl
  | lit n => rfl
  | str t => rfl
  | proj s i e ih => show proj s i (instL ls (instL ls' e)) = _; rw [ih] <;> rfl

theorem instL_liftN (ls : List Level) (n : Nat) : (e : Expr) → (k : Nat) →
    instL ls (liftN n k e) = liftN n k (instL ls e) := by
  intro e
  induction e with
  | bvar i =>
    intro k
    show instL ls (if i < k then bvar i else bvar (i + n)) = (if i < k then bvar i else bvar (i + n))
    by_cases h : i < k
    · rw [if_pos h]; rfl
    · rw [if_neg h]; rfl
  | sort l => intro k; rfl
  | const c us => intro k; rfl
  | app f a ihf iha => intro k; show app (instL ls (liftN n k f)) (instL ls (liftN n k a)) = _; rw [ihf, iha]; rfl
  | lam A b ihA ihb =>
    intro k
    show lam (instL ls (liftN n k A)) (instL ls (liftN n (k + 1) b)) = _
    rw [ihA, ihb]
    rfl
  | pi A b ihA ihb =>
    intro k
    show pi (instL ls (liftN n k A)) (instL ls (liftN n (k + 1) b)) = _
    rw [ihA, ihb]
    rfl
  | letE T v b ihT ihv ihb =>
    intro k
    show letE (instL ls (liftN n k T)) (instL ls (liftN n k v)) (instL ls (liftN n (k + 1) b)) = _
    rw [ihT, ihv, ihb]
    rfl
  | lit m => intro k; rfl
  | str t => intro k; rfl
  | proj s i e ih => intro k; show proj s i (instL ls (liftN n k e)) = _; rw [ih]; rfl

theorem instL_instN (ls : List Level) (s : Expr) : (e : Expr) → (k : Nat) →
    instL ls (instN s k e) = instN (instL ls s) k (instL ls e) := by
  intro e
  induction e with
  | bvar i =>
    intro k
    show instL ls (if i < k then bvar i else if i = k then liftN k 0 s else bvar (i - 1)) =
      (if i < k then bvar i else if i = k then liftN k 0 (instL ls s) else bvar (i - 1))
    by_cases h : i < k
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h]
      by_cases h' : i = k
      · rw [if_pos h', if_pos h', instL_liftN]
      · rw [if_neg h', if_neg h']; rfl
  | sort l => intro k; rfl
  | const c us => intro k; rfl
  | app f a ihf iha => intro k; show app (instL ls (instN s k f)) (instL ls (instN s k a)) = _; rw [ihf, iha]; rfl
  | lam A b ihA ihb =>
    intro k
    show lam (instL ls (instN s k A)) (instL ls (instN s (k + 1) b)) = _
    rw [ihA, ihb]
    rfl
  | pi A b ihA ihb =>
    intro k
    show pi (instL ls (instN s k A)) (instL ls (instN s (k + 1) b)) = _
    rw [ihA, ihb]
    rfl
  | letE T v b ihT ihv ihb =>
    intro k
    show letE (instL ls (instN s k T)) (instL ls (instN s k v)) (instL ls (instN s (k + 1) b)) = _
    rw [ihT, ihv, ihb]
    rfl
  | lit m => intro k; rfl
  | str t => intro k; rfl
  | proj p i e ih => intro k; show proj p i (instL ls (instN s k e)) = _; rw [ih]; rfl

/-! ## Spines and lists -/

theorem liftN_apps (n k : Nat) : (f : Expr) → (xs : List Expr) →
    liftN n k (apps f xs) = apps (liftN n k f) (List.map (liftN n k) xs) := by
  intro f xs
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (app f x)

theorem instL_apps (ls : List Level) : (f : Expr) → (xs : List Expr) →
    instL ls (apps f xs) = apps (instL ls f) (List.map (instL ls) xs) := by
  intro f xs
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (app f x)

theorem instN_apps (s : Expr) (k : Nat) : (f : Expr) → (xs : List Expr) →
    instN s k (apps f xs) = apps (instN s k f) (List.map (instN s k) xs) := by
  intro f xs
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (app f x)

theorem projs_map (F : Expr → Expr) (hF : ∀ (s i : Nat) (e : Expr), F (proj s i e) = proj s i (F e))
    (S : Nat) (t : Expr) : (k nf : Nat) → List.map F (projs S t k nf) = projs S (F t) k nf := by
  intro k nf
  induction nf generalizing k with
  | zero => rfl
  | succ nf ih =>
    show List.cons (F (proj S k t)) (List.map F (projs S t (k + 1) nf)) = List.cons (proj S k (F t)) (projs S (F t) (k + 1) nf)
    rw [hF, ih (k + 1)]

/-! ## Loose bound variables -/

theorem bor_congr {a b c d : Bool} (h1 : a = c) (h2 : b = d) : (a || b) = (c || d) := by rw [h1, h2]

/-- A lift above `j` does not change whether `j` occurs. -/
theorem looseBVar_liftN_lt (n : Nat) : (e : Expr) → (j k : Nat) → j < k → looseBVar j (liftN n k e) = looseBVar j e := by
  intro e
  induction e with
  | bvar i =>
    intro j k h
    by_cases hi : i < k
    · rw [liftN_bvar_lt hi]
    · rw [liftN_bvar_ge (by omega)]
      show Nat.beq (i + n) j = Nat.beq i j
      rw [Nat.beq_eq_false_of_ne' (i + n) j (by omega), Nat.beq_eq_false_of_ne' i j (by omega)]
  | sort l => intro j k _; rfl
  | const c us => intro j k _; rfl
  | app f a ihf iha => intro j k h; exact bor_congr (ihf j k h) (iha j k h)
  | lam A b ihA ihb => intro j k h; exact bor_congr (ihA j k h) (ihb (j + 1) (k + 1) (by omega))
  | pi A b ihA ihb => intro j k h; exact bor_congr (ihA j k h) (ihb (j + 1) (k + 1) (by omega))
  | letE T v b ihT ihv ihb =>
    intro j k h; exact bor_congr (bor_congr (ihT j k h) (ihv j k h)) (ihb (j + 1) (k + 1) (by omega))
  | lit m => intro j k _; rfl
  | str t => intro j k _; rfl
  | proj p i e ih => intro j k h; exact ih j k h

/-- A lift by `n` at `k` leaves no variable in `[k, k + n)`. -/
theorem looseBVar_liftN_mid (n : Nat) : (e : Expr) → (j k : Nat) → k ≤ j → j < k + n → looseBVar j (liftN n k e) = false := by
  intro e
  induction e with
  | bvar i =>
    intro j k h1 h2
    by_cases hi : i < k
    · rw [liftN_bvar_lt hi]
      exact Nat.beq_eq_false_of_ne' i j (by omega)
    · rw [liftN_bvar_ge (by omega)]
      exact Nat.beq_eq_false_of_ne' (i + n) j (by omega)
  | sort l => intro j k _ _; rfl
  | const c us => intro j k _ _; rfl
  | app f a ihf iha =>
    intro j k h1 h2
    show (looseBVar j (liftN n k f) || looseBVar j (liftN n k a)) = false
    rw [ihf j k h1 h2, iha j k h1 h2]
    rfl
  | lam A b ihA ihb =>
    intro j k h1 h2
    show (looseBVar j (liftN n k A) || looseBVar (j + 1) (liftN n (k + 1) b)) = false
    rw [ihA j k h1 h2, ihb (j + 1) (k + 1) (by omega) (by omega)]
    rfl
  | pi A b ihA ihb =>
    intro j k h1 h2
    show (looseBVar j (liftN n k A) || looseBVar (j + 1) (liftN n (k + 1) b)) = false
    rw [ihA j k h1 h2, ihb (j + 1) (k + 1) (by omega) (by omega)]
    rfl
  | letE T v b ihT ihv ihb =>
    intro j k h1 h2
    show (looseBVar j (liftN n k T) || looseBVar j (liftN n k v) || looseBVar (j + 1) (liftN n (k + 1) b)) = false
    rw [ihT j k h1 h2, ihv j k h1 h2, ihb (j + 1) (k + 1) (by omega) (by omega)]
    rfl
  | lit m => intro j k _ _; rfl
  | str t => intro j k _ _; rfl
  | proj p i e ih => intro j k h1 h2; exact ih j k h1 h2

/-- Instantiating a variable above `j` does not change whether `j` occurs. -/
theorem looseBVar_instN_lt (s : Expr) : (e : Expr) → (j k : Nat) → j < k → looseBVar j (instN s k e) = looseBVar j e := by
  intro e
  induction e with
  | bvar i =>
    intro j k h
    by_cases hi : i < k
    · rw [instN_bvar_lt hi]
    · by_cases he : i = k
      · rw [he, instN_bvar_eq, looseBVar_liftN_mid k s j 0 (Nat.zero_le j) (by omega)]
        exact Eq.symm (Nat.beq_eq_false_of_ne' k j (by omega))
      · rw [instN_bvar_gt (by omega)]
        show Nat.beq (i - 1) j = Nat.beq i j
        rw [Nat.beq_eq_false_of_ne' (i - 1) j (by omega), Nat.beq_eq_false_of_ne' i j (by omega)]
  | sort l => intro j k _; rfl
  | const c us => intro j k _; rfl
  | app f a ihf iha => intro j k h; exact bor_congr (ihf j k h) (iha j k h)
  | lam A b ihA ihb => intro j k h; exact bor_congr (ihA j k h) (ihb (j + 1) (k + 1) (by omega))
  | pi A b ihA ihb => intro j k h; exact bor_congr (ihA j k h) (ihb (j + 1) (k + 1) (by omega))
  | letE T v b ihT ihv ihb =>
    intro j k h; exact bor_congr (bor_congr (ihT j k h) (ihv j k h)) (ihb (j + 1) (k + 1) (by omega))
  | lit m => intro j k _; rfl
  | str t => intro j k _; rfl
  | proj p i e ih => intro j k h; exact ih j k h

theorem looseBVar_instL (ls : List Level) : (e : Expr) → (j : Nat) → looseBVar j (instL ls e) = looseBVar j e := by
  intro e
  induction e with
  | bvar i => intro j; rfl
  | sort l => intro j; rfl
  | const c us => intro j; rfl
  | app f a ihf iha => intro j; exact bor_congr (ihf j) (iha j)
  | lam A b ihA ihb => intro j; exact bor_congr (ihA j) (ihb (j + 1))
  | pi A b ihA ihb => intro j; exact bor_congr (ihA j) (ihb (j + 1))
  | letE T v b ihT ihv ihb => intro j; exact bor_congr (bor_congr (ihT j) (ihv j)) (ihb (j + 1))
  | lit m => intro j; rfl
  | str t => intro j; rfl
  | proj p i e ih => intro j; exact ih j

end Expr

/-! ## Parameters and projections under a substitution

`instParams` and `projWalk` (the `proj` rule) commute with any operation
`F k` that commutes with `pi`, `proj` and instantiation of the outermost
variable, and preserves whether variable 0 occurs under one binder:
lifting, instantiation and universe instantiation all do. -/

/-- The properties of `F k` that `instParams` needs. -/
structure SubstOp (F : Nat → Expr → Expr) (k : Nat) : Prop where
  pi : ∀ (A b : Expr), F k (.pi A b) = .pi (F k A) (F (k + 1) b)
  inst : ∀ (b a : Expr), F k (Expr.inst b a) = Expr.inst (F (k + 1) b) (F k a)
  proj : ∀ (s i : Nat) (e : Expr), F k (.proj s i e) = .proj s i (F k e)
  loose : ∀ (b : Expr), Expr.looseBVar 0 (F (k + 1) b) = Expr.looseBVar 0 b

theorem instParams_nil (t : Expr) : instParams t .nil = .some t := by
  cases t <;> rfl

theorem instParams_subst {F : Nat → Expr → Expr} {k : Nat} (hF : SubstOp F k) :
    (ps : List Expr) → (t t' : Expr) → instParams t ps = .some t' →
    instParams (F k t) (List.map (F k) ps) = .some (F k t') := by
  intro ps
  induction ps with
  | nil =>
    intro t t' h
    rw [instParams_nil] at h
    cases h
    exact instParams_nil _
  | cons a as ih =>
    intro t t' h
    cases t with
    | pi A b =>
      rw [hF.pi]
      show instParams (Expr.inst (F (k + 1) b) (F k a)) (List.map (F k) as) = _
      rw [← hF.inst]
      exact ih (Expr.inst b a) t' h
    | _ => cases h

theorem projWalk_subst {F : Nat → Expr → Expr} {k : Nat} (hF : SubstOp F k) (S : Nat) (e : Expr) :
    (i j : Nat) → (t T : Expr) → (ns : List Expr) → projWalk S e j i t = .some (T, ns) →
    projWalk S (F k e) j i (F k t) = .some (F k T, List.map (F k) ns) := by
  intro i
  induction i with
  | zero =>
    intro j t T ns h
    cases t with
    | pi A b =>
      cases h
      rw [hF.pi]
      rfl
    | _ => cases h
  | succ i ih =>
    intro j t T ns h
    cases t with
    | pi A b =>
      have h' : (match projWalk S e (j + 1) i (Expr.inst b (.proj S j e)) with
         | Option.some (T, ps) => Option.some (T, if Expr.looseBVar 0 b then List.cons A ps else ps)
         | Option.none => Option.none) = Option.some (T, ns) := h
      rw [hF.pi]
      show (match projWalk S (F k e) (j + 1) i (Expr.inst (F (k + 1) b) (.proj S j (F k e))) with
         | Option.some (T, ps) => Option.some (T, if Expr.looseBVar 0 (F (k + 1) b) then List.cons (F k A) ps else ps)
         | Option.none => Option.none) = Option.some (F k T, List.map (F k) ns)
      rw [← hF.proj, ← hF.inst, hF.loose]
      cases hw : projWalk S e (j + 1) i (Expr.inst b (.proj S j e)) with
      | none => rw [hw] at h'; cases h'
      | some p =>
        rw [hw] at h'
        cases h'
        rw [ih (j + 1) _ p.1 p.2 hw]
        cases Expr.looseBVar 0 b <;> rfl
    | _ => cases h

/-- `f` on both components: an argument and its declared type. -/
def onPair (f : Expr → Expr) (p : Prod Expr Expr) : Prod Expr Expr := (f p.1, f p.2)

theorem argTypes_nil (T : Expr) : argTypes T .nil = .some .nil := by
  cases T <;> rfl

theorem argTypes_subst {F : Nat → Expr → Expr} {k : Nat} (hF : SubstOp F k) :
    (as : List Expr) → (T : Expr) → (ts : List (Prod Expr Expr)) → argTypes T as = .some ts →
    argTypes (F k T) (List.map (F k) as) = .some (List.map (onPair (F k)) ts) := by
  intro as
  induction as with
  | nil =>
    intro T ts h
    rw [argTypes_nil] at h
    cases h
    exact argTypes_nil _
  | cons a as ih =>
    intro T ts h
    cases T with
    | pi A b =>
      have h' : (match argTypes (Expr.inst b a) as with
        | Option.some ts => Option.some (List.cons (a, A) ts)
        | Option.none => Option.none) = Option.some ts := h
      rw [hF.pi]
      show (match argTypes (Expr.inst (F (k + 1) b) (F k a)) (List.map (F k) as) with
        | Option.some ts => Option.some (List.cons (F k a, F k A) ts)
        | Option.none => Option.none) = _
      rw [← hF.inst]
      cases hr : argTypes (Expr.inst b a) as with
      | none => rw [hr] at h'; cases h'
      | some us =>
        rw [hr] at h'
        cases h'
        rw [ih _ us hr]
        rfl
    | _ => cases h

theorem declTypes_some {env : Env} {c : Nat} {ls : List Level} {as : List Expr} {ts : List (Prod Expr Expr)}
    (h : declTypes env c ls as = .some ts) :
    ∃ ci, Env.find env c = .some ci ∧ List.length ls = ci.lparams ∧ argTypes (Expr.instL ls ci.type) as = .some ts := by
  unfold declTypes at h
  cases hc : Env.find env c with
  | none => rw [hc] at h; cases h
  | some ci =>
    rw [hc] at h
    cases hl : Nat.beq (List.length ls) ci.lparams with
    | false =>
      have h' : (if Nat.beq (List.length ls) ci.lparams then argTypes (Expr.instL ls ci.type) as else Option.none) = Option.some ts := h
      rw [hl] at h'
      cases h'
    | true =>
      have h' : (if Nat.beq (List.length ls) ci.lparams then argTypes (Expr.instL ls ci.type) as else Option.none) = Option.some ts := h
      rw [hl] at h'
      exact ⟨ci, rfl, Nat.eq_of_beq_eq_true _ _ hl, h'⟩

theorem declTypes_intro {env : Env} {c : Nat} {ls : List Level} {as : List Expr} {ts : List (Prod Expr Expr)} {ci : ConstInfo}
    (hc : Env.find env c = .some ci) (hl : List.length ls = ci.lparams)
    (h : argTypes (Expr.instL ls ci.type) as = .some ts) : declTypes env c ls as = .some ts := by
  unfold declTypes
  rw [hc]
  show (if Nat.beq (List.length ls) ci.lparams then argTypes (Expr.instL ls ci.type) as else Option.none) = Option.some ts
  rw [hl, if_pos (Nat.beq_refl' ci.lparams)]
  exact h

/-- The declared types of arguments commute with an operation that leaves
the constant's type alone. -/
theorem declTypes_subst {env : Env} {F : Nat → Expr → Expr} {k : Nat} (hF : SubstOp F k) {c : Nat} {ls : List Level}
    (hcl : ∀ ci, Env.find env c = .some ci → F k (Expr.instL ls ci.type) = Expr.instL ls ci.type)
    {as : List Expr} {ts : List (Prod Expr Expr)} (h : declTypes env c ls as = .some ts) :
    declTypes env c ls (List.map (F k) as) = .some (List.map (onPair (F k)) ts) := by
  obtain ⟨ci, hc, hl, ha⟩ := declTypes_some h
  have := argTypes_subst hF as _ ts ha
  rw [hcl ci hc] at this
  exact declTypes_intro hc hl this

/-- The arguments `as` have the types that the telescope `F` declares. -/
def ArgsTy (env : Env) (U : Nat) (Γ : Ctx) (F : Expr) (as : List Expr) : Prop :=
  ∃ ts, argTypes F as = .some ts ∧ ∀ (i : Nat) (p : Prod Expr Expr), List.get? ts i = .some p → HasType env U Γ p.1 p.2

theorem ArgsTy.nil {env : Env} {U : Nat} {Γ : Ctx} {F : Expr} : ArgsTy env U Γ F .nil :=
  ⟨.nil, argTypes_nil F, fun _ _ h => by cases h⟩

theorem ArgsTy.cons {env : Env} {U : Nat} {Γ : Ctx} {A B a : Expr} {as : List Expr} (ha : HasType env U Γ a A)
    (h : ArgsTy env U Γ (Expr.inst B a) as) : ArgsTy env U Γ (.pi A B) (.cons a as) := by
  obtain ⟨ts, hts, hall⟩ := h
  refine ⟨.cons (a, A) ts, ?_, fun i p hp => ?_⟩
  · show (match argTypes (Expr.inst B a) as with
      | Option.some ts => Option.some (List.cons (a, A) ts)
      | Option.none => Option.none) = _
    rw [hts]
  · cases i with
    | zero => cases hp; exact ha
    | succ i => exact hall i p hp

/-- The arguments of `c.{ls}` have their declared types. -/
theorem ArgsTy.decl {env : Env} {U : Nat} {Γ : Ctx} {c : Nat} {ls : List Level} {ci : ConstInfo} {as : List Expr}
    (hc : Env.find env c = .some ci) (hl : List.length ls = ci.lparams) (h : ArgsTy env U Γ (Expr.instL ls ci.type) as) :
    ∃ ts, declTypes env c ls as = .some ts ∧ ∀ (i : Nat) (p : Prod Expr Expr), List.get? ts i = .some p → HasType env U Γ p.1 p.2 := by
  obtain ⟨ts, hts, hall⟩ := h
  exact ⟨ts, declTypes_intro hc hl hts, hall⟩

theorem all_onPair {P : Expr → Expr → Prop} {f : Expr → Expr} {ts ts' : List (Prod Expr Expr)}
    (h : ∀ (i : Nat) (p : Prod Expr Expr), List.get? (ts ++ ts') i = .some p → P (f p.1) (f p.2)) :
    ∀ (i : Nat) (p : Prod Expr Expr), List.get? (List.map (onPair f) ts ++ List.map (onPair f) ts') i = .some p → P p.1 p.2 := by
  intro i p hp
  rw [← List.map_append, List.get?_map] at hp
  cases hx : List.get? (ts ++ ts') i with
  | none => rw [hx] at hp; cases hp
  | some q =>
    rw [hx] at hp
    cases hp
    exact h i q hx

theorem all_onPair1 {P : Expr → Expr → Prop} {f : Expr → Expr} {ts : List (Prod Expr Expr)}
    (h : ∀ (i : Nat) (p : Prod Expr Expr), List.get? ts i = .some p → P (f p.1) (f p.2)) :
    ∀ (i : Nat) (p : Prod Expr Expr), List.get? (List.map (onPair f) ts) i = .some p → P p.1 p.2 := by
  intro i p hp
  rw [List.get?_map] at hp
  cases hx : List.get? ts i with
  | none => rw [hx] at hp; cases hp
  | some q =>
    rw [hx] at hp
    cases hp
    exact h i q hx

theorem substOp_liftN (n k : Nat) : SubstOp (Expr.liftN n) k :=
  SubstOp.mk (fun _ _ => rfl) (fun b a => Expr.liftN_instN n a b 0 k) (fun _ _ _ => rfl)
    (fun b => Expr.looseBVar_liftN_lt n b 0 (k + 1) (by omega))

theorem substOp_instN (s : Expr) (k : Nat) : SubstOp (Expr.instN s) k :=
  SubstOp.mk (fun _ _ => rfl) (fun b a => Expr.instN_instN s a b 0 k) (fun _ _ _ => rfl)
    (fun b => Expr.looseBVar_instN_lt s b 0 (k + 1) (by omega))

theorem substOp_instL (ls : List Level) (k : Nat) : SubstOp (fun (_ : Nat) => Expr.instL ls) k :=
  SubstOp.mk (fun _ _ => rfl) (fun b a => Expr.instL_instN ls a b 0) (fun _ _ _ => rfl)
    (fun b => Expr.looseBVar_instL ls b 0)

theorem declTypes_instL {env : Env} (us : List Level) {c : Nat} {ls : List Level} {as : List Expr} {ts : List (Prod Expr Expr)}
    (h : declTypes env c ls as = .some ts) :
    declTypes env c (List.map (Level.inst us) ls) (List.map (Expr.instL us) as) = .some (List.map (onPair (Expr.instL us)) ts) := by
  obtain ⟨ci, hc, hl, ha⟩ := declTypes_some h
  have : argTypes (Expr.instL us (Expr.instL ls ci.type)) (List.map (Expr.instL us) as) = .some (List.map (onPair (Expr.instL us)) ts) :=
    argTypes_subst (substOp_instL us 0) as _ ts ha
  rw [Expr.instL_instL] at this
  exact declTypes_intro hc (by rw [List.length_map]; exact hl) this

/-! ## String literals are closed and level-free -/

theorem charList_closed : (s : List Nat) → Expr.closedN 0 (charList s) = true := by
  intro s
  induction s with
  | nil => rfl
  | cons c cs ih =>
    show (true && true && true && true && true && true && true && Expr.closedN 0 (charList cs)) = true
    rw [ih]
    rfl

theorem strExpand_closed (s : List Nat) : Expr.closedN 0 (strExpand s) = true := by
  show (true && Expr.closedN 0 (charList s)) = true
  rw [charList_closed]
  rfl

theorem charList_instL (ls : List Level) : (s : List Nat) → Expr.instL ls (charList s) = charList s := by
  intro s
  induction s with
  | nil => rfl
  | cons c cs ih =>
    show Expr.apps (.const WK.listCons (.cons .zero .nil)) (.cons (.const WK.char .nil) (.cons (charOf c)
      (.cons (Expr.instL ls (charList cs)) .nil))) = _
    rw [ih]
    rfl

theorem strExpand_instL (ls : List Level) (s : List Nat) : Expr.instL ls (strExpand s) = strExpand s := by
  show Expr.app (.const WK.stringMk .nil) (Expr.instL ls (charList s)) = _
  rw [charList_instL]
  rfl

/-! ## Levels under instantiation -/

theorem Level.eval_inst (σ : Nat → Nat) (ls : List Level) : (l : Level) →
    Level.eval σ (Level.inst ls l) = Level.eval (fun i => Level.eval σ ((List.get? ls i).getD .zero)) l := by
  intro l
  induction l with
  | zero => rfl
  | succ l ih => show Level.eval σ (Level.inst ls l) + 1 = _; rw [ih]; rfl
  | max a b iha ihb => show Nat.max (Level.eval σ (Level.inst ls a)) (Level.eval σ (Level.inst ls b)) = _; rw [iha, ihb]; rfl
  | imax a b iha ihb =>
    show (if Level.eval σ (Level.inst ls b) = 0 then 0
      else Nat.max (Level.eval σ (Level.inst ls a)) (Level.eval σ (Level.inst ls b))) = _
    rw [iha, ihb]
    rfl
  | param i => rfl

theorem Level.equiv_inst (ls : List Level) {l l' : Level} (h : Level.Equiv l l') :
    Level.Equiv (Level.inst ls l) (Level.inst ls l') := by
  intro σ
  rw [Level.eval_inst, Level.eval_inst]
  exact h _

theorem Level.equivs_inst (ls : List Level) {us us' : List Level} (h : Level.Equivs us us') :
    Level.Equivs (List.map (Level.inst ls) us) (List.map (Level.inst ls) us') := by
  induction h with
  | nil => exact Level.Equivs.nil
  | cons ha _ ih => exact Level.Equivs.cons (Level.equiv_inst ls ha) ih

theorem Level.allWf_get {U : Nat} : (ls : List Level) → Level.allWf U ls = true →
    (i : Nat) → Level.wf U ((List.get? ls i).getD .zero) = true := by
  intro ls
  induction ls with
  | nil => intro _ i; rfl
  | cons l ls ih =>
    intro h i
    obtain ⟨h1, h2⟩ := band_true' h
    cases i with
    | zero => exact h1
    | succ i => exact ih h2 i

/-- Instantiating by well-formed levels gives a well-formed level, whatever
the parameters of the level were. -/
theorem Level.wf_inst {U : Nat} {ls : List Level} (hls : Level.allWf U ls = true) : (l : Level) →
    Level.wf U (Level.inst ls l) = true := by
  intro l
  induction l with
  | zero => rfl
  | succ l ih => exact ih
  | max a b iha ihb => show (Level.wf U (Level.inst ls a) && Level.wf U (Level.inst ls b)) = true; rw [iha, ihb]; rfl
  | imax a b iha ihb => show (Level.wf U (Level.inst ls a) && Level.wf U (Level.inst ls b)) = true; rw [iha, ihb]; rfl
  | param i => exact Level.allWf_get ls hls i

theorem Level.allWf_inst {U : Nat} {ls : List Level} (hls : Level.allWf U ls = true) : (us : List Level) →
    Level.allWf U (List.map (Level.inst ls) us) = true := by
  intro us
  induction us with
  | nil => rfl
  | cons u us ih => show (Level.wf U (Level.inst ls u) && Level.allWf U (List.map (Level.inst ls) us)) = true; rw [Level.wf_inst hls, ih]; rfl

theorem Level.alwaysZero_inst (ls : List Level) : (l : Level) → Level.alwaysZero l = true →
    Level.alwaysZero (Level.inst ls l) = true := by
  intro l
  induction l with
  | zero => intro _; rfl
  | succ l _ => intro h; cases h
  | max a b iha ihb =>
    intro h
    obtain ⟨h1, h2⟩ := band_true' h
    show (Level.alwaysZero (Level.inst ls a) && Level.alwaysZero (Level.inst ls b)) = true
    rw [iha h1, ihb h2]
    rfl
  | imax a b _ ihb => intro h; exact ihb h
  | param i => intro h; cases h

end Selfcheck
