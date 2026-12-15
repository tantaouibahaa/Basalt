//! Per-tactic tests: `.lean` snippets elaborated after the Prelude with the
//! tactic runner. Every accepted proof has been checked by the kernel.

mod common;

use common::{accepts, rejects};

// ---------------------------------------------------------------- intro

#[test]
fn intro_names_and_patterns() {
    accepts("theorem t (p q : Prop) : p → q → p := by\n  intro hp hq\n  exact hp");
    accepts("theorem t (p q : Prop) : p ∧ q → q := by\n  intro ⟨_, hq⟩\n  exact hq");
    accepts("theorem t : ∀ n : Nat, n = n := by\n  intro n\n  rfl");
    accepts("theorem t (p : Prop) : ¬¬(p → p) := by\n  intro h\n  exact h (fun x => x)");
    accepts("theorem t (p q : Prop) : p → q → p := by\n  intros\n  assumption");
    accepts("theorem t (p q r : Prop) : (p ∧ q) ∧ r → p := by\n  intro ⟨⟨hp, _⟩, _⟩\n  exact hp");
    accepts("theorem t : ∀ (a b : Nat), a + b = a + b := by\n  intro _ _\n  rfl");
}

#[test]
fn intro_errors() {
    rejects("theorem t (p : Prop) (hp : p) : p := by\n  intro h\n  exact hp", "no additional binders");
}

// ---------------------------------------------------------------- exact, apply, refine

#[test]
fn exact_apply_refine() {
    accepts("theorem t (p q : Prop) (hp : p) (hq : q) : p ∧ q := by\n  exact ⟨hp, hq⟩");
    accepts("theorem t (p q : Prop) (h : p → q) (hp : p) : q := by\n  apply h\n  exact hp");
    // `apply` creates goals for the non-dependent premises first.
    accepts(
        "theorem t (p : Nat → Prop) (h : ∀ n, p n → p (n + 1)) (h0 : p 0) : p 1 := by\n  apply h\n  exact h0",
    );
    accepts("theorem t (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c := by\n  apply Eq.trans h1\n  exact h2");
    accepts("theorem t (p q : Prop) (hp : p) (hq : q) : p ∧ q := by\n  refine ⟨?_, hq⟩\n  exact hp");
    accepts("theorem t : ∃ n : Nat, n = 3 := by\n  refine ⟨_, rfl⟩");
    rejects("theorem t (p q : Prop) (hp : p) : q := by\n  exact hp", "type mismatch");
    rejects("theorem t (p q : Prop) (h : p → q) : q := by\n  exact h _", "don't know how to synthesize");
    rejects("theorem t (p q : Prop) (h : p) : q := by\n  apply h", "apply");
}

// ---------------------------------------------------------------- closing tactics

#[test]
fn rfl_assumption_trivial() {
    accepts("theorem t (n : Nat) : n + 0 = n := by rfl");
    accepts("theorem t (p : Prop) : p ↔ p := by rfl");
    accepts("theorem t (n : Nat) : n ≤ n := by rfl");
    accepts("theorem t : 2 + 3 = 5 := by rfl");
    accepts("theorem t (p : Prop) (h : p) : p := by assumption");
    accepts("theorem t : True := by trivial");
    accepts("theorem t (p : Prop) (h : p) : p ∧ True := by trivial");
    rejects("theorem t : 2 + 2 = 5 := by rfl", "The rfl tactic failed");
    rejects("theorem t (a b : Nat) : a + b = b + a := by rfl", "is not definitionally equal");
    rejects("theorem t (p q : Prop) (hp : p) : q := by assumption", "assumption failed");
}

#[test]
fn contradiction_exfalso() {
    accepts("theorem t (p : Prop) (h : False) : p := by contradiction");
    accepts("theorem t (p q : Prop) (h1 : p) (h2 : ¬p) : q := by contradiction");
    accepts("theorem t (q : Prop) (h : 0 = 1) : q := by contradiction");
    accepts("theorem t (q : Prop) (n : Nat) (h : Nat.succ n = 0) : q := by contradiction");
    accepts("theorem t (q : Prop) (a : Nat) (h : a ≠ a) : q := by contradiction");
    accepts("theorem t (q : Prop) (h : 5 < 3) : q := by contradiction");
    accepts("theorem t (q : Prop) (h : [1] = []) : q := by contradiction");
    accepts("theorem t (p : Prop) (h1 : p) (h2 : ¬p) : 1 = 2 := by\n  exfalso\n  exact h2 h1");
    rejects("theorem t (p : Prop) (h : p) : False := by contradiction", "contradiction failed");
}

#[test]
fn constructor_left_right_exists() {
    accepts("theorem t (p q : Prop) (hp : p) (hq : q) : p ∧ q := by\n  constructor\n  exact hp\n  exact hq");
    accepts("theorem t (p q : Prop) (hp : p) : p ∨ q := by\n  left\n  exact hp");
    accepts("theorem t (p q : Prop) (hq : q) : p ∨ q := by\n  right\n  exact hq");
    accepts("theorem t (p : Prop) (hp : p) : p ↔ p := by\n  constructor <;> intro h <;> exact h");
    accepts("theorem t : ∃ n : Nat, n + n = 6 := by\n  exists 3");
    accepts("theorem t : ∃ n m : Nat, n + m = 3 := by\n  exists 1, 2");
    accepts("theorem t : True := by constructor");
    rejects("theorem t (p : Prop) : p := by constructor", "constructor");
}

// ---------------------------------------------------------------- cases / induction

#[test]
fn cases_basic() {
    accepts("theorem t (p q : Prop) (h : p ∨ q) : q ∨ p := by\n  cases h with\n  | inl hp => exact Or.inr hp\n  | inr hq => exact Or.inl hq");
    accepts("theorem t (p q : Prop) (h : p ∧ q) : p := by\n  cases h with\n  | intro hp hq => exact hp");
    accepts("theorem t (b : Bool) : b = true ∨ b = false := by\n  cases b\n  · right; rfl\n  · left; rfl");
    accepts("theorem t (n : Nat) : n = 0 ∨ n ≠ 0 := by\n  cases n with\n  | zero => left; rfl\n  | succ m => right; exact Nat.succ_ne_zero m");
    // On a term.
    accepts("theorem t (n : Nat) : (n + 1 = 0) ∨ True := by\n  cases n + 1\n  · right; trivial\n  · right; trivial");
    // Wildcard alternative.
    accepts("theorem t (n : Nat) : n = n := by\n  cases n with\n  | _ => rfl");
}

#[test]
fn cases_eq_and_indexed_families() {
    // `cases` on `Eq` substitutes.
    accepts("theorem t {α : Type} (a b : α) (h : a = b) : b = a := by\n  cases h\n  rfl");
    accepts("theorem t (f : Nat → Nat) (a b : Nat) (h : a = b) : f a = f b := by\n  cases h\n  rfl");
    // Indexed family with constructor indices: impossible cases vanish.
    accepts(
        "inductive Ev : Nat → Prop where\n  | zero : Ev 0\n  | step {n : Nat} : Ev n → Ev (n + 2)\n\
         theorem t : ¬Ev 1 := by\n  intro h\n  cases h\n\
         theorem t2 (n : Nat) (h : Ev (n + 2)) : Ev n := by\n  cases h with\n  | step h' => exact h'",
    );
    // `≤` on Nat (index generalized with an equation).
    accepts("theorem t (n : Nat) (h : n ≤ 0) : n = 0 := by\n  cases h\n  rfl");
    rejects("theorem t (n : Nat) : n = n := by\n  cases n with\n  | zero => rfl", "alternative `succ` has not been provided");
    rejects("theorem t (n : Nat) : n = n := by\n  cases n with\n  | zero => rfl\n  | foo => rfl", "invalid alternative name");
    rejects("theorem t (f : Nat → Nat) : True := by\n  cases f\n  trivial", "not of an inductive type");
}

#[test]
fn induction_basic() {
    accepts("theorem t (n : Nat) : 0 + n = n := by\n  induction n with\n  | zero => rfl\n  | succ n ih => rw [Nat.add_succ, ih]");
    accepts(
        "theorem t {α : Type} (xs : List α) : xs ++ [] = xs := by\n  induction xs with\n  | nil => rfl\n  | cons x xs ih => rw [List.cons_append, ih]",
    );
    // Unstructured: the goals are tagged with the constructor names.
    accepts("theorem t (n : Nat) : n + 0 = n := by\n  induction n\n  case zero => rfl\n  case succ n ih => rfl");
    // `generalizing`.
    accepts(
        "theorem t (n m : Nat) (h : n + m = m + n) : n + m = m + n := by\n  induction n generalizing m with\n  | zero => exact h\n  | succ n ih => exact h",
    );
    // Induction on a proof of an inductive predicate.
    accepts(
        "theorem t {a b : Nat} (h : a ≤ b) : a ≤ b + 1 := by\n  induction h with\n  | refl => exact Nat.le.step Nat.le.refl\n  | step h ih => exact Nat.le.step ih",
    );
    rejects("theorem t (n : Nat) : n = n := by\n  induction n using foo\n  rfl", "using");
}

#[test]
fn rcases_obtain_rintro() {
    accepts("theorem t (p q r : Prop) (h : p ∧ q ∧ r) : r := by\n  rcases h with ⟨_, _, hr⟩\n  exact hr");
    accepts("theorem t (p q : Prop) (h : p ∨ q) : q ∨ p := by\n  rcases h with hp | hq\n  · exact Or.inr hp\n  · exact Or.inl hq");
    accepts("theorem t (p : Nat → Prop) (h : ∃ n, p n ∧ n = 2) : p 2 := by\n  obtain ⟨n, hn, rfl⟩ := h\n  exact hn");
    accepts("theorem t (p q : Prop) : p ∧ q → q := by\n  rintro ⟨_, hq⟩\n  exact hq");
    accepts("theorem t (p q : Prop) : p ∨ q → q ∨ p := by\n  rintro (hp | hq)\n  · exact Or.inr hp\n  · exact Or.inl hq");
    accepts("theorem t (p q : Prop) (hp : p) (hq : q) : p ∧ q := by\n  obtain h : p ∧ q := ⟨hp, hq⟩\n  exact h");
}

// ---------------------------------------------------------------- have, let, show, suffices, ...

#[test]
fn have_let_show_suffices() {
    accepts("theorem t (p q : Prop) (hp : p) (h : p → q) : q := by\n  have hq : q := h hp\n  exact hq");
    accepts("theorem t (p q : Prop) (hp : p) (h : p → q) : q := by\n  have := h hp\n  exact this");
    accepts("theorem t (p q : Prop) (hp : p) (h : p → q) : q := by\n  have hq : q := by\n    apply h\n    exact hp\n  exact hq");
    accepts("theorem t (p q : Prop) (hp : p) (hq : q) : p ∧ q := by\n  have ⟨a, b⟩ : p ∧ q := ⟨hp, hq⟩\n  exact ⟨a, b⟩");
    accepts("theorem t : 2 + 2 = 4 := by\n  let x := 2\n  show x + x = 4\n  rfl");
    accepts("theorem t (n : Nat) : n + 0 = n := by\n  show n = n\n  rfl");
    accepts("theorem t (p q : Prop) (hp : p) (h : p → q) : q := by\n  suffices hp' : p by exact h hp'\n  exact hp");
    accepts("theorem t (p q : Prop) (hp : p) (h : p → q) : q := by\n  suffices hp' : p from h hp'\n  exact hp");
    rejects("theorem t (n : Nat) : n + 0 = n := by\n  show n = 1\n  rfl", "show");
}

#[test]
fn specialize_revert_clear_subst() {
    accepts("theorem t (p : Nat → Prop) (h : ∀ n, p n) : p 5 := by\n  specialize h 5\n  exact h");
    accepts("theorem t (n : Nat) (h : n = 1) : n = 1 := by\n  revert h\n  intro h'\n  exact h'");
    accepts("theorem t (n m : Nat) (h : n = m) : n = m := by\n  revert n\n  intro n h\n  exact h");
    accepts("theorem t (p q : Prop) (hp : p) (hq : q) : p := by\n  clear hq\n  exact hp");
    accepts("theorem t (a b : Nat) (h : a = b) (h2 : b = 3) : a = 3 := by\n  subst h\n  exact h2");
    accepts("theorem t (a b : Nat) (h : b = a + 1) : b = a + 1 := by\n  subst b\n  rfl");
    accepts("theorem t (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c := by\n  subst_vars\n  rfl");
    rejects("theorem t (n : Nat) (h : n = 1) : n = 1 := by\n  clear n\n  exact h", "depend");
}

#[test]
fn unfold_change_symm_injection() {
    accepts("def double (n : Nat) : Nat := n + n\ntheorem t : double 2 = 4 := by\n  unfold double\n  rfl");
    accepts("def double (n : Nat) : Nat := n + n\ntheorem t (n : Nat) (h : double n = 0) : n + n = 0 := by\n  unfold double at h\n  exact h");
    accepts("theorem t (a b : Nat) (h : a + 0 = b) : a = b := by\n  change a = b at h\n  exact h");
    accepts("theorem t (a : Nat) : a + 0 = a := by\n  change a = a\n  rfl");
    accepts("theorem t (a b : Nat) (h : a = b) : b = a := by\n  symm\n  exact h");
    accepts("theorem t (a b : Nat) (h : Nat.succ a = Nat.succ b) : a = b := by\n  injection h");
    accepts("theorem t (a b : Nat) (h : Nat.succ a = Nat.succ b) : b = a := by\n  injection h with h'\n  exact h'.symm");
    accepts("theorem t (a : Nat) (xs : List Nat) (h : a :: xs = []) : False := by\n  injection h");
    accepts("theorem t : (fun x : Nat => x + 0) = (fun x => x) := by\n  funext x\n  rfl");
    rejects("theorem t (a : Nat) : a + 0 = a := by\n  change a = a + 1\n  rfl", "not definitionally equal to the goal");
}

#[test]
fn calc_in_tactic_mode() {
    accepts("theorem t (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c := by\n  calc a = b := h1\n    _ = c := h2");
    accepts(
        "theorem t (a b c d : Nat) (h1 : a < b) (h2 : b ≤ c) (h3 : c = d) : a < d := by\n  calc a < b := h1\n    _ ≤ c := h2\n    _ = d := h3",
    );
    accepts("theorem t (a b c : Nat) (h1 : a ≤ b) (h2 : b < c) : a < c := by\n  calc a ≤ b := h1\n    _ < c := h2");
    accepts("theorem t (p q r : Prop) (h1 : p ↔ q) (h2 : q ↔ r) : p ↔ r := by\n  calc p ↔ q := h1\n    _ ↔ r := h2");
    rejects("theorem t (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = b := by\n  calc a = b := h1\n    _ = c := h2", "does not match the goal");
}

// ---------------------------------------------------------------- combinators

#[test]
fn combinators() {
    accepts("theorem t (p q : Prop) (hp : p) (hq : q) : p ∧ q := by\n  constructor <;> assumption");
    accepts("theorem t (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by\n  refine ⟨?_, ?_, ?_⟩\n  all_goals assumption");
    accepts("theorem t (p : Prop) (hp : p) : p ∧ True := by\n  constructor\n  any_goals exact hp\n  trivial");
    accepts("theorem t (p q : Prop) (hq : q) : p ∨ q := by\n  first\n  | exact Or.inl (by assumption)\n  | exact Or.inr hq");
    accepts("theorem t (p : Prop) (hp : p) : p := by\n  try contradiction\n  exact hp");
    accepts("theorem t : True ∧ True ∧ True := by\n  repeat constructor");
    accepts("theorem t (p q : Prop) (hp : p) (hq : q) : p ∧ q := by\n  constructor\n  case right => exact hq\n  case left => exact hp");
    accepts("theorem t (p q : Prop) (hp : p) (hq : q) : p ∧ q := by\n  constructor\n  next => exact hp\n  next => exact hq");
    accepts("theorem t (p q : Prop) (hp : p) (hq : q) : p ∧ q := by\n  constructor\n  · exact hp\n  · exact hq");
    accepts("theorem t (p : Prop) (hp : p) : p := by\n  (skip; exact hp)");
    accepts("theorem t (p : Prop) (hp : p) : p := by\n  exact hp\n  done");
    rejects("theorem t (p q : Prop) (hp : p) : p ∧ q := by\n  constructor\n  · exact hp", "unsolved goals");
    rejects("theorem t (p q : Prop) (hp : p) (hq : q) : p ∧ q := by\n  constructor\n  · exact hq\n  · exact hp", "type mismatch");
    rejects("theorem t (p q : Prop) (hp : p) : p ∧ q := by\n  constructor\n  case foo => exact hp", "case tag `foo` not found");
    rejects("theorem t : True := by\n  first\n  | exact Nat.zero\n  | exact Bool.true", "type mismatch");
    rejects("theorem t : True := by\n  trivial\n  trivial", "no goals");
}

#[test]
fn errors_recover_state() {
    // A failing `first` alternative must not leave assignments behind.
    accepts("theorem t (a : Nat) : a = a := by\n  first\n  | (apply Eq.symm; exact rfl; exact rfl)\n  | rfl");
    // `try` restores the goals of a failing tactic.
    accepts("theorem t (p q : Prop) (hp : p) (hq : q) : p ∧ q := by\n  try (constructor; exact hq)\n  exact ⟨hp, hq⟩");
}

// ---------------------------------------------------------------- rw

#[test]
fn rewrite() {
    accepts("theorem t (a b : Nat) (h : a = b) : a + 1 = b + 1 := by\n  rw [h]");
    accepts("theorem t (a b : Nat) (h : a = b) : b + 1 = a + 1 := by\n  rw [← h]");
    accepts("theorem t (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c := by\n  rw [h1, h2]");
    accepts("theorem t (a b : Nat) (h : a = b) (h2 : a = 5) : b = 5 := by\n  rw [h] at h2\n  exact h2");
    accepts("theorem t (a b : Nat) : a + b = b + a := by\n  rw [Nat.add_comm]");
    accepts("theorem t (a b c : Nat) : a + b + c = a + (b + c) := by\n  rw [Nat.add_assoc]");
    accepts("theorem t (f : Nat → Nat) (h : ∀ x, f x = x) : f (f 3) = 3 := by\n  rw [h, h]");
    accepts("theorem t (p q : Prop) (h : p ↔ q) (hq : q) : p := by\n  rw [h]\n  exact hq");
    accepts("theorem t (f : Nat → Prop) (x : Nat) (h : x = 3) (h2 : f x) : f 3 := by\n  rwa [h] at h2");
    accepts("theorem t (xs : List Nat) : (xs ++ []).length = xs.length := by\n  rw [List.append_nil]");
    // `rw [f]` with a definition uses its equations.
    accepts("def f : Nat → Nat\n  | 0 => 1\n  | n + 1 => f n + 1\ntheorem t (n : Nat) : f (n + 1) = f n + 1 := by\n  rw [f]");
    rejects("theorem t (a b c : Nat) (h : a = b) : c = c + 0 := by\n  rw [h]", "did not find instance of the pattern");
    rejects("theorem t (a b k : Nat) : a = b := by\n  rw [k]", "equality or iff proof expected");
    rejects("theorem t (a b : Nat) (h : a = b) : a + 1 = b + 2 := by\n  rw [h]", "unsolved goals");
}

#[test]
fn rewrite_motive_not_type_correct() {
    rejects(
        "inductive V : Nat → Type where\n  | mk (n : Nat) : V n\n\
         theorem t (n m : Nat) (h : n = m) (v : V n) (g : (k : Nat) → V k → Nat) : g n v = 0 := by\n  rw [h]",
        "motive is not type correct",
    );
}

// ---------------------------------------------------------------- simp

#[test]
fn simp_basic() {
    accepts("theorem t (n : Nat) : n + 0 = n := by simp");
    accepts("theorem t (n : Nat) : 0 + n * 1 = n := by simp");
    accepts("theorem t (p : Prop) : (p ∧ True) ↔ p := by simp");
    accepts("theorem t (p : Prop) (hp : p) : p ∧ True := by simp [hp]");
    accepts("theorem t (xs ys : List Nat) : (xs ++ ys ++ []).length = xs.length + ys.length := by simp");
    accepts("theorem t : 2 + 3 * 4 = 14 := by simp");
    accepts("theorem t : 10 ≤ 20 := by simp");
    accepts("theorem t : ¬(20 ≤ 10) := by simp");
    accepts("theorem t (n : Nat) : n + 1 ≠ 0 := by simp");
    accepts("theorem t (a b : Nat) (h : a + 1 = b + 1) : a = b := by\n  simp at h\n  exact h");
    accepts("theorem t (x : Nat) (h : x + 1 = 0) : False := by\n  simp at h");
    accepts("theorem t (f : Nat → Nat) (h : ∀ x, f x = 0) : f 1 + f 2 = 0 := by simp [h]");
    accepts("theorem t (a b : Nat) (h1 : a = 1) (h2 : b = 2) : a + b = 3 := by simp [h1, h2]");
    accepts("theorem t (a b : Nat) (h1 : a = 1) (h2 : b = 2) : a + b = 3 := by simp [*]");
    accepts("theorem t (x y : Nat) (h : x = y) (h2 : y = 0) : x = 0 := by simp_all");
    accepts("theorem t (p q : Prop) (hq : q) : (p → q) := by simp [hq]");
    accepts("theorem t (a : Nat) (h : 0 + a = 2) : a = 2 := by simpa using h");
    accepts("theorem t (a : Nat) (h : a = 2) : a + 0 = 2 := by simpa");
    rejects("theorem t (p : Prop) (hp : p) : p := by simp", "simp made no progress");
    rejects("theorem t (a b : Nat) : a + b = b + a + 1 := by simp", "simp made no progress");
    rejects("theorem t (a b : Nat) : a + 0 = b := by simp", "unsolved goals");
}

#[test]
fn simp_only_and_erase() {
    accepts("theorem t (n : Nat) : n + 0 = n := by simp only [Nat.add_zero]");
    accepts("theorem t (a b : Nat) : a + b = b + a := by simp only [Nat.add_comm]");
    rejects("theorem t (n : Nat) : n + 0 = n := by simp only []", "simp made no progress");
    rejects("theorem t (n : Nat) : n * 1 = n := by simp [-Nat.mul_one]", "simp made no progress");
}

#[test]
fn simp_unfold_definitions() {
    accepts(
        "def len {α : Type} : List α → Nat\n  | [] => 0\n  | _ :: xs => len xs + 1\n\
         theorem t {α : Type} (x : α) (xs : List α) : len (x :: xs) = len xs + 1 := by simp [len]",
    );
    accepts(
        "def rev {α : Type} : List α → List α\n  | [] => []\n  | x :: xs => rev xs ++ [x]\n\
         theorem t {α : Type} (xs ys : List α) : rev (xs ++ ys) = rev ys ++ rev xs := by\n  induction xs with\n  | nil => simp [rev]\n  | cons x xs ih => simp [rev, ih]",
    );
    accepts("theorem t (n : Nat) : Nat.pred (n + 1) = n := by simp [Nat.pred]");
}

#[test]
fn simp_under_binders() {
    accepts("theorem t : (fun x : Nat => x + 0) = (fun x => x) := by simp");
    accepts("theorem t : (∀ x : Nat, x + 0 = x) := by simp");
    accepts("theorem t (p : Nat → Prop) (h : ∀ x, p x) : ∀ x, p (x + 0) := by simp [h]");
}

#[test]
fn simp_terminates() {
    // A looping lemma set hits the step budget instead of diverging.
    rejects(
        "theorem t (f : Nat → Nat) (h : ∀ x, f x = f (f x)) : f 0 = 1 := by simp [h]",
        "maximum number of steps",
    );
}

// ---------------------------------------------------------------- decide

#[test]
fn decide() {
    accepts("theorem t : 2 + 3 = 5 := by decide");
    accepts("theorem t : 10 < 20 ∧ ¬(3 = 4) := by decide");
    accepts("theorem t : 123456789 * 987654321 = 121932631112635269 := by decide");
    accepts("theorem t : (2 ≤ 3) ∨ False := by decide");
    accepts("theorem t : (1 = 1) ↔ True := by decide");
    rejects("theorem t : 10 < 5 := by decide", "decide failed");
    rejects("theorem t (n : Nat) : n = n := by decide", "did not reduce to `true` or `false`");
    rejects("theorem t (p : Prop) : p ∨ ¬p := by decide", "failed to synthesize");
}

// ---------------------------------------------------------------- omega

#[test]
fn omega_proves() {
    accepts("theorem t (x y : Nat) (h : x < y) : x + 1 ≤ y := by omega");
    accepts("theorem t (a b c : Nat) (h1 : a + b ≤ c) (h2 : c < 2 * a) : b < a := by omega");
    accepts("theorem t (x y : Nat) (h : x ≠ y) : x < y ∨ y < x := by omega");
    accepts("theorem t (x y : Nat) : x ≤ y → y ≤ x + 1 → y = x ∨ y = x + 1 := by omega");
    accepts("theorem t (x : Nat) (h : 3 * x + 2 ≤ 1) : False := by omega");
    accepts("theorem t (a : Nat) (h : ¬(a ≤ 4)) : a ≥ 5 := by omega");
    accepts("theorem t (x y z : Nat) (h : x ≤ y ∧ y ≤ z) : x ≤ z := by omega");
    accepts("theorem t (x : Nat) : x * 3 = x + x + x := by omega");
    accepts("theorem t (p : Prop) (x : Nat) (h : p ∨ x > 5) (hp : ¬p) : x ≥ 6 := by omega");
    accepts("theorem t (n : Nat) (h : n > 0) : Nat.succ (n - 1) = n ∨ True := by omega");
    accepts("theorem t (a b : Nat) (h : a = b + 2) : ¬(a < b) := by omega");
    accepts("theorem t (n : Nat) (h : n > 0) : n - 1 + 1 = n := by omega");
    accepts("theorem t (a b : Nat) (h : a ≤ b) : a - b = 0 := by omega");
    accepts("theorem t (a b : Nat) : a - b + b ≥ a := by omega");
    // Integer reasoning: rounding, equalities without unit coefficients,
    // parity, the dark and grey shadows.
    accepts("theorem t (x : Nat) (h : 2 * x = 1) : False := by omega");
    accepts("theorem t (x : Nat) (h : 2 * x = 7) : False := by omega");
    accepts("theorem t (x y : Nat) (h : 2 * x + 1 = 2 * y) : False := by omega");
    accepts("theorem t (x y : Nat) (h : 3 * x + 5 * y = 7) : False := by omega");
    accepts("theorem t (x y : Nat) (h : 6 * x + 4 * y = 9) : False := by omega");
    accepts("theorem t (x y z : Nat) (h1 : x + y = 2 * z + 1) (h2 : x = y) : False := by omega");
    accepts("theorem t (a : Nat) : (a + a) % 2 = 0 := by omega");
    accepts("theorem t (a : Nat) : a % 2 = 0 ∨ a % 2 = 1 := by omega");
    accepts("theorem t (a : Nat) (h : a % 4 = 3) : a % 2 = 1 := by omega");
    accepts("theorem t (n : Nat) (h : n % 2 = 1) : (n + 1) % 2 = 0 := by omega");
    accepts("theorem t (n : Nat) : n / 2 + n / 2 ≤ n := by omega");
    accepts("theorem t (x : Nat) (h : 6 * x ≤ 11) (h2 : 2 ≤ x) : False := by omega");
    accepts("theorem t (x y : Nat) (h1 : 2 ≤ 3 * x + 2 * y) (h2 : 3 * x + 2 * y ≤ 3) (h3 : x ≤ 2 * y) (h4 : 2 * y ≤ x + 1) : False := by omega");
}

#[test]
fn omega_fails_on_false_goals() {
    rejects("theorem t (x : Nat) (h : x ≤ 3) : x ≤ 2 := by omega", "omega could not prove the goal");
    rejects("theorem t (x y : Nat) : x < y := by omega", "omega could not prove the goal");
    rejects("theorem t (f : Nat → Nat) : f = f := by omega", "omega");
    rejects("theorem t (a b : Nat) : a - b + b = a := by omega", "omega could not prove the goal");
    // Satisfiable over the integers, though not over the naturals' rational relaxation tricks.
    rejects("theorem t (x y : Nat) (h : 3 * x + 5 * y = 8) : False := by omega", "omega could not prove the goal");
    rejects("theorem t (x : Nat) (h : 2 * x = 8) : False := by omega", "omega could not prove the goal");
}

// ---------------------------------------------------------------- soundness

#[test]
fn tactics_cannot_prove_false() {
    for tac in ["trivial", "assumption", "contradiction", "simp", "decide", "omega", "constructor", "rfl"] {
        rejects(&format!("theorem bad : False := by {tac}"), "");
    }
    rejects("theorem bad : False := by sorry", "sorry");
}

#[test]
fn tactic_proofs_are_kernel_terms() {
    // The proof term of a tactic proof can be used like any other theorem.
    accepts(
        "theorem t (n : Nat) : n + 0 = n := by simp\ntheorem t2 : 5 + 0 = 5 := t 5",
    );
}
