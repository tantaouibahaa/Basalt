//! Regression tests for tooling gaps hit while proving theorems about the
//! ARM64 model: big literals, `injection` and `rw` on expensive goals,
//! `cases h : e`, structure instances, omega certificates, postponed `by`
//! blocks and `if_pos` instances.

mod common;

use common::{accepts, big_stack, render_errors, round_trip, with_prelude};

// ------------------------------------------------------- big literals

/// `y + BIG` against `succ (y + (BIG - 1))` (or a comparison with `BIG`
/// whose `Decidable` instance unfolds) used to peel one successor per
/// recursive call and overflow the stack.
#[test]
fn big_literals_do_not_unfold_into_succ_chains() {
    accepts(
        "def MyLt (a b : Nat) : Prop := a < b\n\
         def f (i : Nat) : Nat := if MyLt (i * 2 ^ 21) 0x1c000000 then 1 else 0\n\
         def g (i : Nat) : Nat := if h : i * 2 ^ 21 < 0x1c000000 then 1 else 0\n\
         def rpi (i : Nat) : Nat :=\n  if i * 2 ^ 21 < 0x3f000000 then (if i * 2 ^ 21 < 0x1c000000 then 1 else 2) else 0\n\
         example : f 3 = 1 := rfl\n\
         example : rpi 1000 = 0 := by decide\n\
         example (y : Nat) : Nat.succ (y + 10000000) = y + 10000001 := rfl\n\
         example (y : Nat) : y + 10000001 = Nat.succ (y + 10000000) := rfl\n\
         example (y : Nat) (h : y + 10000000 = 0) : False := by contradiction",
    );
}

// ------------------------------------------- expensive goals: injection, rw

/// `e 40` takes 2^40 steps to evaluate (literal arithmetic on the way
/// fails to memoize it fully); `loop 10000000 0` recurses ten million
/// times.
const EXPENSIVE: &str = "def e : Nat → Nat\n  | 0 => 1\n  | n + 1 => e n + e n\n\
     def loop : Nat → Nat → Nat\n  | 0, acc => acc\n  | n + 1, acc => loop n (acc + 1)\n";

/// `injection` closes the goal only with one of its new equations, compared
/// at reducible transparency: it used to try every hypothesis at default
/// transparency, evaluating `e 40` against `0`.
#[test]
fn injection_does_not_reduce_the_goal() {
    accepts(&format!(
        "{EXPENSIVE}\
         theorem t (a b : Nat) (hx : 0 = e 40) (h : Option.some a = Option.some b) : a + e 40 = b + e 40 := by\n  \
           injection h with h'\n  rw [h']\n\
         theorem t2 (a b : Nat) (hx : 0 = e 40) (h : Option.some a = Option.some b) : a = b := by\n  injection h\n\
         theorem t3 (a b : Nat) (hx : 0 = e 40) (h : Option.some a = Option.some b) : b = a := by\n  \
           have h' : _ := by injection h\n  exact h'.symm"
    ));
}

/// `rw`'s closing `rfl` works at reducible transparency, including the
/// step that exposes the relation: it used to unfold `Q` (and with it the
/// `if`) at default transparency, evaluating `loop`.
#[test]
fn rw_closing_rfl_is_reducible() {
    accepts(&format!(
        "{EXPENSIVE}\
         def Q (n : Nat) : Prop := if loop n 0 = 0 then True else 1 = 1\n\
         theorem t (a : Nat) (h : a = 10000000) (hq : Q 10000000) : Q a := by\n  rw [h]\n  assumption"
    ));
}

// ------------------------------------------------------------- omega

/// Elaborate `src` after the Prelude and round trip the result through the
/// export format and `checker2`.
fn checks_independently(src: &str) {
    let src = src.to_string();
    big_stack(move || {
        let mut fe = with_prelude();
        let msgs = fe.process_source(&src);
        let errs = render_errors(&src, &msgs);
        assert!(errs.is_empty(), "unexpected errors:\n{}", errs.join("\n"));
        round_trip(&fe, "omega certificates");
    })
}

/// `word_inj` (`ptos-spec`): cheap to elaborate, but its certificate used to
/// exhaust checker2's work budget. Lemmas are stated with `+`/`≤` and the
/// certificate used `Nat.add`/`Nat.le`; checker2 related `a + 0` to
/// `Nat.add a 0` by unfolding `Nat.add` on the literal first and exploring
/// a failing path exponential in the coefficient (512). Certificates are
/// now written in the class forms, so the lemma types match syntactically.
#[test]
fn omega_certificates_are_cheap_for_checker2() {
    checks_independently(
        "theorem w1 {t i t2 i2 : Nat} (hi : i < 512) (hi2 : i2 < 512) (h : t2 * 512 + i2 = t * 512 + i) : i2 = i := by omega\n\
         theorem w2 {t i t2 i2 : Nat} (hi : i < 512) (hi2 : i2 < 512) (h : t2 * 512 + i2 = t * 512 + i) : t2 = t := by omega\n\
         theorem w3 {t i t2 i2 : Nat} (hi : i < 512) (hi2 : i2 < 512) (h : t2 * 512 + i2 = t * 512 + i) :\n    \
           i2 = i ∧ t2 = t := by\n  constructor <;> omega\n\
         theorem w4 (x y : Nat) (h : x * 4096 + 7 ≤ y * 4096) : x < y := by omega",
    );
}

/// `t' * 512 + i' = t * 512 + i` with `i, i' < 512` gives `i' = i` (the
/// unit-coefficient equality), and literal powers such as `2 ^ 36` are
/// evaluated rather than treated as atoms.
#[test]
fn omega_unit_equalities_and_literal_powers() {
    checks_independently(
        "theorem e1 {t i t2 i2 : Nat} (hi : i < 512) (hi2 : i2 < 512) (h : t2 * 512 + i2 = t * 512 + i) : i2 = i := by omega\n\
         theorem p1 (t : Nat) (h : t < 2 ^ 36) : t * 4096 < 2 ^ 48 := by omega\n\
         theorem p2 (i : Nat) (h : i < 4) : i * 2 ^ 21 < 0x1c000000 := by omega\n\
         theorem p3 : ∀ t < 2 ^ 36, t * 4096 < 2 ^ 48 := by omega\n\
         theorem p4 (t : Nat) (h : t < 2 ^ (30 + 6)) : t < 2 ^ 36 := by omega\n\
         theorem p5 : ∃ x < 5, x > 3 := ⟨4, by decide, by decide⟩",
    );
}

// ------------------------------------------------- structure instances

/// `{ x := …, y := … }` takes its structure from the expected type wherever
/// the positional `⟨…⟩` does: definitions, aliases, arguments of generic
/// functions, list literals, `refine`, structures in `Prop`.
#[test]
fn structure_instances_use_the_expected_type() {
    accepts(
        "structure Pt where\n  x : Nat\n  y : Nat\n\
         structure Box (α : Type) where\n  val : α\n\
         structure Good (p : Pt) : Prop where\n  hx : p.x = 1\n  hy : p.y = 2\n\
         def Pt2 := Pt\n\
         def T (b : Bool) : Type := if b then Pt else Nat\n\
         def f {α : Type} (b : Box α) : α := b.val\n\
         def g {α : Type} (b : Box α) (a : α) : Box α := b\n\
         example : Pt2 := { x := 1, y := 2 }\n\
         example : T true := { x := 1, y := 2 }\n\
         example : Box _ := { val := 1 }\n\
         example : f { val := 3 } = 3 := rfl\n\
         example (n : Nat) := g { val := n } 4\n\
         example : List (Box Nat) := [{ val := 1 }, ⟨2⟩]\n\
         example (p : Pt) : { x := p.x, y := p.y } = p := rfl\n\
         example (p : Pt) (h : p = ⟨1, 2⟩) : p = { x := 1, y := 2 } := h\n\
         example (p : Pt) (h1 : p.x = 1) (h2 : p.y = 2) : Good p := id { hx := h1, hy := h2 }\n\
         example : Good ⟨1, 2⟩ := by\n  refine { hx := ?_, hy := ?_ }\n  · rfl\n  · rfl",
    );
}

// ------------------------------------------------------- if_pos / dif_pos

/// In `rw [if_pos rfl]` the `Decidable` instance comes from unifying the
/// rule with the goal: it used to be synthesized before the rewrite with
/// the proposition's type still unknown (`Decidable (?a = ?a)`, settled at
/// `Nat`), so the pattern missed an `if` on `Bool`. Matching never accepts
/// a candidate tentatively (`2 ^ ?n =?= 4096`).
#[test]
fn if_pos_instances_come_from_the_goal() {
    accepts(
        "def k (b : Bool) : Nat := if b = true then 1 else 2\n\
         example : k true = 1 := by\n  unfold k\n  rw [if_pos rfl]\n\
         def g (n : Nat) : Nat := if h : n = 3 then 1 else 2\n\
         example : g 3 = 1 := by\n  unfold g\n  rw [dif_pos rfl]\n\
         example (a : Nat) : (@ite Nat (a = a) (Nat.decEq a a) 1 2) = 1 := by\n  rw [if_pos rfl]\n\
         example (a b : Nat) (h : a ≤ b) : (if a ≤ b then 1 else 2) = 1 := by\n  rw [if_pos h]\n\
         example (l : Nat) : 4096 * l = l * 2 ^ 12 := by\n  rw [Nat.mul_comm (2 ^ 12)]",
    );
}

// --------------------------------------------------- postponed `by` blocks

/// A `by` block argument runs once the metavariables of its expected type
/// are known: in terms (synthetic opaque, elaborated last), and in `apply`
/// and `rw` rules after the unification with the goal (it used to run
/// first, on `?n < 10`).
#[test]
fn by_blocks_wait_for_their_expected_type() {
    accepts(
        "theorem bar {n : Nat} (h : n < 10) : n < 11 := by omega\n\
         theorem baz {n : Nat} (h : n < 10) : n + 0 = n := by omega\n\
         theorem lt_of {a b : Nat} (h : a < b) (c : Nat) : a < b + c := by omega\n\
         example : 3 < 5 + 2 := lt_of (by decide) 2\n\
         example : 3 < 11 := bar (by decide)\n\
         example : 3 < 11 ∧ 4 < 11 := ⟨bar (by decide), bar (by decide)⟩\n\
         example : 3 < 11 := by apply bar (by decide)\n\
         example : 3 < 11 := by apply id (bar (by decide))\n\
         example : 3 < 11 := by exact bar (by decide)\n\
         example : 3 < 11 := by refine bar (by decide)\n\
         example : 3 + 0 = 3 := by rw [baz (by decide)]",
    );
}
