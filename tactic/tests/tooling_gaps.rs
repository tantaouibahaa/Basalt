//! Regression tests for tooling gaps hit while proving theorems about the
//! ARM64 model: big literals, `injection` and `rw` on expensive goals,
//! `cases h : e`, structure instances, omega certificates, postponed `by`
//! blocks and `if_pos` instances.

mod common;

use common::accepts;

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
