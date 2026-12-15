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
