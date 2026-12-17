//! Usability regressions: `#eval` on well-founded recursion, `omega`'s
//! failure message, and the grouping of binders in printed terms.

mod common;

use common::{big_stack, with_prelude};
use std::time::{Duration, Instant};

/// Elaborate `src` after the Prelude: all messages (rendered), and the
/// time taken.
fn run(src: &str) -> (Vec<String>, Duration) {
    let src = src.to_string();
    big_stack(move || {
        let mut fe = with_prelude();
        let t = Instant::now();
        let msgs = fe.process_source(&src);
        let dt = t.elapsed();
        let idx = syntax::LineIndex::new(&src);
        (msgs.iter().map(|m| m.render(&idx)).collect(), dt)
    })
}

#[track_caller]
fn has(msgs: &[String], needle: &str) {
    assert!(msgs.iter().any(|m| m.contains(needle)), "expected a message containing {needle:?}, got:\n{}", msgs.join("\n"));
}

const DIGITS_LOG2: &str = "def digits (n : Nat) : Nat := if n < 10 then 1 else 1 + digits (n / 10)
termination_by n
decreasing_by omega

def log2 (n : Nat) : Nat :=
  if n < 2 then 0 else 1 + log2 (n / 2)
termination_by n
decreasing_by omega
";

/// `#eval` unfolds a definition by well-founded recursion through its
/// unfolding equation, not through `WellFounded.fix` and the proof of
/// termination (exponential in the recursion depth: `digits 12345` used
/// not to finish in minutes).
#[test]
fn eval_well_founded_is_fast() {
    // 6 s by unfolding `WellFounded.fix`: fails in bounded time if the
    // unfolding equations are not used.
    let (m, dt) = run(&format!("{DIGITS_LOG2}\n#eval digits 1234"));
    has(&m, "10:1: info: 4");
    assert!(dt < Duration::from_secs(3), "#eval digits 1234 took {dt:?}");
    let src = format!("{DIGITS_LOG2}\n#eval digits 123456789\n#eval log2 (2 ^ 60)\n#eval digits 12345\n#eval log2 8");
    let (m, dt) = run(&src);
    assert!(!m.iter().any(|s| s.contains("error")), "{m:?}");
    has(&m, "10:1: info: 9");
    has(&m, "11:1: info: 60");
    has(&m, "12:1: info: 5");
    has(&m, "13:1: info: 3");
    assert!(dt < Duration::from_secs(10), "#eval took {dt:?}");
}

#[test]
fn eval_well_founded_variants() {
    // Universe-polymorphic, with implicit arguments, a `dite`, and a
    // mutual block.
    let src = "def count {α : Type u} (f : α → α) (x : α) (n : Nat) : Nat :=
  if n < 2 then 0 else 1 + count f (f x) (n / 2)
termination_by n
decreasing_by omega
#eval count (fun (b : Bool) => !b) true 1000000

def sumTo (n : Nat) : Nat := if h : n = 0 then 0 else n + sumTo (n - 1)
termination_by n
decreasing_by omega
#eval sumTo 300

mutual
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
termination_by n => n
def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
termination_by n => n
end
#eval isEven 1001
";
    let (m, dt) = run(src);
    assert!(!m.iter().any(|s| s.contains("error")), "{m:?}");
    has(&m, "5:1: info: 19");
    has(&m, "10:1: info: 45150");
    has(&m, "22:1: info: Bool.false");
    assert!(dt < Duration::from_secs(10), "#eval took {dt:?}");
}

/// `#reduce` still unfolds by the definitions' values, and proofs still
/// cannot use `#eval`'s unfolding: `decide` does not compute `log2 8`.
#[test]
fn eval_unfolding_is_eval_only() {
    let src = format!("{DIGITS_LOG2}\nexample : log2 8 = 3 := by decide\nexample : log2 8 = 3 := by simp [log2]");
    let (m, _) = run(&src);
    has(&m, "10:28: decide failed");
    assert_eq!(m.iter().filter(|s| s.contains("error") || s.contains("failed")).count(), 1, "{m:?}");
}

/// `omega` prints its facts with the arithmetic operators, as Lean does,
/// not as the normalizer's `Nat.add`, `Nat.succ`, ….
#[test]
fn omega_failure_uses_notation() {
    let (m, _) = run("theorem t (n : Nat) : n + 2 ≤ n + 1 := by omega");
    has(&m, "omega could not prove the goal: no contradiction found from the facts\n  n + 1 + 1 ≤ n + 2");
    let (m, _) = run("theorem t (n m : Nat) (h : n + 1 ≤ m) : n * 3 + 1 ≤ n + 2 - m / 2 % 5 := by omega");
    has(&m, "omega could not prove the goal");
    assert!(!m.iter().any(|s| s.contains("Nat.add") || s.contains("Nat.sub") || s.contains("Nat.succ") || s.contains("Nat.mul")), "{m:?}");
    has(&m, "  n + 1 ≤ m");
}

/// Consecutive binders with the same type and binder info are printed as
/// one group, as in Lean (`lean` 4.x output in the comments).
#[test]
fn binder_grouping() {
    let src = "theorem a1 (p q : Prop) (h : p ∧ q) : q ∧ p := ⟨h.2, h.1⟩
#check a1
theorem a2 {α : Type} (a b : α) (h : a = b) : b = a := h.symm
#check @a2
#check ∀ (n m : Nat) (h : n = m) (h' : n = m), m = n
#check fun (a b : Nat) (c : Nat) => a + b + c
#check ∀ (α β : Type) (x : α) (y : α) (z : β), x = y ∧ z = z
#check ∀ (f : Nat → Nat) (g : Nat → Nat), f = g
#check ∀ {n m : Nat} (k l : Nat), n + m = k + l
#check ∀ (α : Type) (x : α) (β : Type) (y : β), x = x ∧ y = y
#check ∀ (α : Type) (x : α) (l : List α) (l' : List α), x :: l = l'
";
    let (m, _) = run(src);
    // a1 : ∀ (p q : Prop), p ∧ q → q ∧ p
    has(&m, "2:1: info: a1 : ∀ (p q : Prop), p ∧ q → q ∧ p");
    // @a2 : ∀ {α : Type} (a b : α), a = b → b = a
    has(&m, "4:1: info: a2 : ∀ {α : Type} (a b : α), a = b → b = a");
    // ∀ (n m : Nat), n = m → n = m → m = n : Prop
    has(&m, "5:1: info: ∀ (n m : Nat), n = m → n = m → m = n : Prop");
    // fun a b c => a + b + c (Lean hides the types by default)
    has(&m, "6:1: info: fun (a b c : Nat) => a + b + c : Nat → Nat → Nat → Nat");
    // ∀ (α β : Type) (x y : α) (z : β), x = y ∧ z = z
    has(&m, "7:1: info: ∀ (α β : Type) (x y : α) (z : β), x = y ∧ z = z : Prop");
    // ∀ (f g : Nat → Nat), f = g
    has(&m, "8:1: info: ∀ (f g : Nat → Nat), f = g : Prop");
    // ∀ {n m : Nat} (k l : Nat), n + m = k + l
    has(&m, "9:1: info: ∀ {n m : Nat} (k l : Nat), n + m = k + l : Prop");
    // ∀ (α : Type) (x : α) (β : Type) (y : β), x = x ∧ y = y
    has(&m, "10:1: info: ∀ (α : Type) (x : α) (β : Type) (y : β), x = x ∧ y = y : Prop");
    // ∀ (α : Type) (x : α) (l l' : List α), x :: l = l'
    has(&m, "11:1: info: ∀ (α : Type) (x : α) (l l' : List α), x :: l = l' : Prop");
}
