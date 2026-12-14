//! Regression tests for elaborator gaps: course-of-values structural
//! recursion (`brecOn`), function-typed results, the well-founded fallback
//! notice and `termination_by structural`, instance heads behind reducible
//! abbreviations, decidability instances on `Nat` comparisons.

mod common;

use common::{accepts, big_stack, rejects, with_prelude};

/// The info messages produced by `src` after the Prelude (and no errors).
fn infos(src: &str) -> Vec<String> {
    let src = src.to_string();
    big_stack(move || {
        let mut fe = with_prelude();
        let msgs = fe.process_source(&src);
        let idx = syntax::LineIndex::new(&src);
        let errs: Vec<String> = msgs.iter().filter(|m| m.is_error()).map(|m| m.render(&idx)).collect();
        assert!(errs.is_empty(), "unexpected errors:\n{}", errs.join("\n"));
        msgs.iter().filter(|m| !m.is_error()).map(|m| m.render(&idx)).collect()
    })
}

const FIB: &str = "def fib : Nat → Nat\n  | 0 => 0\n  | 1 => 1\n  | n + 2 => fib n + fib (n + 1)\n";

// ---------------------------------------------------------------- brecOn

#[test]
fn fib_is_structural_and_reduces() {
    accepts(&format!("{FIB}example : fib 20 = 6765 := by decide"));
    accepts(&format!("{FIB}example : fib 10 = 55 := rfl"));
    accepts(&format!("{FIB}theorem t (n : Nat) : fib (n + 2) = fib n + fib (n + 1) := rfl"));
    accepts(&format!("{FIB}theorem t (n : Nat) : fib (n + 2) = fib n + fib (n + 1) := by rw [fib]"));
    accepts(&format!("{FIB}theorem t (n : Nat) : fib (n + 2) = fib n + fib (n + 1) := by simp [fib]"));
    // No well-founded fallback: no notice.
    assert!(infos(FIB).is_empty());
}

#[test]
fn below_and_brecon_are_generated() {
    accepts("#check @Nat.below\n#check @Nat.brecOn\n#check @List.brecOn");
    accepts(
        "inductive Tree where\n  | leaf : Tree\n  | node : Tree → Tree → Tree\n\
         example : Tree.brecOn (motive := fun _ => Nat) (.node .leaf .leaf) (fun _ _ => 7) = 7 := rfl",
    );
}

#[test]
fn course_of_values_on_lists_trees_and_indexed_families() {
    accepts(
        "def everyOther {α : Type} : List α → List α\n  | [] => []\n  | [a] => [a]\n  | a :: _ :: rest => a :: everyOther rest\n\
         example : everyOther [1, 2, 3, 4, 5] = [1, 3, 5] := rfl",
    );
    accepts(
        "inductive Tree where\n  | leaf : Tree\n  | node : Tree → Tree → Tree\n\
         def Tree.grand : Tree → Nat\n  | .leaf => 0\n  | .node .leaf r => 1 + Tree.grand r\n  \
         | .node (.node a b) r => Tree.grand a + Tree.grand b + Tree.grand r\n\
         example : Tree.grand (.node (.node .leaf .leaf) (.node .leaf .leaf)) = 1 := rfl",
    );
    accepts(
        "inductive Vec (α : Type u) : Nat → Type u where\n  | nil : Vec α 0\n  | cons : α → Vec α n → Vec α (n + 1)\n\
         def Vec.alt : Vec Nat n → Nat\n  | .nil => 0\n  | .cons a .nil => a\n  | .cons a (.cons _ v) => a + Vec.alt v\n\
         example : Vec.alt (.cons 1 (.cons 2 (.cons 3 .nil))) = 4 := by decide",
    );
    // A varying second argument.
    accepts(
        "def addAll : Nat → Nat → Nat\n  | 0, m => m\n  | 1, m => m + 1\n  | n + 2, m => addAll n (m + 2)\n\
         example : addAll 7 3 = 10 := by decide",
    );
    // Three levels deep.
    accepts(
        "def trib : Nat → Nat\n  | 0 => 0\n  | 1 => 1\n  | 2 => 1\n  | n + 3 => trib n + trib (n + 1) + trib (n + 2)\n\
         example : trib 10 = 149 := by decide",
    );
}

// ---------------------------------------------------------------- function-typed results

#[test]
fn function_typed_results_are_structural() {
    // Partially applied recursive call: recursion at arity 1.
    accepts("def g : Nat → Nat → Nat\n  | 0 => id\n  | n + 1 => g n\nexample : g 3 4 = 4 := by decide");
    accepts(
        "def f : Nat → (Nat → Nat)\n  | 0 => fun m => m\n  | n + 1 => fun m => f n (m + 1)\nexample : f 3 4 = 7 := by decide",
    );
    accepts(
        "def h : Nat → Nat → Nat\n  | 0 => fun m => m\n  | n + 1 => fun m => h n m + 1\n\
         def hs : Nat → (Nat → Nat)\n  | 0 => h 0\n  | n + 1 => hs n\nexample : hs 2 5 = 5 := by decide",
    );
    assert!(infos("def g : Nat → Nat → Nat\n  | 0 => id\n  | n + 1 => g n").is_empty());
}

// ---------------------------------------------------------------- WF fallback

#[test]
fn well_founded_fallback_is_reported() {
    let is = infos("def down (n : Nat) : Nat := if n = 0 then 0 else down (n - 1)");
    assert!(is.iter().any(|m| m.contains("compiled by well-founded recursion")), "{is:?}");
    // Explicit `termination_by`: no notice.
    let is = infos("def down (n : Nat) : Nat := if n = 0 then 0 else down (n - 1)\ntermination_by n");
    assert!(is.is_empty(), "{is:?}");
}

#[test]
fn termination_by_structural() {
    accepts(&format!("{FIB}termination_by structural n => n\nexample : fib 20 = 6765 := by decide"));
    accepts(
        "def add (n m : Nat) : Nat := match m with\n  | 0 => n\n  | k + 1 => Nat.succ (add n k)\n\
         termination_by structural m\nexample : add 2 3 = 5 := rfl",
    );
    accepts("def len {α : Type} : List α → Nat\n  | [] => 0\n  | _ :: t => len t + 1\ntermination_by structural");
    rejects(
        "def down (n : Nat) : Nat := if n = 0 then 0 else down (n - 1)\ntermination_by structural n",
        "termination_by structural",
    );
    // The fixed argument cannot be the structural one.
    rejects(
        "def add (n m : Nat) : Nat := match m with\n  | 0 => n\n  | k + 1 => Nat.succ (add n k)\ntermination_by structural n",
        "passed unchanged",
    );
    rejects(
        "def add (n m : Nat) : Nat := match m with\n  | 0 => n\n  | k + 1 => Nat.succ (add n k)\ntermination_by structural z",
        "not an argument",
    );
}

// ---------------------------------------------------------------- instances

#[test]
fn instance_heads_behind_reducible_abbreviations() {
    accepts(
        "structure MyFin (n : Nat) where\n  val : Nat\n  lt : val < n\n\
         theorem MyFin.ext {n : Nat} {a b : MyFin n} (h : a.val = b.val) : a = b := by\n  cases a\n  cases b\n  simp at h\n  subst h\n  rfl\n\
         instance foo {n : Nat} : DecidableEq (MyFin n) := fun a b =>\n  \
         if h : a.val = b.val then Decidable.isTrue (MyFin.ext h)\n  \
         else Decidable.isFalse (fun e => h (congrArg MyFin.val e))\n\
         example : (⟨1, by decide⟩ : MyFin 3) = ⟨1, by decide⟩ := by decide\n\
         example : (⟨1, by decide⟩ : MyFin 3) ≠ ⟨2, by decide⟩ := by decide",
    );
}

/// The value of the constant `n` after elaborating `src` (printed).
fn value_of(src: &str, n: &str) -> String {
    let (src, n) = (src.to_string(), n.to_string());
    big_stack(move || {
        let mut fe = with_prelude();
        let msgs = fe.process_source(&src);
        assert!(msgs.iter().all(|m| !m.is_error()), "{msgs:?}");
        match fe.env.get(&kernel::Name::from_dotted(&n)) {
            Some(kernel::env::ConstantInfo::Definition { value, .. }) => format!("{value}"),
            _ => panic!("`{n}` is not a definition"),
        }
    })
}

#[test]
fn nat_le_instances_are_direct() {
    let pre = "def mkD (p : Prop) [d : Decidable p] : Decidable p := d\n";
    // Not `Nat.decLt 7 x` (found by unfolding `<` to `succ n ≤ m`).
    let v = value_of(&format!("{pre}def i (x : Nat) : Decidable (8 ≤ x) := mkD (8 ≤ x)"), "i");
    assert!(v.contains("Nat.decLe") && !v.contains("Nat.decLt"), "{v}");
    let v = value_of(&format!("{pre}def i (x k : Nat) : Decidable (2 ^ k ≤ x) := mkD (2 ^ k ≤ x)"), "i");
    assert!(v.contains("Nat.decLe") && !v.contains("Nat.decLt"), "{v}");
    let v = value_of(&format!("{pre}def i (x : Nat) : Decidable (2 ^ 64 ≤ x) := mkD (2 ^ 64 ≤ x)"), "i");
    assert!(v.contains("Nat.decLe") && !v.contains("Nat.decLt") && !v.contains("18446744073709551615"), "{v}");
    let v = value_of(&format!("{pre}def i (x : Nat) : Decidable (x < 8) := mkD (x < 8)"), "i");
    assert!(v.contains("Nat.decLt"), "{v}");
    // The recursive reference of an instance being defined is not a local instance.
    let v = value_of(&format!("{pre}def i (x : Nat) : Decidable (3 ≤ x) := mkD (3 ≤ x)"), "i");
    assert!(!v.contains("BVar") && v.contains("Nat.decLe"), "{v}");
    accepts("example : 2 ^ 10 ≤ 1024 := by decide");
    accepts("example : ¬ (2 ^ 64 ≤ 2 ^ 63) := by decide");
    accepts("example (k : Nat) (h : k = 3) : 2 ^ k ≤ 8 := by subst h; decide");
}

// ---------------------------------------------------------------- ▸

#[test]
fn subst_notation() {
    accepts("theorem t (a b : Nat) (p : Nat → Prop) (h : a = b) (ha : p a) : p b := h ▸ ha");
    // The expected type is rewritten with `h.symm` when only `a` occurs.
    accepts("theorem t (a b : Nat) (p : Nat → Prop) (h : a = b) (hb : p b) : p a := h ▸ hb");
    accepts("theorem t (a b : Nat) (h : a = b) : b = a := h ▸ rfl");
    accepts("theorem t (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c := h2 ▸ h1");
    accepts("theorem t (p q : Prop) (h : p ↔ q) (hp : p) : q := h ▸ hp");
    // Without an expected type: the term's type is rewritten.
    accepts("theorem t (a b : Nat) (p : Nat → Prop) (h : a = b) (ha : p a) : p b := by\n  have hb := h ▸ ha\n  exact hb");
    // Data.
    accepts(
        "structure V (n : Nat) where\n  x : Nat\n\
         def cast' (a b : Nat) (h : a = b) (v : V a) : V b := h ▸ v",
    );
    rejects("theorem t (a b : Nat) (h : a = b) (q : 1 = 1) : 2 = 2 := h ▸ q", "neither");
    rejects("theorem t (a b : Nat) (p : Prop) (h : a = b) (q : p) : p := by\n  have r := h ▸ q\n  exact r", "neither");
    rejects("theorem t (p : Prop) (q : p) (h : p) : p := h ▸ q", "equality is expected");
}

// ---------------------------------------------------------------- split on match

#[test]
fn split_on_match() {
    accepts(
        "def isZero : Nat → Bool\n  | 0 => true\n  | _ + 1 => false\n\
         theorem t (n : Nat) : isZero n = true ∨ isZero n = false := by\n  unfold isZero\n  split\n  \
         · exact Or.inl rfl\n  · exact Or.inr rfl",
    );
    // Nested patterns: one goal per alternative.
    accepts(
        "def pred2 (n : Nat) : Nat :=\n  match n with\n  | 0 => 0\n  | 1 => 0\n  | k + 2 => k\n\
         theorem t (n : Nat) : pred2 n ≤ n := by\n  unfold pred2\n  split\n  \
         · exact Nat.le_refl 0\n  · exact Nat.zero_le 1\n  · omega",
    );
    // A non-variable discriminant: the equation is a hypothesis.
    accepts(
        "theorem t (f : Nat → Nat) (x : Nat) (h : f x = 0) : (match f x with | 0 => 1 | _ + 1 => 2) = 1 := by\n  \
         split\n  · rfl\n  · omega",
    );
    accepts(
        "def hd : List Nat → Nat\n  | [] => 0\n  | a :: _ => a\n\
         theorem t (l : List Nat) (h : ∀ (a : Nat) (t : List Nat), l = a :: t → a = 0) : hd l = 0 := by\n  unfold hd\n  split\n  \
         · rfl\n  · exact h _ _ rfl",
    );
    rejects("theorem t (n : Nat) : n = n := by\n  split", "split failed");
}
