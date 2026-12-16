//! Regression tests for elaborator gaps: course-of-values structural
//! recursion (`brecOn`), function-typed results, the well-founded fallback
//! notice and `termination_by structural`, instance heads behind reducible
//! abbreviations, decidability instances on `Nat` comparisons,
//! structure-instance patterns, `⊕` / `Sum`, `contradiction` without
//! `decide`, implicit lambdas, `cases`/`induction … using` on mutual and
//! nested inductives, name resolution in `unfold`, uses of declarations
//! that failed, and `omega` on goals that are not arithmetic.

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

// ---------------------------------------------------------------- structure-instance patterns

const POINT: &str = "structure P where\n  x : Nat\n  y : Nat\n";

#[test]
fn struct_inst_patterns_in_match_equations_and_fun() {
    // `match`, with every field given.
    accepts(&format!(
        "{POINT}def f (p : P) : Nat := match p with\n  | {{ x := a, y := b }} => a + b\n\
         example : f ⟨1, 2⟩ = 3 := rfl"
    ));
    // Equations, with a partial field list: missing fields are `_`.
    accepts(&format!(
        "{POINT}def g : P → Nat\n  | {{ x := a }} => a\nexample : g ⟨1, 2⟩ = 1 := rfl\n\
         def g' : P → Nat\n  | {{ }} => 7\nexample : g' ⟨1, 2⟩ = 7 := rfl"
    ));
    // `fun` patterns, typed by an ascription or by the expected type.
    accepts(&format!(
        "{POINT}def h := fun ({{ y := b }} : P) => b\nexample : h ⟨1, 2⟩ = 2 := rfl\n\
         def h' : P → Nat := fun {{ y := b, x := a }} => b - a\nexample : h' ⟨1, 5⟩ = 4 := rfl"
    ));
    // In a tactic-mode `match`.
    accepts(&format!(
        "{POINT}theorem t (p : P) : p.x + p.y = p.y + p.x := by\n  match p with\n  \
         | {{ x := a, y := b }} => exact Nat.add_comm a b"
    ));
}

#[test]
fn struct_inst_patterns_nested_and_inherited() {
    // Nested structure and constructor patterns, with fall-through rows.
    accepts(&format!(
        "{POINT}structure Q where\n  p : P\n  z : Bool\n\
         def k : Q → Nat\n  | {{ p := {{ x := 0 }}, z := true }} => 100\n  \
         | {{ p := {{ x := n + 1, y := m }}, z := false }} => n + m\n  | {{ z := _ }} => 7\n\
         example : k ⟨⟨0, 5⟩, true⟩ = 100 := rfl\nexample : k ⟨⟨3, 5⟩, false⟩ = 7 := rfl\n\
         example : k ⟨⟨4, 5⟩, false⟩ = 8 := rfl\nexample : k ⟨⟨0, 5⟩, false⟩ = 7 := rfl\n\
         example : k ⟨⟨1, 5⟩, true⟩ = 7 := rfl"
    ));
    // Parameterized structures, and fields of an `extends` parent.
    accepts(
        "structure Pair (α : Type) where\n  fst : α\n  snd : α\n\
         def Pair.swap {α : Type} : Pair α → Pair α\n  | { fst := a, snd := b } => ⟨b, a⟩\n\
         example : (Pair.swap ⟨1, 2⟩).fst = 2 := rfl",
    );
    accepts(&format!(
        "{POINT}structure R extends P where\n  w : Nat\n\
         def r : R → Nat\n  | {{ x := a, w := c }} => a + c\n\
         example : r {{ x := 1, y := 2, w := 3 }} = 4 := rfl"
    ));
}

#[test]
fn struct_inst_pattern_errors() {
    rejects(
        &format!("{POINT}def f : P → Nat\n  | {{ q := a }} => a"),
        "`q` is not a field of structure `P`",
    );
    rejects(
        &format!("{POINT}def f : P → Nat\n  | {{ x := a, x := b }} => a"),
        "field `x` has already been specified",
    );
    rejects(
        "def f (n : Nat) : Nat := match n with\n  | { x := a } => a",
        "is not a structure",
    );
    rejects(
        &format!("{POINT}def f (q p : P) : Nat := match p with\n  | {{ q with x := a }} => a"),
        "not allowed in patterns",
    );
    rejects(
        &format!("{POINT}def f : P → Nat\n  | {{ x := 0 }} => 0"),
        "missing cases",
    );
}

// ---------------------------------------------------------------- `⊕` and `Sum`

#[test]
fn sum_notation_and_prelude() {
    accepts(
        "example : (Nat ⊕ Bool) = Sum Nat Bool := rfl\n\
         example : (Nat ⊕ Bool ⊕ Nat) = Sum Nat (Sum Bool Nat) := rfl\n\
         example : (Nat × Nat ⊕ Nat) = Sum (Nat × Nat) Nat := rfl\n\
         example : (Nat ⊕ Nat → Nat) = (Sum Nat Nat → Nat) := rfl\n\
         example : (True ⊕' (1 = 1)) = PSum True (1 = 1) := rfl",
    );
    accepts(
        "def s : Nat ⊕ Bool := .inl 3\n\
         example : Sum.elim (fun n => n + 1) (fun b => cond b 1 0) s = 4 := rfl\n\
         example (f : Nat → Nat) (g : Bool → Nat) (b : Bool) : Sum.elim f g (.inr b) = g b := by simp\n\
         def toNat : Nat ⊕ Bool → Nat\n  | .inl n => n\n  | .inr b => cond b 1 0\n\
         example : toNat (.inr true) = 1 := rfl\n\
         example (p : PSum False (1 = 1)) : 1 = 1 := match p with\n  | .inl h => h.elim\n  | .inr h => h",
    );
    // Decidable equality, and the injectivity / disjointness lemmas.
    accepts(
        "example : (Sum.inl 3 : Nat ⊕ Bool) = .inl 3 := by decide\n\
         example : (Sum.inl 3 : Nat ⊕ Bool) ≠ .inr true := by decide\n\
         example : (Sum.inr false : Nat ⊕ Bool) ≠ .inr true := by decide\n\
         example (a : Nat) (b : Bool) : (Sum.inl a : Nat ⊕ Bool) ≠ .inr b := by simp\n\
         example (a b : Nat) (h : (Sum.inl a : Nat ⊕ Bool) = .inl b) : a = b := Sum.inl.inj h\n\
         example (a : Nat) (b : Bool) (h : (Sum.inr b : Nat ⊕ Bool) = .inl a) : False := by contradiction",
    );
    // Pretty-printed with the notation.
    let out = infos("#check (Sum.inl 1 : Nat ⊕ Bool ⊕ Nat)");
    assert!(
        out.iter().any(|m| m.contains(": Nat ⊕ Bool ⊕ Nat")),
        "{out:?}"
    );
}

// ---------------------------------------------------------------- `contradiction` does not `decide`

#[test]
fn contradiction_does_not_decide() {
    // Lean's default `contradiction` does not evaluate decidable hypotheses.
    rejects(
        "theorem t (q : Prop) (h : ¬(2 < 3)) : q := by contradiction",
        "contradiction failed",
    );
    rejects(
        "theorem t (q : Prop) (h : 10 ≤ 3 ∧ True) : q := by contradiction",
        "contradiction failed",
    );
    // An explicit `decide` or `simp` does it.
    accepts("theorem t (q : Prop) (h : ¬(2 < 3)) : q := absurd (by decide) h");
    accepts("theorem t (q : Prop) (h : ¬(2 < 3)) : q := by simp at h");
    accepts("theorem t (q : Prop) (h : 10 ≤ 3 ∧ True) : q := by\n  exact absurd h.1 (by decide)");
}

#[test]
fn contradiction_on_empty_indexed_families() {
    // As Lean's `elimEmptyInductive`: case splits that close every branch.
    accepts("theorem t (q : Prop) (h : 5 < 3) : q := by contradiction");
    accepts("theorem t (q : Prop) (h : 7 ≤ 2) : q := by contradiction");
    accepts(
        "inductive Ev : Nat → Prop where\n  | zero : Ev 0\n  | add2 : Ev n → Ev (n + 2)\n\
         theorem t (q : Prop) (h : Ev 3) : q := by contradiction",
    );
    accepts("inductive Void : Type\ntheorem t (q : Prop) (v : Void) : q := by contradiction");
    rejects(
        "inductive Ev : Nat → Prop where\n  | zero : Ev 0\n  | add2 : Ev n → Ev (n + 2)\n\
         theorem t (h : Ev 4) : False := by contradiction",
        "contradiction failed",
    );
    rejects(
        "theorem t (n : Nat) (h : n < 3) : False := by contradiction",
        "contradiction failed",
    );
}

// ---------------------------------------------------------------- include / omit

#[test]
fn include_and_omit() {
    // An included variable is a parameter even when unused.
    accepts(
        "section\nvariable (n : Nat) (h : n = 3)\ninclude h\ntheorem t : True := trivial\nend\n\
         example : t 3 rfl = True.intro := rfl",
    );
    // Without `include`, it is not.
    accepts("section\nvariable (n : Nat) (h : n = 3)\ntheorem t : True := trivial\nend\nexample : t = True.intro := rfl");
    // `omit` undoes it.
    accepts(
        "section\nvariable (n : Nat)\ninclude n\ntheorem t1 : True := trivial\nomit n\ntheorem t2 : True := trivial\nend\n\
         example : t1 0 = t2 := rfl",
    );
    // `include` is scoped to its section.
    accepts(
        "section\nvariable (n : Nat)\nsection\ninclude n\ntheorem t1 : True := trivial\nend\n\
         theorem t2 : True := trivial\nend\nexample : t1 0 = t2 := rfl",
    );
    rejects("section\nvariable (n : Nat)\ninclude m\nend", "invalid 'include', variable 'm' has not been declared");
    rejects("omit n", "invalid 'omit', variable 'n' has not been declared");
}

#[test]
fn trivial_term_and_postponed_patterns() {
    accepts("example : True := trivial\nexample : True ∧ True := ⟨trivial, trivial⟩");
    accepts(
        "structure Pt where\n  x : Nat\n  y : Nat\n\
         def f (l : List Pt) : List Nat := l.map fun ⟨a, b⟩ => a + b\n\
         example : f [⟨1, 2⟩] = [3] := rfl",
    );
    // The type never becomes known: still an error, not a hang.
    rejects("def g := fun ⟨a, b⟩ => a + b", "");
}

// ---------------------------------------------------------------- implicit lambdas

#[test]
fn implicit_lambda_as_in_lean() {
    // The expected type is put in whnf: a definition hiding `∀ {m}`.
    accepts("def P (n : Nat) : Prop := ∀ {m : Nat}, m = n → True\ntheorem t (n : Nat) : P n := fun _ => True.intro");
    // A leading strict-implicit binder does not start it (Lean's
    // `useImplicitLambda`), so `_` binds `a` and `n` gets `a = a`.
    rejects(
        "def f : ∀ ⦃a : Nat⦄, a = a → Nat → Nat := fun _ n => n",
        "type mismatch",
    );
    // `no_implicit_lambda%` and `@fun` disable it.
    rejects(
        "def f : ∀ {a : Nat}, a = a → Nat := no_implicit_lambda% (fun _ => 1)",
        "failed to synthesize",
    );
    accepts("def f : ∀ {a : Nat}, a = a → Nat := @fun _ _ => 1");
    // A mismatch of the body names the introduced locals, as Lean does.
    rejects(
        "theorem t : ∀ {m : Nat}, m = m := Nat.zero",
        "the following variables have been introduced by the implicit lambda feature\n  m : Nat",
    );
    // A `by` block gets the binder in its goal (and `exact` its own
    // implicit lambda).
    accepts("theorem t : ∀ {m : Nat}, m = m := by intro m; exact rfl");
    accepts("theorem t : ∀ {m : Nat}, m = m := by exact rfl");
}

// ---------------------------------------------------------------- mutual and nested inductives

const MEV: &str = "mutual\ninductive Ev : Nat → Prop where\n  | zero : Ev 0\n  | succ {n : Nat} : Od n → Ev (n + 1)\n\
                   inductive Od : Nat → Prop where\n  | succ {n : Nat} : Ev n → Od (n + 1)\nend\n";

#[test]
fn induction_on_mutual_families() {
    // As in Lean, plain `induction` does not know the other motive.
    rejects(
        &format!("{MEV}theorem t (n : Nat) (h : Ev n) : True := by\n  induction h"),
        "induction: `Ev` is mutually inductive: give the motives of the other types, `induction h using Ev.rec (motive_2 := …)`, or use `cases`",
    );
    // Two constructors named `succ`: qualify them.
    accepts(&format!(
        "{MEV}theorem t (n : Nat) (h : Ev n) : n % 2 = 0 := by\n  \
         induction h using Ev.rec (motive_2 := fun n _ => n % 2 = 1) with\n  \
         | zero => rfl\n  | Ev.succ h ih => omega\n  | Od.succ h ih => omega"
    ));
    rejects(
        &format!(
            "{MEV}theorem t (n : Nat) (h : Ev n) : n % 2 = 0 := by\n  \
             induction h using Ev.rec (motive_2 := fun n _ => n % 2 = 1) with\n  \
             | zero => rfl\n  | succ h ih => omega"
        ),
        "ambiguous alternative name `succ`: write one of `Ev.succ`, `Od.succ`",
    );
    rejects(
        &format!("{MEV}theorem t (n : Nat) (h : Ev n) : True := by\n  induction h using Ev.rec (motive_1 := fun _ _ => True)"),
        "the motive `motive_1` (of the major premise) is computed from the goal",
    );
    rejects(
        &format!("{MEV}theorem t (n : Nat) (h : Ev n) : True := by\n  induction h using Od.rec (motive_1 := fun _ _ => True)"),
        "`using`: named arguments are only supported with the recursor of the major premise's type",
    );
    rejects(
        &format!("{MEV}theorem t (n : Nat) (h : Ev n) : True := by\n  induction h using Ev.rec (motive_3 := fun _ _ => True)"),
        "`Ev.rec` has no motive `motive_3` (its motives: `motive_1`, `motive_2`)",
    );
    rejects(
        &format!("{MEV}theorem t (n : Nat) (h : Ev n) : True := by\n  cases h using Ev.rec"),
        "`Ev.rec`: could not determine its argument `motive_2`",
    );
    // `rcases` / `obtain` go through `cases`.
    accepts(&format!(
        "{MEV}theorem t (n : Nat) (h : Od n) : n ≥ 1 := by\n  obtain ⟨h'⟩ := h\n  omega"
    ));
}

const TREE: &str = "inductive Tree where\n  | leaf : Nat → Tree\n  | node : List Tree → Tree\n";

/// Nested inductives: `checker2` does not take them yet, so only the kernel
/// and `export::replay` check these.
fn accepts_nested(src: &str) {
    let src = src.to_string();
    big_stack(move || {
        let mut fe = with_prelude();
        let msgs = fe.process_source(&src);
        let errs = common::render_errors(&src, &msgs);
        assert!(errs.is_empty(), "unexpected errors:\n{}\nin:\n{src}", errs.join("\n"));
        let text = export::write(&fe.decls, Some(&fe.env));
        assert!(export::replay(&text).is_accept());
    });
}

#[test]
fn cases_and_match_on_nested_inductives() {
    accepts_nested(&format!(
        "{TREE}theorem t (t : Tree) (h : t = Tree.leaf 1) : ∃ n, t = Tree.leaf n := by\n  \
         cases t with\n  | leaf n => exact ⟨n, rfl⟩\n  | node ts => cases h\n\
         theorem u (ts : List Tree) (h : Tree.node ts = Tree.node []) : ts = [] := by\n  injection h\n\
         def Tree.kids : Tree → List Tree\n  | .leaf _ => []\n  | .node ts => ts\n\
         example : (Tree.node [.leaf 1]).kids.length = 1 := rfl\n\
         theorem v (t : Tree) : True := by\n  \
         induction t using Tree.rec (motive_2 := fun _ => True) with\n  \
         | leaf => trivial\n  | node ts ih => trivial\n  | nil => trivial\n  | cons t ts ih1 ih2 => trivial"
    ));
    rejects(
        &format!("{TREE}theorem t (t : Tree) : True := by\n  induction t"),
        "induction: `Tree` is a nested inductive type",
    );
    // Structural recursion through the nested occurrence (`Tree.brecOn`).
    accepts_nested(&format!(
        "{TREE}def Tree.depth : Tree → Nat\n  | .leaf _ => 0\n  | .node [] => 1\n  | .node (t :: _) => t.depth + 1\n\
         example : (Tree.node [.node [.leaf 0]]).depth = 2 := rfl"
    ));
}

// ---------------------------------------------------------------- name resolution

#[test]
fn unfold_of_the_declaration_being_defined() {
    // As in Lean, `natStd` inside `Env.Extends.natStd` is the theorem being
    // defined (a local), not the global `natStd`: say so, and how to reach
    // the global.
    rejects(
        "def natStd (n : Nat) : Bool := n == n\n\
         theorem Env.Extends.natStd (n : Nat) : _root_.natStd n = (n == n) := by\n  unfold natStd\n  rfl",
        "unfold failed: local variable `natStd` has no definition (`natStd` refers to `Env.Extends.natStd`, the declaration being defined); write `_root_.natStd` for the global `natStd`",
    );
    accepts(
        "def natStd (n : Nat) : Bool := n == n\n\
         theorem Env.Extends.natStd (n : Nat) : _root_.natStd n = (n == n) := by\n  unfold _root_.natStd",
    );
    // `simp [natStd]` and `rw [natStd]` use the recursive reference, as in
    // Lean (whose termination check then fails).
    rejects(
        "def natStd (n : Nat) : Bool := n == n\n\
         theorem Env.Extends.natStd (n : Nat) : _root_.natStd n = (n == n) := by\n  simp [natStd]",
        "fail to show termination",
    );
}

#[test]
fn uses_of_a_failed_declaration() {
    let bad = "structure Env where\n  x : Nat\ndef Env.Ok (e : Env) : Prop := e.x = e.x\n\
               theorem Env.Ok.mono {e : Env} (h : Env.Ok e) : e.x = 0 := by\n  exact h\n";
    for use_ in [
        "theorem u (e : Env) (h : Env.Ok e) : e.x = 0 := h.mono",
        "theorem u (e : Env) (h : Env.Ok e) : e.x = 0 := Env.Ok.mono h",
        "namespace Env\ntheorem u (e : Env) (h : Env.Ok e) : e.x = 0 := Ok.mono h\nend Env",
        "open Env in\ntheorem u (e : Env) (h : Env.Ok e) : e.x = 0 := Ok.mono h",
        "theorem u (e : Env) (h : Env.Ok e) : e.x = 0 := by\n  exact Env.Ok.mono h",
    ] {
        let errs = common::errors(&format!("{bad}{use_}"));
        assert!(
            errs.iter().any(|e| e.contains("unknown constant `Env.Ok.mono` (its declaration failed to elaborate)")),
            "{use_}:\n{}",
            errs.join("\n")
        );
        assert!(!errs.iter().any(|e| e.contains("field notation")), "{use_}:\n{}", errs.join("\n"));
    }
    let bad2 = "theorem bad : 1 = 2 := rfl\n";
    for use_ in [
        "theorem u : 1 = 2 := bad",
        "theorem u : 1 = 2 := by rw [bad]",
        "theorem u : 1 = 2 := by simp [bad]",
        "theorem u : 1 = 2 := by apply bad",
    ] {
        rejects(&format!("{bad2}{use_}"), "unknown constant `bad` (its declaration failed to elaborate)");
    }
    rejects("def bd : Nat := \"x\"\ntheorem u : bd = 2 := by unfold bd", "unknown constant `bd` (its declaration failed to elaborate)");
    // Constructors of a failed inductive type.
    rejects(
        "inductive Bad where\n  | mk : Bad → Nat → Nat\ndef x := Bad.mk",
        "unknown constant `Bad.mk` (its declaration failed to elaborate)",
    );
    // A later successful declaration of the name is used normally.
    let errs = common::errors("theorem bad : 1 = 2 := rfl\ntheorem bad : 1 = 1 := rfl\ntheorem u : 1 = 1 := bad");
    assert_eq!(errs.len(), 1, "{}", errs.join("\n"));
}

// ---------------------------------------------------------------- omega

#[test]
fn omega_on_non_arithmetic_goals() {
    accepts("example (n : Nat) (h : n + 1 ≤ n) (Q : Prop) : Q := by omega");
    accepts("def f (n : Nat) (h : n + 1 ≤ n) : Nat := by omega");
    rejects(
        "example (n : Nat) (Q : Prop) (h : n ≤ 3) : Q := by omega",
        "the goal is not a decidable proposition, so only the hypotheses were used:\n  Q",
    );
}

// ---------------------------------------------------------------- structure updates

/// `n` nested updates `{ { s with d := 0 } with d := 1 } …` of a 7-field
/// structure, each through a lemma: the source of each update is
/// elaborated once and bound (Lean's `have __src := s`), so elaboration
/// and the kernel's check are linear in `n` (it was exponential: 19 s at
/// `n = 8`). The export round trip is checked on a short chain: `checker2`
/// does not cache under binders, so it is exponential on these terms in
/// any form.
fn nested_updates(n: usize) -> String {
    let mut t = String::from("s");
    let mut p = String::from("h");
    for i in 0..n {
        t = format!("{{ {t} with d := {i} }}");
        p = format!("step _ {i} ({p})");
    }
    format!(
        "structure P where\n  a : Nat\n  b : Nat\n  c : Nat\n  d : Nat\n  e : Nat\n  f : Nat\n  g : Nat\n\n\
         def Q (x : P) : Prop := x.a = x.a\n\n\
         theorem step (x : P) (n : Nat) (h : Q x) : Q {{ x with d := n }} := rfl\n\n\
         theorem chain (s : P) (h : Q s) : Q ({t}) := {p}\n\n\
         theorem field (s : P) : ({t}).d = {} ∧ ({t}).a = s.a := ⟨rfl, rfl⟩\n",
        n - 1
    )
}

#[test]
fn nested_structure_updates_are_linear() {
    let src = nested_updates(60);
    let start = std::time::Instant::now();
    big_stack(move || {
        let mut fe = with_prelude();
        let msgs = fe.process_source(&src);
        let errs = common::render_errors(&src, &msgs);
        assert!(errs.is_empty(), "{}", errs.join("\n"));
        let v = export::replay(&export::write(&fe.decls, Some(&fe.env)));
        assert!(v.is_accept(), "{v:?}");
    });
    let t = start.elapsed();
    assert!(t < std::time::Duration::from_secs(20), "60 nested updates took {t:?}");
    let src = nested_updates(5);
    big_stack(move || {
        let mut fe = with_prelude();
        let msgs = fe.process_source(&src);
        assert!(common::render_errors(&src, &msgs).is_empty());
        common::round_trip(&fe, "nested updates");
    });
}

/// An update of a small non-atomic source is still the plain constructor
/// application, so lemmas about `{ f s with … }` rewrite as before.
#[test]
fn structure_update_of_application_rewrites() {
    accepts(
        "structure S where\n  x : Nat\n  y : Nat\n\ndef bump (s : S) : S := { s with x := s.x + 1 }\n\
         theorem bump_y (s : S) (v : Nat) : { bump s with y := v } = bump { s with y := v } := rfl\n\
         example (s : S) (v : Nat) : ({ bump s with y := v }).x = (bump { s with y := v }).x := by rw [bump_y]\n",
    );
}

// ---------------------------------------------------------------- #print axioms

#[test]
fn print_axioms_as_lean() {
    let msgs = infos(
        "theorem a1 : 1 + 1 = 2 := rfl\n#print axioms a1\n\
         theorem a2 (p q : Prop) (h : p = q) : q = p := h ▸ rfl\n#print axioms a2\n\
         theorem a3 (f g : Nat → Nat) (h : ∀ x, f x = g x) : f = g := funext h\n#print axioms a3\n\
         theorem a4 (p : Prop) : (p ∧ True) = p := and_true p\n#print axioms a4\n",
    );
    let has = |s: &str| msgs.iter().any(|m| m.contains(s));
    assert!(has("'a1' does not depend on any axioms"), "{msgs:?}");
    assert!(has("'a2' does not depend on any axioms"), "{msgs:?}");
    assert!(has("'a3' depends on axioms: [Quot.sound]"), "{msgs:?}");
    assert!(has("'a4' depends on axioms: [propext]"), "{msgs:?}");
    rejects("#print axioms nope", "unknown constant `nope`");
}
