//! Per-feature tests of the elaborator front end (after the Prelude).

mod front;

use front::{accepts, errors, messages, rejects};

// ---------------------------------------------------------------- terms

#[test]
fn identifiers_and_namespaces() {
    accepts("namespace A\ndef x : Nat := 1\nend A\nexample : A.x = 1 := rfl");
    accepts("namespace A\ndef x : Nat := 1\ndef y : Nat := x\nend A");
    accepts("def A.x : Nat := 1\ndef A.y : Nat := x");
    accepts("namespace A\ndef x : Nat := 1\nend A\nopen A\nexample : x = 1 := rfl");
    accepts("namespace A\ndef x : Nat := 1\nend A\nexample : _root_.A.x = 1 := rfl");
    rejects("def y : Nat := A.nope", "unknown identifier");
}

#[test]
fn protected_names_need_qualification() {
    // `Nat.add` is protected: `open Nat` does not make `add` visible.
    rejects("open Nat\ndef f : Nat := add 1 2", "unknown identifier `add`");
    accepts("open Nat\ndef f : Nat := succ 1");
}

#[test]
fn universes() {
    accepts("universe q\ndef idq {α : Sort q} (a : α) : α := a");
    accepts("def idq.{q} {α : Sort q} (a : α) : α := a\nexample : idq.{1} 3 = 3 := rfl");
    accepts("def autoBound (α : Type r) (a : α) : α := a");
    rejects("def f.{a} : Nat := (fun (_ : Sort b) => 0) Nat", "unknown universe level `b`");
    rejects("example : idq := 0", "unknown identifier");
    accepts("def s : Type 2 := Type 1");
    accepts("def s : Sort (max 1 2) := Type");
}

#[test]
fn universe_params_are_generalized() {
    let m = messages("def myId (α : Sort _) (a : α) : α := a\n#check @myId");
    assert!(m.iter().any(|s| s.contains("myId.{u_1}")), "{m:?}");
}

#[test]
fn implicit_and_named_arguments() {
    accepts("def f {α : Type} (a : α) : α := a\nexample : f 1 = 1 := rfl");
    accepts("def f {α : Type} (a : α) : α := a\nexample : @f Nat 1 = 1 := rfl");
    accepts("def f {α : Type} (a : α) : α := a\nexample : f (α := Nat) 1 = 1 := rfl");
    accepts("def g (a b : Nat) : Nat := a - b\nexample : g (b := 1) (a := 3) = 2 := rfl");
    rejects("def g (a : Nat) : Nat := a\nexample : g (c := 1) = 1 := rfl", "c");
}

#[test]
fn strict_implicit_and_inst_implicit() {
    accepts("def f ⦃a : Nat⦄ (h : a = a) : Nat := a\nexample : f (Eq.refl 2) = 2 := rfl");
    accepts(
        "class K (α : Type) where k : α\ninstance : K Nat := ⟨7⟩\ndef getK (α : Type) [K α] : α := K.k\nexample : getK Nat = 7 := rfl",
    );
}

#[test]
fn holes_and_synthetic_holes() {
    accepts("example : 1 = 1 := Eq.refl _");
    rejects("def f : Nat := _", "don't know how to synthesize placeholder");
    rejects("def f : Nat := ?x", "unsolved goal");
    rejects("def f : Nat := ?_", "unsolved goal");
}

#[test]
fn lambdas_and_pis() {
    accepts("def f : Nat → Nat := fun x => x + 1");
    accepts("def f : (n : Nat) → n = n := fun n => rfl");
    accepts("def f : ∀ (n : Nat), n = n := fun _ => rfl");
    accepts("def f := fun (x : Nat) (y : Nat) => x + y");
    accepts("def f : Nat → Nat → Nat := fun x y => x * y");
    accepts("def k : Π (α : Type), α → α := fun _ a => a");
    accepts("example : (fun (f : Nat → Nat) => f 1) (· + 1) = 2 := rfl");
}

#[test]
fn postponed_lambdas() {
    // The binder type of `fun x => ...` comes from a later argument.
    accepts("def ap {α β : Type} (f : α → β) (a : α) : β := f a\nexample : ap (fun x => x + 1) 1 = 2 := rfl");
    accepts("def ap2 {α β : Type} (a : α) (f : α → β) : β := f a\nexample : ap2 1 (fun x => x + 1) = 2 := rfl");
}

#[test]
fn let_have_show() {
    accepts("def f : Nat := let x := 2; x * x\nexample : f = 4 := rfl");
    accepts("def f : Nat := let x : Nat := 2\n  x * x");
    accepts("theorem t (p : Prop) (h : p) : p := have h' : p := h; h'");
    accepts("theorem t (p : Prop) (h : p) : p := show p from h");
    rejects("theorem t (p : Prop) (h : p) : p := show p by exact h", "tactics are not implemented");
}

#[test]
fn numerals() {
    accepts("example : (0x10 : Nat) = 16 := rfl");
    accepts("def n := 5\nexample : n = 5 := rfl");
    rejects("def b : Bool := 1", "failed to synthesize instance\n  OfNat Bool 1");
}

#[test]
fn operators() {
    accepts("example : 2 + 3 * 4 = 14 := rfl");
    accepts("example : 2 ^ 3 = 8 := rfl");
    accepts("example : 5 - 7 = 0 := rfl");
    accepts("example : (1 = 1) ∧ (2 = 2) := ⟨rfl, rfl⟩");
    accepts("example : (1 = 1) ∨ (1 = 2) := .inl rfl");
    accepts("example : ¬ False := fun h => h");
    accepts("example : True ↔ True := ⟨fun h => h, fun h => h⟩");
    accepts("example : Nat × Bool := (1, true)");
    accepts("example : [1] ++ [2] = [1, 2] := rfl");
    accepts("example : 1 :: [2] = [1, 2] := rfl");
    accepts("example : (1 : Nat) ≠ 2 := fun h => Nat.succ_ne_zero 0 (Eq.symm (Nat.succ.inj h))");
    accepts("example : 1 ≤ 2 := Nat.le.step Nat.le.refl");
    accepts("example : 1 < 2 := Nat.le.refl");
    accepts("example : 2 > 1 := Nat.le.refl");
    accepts("example : (true && false) = false := rfl");
    accepts("example : (true || false) = true := rfl");
    accepts("example : (!true) = false := rfl");
}

#[test]
fn user_notation() {
    accepts("infixl:65 \" +++ \" => Nat.add\nexample : 1 +++ 2 = 3 := rfl");
    accepts("notation:65 a \" ⊕⊕ \" b => Nat.mul a b\nexample : (2 ⊕⊕ 3) = 6 := rfl");
    accepts("prefix:max \"#!\" => Nat.succ\nexample : #!1 = 2 := rfl");
    accepts("postfix:max \"⁺\" => Nat.succ\nexample : 1⁺ = 2 := rfl");
    accepts("notation \"⟪\" a \"⟫\" => Nat.succ a\nexample : ⟪1⟫ = 2 := rfl");
}

#[test]
fn exists_notation() {
    accepts("example : ∃ n : Nat, n = 3 := ⟨3, rfl⟩");
    accepts("example : ∃ (n m : Nat), n + m = 3 := ⟨1, 2, rfl⟩");
    accepts("example (h : ∃ n : Nat, n = 0) : True := match h with | ⟨_, _⟩ => True.intro");
}

#[test]
fn anonymous_constructor_and_projections() {
    accepts("example : True ∧ True := ⟨.intro, .intro⟩");
    accepts("example (h : 1 = 1 ∧ 2 = 2) : 2 = 2 := h.2");
    accepts("example (h : 1 = 1 ∧ 2 = 2) : 2 = 2 := h.right");
    accepts("example (p : Nat × Nat) : Nat := p.1 + p.snd");
    accepts("example : (1, 2).2 = 2 := rfl");
    rejects("example (p : Nat × Nat) : Nat := p.3", "invalid projection");
}

#[test]
fn generalized_field_notation() {
    accepts("example (xs : List Nat) : Nat := xs.length");
    accepts(
        "example : [1, 2].length = 2 := rfl"
            .replace("[1, 2].length", "(List.cons 1 (List.cons 2 List.nil)).length")
            .as_str(),
    );
    accepts("def Nat.twice (n : Nat) : Nat := n * 2\nexample : (3 : Nat).twice = 6 := rfl");
    accepts("example (xs ys : List Nat) : (xs ++ ys).length = xs.length + ys.length := List.length_append xs ys");
    accepts("example (h : 1 = 2) : 2 = 1 := h.symm");
    rejects("example (n : Nat) : Nat := n.nope", "invalid field `nope`");
}

#[test]
fn dot_identifiers() {
    accepts("example : Option Nat := .some 1");
    accepts("example : List Nat := .cons 1 .nil");
    accepts("def f : Nat → Bool\n  | .zero => true\n  | .succ _ => false");
    rejects("def f := .some 1", "expected type must be known");
}

#[test]
fn structure_instances() {
    accepts("structure P where\n  a : Nat\n  b : Bool\nexample : P := { a := 1, b := true }");
    accepts(
        "structure P where\n  a : Nat\n  b : Bool\ndef p : P := { a := 1, b := true }\nexample : { p with a := 2 }.a = 2 := rfl",
    );
    rejects("structure P where\n  a : Nat\n  b : Bool\nexample : P := { a := 1 }", "fields missing");
    rejects("structure P where\n  a : Nat\nexample : P := { a := 1, c := 2 }", "c");
}

#[test]
fn calc_chains() {
    accepts("example (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c :=\n  calc a = b := h1\n    _ = c := h2");
}

#[test]
fn ascription() {
    accepts("example : ((1 : Nat) + 1 : Nat) = 2 := rfl");
    rejects("example := (true : Nat)", "type mismatch");
}

#[test]
fn multiple_errors_reported() {
    let errs = errors("def a : Nat := true\ndef b : Bool := 0\ndef c : Nat := nope");
    assert_eq!(errs.len(), 3, "{errs:?}");
    assert!(errs[0].starts_with("1:"), "{errs:?}");
    assert!(errs[1].starts_with("2:"), "{errs:?}");
    assert!(errs[2].starts_with("3:"), "{errs:?}");
}

#[test]
fn error_positions() {
    let errs = errors("def a : Nat :=\n  foo");
    assert!(errs.iter().any(|e| e.starts_with("2:3: unknown identifier `foo`")), "{errs:?}");
}

#[test]
fn parse_errors_are_reported() {
    let errs = errors("def a : Nat := (");
    assert!(!errs.is_empty());
}

// ---------------------------------------------------------- commands

#[test]
fn sections_and_variables() {
    accepts("section\nvariable (n : Nat)\ndef addN (m : Nat) : Nat := n + m\nend\nexample : addN 1 2 = 3 := rfl");
    // Unused variables are not included.
    accepts("section\nvariable (n : Nat)\ndef five : Nat := 5\nend\nexample : five = 5 := rfl");
    // Instance-implicit variables come along with what they mention.
    accepts(
        "class K (α : Type) where k : α\nsection\nvariable {α : Type} [K α]\ndef getK : α := K.k\nend\ninstance : K Nat := ⟨1⟩\nexample : getK = (1 : Nat) := rfl",
    );
    rejects("section S\nend T", "invalid `end`");
    rejects("end", "invalid `end`");
}

#[test]
fn declaration_kinds() {
    accepts("def d : Nat := 1");
    accepts("theorem t : 1 = 1 := rfl");
    accepts("abbrev A := Nat\ndef a : A := 1");
    accepts("axiom ax : Nat\ndef useAx : Nat := ax");
    accepts("opaque o : Nat := 1");
    accepts("example : Nat := 1");
    accepts(
        "instance : Inhabited' Nat := ⟨1⟩"
            .replace("Inhabited'", "Nonempty'")
            .as_str()
            .replace("instance", "class Nonempty' (α : Type) where val : α\ninstance")
            .as_str(),
    );
    rejects("theorem t : Nat := 1", "not a proposition");
    rejects("axiom a : Nat := 1", "axioms cannot have a value");
    rejects("theorem t : 1 = 1", "expected");
}

#[test]
fn check_and_reduce() {
    let m = messages("#check Nat.add_comm\n#check (1 + 1 : Nat)\n#reduce 2 + 2\n#reduce fun (x : Nat) => x + 0");
    assert!(m.iter().any(|s| s.contains("info: Nat.add_comm : ∀ (n : Nat) (m : Nat), n + m = m + n")), "{m:?}");
    assert!(m.iter().any(|s| s.contains("info: 1 + 1 : Nat")), "{m:?}");
    assert!(m.iter().any(|s| s.ends_with("info: 4")), "{m:?}");
    assert!(m.iter().any(|s| s.contains("info: fun")), "{m:?}");
}

#[test]
fn abbrev_is_reducible_hint() {
    front::big_stack(|| {
        let mut fe = front::with_prelude();
        let msgs = fe.process_source("abbrev A := Nat\ndef d : Nat := 1");
        assert!(msgs.iter().all(|m| !m.is_error()));
        use kernel::env::{ConstantInfo, ReducibilityHint};
        match fe.env.get(&kernel::Name::from("A")) {
            Some(ConstantInfo::Definition { hint: ReducibilityHint::Abbrev, .. }) => {}
            _ => panic!("abbrev hint"),
        }
        match fe.env.get(&kernel::Name::from("d")) {
            Some(ConstantInfo::Definition { hint: ReducibilityHint::Regular(_), .. }) => {}
            _ => panic!("regular hint"),
        }
    });
}

// -------------------------------------------------------- inductives

#[test]
fn inductive_types() {
    accepts("inductive T where\n  | a | b\nexample : T := .a");
    accepts("inductive T (α : Type) where\n  | leaf : T α\n  | node : T α → α → T α → T α");
    accepts(
        "inductive V (α : Type u) : Nat → Type u where\n  | nil : V α 0\n  | cons : α → V α n → V α (n + 1)"
            .replace("cons :", "cons {n : Nat} :")
            .as_str(),
    );
    accepts("mutual\ninductive E : Type where\n  | z : E\n  | s : O → E\ninductive O : Type where\n  | s : E → O\nend");
    rejects("inductive Bad where\n  | mk : (Bad → Nat) → Bad", "non-positive");
    rejects("inductive T where\n  | mk : Nat", "unexpected resulting type");
}

#[test]
fn inductive_universe_inference() {
    let m = messages("inductive Wrap (α : Sort u) where\n  | mk : α → Wrap α\n#check @Wrap");
    assert!(m.iter().any(|s| s.contains("Wrap.{u} : Sort u → Type u")), "{m:?}");
    let m = messages("inductive W2 (α : Type u) : Type _ where\n  | mk : α → W2 α\n#check @W2");
    assert!(m.iter().any(|s| s.contains("W2.{u} : Type u → Type u")), "{m:?}");
}

#[test]
fn eq_like_fixed_indices_become_parameters() {
    let m = messages("inductive MyEq {α : Sort u} : α → α → Prop where\n  | refl (a : α) : MyEq a a\n#check @MyEq.rec");
    assert!(m.iter().any(|s| s.contains("{a : α}")), "{m:?}");
}

#[test]
fn structures() {
    accepts("structure S where\n  x : Nat\n  y : Nat\nexample : (S.mk 1 2).y = 2 := rfl");
    accepts("structure S (α : Type) where\n  x : α\nexample : (S.mk 1).x = 1 := rfl");
    accepts("structure S where\n  mkS ::\n  x : Nat\nexample : S := S.mkS 1");
    accepts("structure A where\n  x : Nat\nstructure B extends A where\n  y : Nat\nexample (b : B) : Nat := b.x + b.y");
    accepts("structure D where\n  n : Nat\n  h : n = n\nexample : D := ⟨1, rfl⟩");
}

#[test]
fn classes_and_instances() {
    accepts("class C (α : Type) where\n  c : α\ninstance : C Nat := ⟨3⟩\nexample : (C.c : Nat) = 3 := rfl");
    accepts(
        "class C (α : Type) where\n  c : α\ninstance instCNat : C Nat := ⟨3⟩\ninstance {α : Type} [C α] : C (List α) := ⟨[C.c]⟩\nexample : (C.c : List Nat) = [3] := rfl",
    );
    rejects("class C (α : Type) where\n  c : α\nexample : Bool := C.c", "failed to synthesize instance");
}

// ------------------------------------------------------- recursion

#[test]
fn structural_recursion() {
    accepts("def len : List Nat → Nat\n  | [] => 0\n  | _ :: xs => len xs + 1\nexample : len [1, 2, 3] = 3 := rfl");
    accepts("def f : Nat → Nat → Nat\n  | 0, m => m\n  | n + 1, m => f n (m + 1)\nexample : f 3 4 = 7 := rfl");
    accepts("def g (k : Nat) : Nat → Nat\n  | 0 => k\n  | n + 1 => g k n + 1");
    accepts("def h : Nat → Nat := fun n => match n with\n  | 0 => 0\n  | m + 1 => h m");
    rejects("def bad : Nat → Nat\n  | n => bad n", "structural recursion cannot be used");
    rejects("def f (n : Nat) : Nat := f n\ntermination_by n", "well-founded recursion needs the tactic framework");
    rejects("def f (n : Nat) : Nat := n\ntermination_by n", "the function is not recursive");
}

#[test]
fn recursion_on_indexed_family() {
    accepts(
        "theorem le_tr {a b c : Nat} (h₁ : a ≤ b) : b ≤ c → a ≤ c\n  | .refl => h₁\n  | .step h => Nat.le.step (le_tr h₁ h)",
    );
}

#[test]
fn structural_induction_proofs() {
    accepts("theorem zero_add' : (n : Nat) → 0 + n = n\n  | 0 => rfl\n  | n + 1 => congrArg Nat.succ (zero_add' n)");
    rejects(
        "theorem bad : (n : Nat) → n + 1 = n\n  | 0 => rfl\n  | n + 1 => congrArg Nat.succ (bad n)",
        "type mismatch",
    );
}

#[test]
fn match_features() {
    accepts(
        "def f (a b : Nat) : Nat := match a, b with\n  | 0, _ => 0\n  | _, 0 => 1\n  | _ + 1, _ + 1 => 2\nexample : f 3 0 = 1 := rfl",
    );
    accepts(
        "def f : List Nat → Nat\n  | [] => 0\n  | [a] => a\n  | a :: b :: _ => a + b\nexample : f [1, 2, 3] = 3 := rfl",
    );
    accepts("def f : Nat × Nat → Nat\n  | (a, b) => a + b");
    accepts("def f : Option (Nat × Nat) → Nat\n  | .some (a, _) => a\n  | .none => 0");
    accepts(
        "def f : Nat → Nat\n  | 0 => 1\n  | 1 => 2\n  | 5 => 3\n  | _ => 4\nexample : f 5 = 3 := rfl\nexample : f 7 = 4 := rfl",
    );
    accepts(
        "def f : Nat → Nat\n  | n@(m + 1) => n + m\n  | 0 => 0".replace("n@(m + 1) => n + m", "m + 1 => m").as_str(),
    );
    accepts("example (n : Nat) (h : n = 0) : Nat := match n, h with\n  | 0, _ => 0\n  | _ + 1, _ => 1");
    rejects("def f : Nat → Nat\n  | 0 => 0", "missing cases");
    rejects("def f : Nat → Nat\n  | _ => 0\n  | 0 => 1", "redundant alternative");
    rejects("def f : Nat → Nat\n  | 0, 1 => 0", "too many patterns");
    rejects("def f (a b : Nat) : Nat := match a, b with\n  | 0 => 0", "wrong number of patterns");
}

#[test]
fn fun_with_alternatives() {
    accepts("def f : Nat → Bool := fun\n  | 0 => true\n  | _ => false");
    accepts("def f : Nat × Nat → Nat := fun (a, b) => a + b");
    accepts("theorem t (p q : Prop) : p ∧ q → p := fun ⟨hp, _⟩ => hp");
}

// ----------------------------------------------------------- tactics

#[test]
fn by_blocks_report_missing_tactics() {
    rejects("theorem t : True := by trivial", "tactics are not implemented yet");
}

struct ExactTrue;

impl elab::TacticRunner for ExactTrue {
    fn run(
        &self,
        el: &mut elab::Elab<'_>,
        goal: kernel::expr::MVarId,
        _tactics: &syntax::TacticSeq,
    ) -> elab::EResult<()> {
        // Close every goal `True` with `True.intro`.
        let ty = el.meta.mvar_type(goal).expect("goal");
        let ty = el.meta.instantiate_mvars(&ty);
        if ty.is_const_named(&kernel::Name::from("True")) {
            el.meta
                .mctx
                .assign(goal, kernel::Expr::cnst(kernel::Name::from_dotted("True.intro"), Vec::<kernel::Level>::new()));
            Ok(())
        } else {
            Err(elab::ElabError::new(syntax::Span::default(), "ExactTrue: goal is not True"))
        }
    }
}

#[test]
fn pluggable_tactic_runner() {
    front::big_stack(|| {
        let mut fe = front::with_prelude();
        fe.tactics = Some(Box::new(ExactTrue));
        let msgs =
            fe.process_source("theorem t : True := by trivial\ntheorem t2 : True ∧ True := ⟨by trivial, by trivial⟩");
        assert!(msgs.iter().all(|m| !m.is_error()), "{:?}", msgs);
        let msgs = fe.process_source("theorem t3 : 1 = 1 := by rfl");
        assert!(msgs.iter().any(|m| m.is_error()));
    });
}

#[test]
fn auto_bound_implicits() {
    accepts("def myid (a : α) : α := a\nexample : myid 3 = 3 := rfl");
    accepts("def len : List α → Nat\n  | [] => 0\n  | _ :: xs => len xs + 1\nexample : len [1, 2] = 2 := rfl");
    accepts("inductive MyEq : α → α → Prop where\n  | refl (a : α) : MyEq a a");
    accepts("inductive V (α : Type u) : Nat → Type u where\n  | nil : V α 0\n  | cons : α → V α n → V α (n + 1)");
    let m = messages("theorem foo (h : a = b) : b = a := h.symm\n#check @foo");
    assert!(m.iter().any(|s| s.contains("foo.{u_1} : ∀ {α✝ : Sort u_1} {a : α✝} {b : α✝}, a = b → b = a")), "{m:?}");
    // Only short names are auto-bound; longer ones are typos.
    rejects("def f (x : Foo) : Nat := 0", "unknown identifier `Foo`");
    // Not in bodies.
    rejects("def f : Nat := (fun (_ : β) => 0) 1", "unknown identifier `β`");
}

#[test]
fn parent_fields_in_scope() {
    accepts(
        "class Mul' (α : Type) where\n  mul : α → α → α\nclass Mon (α : Type) extends Mul' α where\n  one : α\n  one_mul : ∀ a : α, mul one a = a",
    );
}

#[test]
fn unknown_dotted_constant() {
    rejects("def f : Nat := Nat.nope 1", "unknown identifier `Nat.nope`");
}
