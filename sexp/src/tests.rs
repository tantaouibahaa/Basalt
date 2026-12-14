//! Reader unit tests.

use crate::*;
use kernel::env::ReducibilityHint;
use kernel::{BinderInfo, Declaration, Expr, Level, Name};

fn c(n: &str) -> Expr {
    Expr::cnst(Name::from(n), Vec::<Level>::new())
}
fn b(i: u32) -> Expr {
    Expr::bvar(i)
}
fn lam(x: &str, t: Expr, body: Expr) -> Expr {
    Expr::lam(Name::from(x), BinderInfo::Default, t, body)
}
fn pi(x: &str, t: Expr, body: Expr) -> Expr {
    Expr::pi(Name::from(x), BinderInfo::Default, t, body)
}
fn app(f: Expr, args: &[Expr]) -> Expr {
    Expr::apps(f, args.iter().cloned())
}
fn p(n: &str) -> Level {
    Level::param(Name::from(n))
}
fn rd(s: &str) -> Expr {
    read_expr(s).unwrap_or_else(|e| panic!("{s}: {e}"))
}
fn rd_err(s: &str) -> ReaderError {
    match read_expr(s) {
        Ok(e) => panic!("{s}: expected an error, got {e}"),
        Err(e) => e,
    }
}
fn at(line: u32, col: u32) -> Pos {
    Pos { line, col }
}

#[test]
fn binders_resolve_to_de_bruijn_indices() {
    assert_eq!(
        rd("(fun (x A) (y B) (f x y))"),
        lam("x", c("A"), lam("y", c("B"), app(c("f"), &[b(1), b(0)])))
    );
    // A binder's type sees the earlier binders.
    assert_eq!(
        rd("(Pi (α Type) (a α) α)"),
        pi("α", Expr::sort(Level::one()), pi("a", b(0), b(1)))
    );
    // Innermost binder wins.
    assert_eq!(
        rd("(fun (x A) (x B) x)"),
        lam("x", c("A"), lam("x", c("B"), b(0)))
    );
    // The body of a binder group sees all binders; a later sibling expression does not.
    assert_eq!(
        rd("(f (fun (x A) x) x)"),
        app(c("f"), &[lam("x", c("A"), b(0)), c("x")])
    );
    // Dotted names are constants.
    assert_eq!(
        rd("(Nat.succ Nat.zero)"),
        app(c("Nat.succ"), &[c("Nat.zero")])
    );
    assert_eq!(c("Nat.rec").as_const().unwrap().0.components().len(), 2);
    // `_` binders count for indices but cannot be referenced.
    assert_eq!(
        rd("(fun (x A) (_ B) x)"),
        lam(
            "x",
            c("A"),
            Expr::lam(Name::anon(), BinderInfo::Default, c("B"), b(1))
        )
    );
    assert_eq!(rd_err("(fun (_ A) _)").pos, at(1, 12));
    // λ / Π / ∀ synonyms.
    assert_eq!(rd("(λ (x A) x)"), rd("(fun (x A) x)"));
    assert_eq!(rd("(∀ (x A) (P x))"), rd("(Pi (x A) (P x))"));
    assert_eq!(rd("(Π (x A) (P x))"), rd("(Pi (x A) (P x))"));
}

#[test]
fn arrows_are_right_associative_and_non_dependent() {
    let anon = |t: Expr, body: Expr| Expr::pi(Name::anon(), BinderInfo::Default, t, body);
    assert_eq!(rd("(-> A B C)"), anon(c("A"), anon(c("B"), c("C"))));
    assert_eq!(rd("(-> (-> A B) C)"), anon(anon(c("A"), c("B")), c("C")));
    // Bound variables are shifted under the anonymous binders.
    assert_eq!(
        rd("(fun (x A) (-> x x x))"),
        lam("x", c("A"), anon(b(0), anon(b(1), b(2))))
    );
    assert_eq!(rd("(→ A B)"), rd("(-> A B)"));
    assert!(rd_err("(-> A)").msg.contains("two"));
}

#[test]
fn sorts_and_levels() {
    assert_eq!(rd("Prop"), Expr::prop());
    assert_eq!(rd("Type"), Expr::sort(Level::one()));
    assert_eq!(rd("(Type u)"), Expr::sort(p("u").succ()));
    assert_eq!(rd("(Type 0)"), Expr::sort(Level::one()));
    assert_eq!(rd("(Sort 0)"), Expr::prop());
    assert_eq!(
        rd("(Sort (max u (succ v)))"),
        Expr::sort(Level::max_core(&p("u"), &p("v").succ()))
    );
    assert_eq!(
        rd("(Sort (imax u 0))"),
        Expr::sort(Level::imax_core(&p("u"), &Level::zero()))
    );
    assert_eq!(rd("(Sort (+ u 2))"), Expr::sort(p("u").succ().succ()));
    assert_eq!(rd("Eq.{u}"), Expr::cnst(Name::from("Eq"), vec![p("u")]));
    assert_eq!(
        rd("Eq.rec.{0, u}"),
        Expr::cnst(Name::from("Eq.rec"), vec![Level::zero(), p("u")])
    );
    assert_eq!(rd("Eq.rec.{v,u}"), rd("Eq.rec.{v u}"));
    assert_eq!(
        rd("Foo.{(succ u)}"),
        Expr::cnst(Name::from("Foo"), vec![p("u").succ()])
    );
    assert_eq!(rd("Foo.{}"), c("Foo"));
    assert_eq!(
        rd("(@ Foo 2 (max u v))"),
        Expr::cnst(
            Name::from("Foo"),
            vec![Level::of_nat(2), Level::max_core(&p("u"), &p("v"))]
        )
    );
    assert_eq!(rd("(@ Foo)"), c("Foo"));
    // A local cannot take universe arguments.
    assert_eq!(rd_err("(fun (x A) x.{u})").pos, at(1, 12));
    assert_eq!(rd_err("(Sort (succ))").pos, at(1, 7));
    assert_eq!(rd_err("(Sort Prop)").pos, at(1, 7));
    assert_eq!(rd_err("Foo.{u").pos, at(1, 5));
    assert_eq!(rd_err("Foo{u}").pos, at(1, 4));
}

#[test]
fn let_proj_literals_application() {
    assert_eq!(
        rd("(let (x A a) (y A x) (f x y))"),
        Expr::let_(
            Name::from("x"),
            c("A"),
            c("a"),
            Expr::let_(Name::from("y"), c("A"), b(0), app(c("f"), &[b(1), b(0)]))
        )
    );
    // A let value does not see its own binder.
    assert_eq!(
        rd("(fun (x A) (let (x A (g x)) x))"),
        lam(
            "x",
            c("A"),
            Expr::let_(Name::from("x"), c("A"), app(c("g"), &[b(0)]), b(0))
        )
    );
    assert_eq!(
        rd("(proj Prod 1 p)"),
        Expr::proj(Name::from("Prod"), 1, c("p"))
    );
    assert_eq!(rd("42"), Expr::nat_lit(42u32.into()));
    assert_eq!(
        rd("123456789012345678901234567890"),
        Expr::nat_lit("123456789012345678901234567890".parse().unwrap())
    );
    assert_eq!(rd(r#""a\"b\n""#), Expr::str_lit("a\"b\n"));
    assert_eq!(rd("(f a b c)"), app(c("f"), &[c("a"), c("b"), c("c")]));
    assert_eq!(rd("((f a) b)"), app(c("f"), &[c("a"), c("b")]));
    // Comments.
    assert_eq!(rd("; comment\n(f ; inner\n a)"), app(c("f"), &[c("a")]));
}

#[test]
fn error_positions() {
    let e = rd_err("(f a");
    assert_eq!((e.pos, e.msg.as_str()), (at(1, 1), "unclosed `(`"));
    assert_eq!(rd_err("(f a))").pos, at(1, 6));
    assert_eq!(rd_err("()").pos, at(1, 1));
    assert_eq!(rd_err("(fun (x A))").pos, at(1, 1));
    assert_eq!(rd_err("(fun x A)").pos, at(1, 6));
    assert_eq!(rd_err("(fun (x A B) x)").pos, at(1, 6));
    assert_eq!(rd_err("(fun\n  (x A)\n  (y))").pos, at(3, 3));
    assert_eq!(rd_err("\n\n   \"abc").pos, at(3, 4));
    assert_eq!(rd_err("\"a\\q\"").pos, at(1, 3));
    assert_eq!(rd_err("(proj P x e)").pos, at(1, 9));
    assert_eq!(rd_err("(fun (Type A) x)").pos, at(1, 7));
    assert_eq!(rd_err("a , b").pos, at(1, 3));
    // Columns count characters, not bytes.
    assert_eq!(rd_err("(fun (α A) (β))").pos, at(1, 12));
}

#[test]
fn commands() {
    let cmds = read_commands(
        "(axiom A (u) (Sort u))
         (def f () (-> A A) (fun (x A) x) :abbrev)
         (def g () (-> A A) (fun (x A) x) :opaque)
         (def h () (-> A A) (fun (x A) x))
         (theorem t () P p)
         (opaque o () A a)
         (import \"x/y.sexp\")
         (expect-error AppTypeMismatch (axiom z () (f f)))
         (expect-error ReaderError (axiom z () (fun)))",
    )
    .unwrap();
    assert_eq!(cmds.len(), 9);
    match &cmds[0] {
        Command::Decl(Declaration::Axiom { name, lparams, ty }) => {
            assert_eq!(name, &Name::from("A"));
            assert_eq!(lparams, &vec![Name::from("u")]);
            assert_eq!(ty, &Expr::sort(p("u")));
        }
        c => panic!("{c:?}"),
    }
    let hint = |c: &Command| match c {
        Command::Decl(Declaration::Definition { hint, .. }) => *hint,
        c => panic!("{c:?}"),
    };
    assert_eq!(hint(&cmds[1]), Some(ReducibilityHint::Abbrev));
    assert_eq!(hint(&cmds[2]), Some(ReducibilityHint::Opaque));
    assert_eq!(hint(&cmds[3]), None);
    // The universe parameter list may be omitted.
    let short =
        read_commands("(def T (Sort 1) (Sort 1) :abbrev) (axiom X Type) (theorem t P p)").unwrap();
    assert!(
        matches!(&short[0], Command::Decl(Declaration::Definition { lparams, hint: Some(ReducibilityHint::Abbrev), .. }) if lparams.is_empty())
    );
    assert!(
        matches!(&short[1], Command::Decl(Declaration::Axiom { ty, .. }) if *ty == Expr::sort(Level::one()))
    );
    assert!(matches!(
        &short[2],
        Command::Decl(Declaration::Theorem { .. })
    ));
    assert!(matches!(
        &cmds[4],
        Command::Decl(Declaration::Theorem { .. })
    ));
    assert!(matches!(
        &cmds[5],
        Command::Decl(Declaration::Opaque { .. })
    ));
    assert!(matches!(&cmds[6], Command::Import(p) if p == "x/y.sexp"));
    assert!(
        matches!(&cmds[7], Command::ExpectError { code, inner: Ok(_), .. } if code == "AppTypeMismatch")
    );
    match &cmds[8] {
        Command::ExpectError {
            code,
            name,
            inner: Err(e),
        } => {
            assert_eq!(code, READER_ERROR);
            assert_eq!(name, "z");
            assert_eq!(e.pos, at(9, 48));
        }
        c => panic!("{c:?}"),
    }
}

#[test]
fn inductive_command() {
    let cmds = read_commands(
        "(inductive (u) 1
           (Even (-> (Sort u) Nat Prop) (Even.zero (Pi (α (Sort u)) (Even.{u} α Nat.zero))))
           (Odd (-> (Sort u) Nat Prop)))",
    )
    .unwrap();
    let Command::Decl(Declaration::Inductive(d)) = &cmds[0] else {
        panic!("{:?}", cmds[0])
    };
    assert_eq!(d.lparams, vec![Name::from("u")]);
    assert_eq!(d.nparams, 1);
    assert_eq!(d.types.len(), 2);
    assert_eq!(d.types[0].name, Name::from("Even"));
    assert_eq!(d.types[0].ctors.len(), 1);
    assert_eq!(
        d.types[0].ctors[0].ty,
        pi(
            "α",
            Expr::sort(p("u")),
            app(
                Expr::cnst(Name::from("Even"), vec![p("u")]),
                &[b(0), c("Nat.zero")]
            )
        )
    );
    assert!(d.types[1].ctors.is_empty());
}

#[test]
fn malformed_commands() {
    let err = |s: &str| match read_commands(s) {
        Ok(c) => panic!("{s}: expected an error, got {c:?}"),
        Err(e) => e,
    };
    assert_eq!(err("(axiom A Type Prop)").pos, at(1, 10));
    assert_eq!(err("(axiom A)").pos, at(1, 1));
    assert_eq!(err("(def f () A)").pos, at(1, 1));
    assert_eq!(err("(axiom A ())").pos, at(1, 1));
    assert_eq!(err("(def f () A a :fast)").pos, at(1, 15));
    assert_eq!(err("(frobnicate x)").pos, at(1, 2));
    assert_eq!(err("(inductive () n (A Type))").pos, at(1, 15));
    assert_eq!(err("(inductive () 0 (A Type (A.mk)))").pos, at(1, 25));
    assert_eq!(err("(axiom A () Type)\n(import foo)").pos, at(2, 9));
    assert_eq!(err("(expect-error X (import \"a\"))").pos, at(1, 17));
    assert_eq!(err("(axiom Type () Type)").pos, at(1, 8));
    assert_eq!(err("(axiom A (u.v) Type)").pos, at(1, 11));
}

#[test]
fn driver_runs_commands_and_expectations() {
    let src = "
        (axiom A () Type)
        (axiom a () A)
        (def idA () (-> A A) (fun (x A) x))
        (expect-error AppTypeMismatch (def bad () A (idA idA)))
        (expect-error AlreadyDeclared (axiom a () A))
        (expect-error DeclTypeMismatch (def T (Sort 1) (Sort 1)))
        (expect-error ReaderError (def oops () A (fun)))
        (expect-error TypeExpected (axiom x () a))
        (expect-error AppTypeMismatch (def fine () A (idA a)))
        (expect-error TypeExpected (def wrong () A (idA idA)))
        (def b () A (idA a))
        (axiom bad () Nope)
        (expect-error UndeclaredLevelParam (axiom y () (Sort u)))
        (expect-error TheoremNotProp (theorem th () Type Prop))
        (expect-error InvalidLiteral (def s () A \"str\"))
        (expect-error InvalidLiteral (def n () A 3))
    ";
    let r = Driver::new().run_source(src, "mem.sexp");
    let kinds: Vec<(String, OutcomeKind)> = r
        .outcomes
        .iter()
        .map(|o| (o.name.clone(), o.kind.clone()))
        .collect();
    let ok = OutcomeKind::Ok;
    let exp = |c: &str| OutcomeKind::ExpectedError { code: c.into() };
    assert_eq!(kinds[0], ("A".into(), ok.clone()));
    assert_eq!(kinds[1], ("a".into(), ok.clone()));
    assert_eq!(kinds[2], ("idA".into(), ok.clone()));
    assert_eq!(kinds[3], ("bad".into(), exp("AppTypeMismatch")));
    assert_eq!(kinds[4], ("a".into(), exp("AlreadyDeclared")));
    assert_eq!(kinds[5], ("T".into(), exp("DeclTypeMismatch")));
    assert_eq!(kinds[6], ("oops".into(), exp("ReaderError")));
    assert_eq!(kinds[7], ("x".into(), exp("TypeExpected")));
    // An expect-error whose command succeeds is a failure, and does not
    // change the environment.
    assert_eq!(
        kinds[8],
        (
            "fine".into(),
            OutcomeKind::UnexpectedSuccess {
                expected: "AppTypeMismatch".into()
            }
        )
    );
    assert!(r.outcomes[8].pos.line == 10);
    assert!(!r.outcomes.is_empty());
    assert!(
        matches!(&kinds[9].1, OutcomeKind::WrongError { expected, code, .. } if expected == "TypeExpected" && code == "AppTypeMismatch")
    );
    assert_eq!(kinds[10], ("b".into(), ok.clone()));
    assert!(
        matches!(&kinds[11].1, OutcomeKind::UnexpectedError { code, .. } if code == "UnknownConstant")
    );
    assert_eq!(kinds[12].1, exp("UndeclaredLevelParam"));
    assert_eq!(kinds[13].1, exp("TheoremNotProp"));
    assert_eq!(kinds[14].1, exp("InvalidLiteral"));
    assert_eq!(kinds[15].1, exp("InvalidLiteral"));
    assert!(!r.is_success());
    assert_eq!(r.failures().count(), 3);
    assert_eq!(r.expect_error_count(std::path::Path::new("mem.sexp")), 11);
}

#[test]
fn driver_expect_error_leaves_env_unchanged() {
    let mut d = Driver::new();
    let r = d.run_source(
        "(axiom A () Type) (expect-error AppTypeMismatch (axiom B () Type))",
        "m.sexp",
    );
    assert!(matches!(
        r.outcomes[1].kind,
        OutcomeKind::UnexpectedSuccess { .. }
    ));
    assert!(!d.env().contains(&Name::from("B")));
    assert!(d.env().contains(&Name::from("A")));
}

#[test]
fn driver_reports_syntax_errors_with_position() {
    let r = Driver::new().run_source("(axiom A () Type)\n  (axiom B () ", "m.sexp");
    assert_eq!(r.outcomes.len(), 1);
    assert_eq!(r.outcomes[0].pos, at(2, 3));
    assert!(
        matches!(&r.outcomes[0].kind, OutcomeKind::FileError { msg } if msg.contains("unclosed"))
    );
    // Reader errors in ordinary commands are reported with their position.
    let r = Driver::new().run_source("(axiom A () Type)\n(def f () A\n  (fun (x) x))", "m.sexp");
    assert!(
        matches!(&r.outcomes[1].kind, OutcomeKind::UnexpectedError { code, msg } if code == READER_ERROR && msg.contains("3:8"))
    );
}
