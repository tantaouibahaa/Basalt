//! Structure eta, unit-like conversion, projections and iota on structures.

use kernel::{BinderInfo, Constructor, Declaration, Environment, Expr, InductiveDecl, InductiveType, Level, Name, TypeChecker};

fn n(s: &str) -> Name {
    Name::from(s)
}
fn b(i: u32) -> Expr {
    Expr::bvar(i)
}
fn c(s: &str) -> Expr {
    Expr::cnst(n(s), Vec::<Level>::new())
}
fn app(f: Expr, args: &[Expr]) -> Expr {
    Expr::apps(f, args.iter().cloned())
}
fn pi(x: &str, t: Expr, body: Expr) -> Expr {
    Expr::pi(n(x), BinderInfo::Default, t, body)
}
fn lam(x: &str, t: Expr, body: Expr) -> Expr {
    Expr::lam(n(x), BinderInfo::Default, t, body)
}
fn ty() -> Expr {
    Expr::sort(Level::one())
}
fn ind(name: &str, t: Expr, nparams: u32, ctors: Vec<(&str, Expr)>) -> Declaration {
    Declaration::Inductive(InductiveDecl {
        lparams: vec![],
        nparams,
        types: vec![InductiveType {
            name: n(name),
            ty: t,
            ctors: ctors.into_iter().map(|(cn, ct)| Constructor { name: n(cn), ty: ct }).collect(),
        }],
    })
}
fn ax(name: &str, t: Expr) -> Declaration {
    Declaration::Axiom { name: n(name), lparams: vec![], ty: t }
}

fn env() -> Environment {
    let mut env = Environment::new();
    // structure Pair (α β : Type) := (fst : α) (snd : β)
    env.add(ind(
        "Pair",
        pi("α", ty(), pi("β", ty(), ty())),
        2,
        vec![("Pair.mk", pi("α", ty(), pi("β", ty(), pi("fst", b(1), pi("snd", b(1), app(c("Pair"), &[b(3), b(2)]))))))],
    ))
    .unwrap();
    env.add(ind("Unit", ty(), 0, vec![("Unit.unit", c("Unit"))])).unwrap();
    // A Prop structure with a data field: Ex (P : Nat-free) — use Inhab (α : Type) : Prop := (val : α)
    env.add(ind("Inhab", pi("α", ty(), Expr::prop()), 1, vec![("Inhab.intro", pi("α", ty(), pi("val", b(0), app(c("Inhab"), &[b(1)]))))]))
        .unwrap();
    for (a, t) in [("A", ty()), ("B", ty())] {
        env.add(ax(a, t)).unwrap();
    }
    env.add(ax("p", app(c("Pair"), &[c("A"), c("B")]))).unwrap();
    env.add(ax("u", c("Unit"))).unwrap();
    env.add(ax("a", c("A"))).unwrap();
    env.add(ax("b", c("B"))).unwrap();
    env
}

fn defeq(env: &Environment, x: &Expr, y: &Expr) -> bool {
    let mut tc = TypeChecker::new(env, &[]);
    tc.infer(x).expect("lhs ill-typed");
    tc.infer(y).expect("rhs ill-typed");
    tc.is_def_eq(x, y).unwrap()
}

#[test]
fn eta_for_structures() {
    let env = env();
    let eta = app(c("Pair.mk"), &[c("A"), c("B"), Expr::proj(n("Pair"), 0, c("p")), Expr::proj(n("Pair"), 1, c("p"))]);
    assert!(defeq(&env, &c("p"), &eta));
    assert!(defeq(&env, &eta, &c("p")));
    // but not with the fields swapped or replaced
    let wrong = app(c("Pair.mk"), &[c("A"), c("B"), c("a"), Expr::proj(n("Pair"), 1, c("p"))]);
    assert!(!defeq(&env, &c("p"), &wrong));
    // projections compute
    let mk = app(c("Pair.mk"), &[c("A"), c("B"), c("a"), c("b")]);
    assert!(defeq(&env, &Expr::proj(n("Pair"), 0, mk.clone()), &c("a")));
    assert!(defeq(&env, &Expr::proj(n("Pair"), 1, mk), &c("b")));
}

#[test]
fn unit_like() {
    let env = env();
    assert!(defeq(&env, &c("u"), &c("Unit.unit")));
    let mut env2 = env.clone();
    env2.add(ax("u2", c("Unit"))).unwrap();
    assert!(defeq(&env2, &c("u"), &c("u2")));
    // functions into Unit are all equal by eta + unit-like
    env2.add(ax("f", pi("x", c("A"), c("Unit")))).unwrap();
    env2.add(ax("g", pi("x", c("A"), c("Unit")))).unwrap();
    // (eta fires only against a lambda, as in Lean)
    let eta_f = lam("x", c("A"), app(c("f"), &[b(0)]));
    assert!(defeq(&env2, &eta_f, &c("g")));
    // but not for Pair
    env2.add(ax("q", app(c("Pair"), &[c("A"), c("B")]))).unwrap();
    assert!(!defeq(&env2, &c("p"), &c("q")));
}

#[test]
fn iota_on_structure_variable() {
    let env = env();
    // Pair.rec.{1} A B (fun _ => A) (fun x y => x) p  ≡  p.0
    let pab = app(c("Pair"), &[c("A"), c("B")]);
    let rec = app(
        Expr::cnst(n("Pair.rec"), vec![Level::one()]),
        &[c("A"), c("B"), lam("t", pab, c("A")), lam("x", c("A"), lam("y", c("B"), b(1))), c("p")],
    );
    assert!(defeq(&env, &rec, &Expr::proj(n("Pair"), 0, c("p"))));
}

#[test]
fn no_data_out_of_prop_structures() {
    let env = env();
    // Inhab is a Prop structure with a data field: projecting it is rejected.
    let mut env2 = env.clone();
    env2.add(ax("h", app(c("Inhab"), &[c("A")]))).unwrap();
    let r = env2.add(Declaration::Definition {
        name: n("leak"),
        lparams: vec![],
        ty: c("A"),
        value: Expr::proj(n("Inhab"), 0, c("h")),
        hint: None,
    });
    assert_eq!(r.unwrap_err().code(), "InvalidProj");
    // and its recursor only eliminates into Prop (no universe parameter)
    assert!(env2.get(&n("Inhab.rec")).unwrap().lparams().is_empty());
}
