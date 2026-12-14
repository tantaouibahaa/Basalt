//! Built-in quotients: initialization preconditions and reduction.

use kernel::{BinderInfo, Constructor, Declaration, Environment, Expr, InductiveDecl, InductiveType, Level, Name};

fn n(s: &str) -> Name {
    Name::from(s)
}
fn b(i: u32) -> Expr {
    Expr::bvar(i)
}
fn pi(x: &str, bi: BinderInfo, t: Expr, body: Expr) -> Expr {
    Expr::pi(n(x), bi, t, body)
}
fn app(f: Expr, args: &[Expr]) -> Expr {
    Expr::apps(f, args.iter().cloned())
}
fn cl(s: &str, ls: &[Level]) -> Expr {
    Expr::cnst(n(s), ls.to_vec())
}
fn c(s: &str) -> Expr {
    cl(s, &[])
}
fn one() -> Level {
    Level::one()
}

/// `Eq.{u} : {α : Sort u} → α → α → Prop`, with `sort` the sort of α.
fn eq_decl(sort: Expr) -> Declaration {
    let u = Level::param(n("u"));
    let imp = BinderInfo::Implicit;
    let ty = pi("α", imp, sort.clone(), Expr::arrow(b(0), Expr::arrow(b(0), Expr::prop())));
    let refl = pi("α", imp, sort, pi("a", BinderInfo::Default, b(0), app(cl("Eq", &[u]), &[b(1), b(0), b(0)])));
    Declaration::Inductive(InductiveDecl {
        lparams: vec![n("u")],
        nparams: 2,
        types: vec![InductiveType { name: n("Eq"), ty, ctors: vec![Constructor { name: n("Eq.refl"), ty: refl }] }],
    })
}

fn env_with_eq() -> Environment {
    let mut env = Environment::new();
    env.add(eq_decl(Expr::sort(Level::param(n("u"))))).unwrap();
    env
}

fn ok(env: &mut Environment, d: Declaration) {
    let name = d.name();
    if let Err(e) = env.add(d) {
        panic!("{name} rejected: {e}");
    }
}

#[test]
fn init_requires_eq() {
    let mut env = Environment::new();
    assert_eq!(env.add(Declaration::QuotInit).unwrap_err().code(), "InvalidDecl");
    // An `Eq` of a different shape (α : Type u instead of Sort u) is not accepted.
    let mut env2 = Environment::new();
    env2.add(eq_decl(Expr::sort(Level::param(n("u")).succ()))).unwrap();
    assert_eq!(env2.add(Declaration::QuotInit).unwrap_err().code(), "InvalidDecl");
    let mut env3 = env_with_eq();
    ok(&mut env3, Declaration::QuotInit);
    assert_eq!(env3.add(Declaration::QuotInit).unwrap_err().code(), "InvalidDecl");
}

#[test]
fn lift_and_ind_reduce() {
    let mut env = env_with_eq();
    ok(&mut env, Declaration::QuotInit);
    let ty = Expr::sort(one());
    let ax = |name: &str, t: Expr| Declaration::Axiom { name: n(name), lparams: vec![], ty: t };
    ok(&mut env, ax("A", ty.clone()));
    ok(&mut env, ax("B", ty));
    ok(&mut env, ax("R", Expr::arrow(c("A"), Expr::arrow(c("A"), Expr::prop()))));
    ok(&mut env, ax("f", Expr::arrow(c("A"), c("B"))));
    ok(&mut env, ax("a", c("A")));
    // h : ∀ x y, R x y → f x = f y
    let h_ty = pi(
        "x",
        BinderInfo::Default,
        c("A"),
        pi("y", BinderInfo::Default, c("A"), Expr::arrow(app(c("R"), &[b(1), b(0)]), app(cl("Eq", &[one()]), &[c("B"), app(c("f"), &[b(1)]), app(c("f"), &[b(0)])]))),
    );
    ok(&mut env, ax("h", h_ty));
    let mk_a = app(cl("Quot.mk", &[one()]), &[c("A"), c("R"), c("a")]);
    let lifted = app(cl("Quot.lift", &[one(), one()]), &[c("A"), c("R"), c("B"), c("f"), c("h"), mk_a.clone()]);
    // lift f h (mk R a) = f a  by rfl
    let stmt = app(cl("Eq", &[one()]), &[c("B"), lifted, app(c("f"), &[c("a")])]);
    ok(
        &mut env,
        Declaration::Theorem { name: n("lift_mk"), lparams: vec![], ty: stmt, value: app(cl("Eq.refl", &[one()]), &[c("B"), app(c("f"), &[c("a")])]) },
    );
    // Quot.ind: given p : ∀ a, P (mk a), the term `Quot.ind p (mk a)` has type P (mk a).
    let quot_ar = app(cl("Quot", &[one()]), &[c("A"), c("R")]);
    ok(&mut env, ax("P", Expr::arrow(quot_ar.clone(), Expr::prop())));
    let p_ty = pi("x", BinderInfo::Default, c("A"), app(c("P"), &[app(cl("Quot.mk", &[one()]), &[c("A"), c("R"), b(0)])]));
    ok(&mut env, ax("p", p_ty));
    let ind = app(cl("Quot.ind", &[one()]), &[c("A"), c("R"), c("P"), c("p"), mk_a.clone()]);
    ok(&mut env, Declaration::Theorem { name: n("ind_mk"), lparams: vec![], ty: app(c("P"), &[mk_a]), value: ind });
    // lift on a non-mk quotient element must not reduce
    ok(&mut env, ax("q", quot_ar));
    let stuck = app(cl("Quot.lift", &[one(), one()]), &[c("A"), c("R"), c("B"), c("f"), c("h"), c("q")]);
    let bad = app(cl("Eq", &[one()]), &[c("B"), stuck, app(c("f"), &[c("a")])]);
    let r = env.add(Declaration::Theorem { name: n("bad"), lparams: vec![], ty: bad, value: app(cl("Eq.refl", &[one()]), &[c("B"), app(c("f"), &[c("a")])]) });
    assert_eq!(r.unwrap_err().code(), "DeclTypeMismatch");
}
