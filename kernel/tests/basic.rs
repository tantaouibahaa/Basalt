//! Kernel tests that need no inductive types: polymorphic lambda calculus,
//! Church encodings, universes, let, eta, and rejection of ill-typed input.

use kernel::{BinderInfo, Declaration, Environment, Expr, Level, Name};

fn n(s: &str) -> Name {
    Name::from(s)
}
fn c(s: &str) -> Expr {
    Expr::cnst(n(s), Vec::<Level>::new())
}
fn cl(s: &str, ls: &[Level]) -> Expr {
    Expr::cnst(n(s), ls.to_vec())
}
fn u() -> Level {
    Level::param(n("u"))
}
fn v() -> Level {
    Level::param(n("v"))
}
fn sort(l: Level) -> Expr {
    Expr::sort(l)
}
fn ty() -> Expr {
    Expr::sort(Level::one())
}
fn b(i: u32) -> Expr {
    Expr::bvar(i)
}
fn lam(x: &str, t: Expr, body: Expr) -> Expr {
    Expr::lam(n(x), BinderInfo::Default, t, body)
}
fn pi(x: &str, t: Expr, body: Expr) -> Expr {
    Expr::pi(n(x), BinderInfo::Default, t, body)
}
fn app(f: Expr, args: &[Expr]) -> Expr {
    Expr::apps(f, args.iter().cloned())
}

fn def(name: &str, lps: &[&str], t: Expr, val: Expr) -> Declaration {
    Declaration::Definition { name: n(name), lparams: lps.iter().map(|s| n(s)).collect(), ty: t, value: val, hint: None }
}
fn axiom(name: &str, lps: &[&str], t: Expr) -> Declaration {
    Declaration::Axiom { name: n(name), lparams: lps.iter().map(|s| n(s)).collect(), ty: t }
}

fn ok(env: &mut Environment, d: Declaration) {
    let name = d.name();
    if let Err(e) = env.add(d) {
        panic!("{name} rejected: {e}");
    }
}
fn rejects(env: &mut Environment, d: Declaration, code: &str) {
    let name = d.name();
    match env.add(d) {
        Ok(()) => panic!("SOUNDNESS: {name} was accepted but must be rejected with {code}"),
        Err(e) => assert_eq!(e.code(), code, "{name}: wrong error: {e}"),
    }
}

/// `id.{u} : (α : Sort u) → α → α`
fn id_decl() -> Declaration {
    def("id", &["u"], pi("α", sort(u()), pi("a", b(0), b(1))), lam("α", sort(u()), lam("a", b(0), b(0))))
}

#[test]
fn id_const_comp() {
    let mut env = Environment::new();
    ok(&mut env, id_decl());
    // const.{u,v} : (α : Sort u) → (β : Sort v) → α → β → α
    ok(
        &mut env,
        def(
            "const",
            &["u", "v"],
            pi("α", sort(u()), pi("β", sort(v()), pi("a", b(1), pi("b", b(1), b(3))))),
            lam("α", sort(u()), lam("β", sort(v()), lam("a", b(1), lam("b", b(1), b(1))))),
        ),
    );
    // comp.{u,v,w} : (α β γ) → (β → γ) → (α → β) → α → γ
    let w = Level::param(n("w"));
    let t = pi(
        "α",
        sort(u()),
        pi(
            "β",
            sort(v()),
            pi(
                "γ",
                sort(w.clone()),
                pi("g", Expr::arrow(b(1), b(0)), pi("f", Expr::arrow(b(3), b(2)), pi("x", b(4), b(3)))),
            ),
        ),
    );
    let val = lam(
        "α",
        sort(u()),
        lam(
            "β",
            sort(v()),
            lam(
                "γ",
                sort(w),
                lam("g", Expr::arrow(b(1), b(0)), lam("f", Expr::arrow(b(3), b(2)), lam("x", b(4), app(b(2), &[app(b(1), &[b(0)])])))),
            ),
        ),
    );
    ok(&mut env, def("comp", &["u", "v", "w"], t, val));
    // id applied to itself at a higher universe: id.{u+1} ((α : Sort u) → α → α) id.{u}
    let id_ty = pi("α", sort(u()), pi("a", b(0), b(1)));
    ok(
        &mut env,
        def("id_id", &["u"], id_ty.clone(), app(cl("id", &[Level::imax_core(&u().succ(), &u())]), &[id_ty.clone(), cl("id", &[u()])])),
    );
    // ... and at the wrong universe it is rejected (the type is Prop when u = 0).
    rejects(
        &mut env,
        def("id_id_bad", &["u"], id_ty.clone(), app(cl("id", &[u().succ()]), &[id_ty, cl("id", &[u()])])),
        "AppTypeMismatch",
    );
}

/// Church numerals over `Type`: `CNat := (α : Type) → (α → α) → α → α`.
#[test]
fn church_numerals() {
    let mut env = Environment::new();
    let cnat = pi("α", ty(), pi("s", Expr::arrow(b(0), b(0)), pi("z", b(1), b(2))));
    ok(&mut env, def("CNat", &[], sort(Level::of_nat(2)), cnat.clone()));
    let num = |k: u32| {
        let mut body = b(0);
        for _ in 0..k {
            body = app(b(1), &[body]);
        }
        lam("α", ty(), lam("s", Expr::arrow(b(0), b(0)), lam("z", b(1), body)))
    };
    for (nm, k) in [("c0", 0), ("c1", 1), ("c2", 2), ("c4", 4)] {
        ok(&mut env, def(nm, &[], c("CNat"), num(k)));
    }
    // cadd m n := fun α s z => m α s (n α s z)
    let cadd = lam(
        "m",
        c("CNat"),
        lam(
            "n",
            c("CNat"),
            lam(
                "α",
                ty(),
                lam("s", Expr::arrow(b(0), b(0)), lam("z", b(1), app(b(4), &[b(2), b(1), app(b(3), &[b(2), b(1), b(0)])]))),
            ),
        ),
    );
    let bin = Expr::arrow(c("CNat"), Expr::arrow(c("CNat"), c("CNat")));
    ok(&mut env, def("cadd", &[], bin.clone(), cadd));
    // cmul m n := fun α s => m α (n α s)
    let cmul = lam(
        "m",
        c("CNat"),
        lam("n", c("CNat"), lam("α", ty(), lam("s", Expr::arrow(b(0), b(0)), app(b(3), &[b(1), app(b(2), &[b(1), b(0)])])))),
    );
    ok(&mut env, def("cmul", &[], bin, cmul));
    // Leibniz equality over CNat, to state 2 + 2 = 4 without inductives:
    // LEq a b := (P : CNat → Prop) → P a → P b
    let leq = lam(
        "a",
        c("CNat"),
        lam("b", c("CNat"), pi("P", Expr::arrow(c("CNat"), Expr::prop()), Expr::arrow(app(b(0), &[b(2)]), app(b(0), &[b(1)])))),
    );
    ok(&mut env, def("LEq", &[], Expr::arrow(c("CNat"), Expr::arrow(c("CNat"), Expr::prop())), leq));
    let refl_proof = lam("P", Expr::arrow(c("CNat"), Expr::prop()), lam("h", app(b(0), &[c("c4")]), b(0)));
    let thm = |name: &str, lhs: Expr| Declaration::Theorem {
        name: n(name),
        lparams: vec![],
        ty: app(c("LEq"), &[lhs, c("c4")]),
        value: refl_proof.clone(),
    };
    ok(&mut env, thm("two_add_two", app(c("cadd"), &[c("c2"), c("c2")])));
    ok(&mut env, thm("two_mul_two", app(c("cmul"), &[c("c2"), c("c2")])));
    // and 2 + 1 = 4 must fail
    let c3 = app(c("cadd"), &[c("c2"), c("c1")]);
    rejects(&mut env, thm("two_add_one_bad", c3), "DeclTypeMismatch");
}

/// Church booleans and `if`.
#[test]
fn church_booleans() {
    let mut env = Environment::new();
    // (α : Sort u) → α → α → α is a Prop when u = 0, so it is not in Sort (u+1).
    let cbool_p = pi("α", sort(u()), pi("t", b(0), pi("f", b(1), b(2))));
    rejects(&mut env, def("CBoolBad", &["u"], sort(u().succ()), cbool_p), "DeclTypeMismatch");
    let cbool = pi("α", sort(u().succ()), pi("t", b(0), pi("f", b(1), b(2))));
    ok(&mut env, def("CBool", &["u"], sort(u().succ().succ()), cbool));
    let cb = || cl("CBool", &[u()]);
    ok(&mut env, def("ctrue", &["u"], cb(), lam("α", sort(u().succ()), lam("t", b(0), lam("f", b(1), b(1))))));
    ok(&mut env, def("cfalse", &["u"], cb(), lam("α", sort(u().succ()), lam("t", b(0), lam("f", b(1), b(0))))));
    // cnot.{u} : CBool.{u} → CBool.{u}
    let cnot = lam("x", cb(), lam("α", sort(u().succ()), lam("t", b(0), lam("f", b(1), app(b(3), &[b(2), b(0), b(1)])))));
    ok(&mut env, def("cnot", &["u"], Expr::arrow(cb(), cb()), cnot));
    // cnot (cnot ctrue) ≡ ctrue, checked by a definition whose type forces conversion
    let ax_ty = pi("P", Expr::arrow(cb(), Expr::prop()), Expr::arrow(app(b(0), &[cl("ctrue", &[u()])]), Expr::prop()));
    ok(&mut env, axiom("Q", &["u"], ax_ty));
    let dbl = app(cl("cnot", &[u()]), &[app(cl("cnot", &[u()]), &[cl("ctrue", &[u()])])]);
    // (fun P (h : P (cnot (cnot ctrue))) => Q P h) typechecks iff the conversion holds
    let val = lam("P", Expr::arrow(cb(), Expr::prop()), lam("h", app(b(0), &[dbl]), app(cl("Q", &[u()]), &[b(1), b(0)])));
    let t = pi("P", Expr::arrow(cb(), Expr::prop()), Expr::arrow(app(b(0), &[cl("ctrue", &[u()])]), Expr::prop()));
    ok(&mut env, def("dbl_neg", &["u"], t, val));
}

#[test]
fn universe_errors() {
    let mut env = Environment::new();
    // Type : Type
    rejects(&mut env, def("TypeInType", &[], ty(), ty()), "DeclTypeMismatch");
    // Sort u : Sort u
    rejects(&mut env, def("SortInSort", &["u"], sort(u()), sort(u())), "DeclTypeMismatch");
    // Sort u : Sort (max u 1) is wrong when u = 1 ... (Sort u : Sort (u+1) only)
    rejects(&mut env, def("SortMax", &["u"], sort(Level::max(&u(), &Level::one())), sort(u())), "DeclTypeMismatch");
    ok(&mut env, def("SortOk", &["u"], sort(u().succ()), sort(u())));
    // undeclared universe parameter
    rejects(&mut env, def("Undeclared", &[], sort(u().succ()), sort(u())), "UndeclaredLevelParam");
    rejects(&mut env, axiom("Undeclared2", &[], sort(u())), "UndeclaredLevelParam");
    // duplicate universe parameter
    rejects(&mut env, axiom("Dup", &["u", "u"], sort(u())), "DuplicateLevelParam");
    // wrong number of universe args
    ok(&mut env, id_decl());
    rejects(&mut env, def("bad_id", &[], Expr::arrow(ty(), ty()), cl("id", &[])), "WrongNumLevels");
    // non-cumulativity: a Prop is not a Type
    ok(&mut env, axiom("P", &[], Expr::prop()));
    rejects(&mut env, def("P_as_type", &[], ty(), c("P")), "DeclTypeMismatch");
    // impredicativity: (α : Type) → α → α : Type 1 but (p : Prop) → p : Prop
    ok(&mut env, def("Impred", &[], Expr::prop(), pi("p", Expr::prop(), b(0))));
    rejects(&mut env, def("Pred", &[], ty(), pi("α", ty(), Expr::arrow(b(0), b(0)))), "DeclTypeMismatch");
    ok(&mut env, def("Pred2", &[], sort(Level::of_nat(2)), pi("α", ty(), Expr::arrow(b(0), b(0)))));
}

#[test]
fn structural_errors() {
    let mut env = Environment::new();
    ok(&mut env, id_decl());
    rejects(&mut env, id_decl(), "AlreadyDeclared");
    rejects(&mut env, def("loose", &[], ty(), b(0)), "NotClosed");
    rejects(&mut env, axiom("unk", &[], c("Nope")), "UnknownConstant");
    // theorem whose type is not a Prop
    rejects(
        &mut env,
        Declaration::Theorem { name: n("notprop"), lparams: vec![], ty: Expr::arrow(Expr::prop(), Expr::prop()), value: lam("p", Expr::prop(), b(0)) },
        "TheoremNotProp",
    );
    // applying a non-function
    ok(&mut env, axiom("A", &[], ty()));
    ok(&mut env, axiom("a", &[], c("A")));
    rejects(&mut env, def("app_nonfun", &[], c("A"), app(c("a"), &[c("a")])), "FunctionExpected");
    // ill-typed argument
    ok(&mut env, axiom("f", &[], Expr::arrow(c("A"), c("A"))));
    rejects(&mut env, def("bad_arg", &[], c("A"), app(c("f"), &[c("A")])), "AppTypeMismatch");
    // binder domain not a type
    rejects(&mut env, def("bad_dom", &[], Expr::arrow(Expr::arrow(c("a"), c("A")), c("A")), lam("g", lam("x", c("a"), c("a")), c("a"))), "TypeExpected");
    // let with wrong annotation
    rejects(&mut env, def("bad_let", &[], c("A"), Expr::let_(n("x"), ty(), c("a"), c("a"))), "LetTypeMismatch");
}

#[test]
fn let_eta_and_delta() {
    let mut env = Environment::new();
    ok(&mut env, axiom("A", &[], ty()));
    ok(&mut env, axiom("a", &[], c("A")));
    ok(&mut env, axiom("f", &[], Expr::arrow(c("A"), c("A"))));
    // let x := a; f x
    ok(&mut env, def("l1", &[], c("A"), Expr::let_(n("x"), c("A"), c("a"), app(c("f"), &[b(0)]))));
    // dependent let: let T := A; (fun (y : T) => y) a — needs zeta in types
    ok(
        &mut env,
        def("l2", &[], c("A"), Expr::let_(n("T"), ty(), c("A"), app(lam("y", b(0), b(0)), &[c("a")]))),
    );
    // eta: P f → P (fun x => f x)
    let ft = Expr::arrow(c("A"), c("A"));
    ok(&mut env, axiom("P", &[], Expr::arrow(ft.clone(), Expr::prop())));
    ok(&mut env, axiom("pf", &[], app(c("P"), &[c("f")])));
    let eta = lam("x", c("A"), app(c("f"), &[b(0)]));
    ok(&mut env, Declaration::Theorem { name: n("eta1"), lparams: vec![], ty: app(c("P"), &[eta]), value: c("pf") });
    // delta with heights: g := f, h := g; P h from pf
    ok(&mut env, def("g", &[], ft.clone(), c("f")));
    ok(&mut env, def("h", &[], ft.clone(), c("g")));
    ok(&mut env, Declaration::Theorem { name: n("delta1"), lparams: vec![], ty: app(c("P"), &[c("h")]), value: c("pf") });
    // opaque definitions do not unfold
    ok(&mut env, Declaration::Opaque { name: n("o"), lparams: vec![], ty: ft.clone(), value: c("f") });
    rejects(
        &mut env,
        Declaration::Theorem { name: n("opaque_unfolds"), lparams: vec![], ty: app(c("P"), &[c("o")]), value: c("pf") },
        "DeclTypeMismatch",
    );
}

#[test]
fn proof_irrelevance() {
    let mut env = Environment::new();
    ok(&mut env, axiom("p", &[], Expr::prop()));
    ok(&mut env, axiom("h1", &[], c("p")));
    ok(&mut env, axiom("h2", &[], c("p")));
    ok(&mut env, axiom("Q", &[], Expr::arrow(c("p"), Expr::prop())));
    ok(&mut env, axiom("q1", &[], app(c("Q"), &[c("h1")])));
    // Q h1 ≡ Q h2 by proof irrelevance
    ok(&mut env, Declaration::Theorem { name: n("pi1"), lparams: vec![], ty: app(c("Q"), &[c("h2")]), value: c("q1") });
    // but not for data
    ok(&mut env, axiom("A", &[], ty()));
    ok(&mut env, axiom("a1", &[], c("A")));
    ok(&mut env, axiom("a2", &[], c("A")));
    ok(&mut env, axiom("R", &[], Expr::arrow(c("A"), Expr::prop())));
    ok(&mut env, axiom("r1", &[], app(c("R"), &[c("a1")])));
    rejects(
        &mut env,
        Declaration::Theorem { name: n("pi_data"), lparams: vec![], ty: app(c("R"), &[c("a2")]), value: c("r1") },
        "DeclTypeMismatch",
    );
}

#[test]
fn metavariables_are_rejected() {
    use kernel::expr::MVarId;
    use kernel::level::LMVarId;
    let mut env = Environment::new();
    rejects(&mut env, axiom("m1", &[], Expr::mvar(MVarId(1))), "HasMetavariable");
    rejects(&mut env, axiom("m2", &[], sort(Level::mvar(LMVarId(1)))), "HasMetavariable");
    rejects(&mut env, def("m3", &[], ty(), app(lam("x", ty(), b(0)), &[Expr::mvar(MVarId(2))])), "HasMetavariable");
    ok(&mut env, id_decl());
    rejects(&mut env, def("m4", &[], pi("α", ty(), pi("a", b(0), b(1))), cl("id", &[Level::mvar(LMVarId(3))])), "HasMetavariable");
    // Level comparison treats metavariables as opaque atoms.
    let m = Level::mvar(LMVarId(7));
    assert!(m.succ().is_geq(&m));
    assert!(!m.is_geq(&u()));
    assert!(Level::max(&m, &u()).is_equiv(&Level::max(&u(), &m)));
}
