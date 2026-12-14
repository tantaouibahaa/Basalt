//! String literals: typing, expansion to `String.mk [Char.mk c h, …]`, and
//! the shape gate (DESIGN.md §9b).

use kernel::nat::NatOp;
use kernel::string::{is_valid_char_type, is_valid_char_value, str_lit_to_ctor};
use kernel::{BinderInfo, Constructor, Declaration, Environment, Expr, InductiveDecl, InductiveType, Level, Name, TypeChecker};
use num_bigint::BigUint;

fn n(s: &str) -> Name {
    Name::from(s)
}
fn c(s: &str) -> Expr {
    Expr::cnst(n(s), Vec::<Level>::new())
}
fn cl(s: &str, ls: Vec<Level>) -> Expr {
    Expr::cnst(n(s), ls)
}
fn lit(k: u64) -> Expr {
    Expr::nat_lit(BigUint::from(k))
}
fn s(x: &str) -> Expr {
    Expr::str_lit(x)
}
fn pi(x: &str, bi: BinderInfo, t: Expr, b: Expr) -> Expr {
    Expr::pi(n(x), bi, t, b)
}
fn lam(x: &str, t: Expr, b: Expr) -> Expr {
    Expr::lam(n(x), BinderInfo::Default, t, b)
}
fn simple_ind(name: &str, ctors: Vec<(&str, Expr)>) -> Declaration {
    Declaration::Inductive(InductiveDecl {
        lparams: vec![],
        nparams: 0,
        types: vec![InductiveType {
            name: n(name),
            ty: Expr::sort(Level::one()),
            ctors: ctors.into_iter().map(|(k, t)| Constructor { name: n(k), ty: t }).collect(),
        }],
    })
}
fn def(env: &mut Environment, name: &str, ty: Expr, value: Expr) {
    env.add(Declaration::Definition { name: n(name), lparams: vec![], ty, value, hint: None }).unwrap();
}
fn eq_bool(a: Expr, b: Expr) -> Expr {
    Expr::apps(cl("Eq", vec![Level::one()]), [c("Bool"), a, b])
}

/// Nat, Bool, Eq and the Nat operations up to `ble`.
fn prelude(ble_reference: bool) -> Environment {
    let mut env = Environment::new();
    env.add(simple_ind("Nat", vec![("Nat.zero", c("Nat")), ("Nat.succ", Expr::arrow(c("Nat"), c("Nat")))])).unwrap();
    env.add(simple_ind("Bool", vec![("Bool.false", c("Bool")), ("Bool.true", c("Bool"))])).unwrap();
    let u = Level::param(n("u"));
    let eq_ty = pi("α", BinderInfo::Implicit, Expr::sort(u.clone()), Expr::arrow(Expr::bvar(0), Expr::arrow(Expr::bvar(0), Expr::prop())));
    let refl_ty = pi(
        "α",
        BinderInfo::Implicit,
        Expr::sort(u.clone()),
        pi("a", BinderInfo::Default, Expr::bvar(0), Expr::apps(cl("Eq", vec![u.clone()]), [Expr::bvar(1), Expr::bvar(0), Expr::bvar(0)])),
    );
    env.add(Declaration::Inductive(InductiveDecl {
        lparams: vec![n("u")],
        nparams: 2,
        types: vec![InductiveType { name: n("Eq"), ty: eq_ty, ctors: vec![Constructor { name: n("Eq.refl"), ty: refl_ty }] }],
    }))
    .unwrap();
    for op in [NatOp::Add, NatOp::Pred, NatOp::Sub, NatOp::Mul, NatOp::Pow, NatOp::Beq] {
        def(&mut env, &op.name().to_string(), op.ref_type(), op.ref_value());
    }
    let ble = if ble_reference {
        NatOp::Ble.ref_value()
    } else {
        lam("a", c("Nat"), lam("b", c("Nat"), c("Bool.false")))
    };
    def(&mut env, "Nat.ble", NatOp::Ble.ref_type(), ble);
    assert_eq!(env.extensions().nat_op(NatOp::Ble), ble_reference);
    env
}

fn list_decl() -> Declaration {
    let u = Level::param(n("u"));
    let ty_u = Expr::sort(u.succ());
    let list_of = |a: Expr| Expr::app(cl("List", vec![u.clone()]), a);
    Declaration::Inductive(InductiveDecl {
        lparams: vec![n("u")],
        nparams: 1,
        types: vec![InductiveType {
            name: n("List"),
            ty: Expr::arrow(ty_u.clone(), ty_u.clone()),
            ctors: vec![
                Constructor { name: n("List.nil"), ty: pi("α", BinderInfo::Implicit, ty_u.clone(), list_of(Expr::bvar(0))) },
                Constructor {
                    name: n("List.cons"),
                    ty: pi(
                        "α",
                        BinderInfo::Implicit,
                        ty_u,
                        pi("head", BinderInfo::Default, Expr::bvar(0), pi("tail", BinderInfo::Default, list_of(Expr::bvar(1)), list_of(Expr::bvar(2)))),
                    ),
                },
            ],
        }],
    })
}

fn char_mk_ty() -> Expr {
    pi("val", BinderInfo::Default, c("Nat"), Expr::arrow(Expr::app(c("Nat.isValidChar"), Expr::bvar(0)), c("Char")))
}

fn string_env() -> Environment {
    let mut env = prelude(true);
    def(&mut env, "Nat.isValidChar", is_valid_char_type(), is_valid_char_value());
    env.add(list_decl()).unwrap();
    env.add(simple_ind("Char", vec![("Char.mk", char_mk_ty())])).unwrap();
    assert!(!env.extensions().string);
    let list_char = Expr::app(cl("List", vec![Level::zero()]), c("Char"));
    env.add(simple_ind("String", vec![("String.mk", Expr::arrow(list_char, c("String")))])).unwrap();
    assert!(env.extensions().string);
    env
}

fn infer(env: &Environment, e: &Expr) -> Result<Expr, &'static str> {
    TypeChecker::new(env, &[]).infer(e).map_err(|e| e.code())
}
fn defeq(env: &Environment, a: &Expr, b: &Expr) -> bool {
    let mut tc = TypeChecker::new(env, &[]);
    tc.infer(a).unwrap();
    tc.infer(b).unwrap();
    tc.is_def_eq(a, b).unwrap()
}

const SAMPLES: &[&str] = &["", "a", "hello, world", "é", "日本語", "😀", "\u{0}", "\u{D7FF}", "\u{E000}", "\u{FFFF}", "\u{10000}", "\u{10FFFF}"];

#[test]
fn literals_are_typed_only_after_the_gate() {
    let mut env = prelude(true);
    assert_eq!(infer(&env, &s("x")), Err("InvalidLiteral"));
    def(&mut env, "Nat.isValidChar", is_valid_char_type(), is_valid_char_value());
    env.add(list_decl()).unwrap();
    assert_eq!(infer(&env, &s("x")), Err("InvalidLiteral"));
    let env = string_env();
    assert_eq!(infer(&env, &s("x")), Ok(c("String")));
}

#[test]
fn expansions_type_check_and_agree() {
    let env = string_env();
    for x in SAMPLES {
        let e = str_lit_to_ctor(x);
        assert_eq!(infer(&env, &e), Ok(c("String")), "{x:?}");
        assert!(defeq(&env, &s(x), &e), "{x:?}");
        assert!(defeq(&env, &e, &s(x)), "{x:?}");
        for y in SAMPLES {
            assert_eq!(defeq(&env, &s(x), &s(y)), x == y);
            assert_eq!(defeq(&env, &s(x), &str_lit_to_ctor(y)), x == y, "{x:?} vs {y:?}");
        }
    }
}

#[test]
fn literals_compute() {
    let mut env = string_env();
    // firstVal s := List.rec 0 (fun h _ _ => h.val) s.data   (0 for "")
    let motive = lam("_", Expr::app(cl("List", vec![Level::zero()]), c("Char")), c("Nat"));
    let cons_case = lam(
        "h",
        c("Char"),
        lam("t", Expr::app(cl("List", vec![Level::zero()]), c("Char")), lam("ih", c("Nat"), Expr::proj(n("Char"), 0, Expr::bvar(2)))),
    );
    let body = Expr::apps(
        cl("List.rec", vec![Level::one(), Level::zero()]),
        [c("Char"), motive, lit(0), cons_case, Expr::proj(n("String"), 0, Expr::bvar(0))],
    );
    def(&mut env, "firstVal", Expr::arrow(c("String"), c("Nat")), lam("s", c("String"), body));
    let nat_eq = |a: Expr, b: Expr| Expr::apps(cl("Eq", vec![Level::one()]), [c("Nat"), a, b]);
    let refl = |a: Expr| Expr::apps(cl("Eq.refl", vec![Level::one()]), [c("Nat"), a]);
    let fv = |x: &str| Expr::app(c("firstVal"), s(x));
    for (x, v) in [("A", 65u64), ("😀z", 0x1F600), ("", 0)] {
        let thm = Declaration::Theorem { name: n(&format!("t{v}")), lparams: vec![], ty: nat_eq(fv(x), lit(v)), value: refl(fv(x)) };
        env.add(thm).unwrap();
        let bad = Declaration::Theorem { name: n(&format!("bad{v}")), lparams: vec![], ty: nat_eq(fv(x), lit(v + 1)), value: refl(fv(x)) };
        assert_eq!(env.add(bad).unwrap_err().code(), "DeclTypeMismatch");
    }
    // The validity proof inside a literal has the right type.
    let head = Expr::proj(n("String"), 0, s("q"));
    let mut tc = TypeChecker::new(&env, &[]);
    let w = tc.whnf(&head).unwrap();
    let (_, args) = w.get_app_fn_args();
    let h = Expr::proj(n("Char"), 1, args[1].clone());
    let ty = tc.infer(&h).unwrap();
    assert!(tc.is_def_eq(&ty, &Expr::app(c("Nat.isValidChar"), lit('q' as u64))).unwrap());
    assert!(tc.is_def_eq(&ty, &eq_bool(c("Bool.true"), c("Bool.true"))).unwrap());
}

#[test]
fn the_validity_predicate_is_lean_s() {
    let env = string_env();
    let mut tc = TypeChecker::new(&env, &[]);
    let tt = eq_bool(c("Bool.true"), c("Bool.true"));
    let valid = |tc: &mut TypeChecker, k: u64| tc.is_def_eq(&Expr::app(c("Nat.isValidChar"), lit(k)), &tt).unwrap();
    for k in [0u64, 0x41, 0xD7FF, 0xE000, 0xFFFF, 0x10000, 0x10FFFF] {
        assert!(valid(&mut tc, k), "{k:#x}");
    }
    for k in [0xD800u64, 0xDABC, 0xDFFF, 0x110000, 0x7FFF_FFFF] {
        assert!(!valid(&mut tc, k), "{k:#x}");
        // So a surrogate can't be packed into a `Char` with the literal's proof.
        let proof = Expr::apps(cl("Eq.refl", vec![Level::one()]), [c("Bool"), c("Bool.true")]);
        let bad = Expr::apps(c("Char.mk"), [lit(k), proof]);
        assert_eq!(infer(&env, &bad), Err("AppTypeMismatch"), "{k:#x}");
    }
    let good = Expr::apps(c("Char.mk"), [lit(0x41), Expr::apps(cl("Eq.refl", vec![Level::one()]), [c("Bool"), c("Bool.true")])]);
    assert_eq!(infer(&env, &good), Ok(c("Char")));
}

#[test]
fn the_gate_needs_every_standard_shape() {
    let string_decl = || simple_ind("String", vec![("String.mk", Expr::arrow(Expr::app(cl("List", vec![Level::zero()]), c("Char")), c("String")))]);
    // 1. A non-reference `Nat.ble` (always false): the reference validity
    //    predicate would be false for every code point, so an expansion
    //    `Char.mk 97 (Eq.refl true)` would be ill-typed. No literals.
    {
        let mut env = prelude(false);
        def(&mut env, "Nat.isValidChar", is_valid_char_type(), is_valid_char_value());
        env.add(list_decl()).unwrap();
        env.add(simple_ind("Char", vec![("Char.mk", char_mk_ty())])).unwrap();
        env.add(string_decl()).unwrap();
        assert!(!env.extensions().string);
        assert_eq!(infer(&env, &s("a")), Err("InvalidLiteral"));
    }
    // 2. A different validity predicate.
    {
        let mut env = prelude(true);
        def(&mut env, "Nat.isValidChar", is_valid_char_type(), lam("n", c("Nat"), eq_bool(c("Bool.true"), c("Bool.true"))));
        env.add(list_decl()).unwrap();
        env.add(simple_ind("Char", vec![("Char.mk", char_mk_ty())])).unwrap();
        env.add(string_decl()).unwrap();
        assert!(!env.extensions().string);
    }
    // 3. `Char` without the validity field.
    {
        let mut env = prelude(true);
        def(&mut env, "Nat.isValidChar", is_valid_char_type(), is_valid_char_value());
        env.add(list_decl()).unwrap();
        env.add(simple_ind("Char", vec![("Char.mk", Expr::arrow(c("Nat"), c("Char")))])).unwrap();
        env.add(string_decl()).unwrap();
        assert!(!env.extensions().string);
    }
    // 4. `String` over something else.
    {
        let mut env = prelude(true);
        def(&mut env, "Nat.isValidChar", is_valid_char_type(), is_valid_char_value());
        env.add(list_decl()).unwrap();
        env.add(simple_ind("Char", vec![("Char.mk", char_mk_ty())])).unwrap();
        env.add(simple_ind("String", vec![("String.mk", Expr::arrow(c("Nat"), c("String")))])).unwrap();
        assert!(!env.extensions().string);
    }
    // 5. The declarations in another order still enable literals once complete.
    {
        let mut env = prelude(true);
        env.add(list_decl()).unwrap();
        def(&mut env, "Nat.isValidChar", is_valid_char_type(), is_valid_char_value());
        env.add(simple_ind("Char", vec![("Char.mk", char_mk_ty())])).unwrap();
        env.add(string_decl()).unwrap();
        assert!(env.extensions().string);
    }
}

#[test]
fn long_literals() {
    let r = std::thread::Builder::new()
        .stack_size(8 << 20)
        .spawn(|| {
            let env = string_env();
            let long: String = "ab".repeat(50_000);
            assert_eq!(infer(&env, &s(&long)), Ok(c("String")));
            let mut tc = TypeChecker::new(&env, &[]);
            match tc.is_def_eq(&s(&long), &str_lit_to_ctor(&long)) {
                Ok(b) => assert!(b),
                Err(e) => assert_eq!(e.code(), "DeepRecursion"),
            }
        })
        .unwrap()
        .join();
    r.unwrap();
}
