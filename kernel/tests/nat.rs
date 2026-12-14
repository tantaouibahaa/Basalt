//! Nat literals and big-integer acceleration, cross-checked against
//! ordinary reduction of identical definitions under non-accelerated names.

use kernel::nat::NatOp;
use kernel::{BinderInfo, Constructor, Declaration, Environment, Expr, InductiveDecl, InductiveType, Level, Name, TypeChecker};
use num_bigint::BigUint;

fn n(s: &str) -> Name {
    Name::from(s)
}
fn c(s: &str) -> Expr {
    Expr::cnst(n(s), Vec::<Level>::new())
}
fn lit(k: u64) -> Expr {
    Expr::nat_lit(BigUint::from(k))
}

fn nat_env() -> Environment {
    let mut env = Environment::new();
    env.add(Declaration::Inductive(InductiveDecl {
        lparams: vec![],
        nparams: 0,
        types: vec![InductiveType {
            name: n("Nat"),
            ty: Expr::sort(Level::one()),
            ctors: vec![
                Constructor { name: n("Nat.zero"), ty: c("Nat") },
                Constructor { name: n("Nat.succ"), ty: Expr::arrow(c("Nat"), c("Nat")) },
            ],
        }],
    }))
    .unwrap();
    assert!(env.extensions().nat);
    env
}

fn def(env: &mut Environment, name: &str, ty: Expr, value: Expr) {
    env.add(Declaration::Definition { name: n(name), lparams: vec![], ty, value, hint: None }).unwrap();
}

/// Rename `Nat.add` ↦ `slow.add` etc. inside a reference body.
fn slow_body(op: NatOp) -> Expr {
    op.ref_value().replace(&mut |e, _| {
        let (nm, _) = e.as_const()?;
        let o = NatOp::from_name(nm)?;
        Some(Expr::cnst(slow_name(o), Vec::<Level>::new()))
    })
}
fn slow_name(op: NatOp) -> Name {
    n(&op.name().to_string().replace("Nat.", "slow."))
}

fn full_env() -> Environment {
    let mut env = nat_env();
    for op in NatOp::ALL {
        def(&mut env, &op.name().to_string(), op.ref_type(), op.ref_value());
        assert!(env.extensions().nat_op(op), "{op:?} not accelerated");
        def(&mut env, &slow_name(op).to_string(), op.ref_type(), slow_body(op));
    }
    assert_eq!(env.extensions().nat_ops.len(), 5);
    env
}

fn defeq(env: &Environment, a: &Expr, b: &Expr) -> bool {
    let mut tc = TypeChecker::new(env, &[]);
    tc.infer(a).expect("ill-typed lhs");
    tc.is_def_eq(a, b).unwrap()
}

fn call(f: Name, args: &[Expr]) -> Expr {
    Expr::apps(Expr::cnst(f, Vec::<Level>::new()), args.iter().cloned())
}

#[test]
fn accelerated_agrees_with_reduction() {
    let env = full_env();
    for op in NatOp::ALL {
        let range: &[u64] = if op == NatOp::Pow { &[0, 1, 2, 3] } else { &[0, 1, 2, 3, 5, 7] };
        for &a in &[0u64, 1, 2, 3, 6] {
            for &b in range {
                let args: Vec<Expr> = if op.arity() == 1 { vec![lit(a)] } else { vec![lit(a), lit(b)] };
                let expect = op.eval(&BigUint::from(a), &BigUint::from(b)).unwrap();
                let fast = call(op.name(), &args);
                let slow = call(slow_name(op), &args);
                assert!(defeq(&env, &fast, &Expr::nat_lit(expect.clone())), "{op:?} {a} {b} fast");
                assert!(defeq(&env, &slow, &Expr::nat_lit(expect.clone())), "{op:?} {a} {b} slow");
                assert!(defeq(&env, &fast, &slow), "{op:?} {a} {b} fast vs slow");
                // and not equal to a wrong answer
                assert!(!defeq(&env, &fast, &Expr::nat_lit(expect + 1u32)), "{op:?} {a} {b} wrong");
            }
        }
    }
}

#[test]
fn big_numbers_are_fast() {
    let env = full_env();
    // 2^4096 * 3 - 1 computed with big integers, compared against the literal.
    let p = call(n("Nat.pow"), &[lit(2), lit(4096)]);
    let e = call(n("Nat.sub"), &[call(n("Nat.mul"), &[p, lit(3)]), lit(1)]);
    let expect: BigUint = (BigUint::from(1u32) << 4096u32) * 3u32 - 1u32;
    assert!(defeq(&env, &e, &Expr::nat_lit(expect.clone())));
    assert!(!defeq(&env, &e, &Expr::nat_lit(expect - 1u32)));
}

#[test]
fn non_reference_definitions_are_not_accelerated() {
    let mut env = nat_env();
    // `Nat.add` defined to ignore its second argument: legal, but must not be
    // accelerated, so `Nat.add 2 3` is 2, not 5.
    let bogus = Expr::lam(n("a"), BinderInfo::Default, c("Nat"), Expr::lam(n("b"), BinderInfo::Default, c("Nat"), Expr::bvar(1)));
    def(&mut env, "Nat.add", NatOp::Add.ref_type(), bogus);
    assert!(!env.extensions().nat_op(NatOp::Add));
    let e = call(n("Nat.add"), &[lit(2), lit(3)]);
    assert!(defeq(&env, &e, &lit(2)));
    assert!(!defeq(&env, &e, &lit(5)));
    // Nat.mul's reference body uses Nat.add, which isn't accelerated here, so mul isn't either.
    def(&mut env, "Nat.mul", NatOp::Mul.ref_type(), NatOp::Mul.ref_value());
    assert!(!env.extensions().nat_op(NatOp::Mul));
}

#[test]
fn literals_and_constructors() {
    let env = full_env();
    let three = Expr::app(c("Nat.succ"), Expr::app(c("Nat.succ"), Expr::app(c("Nat.succ"), c("Nat.zero"))));
    assert!(defeq(&env, &lit(3), &three));
    assert!(defeq(&env, &three, &lit(3)));
    assert!(!defeq(&env, &lit(4), &three));
    assert!(defeq(&env, &lit(0), &c("Nat.zero")));
    // Nat.rec on a literal major premise
    let rec = Expr::apps(
        Expr::cnst(n("Nat.rec"), vec![Level::one()]),
        [
            Expr::lam(n("_"), BinderInfo::Default, c("Nat"), c("Nat")),
            lit(10),
            Expr::lam(n("_"), BinderInfo::Default, c("Nat"), Expr::lam(n("ih"), BinderInfo::Default, c("Nat"), Expr::app(c("Nat.succ"), Expr::bvar(0)))),
            lit(5),
        ],
    );
    assert!(defeq(&env, &rec, &lit(15)));
}
