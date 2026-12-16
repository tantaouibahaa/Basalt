//! Nat literals and big-integer acceleration, cross-checked against
//! ordinary reduction of identical definitions under non-accelerated names.

use kernel::nat::NatOp;
use kernel::{
    BinderInfo, Constructor, Declaration, Environment, Expr, InductiveDecl, InductiveType, Level,
    Name, TypeChecker,
};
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
                Constructor {
                    name: n("Nat.zero"),
                    ty: c("Nat"),
                },
                Constructor {
                    name: n("Nat.succ"),
                    ty: Expr::arrow(c("Nat"), c("Nat")),
                },
            ],
        }],
    }))
    .unwrap();
    assert!(env.extensions().nat);
    env
}

fn bool_decl(ctors: [&str; 2]) -> Declaration {
    Declaration::Inductive(InductiveDecl {
        lparams: vec![],
        nparams: 0,
        types: vec![InductiveType {
            name: n("Bool"),
            ty: Expr::sort(Level::one()),
            ctors: ctors
                .iter()
                .map(|k| Constructor {
                    name: n(k),
                    ty: c("Bool"),
                })
                .collect(),
        }],
    })
}

fn nat_bool_env() -> Environment {
    let mut env = nat_env();
    env.add(bool_decl(["Bool.false", "Bool.true"])).unwrap();
    assert!(env.extensions().bool);
    env
}

fn def(env: &mut Environment, name: &str, ty: Expr, value: Expr) {
    env.add(Declaration::Definition {
        name: n(name),
        lparams: vec![],
        ty,
        value,
        hint: None,
    })
    .unwrap();
}

/// Rename `Nat.add` ↦ `slow.add` etc. inside a reference body.
fn slow_body(op: NatOp) -> Expr {
    op.ref_value().replace(&mut |e, _| {
        let (nm, _) = e.as_const()?;
        let o = NatOp::from_name(nm)?;
        Some(Expr::cnst(slow_name(o), Vec::<Level>::new()))
    })
}
fn semi_name(op: NatOp) -> Name {
    n(&op.name().to_string().replace("Nat.", "semi."))
}
fn slow_name(op: NatOp) -> Name {
    n(&op.name().to_string().replace("Nat.", "slow."))
}

fn full_env() -> Environment {
    let mut env = nat_bool_env();
    for op in NatOp::ALL {
        def(
            &mut env,
            &op.name().to_string(),
            op.ref_type(),
            op.ref_value(),
        );
        assert!(env.extensions().nat_op(op), "{op:?} not accelerated");
        def(&mut env, &slow_name(op).to_string(), op.ref_type(), slow_body(op));
        // The same body under another name, using the accelerated operations
        // it depends on: checks each body on its own, given its dependencies.
        def(&mut env, &semi_name(op).to_string(), op.ref_type(), op.ref_value());
    }
    assert_eq!(env.extensions().nat_ops.len(), NatOp::ALL.len());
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

/// Fully reduce `e` and read off a numeral or a boolean.
fn value(tc: &mut TypeChecker, e: &Expr) -> Expr {
    let w = tc.whnf(e).expect("whnf");
    if w.is_const_named(&n("Nat.zero")) {
        lit(0)
    } else {
        w
    }
}

/// `op a b` through the accelerated definition and through ordinary
/// reduction of the same body under another name: with the accelerated
/// dependencies (`semi.*`) and, if `slow`, with every operation renamed to an
/// unaccelerated copy (`slow.*`). All are compared structurally with the
/// big-integer value.
fn check_op(tc: &mut TypeChecker, op: NatOp, a: u64, b: u64, slow: bool) {
    let args: Vec<Expr> = if op.arity() == 1 { vec![lit(a)] } else { vec![lit(a), lit(b)] };
    let expect = op.eval(&BigUint::from(a), &BigUint::from(b)).unwrap().to_expr();
    let fast = value(tc, &call(op.name(), &args));
    assert_eq!(fast, expect, "{op:?} {a} {b} fast");
    let semi = value(tc, &call(semi_name(op), &args));
    assert_eq!(semi, expect, "{op:?} {a} {b} semi");
    if slow {
        let slow = value(tc, &call(slow_name(op), &args));
        assert_eq!(slow, expect, "{op:?} {a} {b} slow");
    }
}

/// Small inputs, exhaustively: every pair up to 40 (operations whose unary
/// evaluation explodes get a smaller range for the exponent).
fn exhaustive(op: NatOp) {
    big_stack(move || {
        let mut env = full_env();
        env.set_max_rec_depth(200_000);
        // One checker for thousands of unary evaluations: ~4M units.
        env.set_max_memory(1 << 24);
        let mut tc = TypeChecker::new(&env, &[]);
        let (ra, rb): (u64, u64) = match op {
            NatOp::Pow => (12, 4),
            NatOp::ShiftLeft => (40, 6),
            NatOp::ShiftRight => (40, 9),
            _ if op.arity() == 1 => (40, 0),
            _ => (40, 40),
        };
        for a in 0..=ra {
            for b in 0..=rb {
                // Fully unary `div` (and `shiftRight`, which divides) is
                // slow: below 25 only.
                let slow = !matches!(op, NatOp::Div | NatOp::ShiftRight) || (a < 25 && b < 25);
                check_op(&mut tc, op, a, b, slow);
            }
        }
    });
}

macro_rules! exhaustive_tests {
    ($($t:ident => $op:ident),* $(,)?) => {
        $(
            #[test]
            fn $t() {
                exhaustive(NatOp::$op);
            }
        )*
    };
}

exhaustive_tests! {
    exhaustive_add => Add, exhaustive_pred => Pred, exhaustive_sub => Sub, exhaustive_mul => Mul,
    exhaustive_pow => Pow, exhaustive_beq => Beq, exhaustive_ble => Ble, exhaustive_mod => Mod,
    exhaustive_div => Div, exhaustive_gcd => Gcd, exhaustive_log2 => Log2, exhaustive_land => Land,
    exhaustive_lor => Lor, exhaustive_xor => Xor, exhaustive_shift_left => ShiftLeft,
    exhaustive_shift_right => ShiftRight,
}

/// Unary reduction recurses deeply: run on a big stack (with a matching budget).
fn big_stack(f: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(f)
        .unwrap()
        .join()
        .unwrap();
}

/// Larger random inputs, against the same body under another name that
/// uses the accelerated operations it depends on (so each body is checked
/// on its own, given its dependencies), on a big stack with a raised budget.
#[test]
fn accelerated_agrees_with_reduction_large() {
    std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn(|| {
            let mut env = full_env();
            env.set_max_rec_depth(200_000);
            env.set_max_memory(1 << 24);
            let mut seed: u64 = 0x2545_f491_4f6c_dd1d;
            let mut rnd = |k: u64| {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                seed % k
            };
            for op in NatOp::ALL {
                let mut tc = TypeChecker::new(&env, &[]);
                for _ in 0..12 {
                    // The fuel of `mod`, `div`, `gcd`, `log2` and the bitwise
                    // operations is the first argument (or the sum), so
                    // ordinary reduction takes that many iota steps.
                    let (a, b) = match op {
                        NatOp::Pow => (rnd(1000), rnd(60)),
                        NatOp::ShiftLeft | NatOp::ShiftRight => (rnd(3000), rnd(70)),
                        NatOp::Beq | NatOp::Ble => {
                            let a = rnd(2000);
                            (a, if rnd(2) == 0 { a } else { rnd(2000) })
                        }
                        NatOp::Div | NatOp::Mod | NatOp::Gcd => (rnd(3000), rnd(60)),
                        _ => (rnd(1500), rnd(1500)),
                    };
                    let args: Vec<Expr> = if op.arity() == 1 {
                        vec![lit(a)]
                    } else {
                        vec![lit(a), lit(b)]
                    };
                    let expect = op
                        .eval(&BigUint::from(a), &BigUint::from(b))
                        .unwrap()
                        .to_expr();
                    let semi = call(semi_name(op), &args);
                    assert_eq!(value(&mut tc, &semi), expect, "{op:?} {a} {b}");
                }
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn boundary_values() {
    let env = full_env();
    let mut tc = TypeChecker::new(&env, &[]);
    let v = |tc: &mut TypeChecker, f: &str, args: &[Expr]| value(tc, &call(n(f), args));
    assert_eq!(v(&mut tc, "Nat.div", &[lit(7), lit(0)]), lit(0));
    assert_eq!(v(&mut tc, "Nat.mod", &[lit(7), lit(0)]), lit(7));
    assert_eq!(v(&mut tc, "Nat.gcd", &[lit(0), lit(0)]), lit(0));
    assert_eq!(v(&mut tc, "Nat.log2", &[lit(0)]), lit(0));
    assert_eq!(v(&mut tc, "Nat.log2", &[lit(1)]), lit(0));
    let big = (BigUint::from(1u32) << 1000u32) + 5u32;
    let bl = Expr::nat_lit(big.clone());
    assert_eq!(v(&mut tc, "Nat.log2", std::slice::from_ref(&bl)), lit(1000));
    assert_eq!(
        v(&mut tc, "Nat.shiftRight", &[bl.clone(), lit(998)]),
        lit(4)
    );
    assert_eq!(
        v(
            &mut tc,
            "Nat.shiftRight",
            &[bl.clone(), Expr::nat_lit(BigUint::from(1u32) << 80u32)]
        ),
        lit(0)
    );
    assert_eq!(v(&mut tc, "Nat.mod", &[bl.clone(), lit(1 << 20)]), lit(5));
    assert_eq!(v(&mut tc, "Nat.land", &[bl.clone(), lit(7)]), lit(5));
    assert_eq!(
        v(&mut tc, "Nat.beq", &[bl.clone(), bl.clone()]),
        c("Bool.true")
    );
    assert_eq!(
        v(&mut tc, "Nat.ble", &[bl.clone(), lit(3)]),
        c("Bool.false")
    );
    // A huge shift is left to ordinary (lazy) reduction: not evaluated.
    assert_eq!(
        NatOp::ShiftLeft.eval(&BigUint::from(1u32), &(BigUint::from(1u32) << 40u32)),
        None
    );
    assert_eq!(
        NatOp::Pow.eval(&BigUint::from(2u32), &(BigUint::from(1u32) << 40u32)),
        None
    );
}

#[test]
fn bool_must_have_the_standard_shape() {
    // Constructors swapped: `Bool.rec`'s first minor would be the `true`
    // case, so the reference bodies would compute something else.
    let mut env = nat_env();
    env.add(bool_decl(["Bool.true", "Bool.false"])).unwrap();
    assert!(!env.extensions().bool);
    for op in NatOp::ALL {
        def(
            &mut env,
            &op.name().to_string(),
            op.ref_type(),
            op.ref_value(),
        );
        assert_eq!(
            env.extensions().nat_op(op),
            !op.needs_bool() && op.deps().iter().all(|d| !d.needs_bool()),
            "{op:?}"
        );
    }
    // Ordinary reduction of the (unaccelerated) body now computes something
    // else: `if` takes the wrong branch, so `7 % 3` reduces to 7, not 1.
    let mut tc = TypeChecker::new(&env, &[]);
    assert_eq!(
        value(&mut tc, &call(n("Nat.mod"), &[lit(7), lit(3)])),
        lit(7)
    );
}

#[test]
fn dependencies_must_be_accelerated_first() {
    let mut env = nat_bool_env();
    for op in [NatOp::Add, NatOp::Pred, NatOp::Sub, NatOp::Mul] {
        def(
            &mut env,
            &op.name().to_string(),
            op.ref_type(),
            op.ref_value(),
        );
    }
    // `Nat.ble` is not declared yet, so the reference body of `Nat.mod`
    // can't even be checked; under another `Nat.ble` it isn't accelerated.
    let bogus_ble = Expr::lam(
        n("a"),
        BinderInfo::Default,
        c("Nat"),
        Expr::lam(n("b"), BinderInfo::Default, c("Nat"), c("Bool.true")),
    );
    def(&mut env, "Nat.ble", NatOp::Ble.ref_type(), bogus_ble);
    assert!(!env.extensions().nat_op(NatOp::Ble));
    def(
        &mut env,
        "Nat.mod",
        NatOp::Mod.ref_type(),
        NatOp::Mod.ref_value(),
    );
    assert!(!env.extensions().nat_op(NatOp::Mod));
    // With the bogus `ble` (always true), the body subtracts n times: 0.
    let mut tc = TypeChecker::new(&env, &[]);
    assert_eq!(
        value(&mut tc, &call(n("Nat.mod"), &[lit(7), lit(3)])),
        lit(0)
    );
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
    let bogus = Expr::lam(
        n("a"),
        BinderInfo::Default,
        c("Nat"),
        Expr::lam(n("b"), BinderInfo::Default, c("Nat"), Expr::bvar(1)),
    );
    def(&mut env, "Nat.add", NatOp::Add.ref_type(), bogus);
    assert!(!env.extensions().nat_op(NatOp::Add));
    let e = call(n("Nat.add"), &[lit(2), lit(3)]);
    assert!(defeq(&env, &e, &lit(2)));
    assert!(!defeq(&env, &e, &lit(5)));
    // Nat.mul's reference body uses Nat.add, which isn't accelerated here, so mul isn't either.
    def(
        &mut env,
        "Nat.mul",
        NatOp::Mul.ref_type(),
        NatOp::Mul.ref_value(),
    );
    assert!(!env.extensions().nat_op(NatOp::Mul));
}

#[test]
fn literals_and_constructors() {
    let env = full_env();
    let three = Expr::app(
        c("Nat.succ"),
        Expr::app(c("Nat.succ"), Expr::app(c("Nat.succ"), c("Nat.zero"))),
    );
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
            Expr::lam(
                n("_"),
                BinderInfo::Default,
                c("Nat"),
                Expr::lam(
                    n("ih"),
                    BinderInfo::Default,
                    c("Nat"),
                    Expr::app(c("Nat.succ"), Expr::bvar(0)),
                ),
            ),
            lit(5),
        ],
    );
    assert!(defeq(&env, &rec, &lit(15)));
}


#[test]
fn op_table_is_consistent() {
    for (i, op) in NatOp::ALL.iter().enumerate() {
        assert_eq!(*op as usize, i);
        assert_eq!(NatOp::from_name(&op.name()), Some(*op));
        // Dependencies come first.
        assert!(op.deps().iter().all(|d| (*d as usize) < i), "{op:?}");
    }
}

/// `NatOp::result_bits` bounds the length of every result it lets through
/// (DESIGN.md §9a), and refuses the huge ones without computing them.
#[test]
fn result_bits_bounds_every_result() {
    use kernel::nat::{MAX_BITS, POW_LIMIT};
    let mut xs: Vec<BigUint> =
        [0u64, 1, 2, 3, 7, 64, 255, 256, 1 << 40, u64::MAX].iter().map(|x| BigUint::from(*x)).collect();
    xs.push(BigUint::from(3u32).pow(100));
    xs.push(BigUint::from(1u32) << 200u32);
    for op in NatOp::ALL {
        for a in &xs {
            for b in &xs {
                if let Some(kernel::nat::NatValue::Nat(v)) = op.eval(a, b) {
                    assert!(v.bits() <= op.result_bits(a, b), "{op:?} {a} {b}");
                }
            }
        }
    }
    let huge = BigUint::from(1u32) << (MAX_BITS - 1);
    let (zero, two, limit) = (BigUint::from(0u32), BigUint::from(2u32), BigUint::from(POW_LIMIT));
    assert!(NatOp::Mul.result_bits(&huge, &huge) > MAX_BITS);
    assert!(NatOp::Pow.result_bits(&huge, &two) > MAX_BITS);
    assert!(NatOp::Pow.result_bits(&BigUint::from(3u32), &limit) <= MAX_BITS);
    assert!(NatOp::ShiftLeft.result_bits(&huge, &limit) > MAX_BITS);
    assert_eq!(NatOp::Mul.result_bits(&zero, &huge), 0);
    // Beyond the exponent limit nothing is evaluated: ordinary reduction.
    assert_eq!(NatOp::Pow.result_bits(&huge, &(limit + 1u32)), 0);
}
