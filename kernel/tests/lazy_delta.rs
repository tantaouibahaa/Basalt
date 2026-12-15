//! The same-head shortcut of lazy delta reduction (DESIGN.md §8): with
//! equal heights and the same head constant, the arguments are compared
//! before unfolding. The shortcut can only conclude `true`; when the
//! argument comparison fails, *or runs out of depth*, both sides are
//! unfolded. These tests make the argument comparison deep (unary `Nat`
//! evaluation under an opaque constant, ~`N` levels) while the unfolded
//! comparison is shallow, and check that
//! - a true equation is accepted through the fallback (it used to be
//!   `DeepRecursion`);
//! - a false equation whose shortcut runs out of depth is still rejected,
//!   as a type mismatch when unfolding decides it quickly, and as
//!   `DeepRecursion` when unfolding is just as deep (never accepted).

use kernel::env::ReducibilityHint;
use kernel::{
    BinderInfo, Constructor, Declaration, Environment, Expr, InductiveDecl, InductiveType, Level, Name, TypeChecker,
};
use num_bigint::BigUint;

/// Deeper than the default budget (`DEFAULT_MAX_REC_DEPTH` = 4000), so
/// comparing `add x N` with `add y N` runs out of depth.
const N: u64 = 10_000;

fn on_big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new().stack_size(64 << 20).spawn(f).expect("spawn").join().expect("checker thread panicked")
}

fn n(s: &str) -> Name {
    Name::from(s)
}
fn c(s: &str) -> Expr {
    Expr::cnst(n(s), Vec::<Level>::new())
}
fn nat() -> Expr {
    c("Nat")
}
fn lit(k: u64) -> Expr {
    Expr::nat_lit(BigUint::from(k))
}
fn app(f: Expr, args: &[Expr]) -> Expr {
    Expr::apps(f, args.iter().cloned())
}
fn lam(x: &str, t: Expr, body: Expr) -> Expr {
    Expr::lam(n(x), BinderInfo::Default, t, body)
}
fn ax(env: &mut Environment, name: &str, ty: Expr) {
    env.add(Declaration::Axiom { name: n(name), lparams: vec![], ty }).unwrap();
}
fn def(
    env: &mut Environment,
    name: &str,
    ty: Expr,
    value: Expr,
    hint: Option<ReducibilityHint>,
) -> Option<&'static str> {
    env.add(Declaration::Definition { name: n(name), lparams: vec![], ty, value, hint }).err().map(|e| e.code())
}

/// `Nat` (standard shape, so literals are available), axioms
/// `x y z w : Nat` and `P : Nat → Prop`, unary `add` (not accelerated: it
/// is not `Nat.add`), the regular `K a b := b`, the abbreviation
/// `Kabbrev a b := b`, and a structure `Pair := (fst snd : Nat)` with the
/// abbreviation `Pair.snd' p := p.2`.
fn env() -> Environment {
    let mut env = Environment::new();
    env.add(Declaration::Inductive(InductiveDecl {
        lparams: vec![],
        nparams: 0,
        types: vec![InductiveType {
            name: n("Nat"),
            ty: Expr::sort(Level::one()),
            ctors: vec![
                Constructor { name: n("Nat.zero"), ty: nat() },
                Constructor { name: n("Nat.succ"), ty: Expr::arrow(nat(), nat()) },
            ],
        }],
    }))
    .unwrap();
    for v in ["x", "y", "z", "w"] {
        ax(&mut env, v, nat());
    }
    ax(&mut env, "P", Expr::arrow(nat(), Expr::prop()));
    let nn = Expr::arrow(nat(), Expr::arrow(nat(), nat()));
    // add n m := Nat.rec (fun _ => Nat) n (fun _ ih => Nat.succ ih) m
    let add = lam(
        "n",
        nat(),
        lam(
            "m",
            nat(),
            app(
                Expr::cnst(n("Nat.rec"), vec![Level::one()]),
                &[
                    lam("_", nat(), nat()),
                    Expr::bvar(1),
                    lam("_", nat(), lam("ih", nat(), Expr::app(c("Nat.succ"), Expr::bvar(0)))),
                    Expr::bvar(0),
                ],
            ),
        ),
    );
    assert_eq!(def(&mut env, "add", nn.clone(), add, None), None);
    let k = lam("a", nat(), lam("b", nat(), Expr::bvar(0)));
    assert_eq!(def(&mut env, "K", nn.clone(), k.clone(), None), None);
    assert_eq!(def(&mut env, "Kabbrev", nn, k, Some(ReducibilityHint::Abbrev)), None);
    env.add(Declaration::Inductive(InductiveDecl {
        lparams: vec![],
        nparams: 0,
        types: vec![InductiveType {
            name: n("Pair"),
            ty: Expr::sort(Level::one()),
            ctors: vec![Constructor { name: n("Pair.mk"), ty: Expr::arrow(nat(), Expr::arrow(nat(), c("Pair"))) }],
        }],
    }))
    .unwrap();
    let snd = lam("p", c("Pair"), Expr::proj(n("Pair"), 1, Expr::bvar(0)));
    assert_eq!(def(&mut env, "Pair.snd'", Expr::arrow(c("Pair"), nat()), snd, Some(ReducibilityHint::Abbrev)), None);
    env
}

/// `add v N`: comparing two of these with different `v` takes ~`N` levels.
fn deep(v: &str) -> Expr {
    app(c("add"), &[c(v), lit(N)])
}

/// Check `theorem t : P rhs := h` with `h : P lhs`; the error code if
/// rejected.
fn convert(env: &Environment, name: &str, lhs: Expr, rhs: Expr) -> Option<&'static str> {
    let mut env = Environment::extend(std::sync::Arc::new(env.clone()));
    let h = format!("{name}.h");
    ax(&mut env, &h, Expr::app(c("P"), lhs));
    env.add(Declaration::Theorem { name: n(name), lparams: vec![], ty: Expr::app(c("P"), rhs), value: c(&h) })
        .err()
        .map(|e| e.code())
}

#[test]
fn deep_arguments_alone_run_out_of_depth() {
    on_big_stack(|| {
        // The control: the arguments themselves are too deep to compare.
        let env = env();
        let mut tc = TypeChecker::new(&env, &[]);
        let err = tc.is_def_eq(&deep("x"), &deep("y")).expect_err("deeper than the budget");
        assert_eq!(err.code(), "DeepRecursion");
        assert_eq!(convert(&env, "t", deep("x"), deep("y")), Some("DeepRecursion"));
    });
}

#[test]
fn shortcut_out_of_depth_falls_back_to_unfolding() {
    on_big_stack(|| {
        let env = env();
        for k in ["K", "Kabbrev"] {
            // K (add x N) z ≡ K (add y N) z: the arguments run out of depth,
            // unfolding gives z ≡ z.
            let l = app(c(k), &[deep("x"), c("z")]);
            let r = app(c(k), &[deep("y"), c("z")]);
            let mut tc = TypeChecker::new(&env, &[]);
            assert!(tc.is_def_eq(&l, &r).unwrap(), "{k}");
            assert_eq!(convert(&env, "t", l, r), None, "{k}");
        }
        // The shape of `({ p with a := … }).b = p.b`: a projection function
        // (an abbreviation) of two constructor applications.
        let pair = |v: &str| app(c("Pair.mk"), &[deep(v), c("z")]);
        let l = Expr::app(c("Pair.snd'"), pair("x"));
        let r = Expr::app(c("Pair.snd'"), pair("y"));
        let mut tc = TypeChecker::new(&env, &[]);
        assert!(tc.is_def_eq(&l, &r).unwrap());
        assert_eq!(convert(&env, "t", l, r), None);
    });
}

#[test]
fn shortcut_out_of_depth_never_accepts_a_false_equation() {
    on_big_stack(|| {
        let env = env();
        for k in ["K", "Kabbrev"] {
            // Unfolding decides quickly: z ≢ w.
            let l = app(c(k), &[deep("x"), c("z")]);
            let r = app(c(k), &[deep("y"), c("w")]);
            let mut tc = TypeChecker::new(&env, &[]);
            assert!(!tc.is_def_eq(&l, &r).unwrap(), "{k}");
            assert_eq!(convert(&env, "t", l, r), Some("DeclTypeMismatch"), "{k}");
            // Unfolding is as deep as the shortcut: still a resource error.
            let l = app(c(k), &[c("z"), deep("x")]);
            let r = app(c(k), &[c("z"), deep("y")]);
            let mut tc = TypeChecker::new(&env, &[]);
            assert_eq!(tc.is_def_eq(&l, &r).expect_err("deep").code(), "DeepRecursion", "{k}");
            assert_eq!(convert(&env, "t", l, r), Some("DeepRecursion"), "{k}");
            // Both: the shortcut runs out of depth, unfolding decides z ≢ w
            // after it.
            let l = app(c(k), &[deep("x"), c("z")]);
            let r = app(c(k), &[deep("x"), c("w")]);
            assert_eq!(convert(&env, "t", l, r), Some("DeclTypeMismatch"), "{k}");
        }
        // The projection shape with different fields: not equal.
        let l = Expr::app(c("Pair.snd'"), app(c("Pair.mk"), &[deep("x"), c("z")]));
        let r = Expr::app(c("Pair.snd'"), app(c("Pair.mk"), &[deep("y"), c("w")]));
        assert_eq!(convert(&env, "t", l, r), Some("DeclTypeMismatch"));
        // ... and the field that is compared is the deep one.
        let l = Expr::app(c("Pair.snd'"), app(c("Pair.mk"), &[c("z"), deep("x")]));
        let r = Expr::app(c("Pair.snd'"), app(c("Pair.mk"), &[c("z"), deep("y")]));
        assert_eq!(convert(&env, "t", l, r), Some("DeepRecursion"));
    });
}

#[test]
fn the_checker_is_reusable_after_a_fallback() {
    on_big_stack(|| {
        // A fallback leaves the checker consistent: the depth is back to
        // zero (a deep check still has its full budget), and the failure
        // cache entry it records only skips the shortcut.
        let env = env();
        let mut tc = TypeChecker::new(&env, &[]);
        let l = app(c("K"), &[deep("x"), c("z")]);
        let r = app(c("K"), &[deep("y"), c("z")]);
        for _ in 0..3 {
            assert!(tc.is_def_eq(&l, &r).unwrap());
            assert!(!tc.is_def_eq(&l, &app(c("K"), &[deep("y"), c("w")])).unwrap());
        }
        // Something that needs most of the budget still succeeds.
        let near = app(c("add"), &[c("x"), lit(1_000)]);
        assert!(tc.is_def_eq(&near, &near.clone()).unwrap());
        let succs = (0..1_000).fold(c("x"), |e, _| Expr::app(c("Nat.succ"), e));
        assert!(tc.is_def_eq(&near, &succs).unwrap());
    });
}
