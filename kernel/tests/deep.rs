//! Resource limits: pathological, deeply nested inputs must produce a
//! verdict or `DeepRecursion`, never a stack overflow. Every test runs on an
//! explicitly sized 8 MiB thread (the main thread's usual size), in both
//! the test and the release profile.

use kernel::{BinderInfo, Constructor, Declaration, Environment, Expr, InductiveDecl, InductiveType, KResult, Level, Name, TypeChecker};
use num_bigint::BigUint;

const STACK: usize = 8 << 20;

fn on_8mib<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new().stack_size(STACK).spawn(f).expect("spawn").join().expect("checker thread panicked")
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

fn nat_env() -> Environment {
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
    env.add(Declaration::Axiom { name: n("f"), lparams: vec![], ty: Expr::arrow(nat(), nat()) }).unwrap();
    env
}

/// A verdict (any) or `DeepRecursion`; returns the error code if rejected.
fn verdict(r: KResult<()>) -> Option<&'static str> {
    r.err().map(|e| e.code())
}

fn def(env: &mut Environment, name: &str, ty: Expr, value: Expr) -> Option<&'static str> {
    verdict(env.add(Declaration::Definition { name: n(name), lparams: vec![], ty, value, hint: None }))
}

fn accepted_or_deep(code: Option<&'static str>) {
    assert!(matches!(code, None | Some("DeepRecursion")), "unexpected verdict {code:?}");
}

/// `f (f (… (f x)))`, `k` times, built bottom-up.
fn tower(head: &Expr, base: Expr, k: usize) -> Expr {
    (0..k).fold(base, |e, _| Expr::app(head.clone(), e))
}

#[test]
fn nested_applications() {
    on_8mib(|| {
        for k in [1_000usize, 100_000, 1_000_000] {
            let mut env = nat_env();
            let e = tower(&c("f"), lit(0), k);
            let r = def(&mut env, "t", nat(), e);
            if k <= 1_000 {
                assert_eq!(r, None);
            } else {
                assert_eq!(r, Some("DeepRecursion"), "k = {k}");
            }
        }
    });
}

#[test]
fn succ_towers() {
    on_8mib(|| {
        for k in [500usize, 100_000, 1_000_000] {
            let mut env = nat_env();
            let e = tower(&c("Nat.succ"), c("Nat.zero"), k);
            accepted_or_deep(def(&mut env, "t", nat(), e.clone()));
            // conversion against the literal, directly through the checker
            let mut tc = TypeChecker::new(&env, &[]);
            match tc.is_def_eq(&e, &lit(k as u64)) {
                Ok(b) => assert!(b, "k = {k}"),
                Err(err) => assert_eq!(err.code(), "DeepRecursion"),
            }
            match tc.is_def_eq(&e, &lit(k as u64 + 1)) {
                Ok(b) => assert!(!b, "k = {k}"),
                Err(err) => assert_eq!(err.code(), "DeepRecursion"),
            }
            match tc.whnf(&e) {
                Ok(w) => assert_eq!(w, lit(k as u64)),
                Err(err) => assert_eq!(err.code(), "DeepRecursion"),
            }
        }
    });
}

#[test]
fn long_spines_are_not_deep() {
    on_8mib(|| {
        // g : Nat → Nat → … → Nat (100k arguments), applied to 100k literals.
        let k = 100_000usize;
        let mut env = nat_env();
        let gty = (0..k).fold(nat(), |t, _| Expr::arrow(nat(), t));
        env.add(Declaration::Axiom { name: n("g"), lparams: vec![], ty: gty }).unwrap();
        let e = Expr::apps(c("g"), (0..k).map(|i| lit(i as u64)));
        assert_eq!(def(&mut env, "t", nat(), e), None);
    });
}

#[test]
fn deep_lambdas_and_pis() {
    on_8mib(|| {
        let k = 100_000usize;
        let mut env = nat_env();
        // fun (x₁ … xₖ : Nat) => x₁  :  Nat → … → Nat
        let body = Expr::bvar(k as u32 - 1);
        let lam = (0..k).fold(body, |b, _| Expr::lam(n("x"), BinderInfo::Default, nat(), b));
        let ty = (0..k).fold(nat(), |t, _| Expr::arrow(nat(), t));
        assert_eq!(def(&mut env, "proj1", ty.clone(), lam), None);
        // A wrong type is still rejected.
        let bad = (0..k).fold(Expr::bvar(k as u32 - 1), |b, _| Expr::lam(n("x"), BinderInfo::Default, nat(), b));
        let bad_ty = (0..k).fold(Expr::sort(Level::zero()), |t, _| Expr::arrow(nat(), t));
        assert_eq!(def(&mut env, "bad", bad_ty, bad), Some("DeclTypeMismatch"));
    });
}

#[test]
fn deep_lets() {
    on_8mib(|| {
        for k in [1_000usize, 100_000] {
            let mut env = nat_env();
            // let x₁ := 0; let x₂ := f x₁; …; xₖ
            let mut e = Expr::bvar(0);
            for i in (0..k).rev() {
                let v = if i == 0 { lit(0) } else { Expr::app(c("f"), Expr::bvar(0)) };
                e = Expr::let_(n("x"), nat(), v, e);
            }
            assert_eq!(def(&mut env, "t", nat(), e), None, "k = {k}");
        }
    });
}

#[test]
fn deep_universe_levels() {
    on_8mib(|| {
        let mut env = nat_env();
        let deep = (0..1_000_000).fold(Level::zero(), |l, _| l.succ());
        let r = verdict(env.add(Declaration::Axiom { name: n("A"), lparams: vec![], ty: Expr::sort(deep) }));
        assert_eq!(r, Some("DeepRecursion"));
        // max-nesting of a parameter
        let u = Level::param(n("u"));
        let deep = (0..100_000).fold(u.clone(), |l, _| Level::max(&l, &Level::param(n("v")).succ()).succ());
        let r = verdict(env.add(Declaration::Axiom { name: n("B"), lparams: vec![n("u"), n("v")], ty: Expr::sort(deep) }));
        assert_eq!(r, Some("DeepRecursion"));
        // A Pi over 100k universe-polymorphic binders: its sort is a deep
        // `imax` chain, which is fine as long as nobody compares it.
        let k = 100_000usize;
        // (α : Sort u) (β : Sort v) → α → β → α → … → α
        let mut t = Expr::bvar(k as u32 + 1);
        for j in (0..k).rev() {
            let dom = if j % 2 == 0 { Expr::bvar(j as u32 + 1) } else { Expr::bvar(j as u32) };
            t = Expr::pi(n("a"), BinderInfo::Default, dom, t);
        }
        let ty = Expr::pi(n("β"), BinderInfo::Implicit, Expr::sort(Level::param(n("v"))), t);
        let ty = Expr::pi(n("α"), BinderInfo::Implicit, Expr::sort(u.clone()), ty);
        accepted_or_deep(verdict(env.add(Declaration::Axiom { name: n("C"), lparams: vec![n("u"), n("v")], ty })));
    });
}

#[test]
fn deep_names() {
    on_8mib(|| {
        let mut env = nat_env();
        let mut nm = Name::anon();
        for i in 0..200_000u64 {
            nm = nm.num(i);
        }
        let nm2 = (0..200_000u64).fold(Name::anon(), |m, i| m.num(i));
        assert_eq!(nm, nm2);
        env.add(Declaration::Axiom { name: nm.clone(), lparams: vec![], ty: nat() }).unwrap();
        assert!(env.contains(&nm2));
        let e = Expr::cnst(nm2, Vec::<Level>::new());
        assert_eq!(def(&mut env, "t", nat(), e), None);
    });
}

#[test]
fn deep_terms_structural_operations() {
    on_8mib(|| {
        let k = 1_000_000usize;
        let x = Expr::bvar(0);
        let a = tower(&c("f"), x.clone(), k);
        let b = tower(&c("f"), x, k);
        assert!(a == b && !a.ptr_eq(&b));
        let other = tower(&c("f"), Expr::bvar(1), k);
        assert!(a != other);
        // instantiate / abstract / lift through 10⁶ levels
        let inst = a.instantiate1(&lit(7));
        assert_eq!(inst, tower(&c("f"), lit(7), k));
        assert!(a.has_loose_bvar(0) && !a.has_loose_bvar(1));
        let fv = kernel::FVarId::fresh();
        let opened = a.instantiate1(&Expr::fvar(fv));
        assert_eq!(opened.abstract_fvars(&[fv]), a);
        assert_eq!(a.lift_loose_bvars(0, 1), other);
        let mut count = 0usize;
        a.for_each(&mut |_, _| {
            count += 1;
            true
        });
        assert_eq!(count, k + 2);
        // deep lambdas, lets and projections drop and print fine
        let lams = (0..k).fold(Expr::bvar(0), |b, _| Expr::lam(n("x"), BinderInfo::Default, nat(), b));
        let lets = (0..k).fold(lit(0), |b, _| Expr::let_(n("x"), nat(), lit(1), b));
        let projs = (0..k).fold(lit(0), |b, _| Expr::proj(n("S"), 0, b));
        for e in [&a, &lams, &lets, &projs] {
            let s = e.to_string();
            assert!(s.len() < 10_000, "printing is depth-limited");
        }
        drop((a, b, other, inst, opened, lams, lets, projs));
    });
}

#[test]
fn deep_defeq_problems() {
    on_8mib(|| {
        let env = nat_env();
        let k = 100_000usize;
        let a = tower(&c("f"), lit(0), k);
        let b = tower(&c("f"), lit(1), k);
        let mut tc = TypeChecker::new(&env, &[]);
        match tc.is_def_eq(&a, &b) {
            Ok(r) => assert!(!r),
            Err(e) => assert_eq!(e.code(), "DeepRecursion"),
        }
        // the checker is still usable after hitting the limit
        assert!(tc.is_def_eq(&lit(3), &lit(3)).unwrap());
        let a2 = tower(&c("f"), lit(0), k);
        assert!(tc.is_def_eq(&a, &a2).unwrap());
    });
}

#[test]
fn raising_the_budget_on_a_big_stack() {
    // A front end with a big stack may raise the budget.
    let r = std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(|| {
            let mut env = nat_env();
            env.set_max_rec_depth(20_000);
            def(&mut env, "t", nat(), tower(&c("f"), lit(0), 10_000))
        })
        .unwrap()
        .join()
        .unwrap();
    assert_eq!(r, None);
}
