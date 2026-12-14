//! Property-based tests for the type checker.
//!
//! A type-directed generator produces random well-typed terms of a simply
//! typed fragment (over axiomatized base types, with polymorphic `id`,
//! beta-redexes, lets and eta-expansions). Properties:
//! 1. generated terms are accepted at their generated type;
//! 2. the inferred type is itself well-typed (its type is a sort);
//! 3. whnf preserves the type;
//! 4. random mutations never panic the kernel, are deterministic, and when
//!    accepted, the result is genuinely well-typed at the declared type.

use kernel::{BinderInfo, Declaration, Environment, Expr, Level, Name, TypeChecker};
use proptest::prelude::*;
use std::sync::Arc;

#[derive(Clone, Debug, PartialEq)]
enum Ty {
    A,
    B,
    Arr(Box<Ty>, Box<Ty>),
}

fn ty_expr(t: &Ty) -> Expr {
    match t {
        Ty::A => c("A"),
        Ty::B => c("B"),
        Ty::Arr(x, y) => Expr::arrow(ty_expr(x), ty_expr(y)),
    }
}

fn c(s: &str) -> Expr {
    Expr::cnst(Name::from(s), Vec::<Level>::new())
}

/// splitmix64
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn chance(&mut self, pct: u64) -> bool {
        self.next() % 100 < pct
    }
}

fn base_env() -> Arc<Environment> {
    let mut env = Environment::new();
    let ty = Expr::sort(Level::one());
    let ax = |n: &str, t: Expr| Declaration::Axiom { name: Name::from(n), lparams: vec![], ty: t };
    env.add(ax("A", ty.clone())).unwrap();
    env.add(ax("B", ty)).unwrap();
    env.add(ax("a", c("A"))).unwrap();
    env.add(ax("b", c("B"))).unwrap();
    env.add(ax("f", Expr::arrow(c("A"), c("B")))).unwrap();
    env.add(ax("g", Expr::arrow(c("B"), c("A")))).unwrap();
    env.add(ax("h", Expr::arrow(c("A"), Expr::arrow(c("B"), c("A"))))).unwrap();
    // id.{u} : (α : Sort u) → α → α
    let u = Level::param(Name::from("u"));
    let id_ty = Expr::pi("α".into(), BinderInfo::Default, Expr::sort(u.clone()), Expr::pi("x".into(), BinderInfo::Default, Expr::bvar(0), Expr::bvar(1)));
    let id_val = Expr::lam("α".into(), BinderInfo::Default, Expr::sort(u), Expr::lam("x".into(), BinderInfo::Default, Expr::bvar(0), Expr::bvar(0)));
    env.add(Declaration::Definition { name: "id".into(), lparams: vec!["u".into()], ty: id_ty, value: id_val, hint: None }).unwrap();
    env.freeze()
}

fn consts() -> Vec<(&'static str, Ty)> {
    use Ty::*;
    vec![
        ("a", A),
        ("b", B),
        ("f", Ty::Arr(Box::new(A), Box::new(B))),
        ("g", Ty::Arr(Box::new(B), Box::new(A))),
        ("h", Ty::Arr(Box::new(A), Box::new(Ty::Arr(Box::new(B), Box::new(A))))),
    ]
}

fn rand_ty(r: &mut Rng, depth: u32) -> Ty {
    if depth == 0 || r.chance(60) {
        if r.chance(50) { Ty::A } else { Ty::B }
    } else {
        Ty::Arr(Box::new(rand_ty(r, depth - 1)), Box::new(rand_ty(r, depth - 1)))
    }
}

/// Peel arrows: `X₁ → … → Xₙ → R`.
fn spine(t: &Ty) -> (Vec<Ty>, Ty) {
    let mut args = vec![];
    let mut t = t.clone();
    while let Ty::Arr(x, y) = t {
        args.push(*x);
        t = *y;
    }
    (args, t)
}

/// Generate a closed-under-`ctx` term of type `t`. `ctx[i]` is the type of
/// `BVar(ctx.len() - 1 - i)`.
fn gen_term(r: &mut Rng, ctx: &mut Vec<Ty>, t: &Ty, fuel: u32) -> Expr {
    // Heads whose result type, after some args, is `t`.
    let mut heads: Vec<(Expr, Vec<Ty>)> = vec![];
    let n = ctx.len();
    for (i, vt) in ctx.iter().enumerate() {
        let (args, res) = spine(vt);
        for k in 0..=args.len() {
            let rest = args[k..].iter().rev().fold(res.clone(), |acc, a| Ty::Arr(Box::new(a.clone()), Box::new(acc)));
            if &rest == t {
                heads.push((Expr::bvar((n - 1 - i) as u32), args[..k].to_vec()));
            }
        }
    }
    for (name, ct) in consts() {
        let (args, res) = spine(&ct);
        for k in 0..=args.len() {
            let rest = args[k..].iter().rev().fold(res.clone(), |acc, a| Ty::Arr(Box::new(a.clone()), Box::new(acc)));
            if &rest == t {
                heads.push((c(name), args[..k].to_vec()));
            }
        }
    }
    let choice = r.below(10);
    if fuel > 0 && choice == 0 {
        // beta-redex: (fun x : X => body) arg
        let x = rand_ty(r, 1);
        ctx.push(x.clone());
        let body = gen_term(r, ctx, t, fuel - 1);
        ctx.pop();
        let arg = gen_term(r, ctx, &x, fuel - 1);
        return Expr::app(Expr::lam("x".into(), BinderInfo::Default, ty_expr(&x), body), arg);
    }
    if fuel > 0 && choice == 1 {
        // let x : X := v; body
        let x = rand_ty(r, 1);
        let v = gen_term(r, ctx, &x, fuel - 1);
        ctx.push(x.clone());
        let body = gen_term(r, ctx, t, fuel - 1);
        ctx.pop();
        return Expr::let_("x".into(), ty_expr(&x), v, body);
    }
    if fuel > 0 && choice == 2 {
        // id.{1} T e
        let e = gen_term(r, ctx, t, fuel - 1);
        return Expr::apps(Expr::cnst("id".into(), vec![Level::one()]), [ty_expr(t), e]);
    }
    if let Ty::Arr(x, y) = t
        && (heads.is_empty() || fuel > 0 && r.chance(50))
    {
        ctx.push((**x).clone());
        let body = gen_term(r, ctx, y, fuel.saturating_sub(1));
        ctx.pop();
        return Expr::lam("y".into(), BinderInfo::Default, ty_expr(x), body);
    }
    if heads.is_empty() {
        // Only possible for base types with nothing in scope; constants
        // `a`/`b` always exist, so this is unreachable for A and B.
        unreachable!("no head for {t:?}");
    }
    let (h, args) = heads[r.below(heads.len())].clone();
    let args: Vec<Expr> = args.iter().map(|a| gen_term(r, ctx, a, fuel.saturating_sub(1))).collect();
    Expr::apps(h, args)
}

fn subterm_count(e: &Expr) -> usize {
    use kernel::ExprKind::*;
    1 + match e.kind() {
        App(f, a) => subterm_count(f) + subterm_count(a),
        Lam(_, _, t, b) | Pi(_, _, t, b) => subterm_count(t) + subterm_count(b),
        Let(_, t, v, b) => subterm_count(t) + subterm_count(v) + subterm_count(b),
        Proj(_, _, x) => subterm_count(x),
        _ => 0,
    }
}

/// Replace the `k`-th subterm (preorder) with `rep`.
fn replace_nth(e: &Expr, k: &mut usize, rep: &Expr) -> Expr {
    use kernel::ExprKind::*;
    if *k == 0 {
        *k = usize::MAX;
        return rep.clone();
    }
    if *k == usize::MAX {
        return e.clone();
    }
    *k -= 1;
    match e.kind() {
        App(f, a) => {
            let f2 = replace_nth(f, k, rep);
            let a2 = replace_nth(a, k, rep);
            Expr::app(f2, a2)
        }
        Lam(n, bi, t, b) => {
            let t2 = replace_nth(t, k, rep);
            let b2 = replace_nth(b, k, rep);
            Expr::lam(n.clone(), *bi, t2, b2)
        }
        Pi(n, bi, t, b) => {
            let t2 = replace_nth(t, k, rep);
            let b2 = replace_nth(b, k, rep);
            Expr::pi(n.clone(), *bi, t2, b2)
        }
        Let(n, t, v, b) => {
            let t2 = replace_nth(t, k, rep);
            let v2 = replace_nth(v, k, rep);
            let b2 = replace_nth(b, k, rep);
            Expr::let_(n.clone(), t2, v2, b2)
        }
        _ => e.clone(),
    }
}

fn random_junk(r: &mut Rng) -> Expr {
    let pool = [
        c("a"),
        c("b"),
        c("f"),
        c("g"),
        c("A"),
        c("B"),
        Expr::prop(),
        Expr::sort(Level::one()),
        Expr::bvar(r.below(4) as u32),
        Expr::app(c("f"), c("b")),
        Expr::app(c("g"), c("a")),
        Expr::cnst("id".into(), vec![Level::zero()]),
        Expr::cnst("id".into(), vec![]),
        Expr::lam("z".into(), BinderInfo::Default, c("B"), Expr::bvar(0)),
    ];
    pool[r.below(pool.len())].clone()
}

fn add_def(base: &Arc<Environment>, ty: &Expr, val: &Expr) -> Result<(), String> {
    let mut env = Environment::extend(base.clone());
    env.add(Declaration::Definition { name: "t".into(), lparams: vec![], ty: ty.clone(), value: val.clone(), hint: None })
        .map_err(|e| e.code().to_string())
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 2000, ..ProptestConfig::default() })]

    #[test]
    fn generated_terms_check(seed in any::<u64>()) {
        let base = base_env();
        let mut r = Rng(seed);
        let t = rand_ty(&mut r, 2);
        let e = gen_term(&mut r, &mut vec![], &t, 4);
        let te = ty_expr(&t);
        prop_assert!(add_def(&base, &te, &e).is_ok(), "rejected well-typed term {} : {}", e, te);

        let mut tc = TypeChecker::new(&base, &[]);
        let inferred = tc.infer(&e).unwrap();
        prop_assert!(tc.is_def_eq(&inferred, &te).unwrap());
        // the inferred type is a type
        prop_assert!(tc.ensure_type(&inferred).is_ok());
        // whnf preserves the type
        let w = tc.whnf(&e).unwrap();
        let wt = tc.infer(&w).unwrap();
        prop_assert!(tc.is_def_eq(&wt, &te).unwrap(), "whnf changed type: {} ~> {}", e, w);
    }

    #[test]
    fn mutations_are_consistent(seed in any::<u64>()) {
        let base = base_env();
        let mut r = Rng(seed);
        let t = rand_ty(&mut r, 2);
        let e = gen_term(&mut r, &mut vec![], &t, 4);
        let mut k = r.below(subterm_count(&e));
        let junk = random_junk(&mut r);
        let m = replace_nth(&e, &mut k, &junk);
        // Also sometimes mutate the declared type instead.
        let (mty, mval) = if r.chance(20) { (rand_ty(&mut r, 2), m.clone()) } else { (t.clone(), m.clone()) };
        let mte = ty_expr(&mty);
        let r1 = add_def(&base, &mte, &mval);
        let r2 = add_def(&base, &mte, &mval);
        prop_assert_eq!(&r1, &r2, "nondeterministic verdict");
        if r1.is_ok() {
            // Accepted: re-verify independently via a fresh checker.
            let mut tc = TypeChecker::new(&base, &[]);
            let it = tc.infer(&mval).unwrap();
            prop_assert!(tc.is_def_eq(&it, &mte).unwrap());
        }
    }
}

/// Guard against a vacuous generator: mutations must produce a healthy mix
/// of accepted and rejected terms, and generated terms must be non-trivial.
#[test]
fn generator_is_not_vacuous() {
    let base = base_env();
    let (mut acc, mut rej, mut big) = (0, 0, 0);
    for seed in 0..1000u64 {
        let mut r = Rng(seed);
        let t = rand_ty(&mut r, 2);
        let e = gen_term(&mut r, &mut vec![], &t, 4);
        if subterm_count(&e) > 10 {
            big += 1;
        }
        let mut k = r.below(subterm_count(&e));
        let junk = random_junk(&mut r);
        let m = replace_nth(&e, &mut k, &junk);
        match add_def(&base, &ty_expr(&t), &m) {
            Ok(()) => acc += 1,
            Err(_) => rej += 1,
        }
    }
    eprintln!("accepted {acc}, rejected {rej}, big {big}");
    assert!(acc > 30 && rej > 300 && big > 300);
}
