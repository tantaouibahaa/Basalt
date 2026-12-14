//! Declaration builders and exact (binder-name-aware) comparison for tests.
#![allow(dead_code)]

use kernel::env::ReducibilityHint;
use kernel::expr::{BinderInfo, ExprKind};
use kernel::level::LevelKind;
use kernel::nat::NatOp;
use kernel::{Constructor, Declaration, Expr, InductiveDecl, InductiveType, Level, Name};
use num_bigint::BigUint;

pub const D: BinderInfo = BinderInfo::Default;
pub const I: BinderInfo = BinderInfo::Implicit;

pub fn n(s: &str) -> Name {
    Name::from(s)
}
pub fn b(i: u32) -> Expr {
    Expr::bvar(i)
}
pub fn c(s: &str) -> Expr {
    Expr::cnst(n(s), Vec::<Level>::new())
}
pub fn cl(s: &str, ls: &[Level]) -> Expr {
    Expr::cnst(n(s), ls.to_vec())
}
pub fn lp(s: &str) -> Level {
    Level::param(n(s))
}
pub fn app(f: Expr, args: &[Expr]) -> Expr {
    Expr::apps(f, args.iter().cloned())
}
pub fn pi(x: &str, bi: BinderInfo, t: Expr, body: Expr) -> Expr {
    Expr::pi(if x.is_empty() { Name::anon() } else { n(x) }, bi, t, body)
}
pub fn lam(x: &str, bi: BinderInfo, t: Expr, body: Expr) -> Expr {
    Expr::lam(if x.is_empty() { Name::anon() } else { n(x) }, bi, t, body)
}
pub fn lit(k: u64) -> Expr {
    Expr::nat_lit(BigUint::from(k))
}
pub fn nat() -> Expr {
    c("Nat")
}
/// `(type name, type, [(constructor name, constructor type)])`.
pub type IndSpec<'a> = (&'a str, Expr, Vec<(&'a str, Expr)>);

pub fn ind(lps: &[&str], nparams: u32, types: Vec<IndSpec>) -> Declaration {
    Declaration::Inductive(InductiveDecl {
        lparams: lps.iter().map(|s| n(s)).collect(),
        nparams,
        types: types
            .into_iter()
            .map(|(name, ty, ctors)| InductiveType {
                name: n(name),
                ty,
                ctors: ctors.into_iter().map(|(cn, ct)| Constructor { name: n(cn), ty: ct }).collect(),
            })
            .collect(),
    })
}
pub fn axiom(name: &str, lps: &[&str], ty: Expr) -> Declaration {
    Declaration::Axiom { name: n(name), lparams: lps.iter().map(|s| n(s)).collect(), ty }
}
pub fn def(name: &str, lps: &[&str], ty: Expr, value: Expr) -> Declaration {
    Declaration::Definition { name: n(name), lparams: lps.iter().map(|s| n(s)).collect(), ty, value, hint: None }
}
pub fn thm(name: &str, lps: &[&str], ty: Expr, value: Expr) -> Declaration {
    Declaration::Theorem { name: n(name), lparams: lps.iter().map(|s| n(s)).collect(), ty, value }
}

pub fn nat_decl() -> Declaration {
    ind(&[], 0, vec![("Nat", Expr::sort(Level::one()), vec![("Nat.zero", nat()), ("Nat.succ", pi("n", D, nat(), nat()))])])
}

/// `Eq.{u} : {α : Sort u} → (a : α) → (b : α) → Prop`, as in §11.
pub fn eq_decl() -> Declaration {
    let u = lp("u");
    let ty = pi("α", I, Expr::sort(u.clone()), pi("a", D, b(0), pi("b", D, b(1), Expr::prop())));
    let refl = pi("α", I, Expr::sort(u.clone()), pi("a", D, b(0), app(cl("Eq", &[u]), &[b(1), b(0), b(0)])));
    ind(&["u"], 2, vec![("Eq", ty, vec![("Eq.refl", refl)])])
}

/// `theorem two_add_two : @Eq.{1} Nat (Nat.add 2 2) 4 := @Eq.refl.{1} Nat proof`
pub fn two_add_two(proof: u64) -> Declaration {
    let one = Level::one();
    let ty = app(cl("Eq", std::slice::from_ref(&one)), &[nat(), app(c("Nat.add"), &[lit(2), lit(2)]), lit(4)]);
    thm("two_add_two", &[], ty, app(cl("Eq.refl", &[one]), &[nat(), lit(proof)]))
}

/// The declarations of the worked example (§11), with its binder names.
pub fn worked_example() -> Vec<Declaration> {
    let add_ty = pi("n", D, nat(), pi("m", D, nat(), nat()));
    let motive = lam("t", D, nat(), nat());
    let step = lam("k", D, nat(), lam("ih", D, nat(), app(c("Nat.succ"), &[b(0)])));
    let body = app(cl("Nat.rec", &[Level::one()]), &[motive, b(1), step, b(0)]);
    let add = def("Nat.add", &[], add_ty, lam("n", D, nat(), lam("m", D, nat(), body)));
    vec![nat_decl(), add, eq_decl(), two_add_two(4)]
}

/// Mutual `Even`/`Odd : Nat → Prop`.
pub fn even_odd() -> Declaration {
    let succ = |e: Expr| app(c("Nat.succ"), &[e]);
    ind(
        &[],
        0,
        vec![
            (
                "Even",
                pi("n", D, nat(), Expr::prop()),
                vec![
                    ("Even.zero", app(c("Even"), &[c("Nat.zero")])),
                    ("Even.succ", pi("n", D, nat(), pi("h", D, app(c("Odd"), &[b(0)]), app(c("Even"), &[succ(b(1))])))),
                ],
            ),
            (
                "Odd",
                pi("n", D, nat(), Expr::prop()),
                vec![("Odd.succ", pi("n", D, nat(), pi("h", D, app(c("Even"), &[b(0)]), app(c("Odd"), &[succ(b(1))]))))],
            ),
        ],
    )
}

pub fn iff_decl() -> Declaration {
    let ty = Expr::arrow(Expr::prop(), Expr::arrow(Expr::prop(), Expr::prop()));
    let intro = pi(
        "a",
        I,
        Expr::prop(),
        pi("b", I, Expr::prop(), pi("mp", D, pi("", D, b(1), b(1)), pi("mpr", D, pi("", D, b(1), b(3)), app(c("Iff"), &[b(3), b(2)])))),
    );
    ind(&[], 2, vec![("Iff", ty, vec![("Iff.intro", intro)])])
}

pub fn nonempty_decl() -> Declaration {
    let u = lp("u");
    let ty = pi("α", D, Expr::sort(u.clone()), Expr::prop());
    let intro = pi("α", I, Expr::sort(u.clone()), pi("val", D, b(0), app(cl("Nonempty", &[u]), &[b(1)])));
    ind(&["u"], 1, vec![("Nonempty", ty, vec![("Nonempty.intro", intro)])])
}

pub fn propext() -> Declaration {
    let ty = pi(
        "a",
        I,
        Expr::prop(),
        pi("b", I, Expr::prop(), pi("h", D, app(c("Iff"), &[b(1), b(0)]), app(cl("Eq", &[Level::one()]), &[Expr::prop(), b(2), b(1)]))),
    );
    axiom("propext", &[], ty)
}

pub fn choice() -> Declaration {
    let u = lp("w");
    let ty = pi("α", I, Expr::sort(u.clone()), pi("h", D, app(cl("Nonempty", &[u]), &[b(0)]), b(1)));
    axiom("Classical.choice", &["w"], ty)
}

/// `Quot.sound` for this kernel's `Quot : … → Sort (max 1 u)` (EXPORT.md changelog).
pub fn quot_sound() -> Declaration {
    let u = lp("u");
    let quot = |a: Expr, r: Expr| app(cl("Quot", std::slice::from_ref(&u)), &[a, r]);
    let mk = |a: Expr, r: Expr, x: Expr| app(cl("Quot.mk", std::slice::from_ref(&u)), &[a, r, x]);
    // Under α r a b h: α = #4, r = #3, a = #2, b = #1.
    let concl = app(
        cl("Eq", &[Level::max_core(&Level::one(), &u)]),
        &[quot(b(4), b(3)), mk(b(4), b(3), b(2)), mk(b(4), b(3), b(1))],
    );
    let rel = pi("", D, b(0), pi("", D, b(1), Expr::prop()));
    let ty = pi(
        "α",
        I,
        Expr::sort(u.clone()),
        pi("r", I, rel, pi("a", I, b(1), pi("b", I, b(2), pi("h", D, app(b(2), &[b(1), b(0)]), concl)))),
    );
    axiom("Quot.sound", &["u"], ty)
}

/// `Prod.{u,v} : Type u → Type v → Type (max u v)` and `Prod.fst` by projection.
pub fn prod_decls() -> Vec<Declaration> {
    let (u1, v1) = (lp("u").succ(), lp("v").succ());
    let ty = pi("α", D, Expr::sort(u1.clone()), pi("β", D, Expr::sort(v1.clone()), Expr::sort(Level::max_core(&u1, &v1))));
    let prod = |a: Expr, bb: Expr| app(cl("Prod", &[lp("u"), lp("v")]), &[a, bb]);
    let mk = pi(
        "α",
        I,
        Expr::sort(u1.clone()),
        pi("β", I, Expr::sort(v1.clone()), pi("fst", D, b(1), pi("snd", D, b(1), prod(b(3), b(2))))),
    );
    let fst_ty = pi("α", I, Expr::sort(u1.clone()), pi("β", I, Expr::sort(v1.clone()), pi("p", D, prod(b(1), b(0)), b(2))));
    let fst_val = lam(
        "α",
        I,
        Expr::sort(u1),
        lam("β", I, Expr::sort(v1), lam("p", D, prod(b(1), b(0)), Expr::proj(n("Prod"), 0, b(0)))),
    );
    vec![ind(&["u", "v"], 2, vec![("Prod", ty, vec![("Prod.mk", mk)])]), def("Prod.fst", &["u", "v"], fst_ty, fst_val)]
}

/// A small library exercising every declaration kind the kernel accepts.
pub fn library() -> Vec<Declaration> {
    let mut v = vec![
        nat_decl(),
        Declaration::Definition {
            name: NatOp::Add.name(),
            lparams: vec![],
            ty: NatOp::Add.ref_type(),
            value: NatOp::Add.ref_value(),
            hint: None,
        },
        eq_decl(),
        two_add_two(4),
        even_odd(),
        thm("even_zero", &[], app(c("Even"), &[lit(0)]), c("Even.zero")),
        Declaration::QuotInit,
        quot_sound(),
        iff_decl(),
        propext(),
        nonempty_decl(),
        choice(),
    ];
    v.extend(prod_decls());
    v.push(Declaration::Definition {
        name: n("four"),
        lparams: vec![],
        ty: nat(),
        value: Expr::let_(n("x"), nat(), lit(2), app(c("Nat.add"), &[b(0), b(0)])),
        hint: Some(ReducibilityHint::Abbrev),
    });
    v.push(Declaration::Opaque { name: n("secret"), lparams: vec![], ty: nat(), value: lit(7) });
    v.push(Declaration::Definition {
        name: n("sealed"),
        lparams: vec![],
        ty: nat(),
        value: c("secret"),
        hint: Some(ReducibilityHint::Opaque),
    });
    v
}

// ---------------------------------------------------------------------------
// Exact comparison: structure, binder names and binder infos.

pub fn level_identical(a: &Level, b: &Level) -> bool {
    match (a.kind(), b.kind()) {
        (LevelKind::Zero, LevelKind::Zero) => true,
        (LevelKind::Succ(x), LevelKind::Succ(y)) => level_identical(x, y),
        (LevelKind::Max(x1, y1), LevelKind::Max(x2, y2)) | (LevelKind::IMax(x1, y1), LevelKind::IMax(x2, y2)) => {
            level_identical(x1, x2) && level_identical(y1, y2)
        }
        (LevelKind::Param(x), LevelKind::Param(y)) => x == y,
        _ => false,
    }
}

pub fn expr_identical(a: &Expr, e: &Expr) -> bool {
    use ExprKind::*;
    match (a.kind(), e.kind()) {
        (BVar(i), BVar(j)) => i == j,
        (Sort(l), Sort(m)) => level_identical(l, m),
        (Const(x, ls), Const(y, ms)) => x == y && ls.len() == ms.len() && ls.iter().zip(ms.iter()).all(|(l, m)| level_identical(l, m)),
        (App(f, x), App(g, y)) => expr_identical(f, g) && expr_identical(x, y),
        (Lam(n1, i1, t1, b1), Lam(n2, i2, t2, b2)) | (Pi(n1, i1, t1, b1), Pi(n2, i2, t2, b2)) => {
            n1 == n2 && i1 == i2 && expr_identical(t1, t2) && expr_identical(b1, b2)
        }
        (Let(n1, t1, v1, b1), Let(n2, t2, v2, b2)) => {
            n1 == n2 && expr_identical(t1, t2) && expr_identical(v1, v2) && expr_identical(b1, b2)
        }
        (Lit(x), Lit(y)) => x == y,
        (Proj(s1, i1, x1), Proj(s2, i2, x2)) => s1 == s2 && i1 == i2 && expr_identical(x1, x2),
        _ => false,
    }
}

pub fn decl_identical(x: &Declaration, y: &Declaration) -> bool {
    use Declaration::*;
    match (x, y) {
        (Axiom { name: a, lparams: la, ty: ta }, Axiom { name: b2, lparams: lb, ty: tb }) => {
            a == b2 && la == lb && expr_identical(ta, tb)
        }
        (
            Definition { name: a, lparams: la, ty: ta, value: va, hint: ha },
            Definition { name: b2, lparams: lb, ty: tb, value: vb, hint: hb },
        ) => {
            let norm = |h: &Option<ReducibilityHint>| match h {
                Some(ReducibilityHint::Regular(_)) => None,
                h => *h,
            };
            a == b2 && la == lb && expr_identical(ta, tb) && expr_identical(va, vb) && norm(ha) == norm(hb)
        }
        (Theorem { name: a, lparams: la, ty: ta, value: va }, Theorem { name: b2, lparams: lb, ty: tb, value: vb })
        | (Opaque { name: a, lparams: la, ty: ta, value: va }, Opaque { name: b2, lparams: lb, ty: tb, value: vb }) => {
            a == b2 && la == lb && expr_identical(ta, tb) && expr_identical(va, vb)
        }
        (Inductive(a), Inductive(b2)) => {
            a.lparams == b2.lparams
                && a.nparams == b2.nparams
                && a.types.len() == b2.types.len()
                && a.types.iter().zip(&b2.types).all(|(s, t)| {
                    s.name == t.name
                        && expr_identical(&s.ty, &t.ty)
                        && s.ctors.len() == t.ctors.len()
                        && s.ctors.iter().zip(&t.ctors).all(|(p, q)| p.name == q.name && expr_identical(&p.ty, &q.ty))
                })
        }
        (QuotInit, QuotInit) => true,
        _ => false,
    }
}

pub fn decls_identical(xs: &[Declaration], ys: &[Declaration]) -> bool {
    xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| decl_identical(x, y))
}

/// Build an environment by adding `decls` directly to the kernel.
pub fn kernel_env(decls: &[Declaration]) -> kernel::Environment {
    let mut env = kernel::Environment::new();
    for d in decls {
        let name = d.name();
        if let Err(e) = env.add(d.clone()) {
            panic!("{name} rejected by the kernel: {e}");
        }
    }
    env
}

/// The golden file of the worked example.
pub fn golden() -> String {
    std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/golden/worked_example.export")).unwrap()
}

/// `text` without comment lines.
pub fn strip_comments(text: &str) -> String {
    text.split_inclusive('\n').filter(|l| !l.starts_with('#')).collect()
}
