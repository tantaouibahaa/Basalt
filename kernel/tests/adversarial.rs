//! Adversarial soundness tests for the kernel.
//!
//! Each test is an attack: a declaration (or a family of them) that a sound
//! CIC kernel must reject, sometimes paired with a near-miss that it must
//! accept, so the rejection is known to come from the intended check. Every
//! rejection asserts the exact error code.

use kernel::level::LevelKind;
use kernel::{BinderInfo, Constructor, Declaration, Environment, Expr, InductiveDecl, InductiveType, Level, Name};
use num_bigint::BigUint;
use std::sync::Arc;
use std::sync::mpsc;
use std::time::Duration;

// ---------------------------------------------------------------------------
// Term-building helpers

fn n(s: &str) -> Name {
    Name::from(s)
}
fn c(s: &str) -> Expr {
    Expr::cnst(n(s), Vec::<Level>::new())
}
fn cl(s: &str, ls: &[Level]) -> Expr {
    Expr::cnst(n(s), ls.to_vec())
}
fn lp(s: &str) -> Level {
    Level::param(n(s))
}
fn sort(l: Level) -> Expr {
    Expr::sort(l)
}
fn prop() -> Expr {
    Expr::prop()
}
/// `Type` = `Sort 1`.
fn ty() -> Expr {
    Expr::sort(Level::one())
}
/// `Type 1` = `Sort 2`.
fn ty1() -> Expr {
    Expr::sort(Level::of_nat(2))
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
fn arr(a: Expr, body: Expr) -> Expr {
    Expr::arrow(a, body)
}
fn app(f: Expr, args: &[Expr]) -> Expr {
    Expr::apps(f, args.iter().cloned())
}
fn lps(ps: &[&str]) -> Vec<Name> {
    ps.iter().map(|s| n(s)).collect()
}

fn def(name: &str, ps: &[&str], t: Expr, val: Expr) -> Declaration {
    Declaration::Definition { name: n(name), lparams: lps(ps), ty: t, value: val, hint: None }
}
fn thm(name: &str, ps: &[&str], t: Expr, val: Expr) -> Declaration {
    Declaration::Theorem { name: n(name), lparams: lps(ps), ty: t, value: val }
}
fn opaque(name: &str, t: Expr, val: Expr) -> Declaration {
    Declaration::Opaque { name: n(name), lparams: vec![], ty: t, value: val }
}
fn axiom(name: &str, ps: &[&str], t: Expr) -> Declaration {
    Declaration::Axiom { name: n(name), lparams: lps(ps), ty: t }
}
fn ity(name: &str, t: Expr, ctors: Vec<(&str, Expr)>) -> InductiveType {
    InductiveType {
        name: n(name),
        ty: t,
        ctors: ctors.into_iter().map(|(cn, ct)| Constructor { name: n(cn), ty: ct }).collect(),
    }
}
fn ind(ps: &[&str], nparams: u32, types: Vec<InductiveType>) -> Declaration {
    Declaration::Inductive(InductiveDecl { lparams: lps(ps), nparams, types })
}

#[track_caller]
fn ok(env: &mut Environment, d: Declaration) {
    let name = d.name();
    if let Err(e) = env.add(d) {
        panic!("{name} rejected: {e}");
    }
}
#[track_caller]
fn rejects(env: &mut Environment, d: Declaration, code: &str) {
    let name = d.name();
    match env.add(d) {
        Ok(()) => panic!("SOUNDNESS: {name} was accepted but must be rejected with {code}"),
        Err(e) => assert_eq!(e.code(), code, "{name}: wrong error: {e}"),
    }
}
/// Like `rejects`, on a scratch copy of `env`.
#[track_caller]
fn rejects_in(env: &Environment, d: Declaration, code: &str) {
    rejects(&mut env.clone(), d, code);
}

fn rec_lparams(env: &Environment, r: &str) -> Vec<Name> {
    env.get(&n(r)).unwrap_or_else(|| panic!("no {r}")).lparams().to_vec()
}

// ----- standard library fragments -----

fn nat() -> Expr {
    c("Nat")
}
fn zero() -> Expr {
    c("Nat.zero")
}
fn succ(e: Expr) -> Expr {
    Expr::app(c("Nat.succ"), e)
}
fn lit(k: u64) -> Expr {
    Expr::nat_lit(BigUint::from(k))
}
fn bool_() -> Expr {
    c("Bool")
}
fn tt() -> Expr {
    c("Bool.true")
}
fn ff() -> Expr {
    c("Bool.false")
}
/// `@Eq.{l} t x y`
fn eq(l: Level, t: Expr, x: Expr, y: Expr) -> Expr {
    app(cl("Eq", &[l]), &[t, x, y])
}
/// `@Eq.refl.{l} t x`
fn refl(l: Level, t: Expr, x: Expr) -> Expr {
    app(cl("Eq.refl", &[l]), &[t, x])
}
fn eq_nat(x: Expr, y: Expr) -> Expr {
    eq(Level::one(), nat(), x, y)
}
fn refl_nat(x: Expr) -> Expr {
    refl(Level::one(), nat(), x)
}

fn nat_decl() -> Declaration {
    ind(&[], 0, vec![ity("Nat", ty(), vec![("Nat.zero", nat()), ("Nat.succ", arr(nat(), nat()))])])
}

/// Nat, Bool, True, False, Eq, And, Or, Exists, List.
fn base() -> Environment {
    let mut env = Environment::new();
    ok(&mut env, nat_decl());
    ok(&mut env, ind(&[], 0, vec![ity("Bool", ty(), vec![("Bool.false", bool_()), ("Bool.true", bool_())])]));
    ok(&mut env, ind(&[], 0, vec![ity("True", prop(), vec![("True.intro", c("True"))])]));
    ok(&mut env, ind(&[], 0, vec![ity("False", prop(), vec![])]));
    // Eq.{u} {α : Sort u} (a : α) : α → Prop | refl : Eq a a
    let u = lp("u");
    let eq_ty = pi("α", sort(u.clone()), pi("a", b(0), pi("b", b(1), prop())));
    let eq_refl = pi("α", sort(u.clone()), pi("a", b(0), app(cl("Eq", std::slice::from_ref(&u)), &[b(1), b(0), b(0)])));
    ok(&mut env, ind(&["u"], 2, vec![ity("Eq", eq_ty, vec![("Eq.refl", eq_refl)])]));
    // And / Or
    let pp = pi("a", prop(), pi("b", prop(), prop()));
    let and_intro = pi("a", prop(), pi("b", prop(), pi("left", b(1), pi("right", b(1), app(c("And"), &[b(3), b(2)])))));
    ok(&mut env, ind(&[], 2, vec![ity("And", pp.clone(), vec![("And.intro", and_intro)])]));
    let inl = pi("a", prop(), pi("b", prop(), pi("h", b(1), app(c("Or"), &[b(2), b(1)]))));
    let inr = pi("a", prop(), pi("b", prop(), pi("h", b(0), app(c("Or"), &[b(2), b(1)]))));
    ok(&mut env, ind(&[], 2, vec![ity("Or", pp, vec![("Or.inl", inl), ("Or.inr", inr)])]));
    // Exists.{u} {α : Sort u} (p : α → Prop) : Prop | intro (w : α) (h : p w)
    let ex_ty = pi("α", sort(u.clone()), pi("p", arr(b(0), prop()), prop()));
    let ex_intro = pi(
        "α",
        sort(u.clone()),
        pi("p", arr(b(0), prop()), pi("w", b(1), pi("h", app(b(1), &[b(0)]), app(cl("Exists", std::slice::from_ref(&u)), &[b(3), b(2)])))),
    );
    ok(&mut env, ind(&["u"], 2, vec![ity("Exists", ex_ty, vec![("Exists.intro", ex_intro)])]));
    // List.{u} (α : Type u) : Type u
    let tu = sort(u.succ());
    let list = |a: Expr| app(cl("List", std::slice::from_ref(&u)), &[a]);
    let nil = pi("α", tu.clone(), list(b(0)));
    let cons = pi("α", tu.clone(), pi("head", b(0), pi("tail", list(b(1)), list(b(2)))));
    ok(&mut env, ind(&["u"], 1, vec![ity("List", pi("α", tu.clone(), tu), vec![("List.nil", nil), ("List.cons", cons)])]));
    env
}

// ---------------------------------------------------------------------------
// 1. Universe levels

const PS: [&str; 3] = ["p", "q", "r"];

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn below(&mut self, k: u64) -> u64 {
        self.next() % k
    }
}

fn rand_level(r: &mut Rng, depth: u32) -> Level {
    let k = if depth == 0 { r.below(3) } else { r.below(6) };
    match k {
        0 => Level::zero(),
        1 | 2 => lp(PS[r.below(3) as usize]),
        3 => rand_level(r, depth - 1).succ(),
        4 => Level::max_core(&rand_level(r, depth - 1), &rand_level(r, depth - 1)),
        _ => Level::imax_core(&rand_level(r, depth - 1), &rand_level(r, depth - 1)),
    }
}

fn eval_level(l: &Level, s: &[u64; 3]) -> u64 {
    match l.kind() {
        LevelKind::Zero => 0,
        LevelKind::Succ(x) => eval_level(x, s) + 1,
        LevelKind::Max(a, c) => eval_level(a, s).max(eval_level(c, s)),
        LevelKind::IMax(a, c) => {
            let y = eval_level(c, s);
            if y == 0 { 0 } else { eval_level(a, s).max(y) }
        }
        LevelKind::Param(p) => s[PS.iter().position(|q| n(q) == *p).expect("unknown param")],
        LevelKind::MVar(_) => unreachable!("no metavariables in generated levels"),
    }
}

/// Attack: find a pair of levels where the "complete" decision procedure
/// claims `l₁ ≥ l₂` (which would let a too-big field into an inductive, or
/// equate distinct sorts) although some assignment refutes it.
#[test]
fn level_geq_agrees_with_brute_force() {
    let mut r = Rng(0x5eed);
    for _ in 0..20_000 {
        let l1 = rand_level(&mut r, 4);
        let l2 = rand_level(&mut r, 4);
        let mut holds = true;
        for x in 0..5 {
            for y in 0..5 {
                for z in 0..5 {
                    if eval_level(&l1, &[x, y, z]) < eval_level(&l2, &[x, y, z]) {
                        holds = false;
                    }
                }
            }
        }
        if l1.is_geq(&l2) {
            assert!(holds, "unsound: {l1} >= {l2} claimed");
        }
        if l1.is_equiv(&l2) {
            assert!(holds && l2.is_geq(&l1), "unsound equivalence {l1} == {l2}");
        }
    }
}

/// Attack: `Type : Type` and `Sort u : Sort u`.
#[test]
fn type_in_type_rejected() {
    let mut env = base();
    rejects(&mut env, def("T", &[], ty(), ty()), "DeclTypeMismatch");
    rejects(&mut env, def("Tu", &["u"], sort(lp("u").succ()), sort(lp("u").succ())), "DeclTypeMismatch");
    // Prop : Prop
    rejects(&mut env, def("P", &[], prop(), prop()), "DeclTypeMismatch");
    ok(&mut env, def("P1", &[], ty(), prop()));
}

/// Attack: cumulativity. `Nat : Type` is not `Nat : Type 1`, and a Prop is not a Type.
#[test]
fn non_cumulativity() {
    let mut env = base();
    rejects(&mut env, def("N1", &[], ty1(), nat()), "DeclTypeMismatch");
    rejects(&mut env, def("T1", &[], ty(), c("True")), "DeclTypeMismatch");
    // `id.{2} Nat` must not typecheck (Nat : Type, not Type 1).
    let id_ty = pi("α", sort(lp("u")), pi("a", b(0), b(1)));
    ok(&mut env, def("id", &["u"], id_ty, lam("α", sort(lp("u")), lam("a", b(0), b(0)))));
    rejects(&mut env, def("bad", &[], nat(), app(cl("id", &[Level::of_nat(2)]), &[nat(), zero()])), "AppTypeMismatch");
}

/// Attack: impredicativity in the wrong place. Quantifying over a `Sort u`
/// type into a non-Prop codomain doesn't land in Prop; Pi over anything
/// into Prop does.
#[test]
fn impredicativity_bounds() {
    let mut env = base();
    rejects(&mut env, def("P", &["u"], prop(), pi("A", sort(lp("u")), arr(b(0), b(0)))), "DeclTypeMismatch");
    // Π (A : Type) (x : A), True  :  Prop
    ok(&mut env, def("Q", &[], prop(), pi("A", ty(), pi("x", b(0), c("True")))));
    // Sort (imax u v) is not Sort (max u v) (v may be 0).
    let (u, v) = (lp("u"), lp("v"));
    let t = pi("A", sort(u.clone()), sort(v.clone()));
    // (A : Sort u) → Sort v : Sort (imax (u+1) (v+1)) = Sort (max (u+1) (v+1))
    ok(&mut env, def("T", &["u", "v"], sort(Level::max_core(&u.succ(), &v.succ())), t.clone()));
    rejects(&mut env, def("T2", &["u", "v"], sort(Level::max_core(&u, &v.succ())), t), "DeclTypeMismatch");
    // (n : Nat) → Sort v lives in Sort (imax 1 (v+1)) = Sort (v+1), not Sort (max 1 v).
    let t3 = pi("n", nat(), sort(v.clone()));
    ok(&mut env, def("T3", &["v"], sort(v.succ()), t3.clone()));
    rejects(&mut env, def("T4", &["v"], sort(Level::max_core(&Level::one(), &v)), t3), "DeclTypeMismatch");
}

/// Attack: Sort defeq must be level equivalence, not syntactic, and not ≥.
#[test]
fn sort_defeq_is_level_equivalence() {
    let mut env = base();
    let (u, v) = (lp("u"), lp("v"));
    ok(&mut env, def("S1", &["u", "v"], sort(Level::max_core(&u, &v).succ()), sort(Level::max_core(&v, &u))));
    rejects(&mut env, def("S2", &["u", "v"], sort(Level::imax_core(&u, &v).succ()), sort(Level::max_core(&u, &v))), "DeclTypeMismatch");
    rejects(&mut env, def("S3", &["u", "v"], sort(u.succ().succ()), sort(Level::max_core(&u, &v))), "DeclTypeMismatch");
    // imax u u = u
    ok(&mut env, def("S4", &["u"], sort(u.succ()), sort(Level::imax_core(&u, &u))));
}

/// Attack: universe parameter bookkeeping. Undeclared parameters, wrong
/// argument counts, duplicates.
#[test]
fn universe_parameter_checks() {
    let mut env = base();
    let id_ty = pi("α", sort(lp("u")), pi("a", b(0), b(1)));
    ok(&mut env, def("id", &["u"], id_ty, lam("α", sort(lp("u")), lam("a", b(0), b(0)))));
    // Undeclared in a lambda domain.
    rejects(&mut env, def("f", &[], nat(), app(lam("A", sort(lp("v")), zero()), &[c("True")])), "UndeclaredLevelParam");
    // Undeclared in a constant's level argument.
    rejects(&mut env, def("g", &[], nat(), app(cl("id", &[lp("v")]), &[nat(), zero()])), "UndeclaredLevelParam");
    // Undeclared only in the declared type.
    rejects(&mut env, axiom("ax", &[], sort(lp("w"))), "UndeclaredLevelParam");
    // Wrong number of level arguments.
    rejects(&mut env, def("h", &[], nat(), app(c("id"), &[nat(), zero()])), "WrongNumLevels");
    rejects(&mut env, def("h2", &[], nat(), app(cl("id", &[Level::one(), Level::one()]), &[nat(), zero()])), "WrongNumLevels");
    rejects(&mut env, def("h3", &[], ty(), cl("Nat", &[Level::one()])), "WrongNumLevels");
    // Recursors: Nat.rec has exactly one level parameter.
    let motive = lam("x", nat(), nat());
    let s = lam("n", nat(), lam("ih", nat(), b(0)));
    rejects(&mut env, def("h4", &[], nat(), app(c("Nat.rec"), &[motive, zero(), s, zero()])), "WrongNumLevels");
    rejects(&mut env, axiom("dup", &["u", "u"], sort(lp("u"))), "DuplicateLevelParam");
}

/// Attack: universe parameter instantiation must be simultaneous; swapping
/// `u` and `v` must not collapse them.
#[test]
fn level_instantiation_is_simultaneous() {
    let mut env = base();
    let (u, v) = (lp("u"), lp("v"));
    // const.{u,v} : (α : Sort u) → (β : Sort v) → α → β → α
    let const_ty = |a: Level, bb: Level| pi("α", sort(a), pi("β", sort(bb), pi("x", b(1), pi("y", b(1), b(3)))));
    let const_val = lam("α", sort(u.clone()), lam("β", sort(v.clone()), lam("x", b(1), lam("y", b(1), b(1)))));
    ok(&mut env, def("const", &["u", "v"], const_ty(u.clone(), v.clone()), const_val));
    ok(&mut env, def("k", &["u", "v"], const_ty(v.clone(), u.clone()), cl("const", &[v.clone(), u.clone()])));
    rejects(&mut env, def("k2", &["u", "v"], const_ty(v.clone(), u.clone()), cl("const", &[u.clone(), v.clone()])), "DeclTypeMismatch");
}

/// DoS: the level decision procedure case-splits on every parameter that
/// decides an `imax`, so `max (imax a b₁) … (imax a bₙ)` against a
/// permutation of itself takes 2ⁿ steps. Lean's normalization-based check
/// is polynomial. With n = 32 a single declaration hangs the kernel.
#[test]
fn level_decision_is_not_exponential() {
    let k = 32usize;
    let a = lp("a");
    let bs: Vec<Level> = (0..k).map(|i| lp(&format!("b{i}"))).collect();
    let terms: Vec<Level> = bs.iter().map(|bi| Level::imax_core(&a, bi)).collect();
    let l1 = terms[1..].iter().fold(terms[0].clone(), |acc, t| Level::max_core(&acc, t));
    let l2 = terms[..k - 1].iter().rev().fold(terms[k - 1].clone(), |acc, t| Level::max_core(&acc, t));
    let mut names = vec!["a".to_string()];
    names.extend((0..k).map(|i| format!("b{i}")));
    let d = Declaration::Definition {
        name: n("slow"),
        lparams: names.iter().map(|s| n(s)).collect(),
        ty: sort(l1.succ()),
        value: sort(l2),
        hint: None,
    };
    let (tx, rx) = mpsc::channel();
    std::thread::spawn(move || {
        let mut env = Environment::new();
        let _ = tx.send(env.add(d).map_err(|e| e.code()));
    });
    match rx.recv_timeout(Duration::from_secs(10)) {
        Ok(r) => assert_eq!(r, Ok(())),
        Err(_) => panic!("kernel did not decide a 33-parameter universe equation within 10s"),
    }
}

// ---------------------------------------------------------------------------
// 2. Elimination restrictions (no data out of proofs)

/// Attack: eliminate `Or` into `Bool` to decide which branch a proof took.
#[test]
fn or_has_no_large_elimination() {
    let env = base();
    assert!(rec_lparams(&env, "Or.rec").is_empty());
    let or_tt = app(c("Or"), &[c("True"), c("True")]);
    let mk = |rec: Expr| {
        let motive = lam("t", or_tt.clone(), bool_());
        let body = app(rec, &[c("True"), c("True"), motive, lam("h", c("True"), tt()), lam("h", c("True"), ff()), b(0)]);
        def("which", &[], arr(or_tt.clone(), bool_()), lam("h", or_tt.clone(), body))
    };
    rejects_in(&env, mk(c("Or.rec")), "AppTypeMismatch");
    rejects_in(&env, mk(cl("Or.rec", &[Level::one()])), "WrongNumLevels");
}

/// Attack: extract the witness of an `Exists` by recursion into `Nat`.
#[test]
fn exists_has_no_large_elimination() {
    let mut env = base();
    assert_eq!(rec_lparams(&env, "Exists.rec"), vec![n("u")]);
    let p = lam("x", nat(), c("True"));
    let ex = app(cl("Exists", &[Level::one()]), &[nat(), p.clone()]);
    ok(&mut env, axiom("h", &[], ex.clone()));
    let motive = lam("t", ex.clone(), nat());
    let minor = lam("w", nat(), lam("hw", app(p.clone(), &[b(0)]), b(1)));
    let body = |rec: Expr| app(rec, &[nat(), p.clone(), motive.clone(), minor.clone(), c("h")]);
    rejects_in(&env, def("w", &[], nat(), body(cl("Exists.rec", &[Level::one()]))), "AppTypeMismatch");
    rejects_in(&env, def("w", &[], nat(), body(cl("Exists.rec", &[Level::one(), Level::one()]))), "WrongNumLevels");
}

/// Attack: extract the witness of an `Exists` with a primitive projection,
/// or a later field that depends on it.
#[test]
fn exists_projections_rejected() {
    let mut env = base();
    let p = lam("x", nat(), c("True"));
    ok(&mut env, axiom("h", &[], app(cl("Exists", &[Level::one()]), &[nat(), p])));
    rejects_in(&env, def("w", &[], nat(), Expr::proj(n("Exists"), 0, c("h"))), "InvalidProj");
    // Field 1 : p w mentions w, so projecting it passes through the data field.
    rejects_in(&env, thm("pw", &[], c("True"), Expr::proj(n("Exists"), 1, c("h"))), "InvalidProj");
    // Through a definitional alias of the type: still rejected.
    let ex = app(cl("Exists", &[Level::one()]), &[nat(), lam("x", nat(), c("True"))]);
    ok(&mut env, def("MyEx", &[], prop(), ex));
    ok(&mut env, axiom("h2", &[], c("MyEx")));
    rejects_in(&env, def("w2", &[], nat(), Expr::proj(n("Exists"), 0, c("h2"))), "InvalidProj");
    // Projecting a proof field out of And is fine.
    ok(&mut env, axiom("hab", &[], app(c("And"), &[c("True"), eq_nat(zero(), zero())])));
    ok(&mut env, thm("right", &[], eq_nat(zero(), zero()), Expr::proj(n("And"), 1, c("hab"))));
}

/// Attack: a universe-polymorphic Prop structure with a field `val : α` where
/// `α : Sort u`. At `u = 1` the field is data.
#[test]
fn polymorphic_prop_structure_projection() {
    let mut env = base();
    let u = lp("u");
    let ps = |a: Expr| app(cl("PS", std::slice::from_ref(&u)), &[a]);
    let mk = pi("α", sort(u.clone()), pi("val", b(0), ps(b(1))));
    ok(&mut env, ind(&["u"], 1, vec![ity("PS", pi("α", sort(u.clone()), prop()), vec![("PS.mk", mk)])]));
    assert_eq!(rec_lparams(&env, "PS.rec"), vec![n("u")], "PS must not eliminate into Type");
    ok(&mut env, axiom("h", &[], app(cl("PS", &[Level::one()]), &[nat()])));
    rejects_in(&env, def("d", &[], nat(), Expr::proj(n("PS"), 0, c("h"))), "InvalidProj");
    // Large elimination attempt.
    let pst = app(cl("PS", &[Level::one()]), &[nat()]);
    let r = app(cl("PS.rec", &[Level::one(), Level::one()]), &[nat(), lam("t", pst, nat()), lam("v", nat(), b(0)), c("h")]);
    rejects_in(&env, def("d2", &[], nat(), r), "WrongNumLevels");
}

/// Attack: a `Sort u` inductive that is Prop at `u = 0` with two
/// constructors (an `Or` that is also a sum type). Must not large-eliminate.
#[test]
fn sort_u_sum_has_no_large_elimination() {
    let mut env = base();
    let u = lp("u");
    let or_ = |a: Expr, bb: Expr| app(cl("POr", std::slice::from_ref(&u)), &[a, bb]);
    let t = pi("a", prop(), pi("b", prop(), sort(u.clone())));
    let inl = pi("a", prop(), pi("b", prop(), pi("h", b(1), or_(b(2), b(1)))));
    let inr = pi("a", prop(), pi("b", prop(), pi("h", b(0), or_(b(2), b(1)))));
    ok(&mut env, ind(&["u"], 2, vec![ity("POr", t, vec![("POr.inl", inl), ("POr.inr", inr)])]));
    assert_eq!(rec_lparams(&env, "POr.rec"), vec![n("u")]);
    // A one-constructor Sort u type whose field is `α : Sort u` (PLift-ish but
    // possibly Prop) also must not large-eliminate.
    let w = |a: Expr| app(cl("W", std::slice::from_ref(&u)), &[a]);
    let wmk = pi("α", sort(u.clone()), pi("val", b(0), w(b(1))));
    ok(&mut env, ind(&["u"], 1, vec![ity("W", pi("α", sort(u.clone()), sort(u.clone())), vec![("W.mk", wmk)])]));
    assert_eq!(rec_lparams(&env, "W.rec"), vec![n("u")]);
    // Projection of W.{1} is data and fine; of W.{0} is a proof and fine.
    let w1 = app(cl("W.mk", &[Level::one()]), &[nat(), lit(3)]);
    ok(&mut env, def("w3", &[], nat(), Expr::proj(n("W"), 0, w1.clone())));
    ok(&mut env, thm("w3_eq", &[], eq_nat(c("w3"), lit(3)), refl_nat(lit(3))));
    rejects_in(&env, thm("w3_bad", &[], eq_nat(c("w3"), lit(4)), refl_nat(lit(4))), "DeclTypeMismatch");
}

/// Attack: a Prop with one constructor carrying a data field that occurs in
/// the result indices only *inside* a bigger term (`Foo (succ n)`). The index
/// does not determine `n` syntactically, so no large elimination.
#[test]
fn index_determined_fields_must_be_exact_indices() {
    let mut env = base();
    let foo = |i: Expr| app(c("Foo"), &[i]);
    ok(&mut env, ind(&[], 0, vec![ity("Foo", arr(nat(), prop()), vec![("Foo.mk", pi("n", nat(), foo(succ(b(0)))))])]));
    assert!(rec_lparams(&env, "Foo.rec").is_empty());
    let foo2 = |i: Expr| app(c("Foo2"), &[i]);
    ok(&mut env, ind(&[], 0, vec![ity("Foo2", arr(nat(), prop()), vec![("Foo2.mk", pi("n", nat(), foo2(b(0))))])]));
    assert_eq!(rec_lparams(&env, "Foo2.rec").len(), 1, "exact index: large elimination is allowed (as in Lean)");
    // A Prop carrying a Nat: no large elimination.
    ok(&mut env, ind(&[], 0, vec![ity("Sub", prop(), vec![("Sub.mk", arr(nat(), c("Sub")))])]));
    assert!(rec_lparams(&env, "Sub.rec").is_empty());
}

/// Attack: mutual inductive predicates carrying data; Lean forbids large
/// elimination for mutual Props.
#[test]
fn mutual_prop_has_no_large_elimination() {
    let mut env = base();
    let ev = |i: Expr| app(c("Ev"), &[i]);
    let od = |i: Expr| app(c("Od"), &[i]);
    let d = ind(
        &[],
        0,
        vec![
            ity("Ev", arr(nat(), prop()), vec![("Ev.zero", ev(zero())), ("Ev.succ", pi("n", nat(), arr(od(b(0)), ev(succ(b(0))))))]),
            ity("Od", arr(nat(), prop()), vec![("Od.succ", pi("n", nat(), arr(ev(b(0)), od(succ(b(0))))))]),
        ],
    );
    ok(&mut env, d);
    assert!(rec_lparams(&env, "Ev.rec").is_empty());
    assert!(rec_lparams(&env, "Od.rec").is_empty());
    // Even a single-constructor, field-free mutual Prop gets no large elim.
    let d2 = ind(&[], 0, vec![ity("MA", prop(), vec![("MA.mk", c("MA"))]), ity("MB", prop(), vec![("MB.mk", c("MB"))])]);
    ok(&mut env, d2);
    assert!(rec_lparams(&env, "MA.rec").is_empty());
}

// ---------------------------------------------------------------------------
// 3. Strict positivity

fn bad(name: &str, field: Expr) -> Declaration {
    ind(&[], 0, vec![ity(name, ty(), vec![(&format!("{name}.mk"), arr(field, c(name)))])])
}

/// Attack: the classic negative inductive `Bad | mk : (Bad → Nat) → Bad`.
#[test]
fn negative_occurrence_rejected() {
    let env = base();
    rejects_in(&env, bad("Bad", arr(c("Bad"), nat())), "NonPositive");
    rejects_in(&env, bad("Bad", arr(arr(arr(c("Bad"), nat()), nat()), nat())), "NonPositive");
    // Positive (reflexive) occurrence is fine.
    let mut env2 = env.clone();
    ok(&mut env2, bad("Ok", arr(nat(), c("Ok"))));
}

/// Attack: hide the negative occurrence behind reductions: a definition
/// (delta), a beta-redex, a let (zeta), a structure projection, and iota.
#[test]
fn negative_occurrence_hidden_by_reduction_rejected() {
    let mut env = base();
    ok(&mut env, def("Neg", &[], arr(ty(), ty()), lam("X", ty(), arr(b(0), nat()))));
    rejects_in(&env, bad("Bad", app(c("Neg"), &[c("Bad")])), "NonPositive");
    // beta
    rejects_in(&env, bad("Bad", app(lam("X", ty(), arr(b(0), nat())), &[c("Bad")])), "NonPositive");
    // zeta
    rejects_in(&env, bad("Bad", Expr::let_(n("T"), ty(), arr(c("Bad"), nat()), b(0))), "NonPositive");
    // projection: (Box.mk (Bad → Nat)).1
    ok(&mut env, ind(&[], 0, vec![ity("Box", ty1(), vec![("Box.mk", arr(ty(), c("Box")))])]));
    let boxed = Expr::proj(n("Box"), 0, app(c("Box.mk"), &[arr(c("Bad"), nat())]));
    rejects_in(&env, bad("Bad", boxed), "NonPositive");
    // iota: Bool.rec (motive := fun _ => Type) Nat (Bad → Nat) true
    let motive = lam("b", bool_(), ty());
    let r = app(cl("Bool.rec", &[Level::of_nat(2)]), &[motive, nat(), arr(c("Bad"), nat()), tt()]);
    rejects_in(&env, bad("Bad", r), "NonPositive");
    // Neg under a Pi: (n : Nat) → Neg Bad
    rejects_in(&env, bad("Bad", pi("k", nat(), app(c("Neg"), &[c("Bad")]))), "NonPositive");
}

/// Attack: an opaque type former could be negative; any occurrence of the
/// block under an axiom or opaque constant must be rejected.
#[test]
fn occurrence_under_opaque_type_former_rejected() {
    let mut env = base();
    ok(&mut env, axiom("F", &[], arr(ty(), ty())));
    rejects_in(&env, bad("Bad", app(c("F"), &[c("Bad")])), "NonPositive");
    ok(&mut env, opaque("G", arr(ty(), ty()), lam("X", ty(), arr(b(0), nat()))));
    rejects_in(&env, bad("Bad", app(c("G"), &[c("Bad")])), "NonPositive");
    // A nested occurrence through a positive inductive (List Bad) is fine:
    // nested inductives are supported, and List uses its parameter positively.
    let mut env2 = env.clone();
    ok(&mut env2, bad("Bad", app(cl("List", &[Level::zero()]), &[c("Bad")])));
}

/// Attack: recursive occurrence with different parameters or different
/// universe levels than the declared ones (non-uniform / nested).
#[test]
fn recursive_occurrence_must_be_uniform() {
    let env = base();
    // I (A : Type) | mk : I (I A) → I A
    let i = |a: Expr| app(c("I"), &[a]);
    let mk = pi("A", ty(), arr(i(i(b(0))), i(b(0))));
    rejects_in(&env, ind(&[], 1, vec![ity("I", arr(ty(), ty()), vec![("I.mk", mk)])]), "BadConstructor");
    // I (A : Type) | mk : I Nat → I A   (parameter changes)
    let mk = pi("A", ty(), arr(i(nat()), i(b(0))));
    rejects_in(&env, ind(&[], 1, vec![ity("I", arr(ty(), ty()), vec![("I.mk", mk)])]), "BadConstructor");
    // J.{u} : Type | mk : J.{0} → J.{u}
    let u = lp("u");
    let mk = arr(cl("J", &[Level::zero()]), cl("J", std::slice::from_ref(&u)));
    rejects_in(&env, ind(&["u"], 0, vec![ity("J", ty(), vec![("J.mk", mk)])]), "BadConstructor");
    // Block occurrence in an index of the result: K : Type → Type | mk : K Nat → K (K Nat).
    let k = |a: Expr| app(c("K"), &[a]);
    rejects_in(&env, ind(&[], 0, vec![ity("K", arr(ty(), ty()), vec![("K.mk", arr(k(nat()), k(k(nat()))))])]), "BadConstructor");
    // ... and in the index of a recursive field: mk : K (K Nat) → K Nat.
    rejects_in(&env, ind(&[], 0, vec![ity("K", arr(ty(), ty()), vec![("K.mk", arr(k(k(nat())), k(nat())))])]), "NonPositive");
}

/// Attack: mutual block where one type occurs negatively in the other.
#[test]
fn mutual_negative_rejected() {
    let env = base();
    let d = ind(
        &[],
        0,
        vec![
            ity("A", ty(), vec![("A.mk", arr(arr(c("B"), nat()), c("A")))]),
            ity("B", ty(), vec![("B.mk", arr(c("A"), c("B")))]),
        ],
    );
    rejects_in(&env, d, "NonPositive");
}

// ---------------------------------------------------------------------------
// 4. Universe constraints on constructor fields

/// Attack: put a bigger universe inside a smaller inductive (Girard-style
/// `U : Type | mk : Type → U`), including the polymorphic and imax variants.
#[test]
fn constructor_universe_too_big() {
    let env = base();
    rejects_in(&env, ind(&[], 0, vec![ity("U", ty(), vec![("U.mk", arr(ty(), c("U")))])]), "UniverseTooBig");
    let u = lp("u");
    let v = lp("v");
    // U.{u} : Sort (max 1 u) | mk : Sort u → U
    let t = sort(Level::max_core(&Level::one(), &u));
    let mk = arr(sort(u.clone()), cl("U", std::slice::from_ref(&u)));
    rejects_in(&env, ind(&["u"], 0, vec![ity("U", t, vec![("U.mk", mk)])]), "UniverseTooBig");
    // V.{u,v} (α : Sort u) : Sort (max 1 (imax u v)) | mk : α → V α   — too big when v = 0, u ≥ 2.
    let vv = |a: Expr| app(cl("V", &[u.clone(), v.clone()]), &[a]);
    let t = pi("α", sort(u.clone()), sort(Level::max_core(&Level::one(), &Level::imax_core(&u, &v))));
    let mk = pi("α", sort(u.clone()), arr(b(0), vv(b(0))));
    rejects_in(&env, ind(&["u", "v"], 1, vec![ity("V", t, vec![("V.mk", mk.clone())])]), "UniverseTooBig");
    // Near miss: Sort (max 1 (max u v)) is fine.
    let t = pi("α", sort(u.clone()), sort(Level::max_core(&Level::one(), &Level::max_core(&u, &v))));
    ok(&mut env.clone(), ind(&["u", "v"], 1, vec![ity("V", t, vec![("V.mk", mk)])]));
    // A field whose type is a type-level definition unfolding to a big sort.
    let mut env2 = env.clone();
    ok(&mut env2, def("MyType", &[], ty1(), ty()));
    rejects_in(&env2, ind(&[], 0, vec![ity("U", ty(), vec![("U.mk", arr(c("MyType"), c("U")))])]), "UniverseTooBig");
}

// ---------------------------------------------------------------------------
// 5. Inductive declaration shape

#[test]
fn constructor_shape_errors() {
    let env = base();
    let i = |a: Expr| app(c("I"), &[a]);
    let it = |mk: Expr| ind(&[], 1, vec![ity("I", arr(ty(), ty()), vec![("I.mk", mk)])]);
    // Wrong parameter in the result.
    rejects_in(&env, it(pi("A", ty(), i(nat()))), "BadConstructor");
    // Parameter of the wrong type (caught while typing the constructor).
    rejects_in(&env, it(pi("A", prop(), i(b(0)))), "AppTypeMismatch");
    rejects_in(&env, it(pi("A", ty1(), i(nat()))), "BadConstructor");
    // Missing parameter.
    rejects_in(&env, it(i(nat())), "BadConstructor");
    // Result is another type.
    rejects_in(&env, it(pi("A", ty(), nat())), "BadConstructor");
    // Constructor mentions the block's recursor / another constructor.
    rejects_in(
        &env,
        ind(&[], 0, vec![ity("T", ty(), vec![("T.a", c("T")), ("T.b", arr(app(cl("T.rec", &[Level::one()]), &[]), c("T")))])]),
        "UnknownConstant",
    );
    rejects_in(
        &env,
        ind(&[], 0, vec![ity("T", ty(), vec![("T.a", c("T")), ("T.b", arr(eq(Level::one(), c("T"), c("T.a"), c("T.a")), c("T")))])]),
        "UnknownConstant",
    );
}

#[test]
fn inductive_type_shape_errors() {
    let env = base();
    // The type mentions itself.
    rejects_in(&env, ind(&[], 0, vec![ity("I", arr(c("I"), ty()), vec![])]), "UnknownConstant");
    // Not ending in a sort.
    rejects_in(&env, ind(&[], 0, vec![ity("I", arr(nat(), nat()), vec![])]), "InvalidInductive");
    // Mutual types in different universes / with different parameters.
    let d = ind(&[], 0, vec![ity("A", ty(), vec![]), ity("B", prop(), vec![])]);
    rejects_in(&env, d, "InvalidInductive");
    let d = ind(&[], 1, vec![ity("A", arr(ty(), ty()), vec![]), ity("B", arr(prop(), ty()), vec![])]);
    rejects_in(&env, d, "InvalidInductive");
    // Too many parameters.
    rejects_in(&env, ind(&[], 2, vec![ity("A", arr(ty(), ty()), vec![])]), "InvalidInductive");
    // Name clashes with the generated recursor.
    rejects_in(&env, ind(&[], 0, vec![ity("Q", ty(), vec![("Q.rec", c("Q"))])]), "AlreadyDeclared");
    let mut env2 = env.clone();
    ok(&mut env2, axiom("Z.rec", &[], ty()));
    rejects_in(&env2, ind(&[], 0, vec![ity("Z", ty(), vec![])]), "AlreadyDeclared");
}

// ---------------------------------------------------------------------------
// 6. Reduction: iota, K, literals

/// Attack: K-like reduction must only fire when the major's type matches the
/// constructor's: `Eq.rec … (h : 0 = 1)` must not compute.
#[test]
fn k_like_reduction_requires_matching_indices() {
    let mut env = base();
    let one = Level::one();
    ok(&mut env, axiom("h01", &[], eq_nat(zero(), succ(zero()))));
    ok(&mut env, axiom("h00", &[], eq_nat(zero(), zero())));
    // Eq.rec.{1,1} Nat 0 (motive := fun _ _ => Nat) 5 b h : Nat
    let motive = lam("x", nat(), lam("h", eq_nat(zero(), b(0)), nat()));
    let cast = |bb: Expr, h: &str| app(cl("Eq.rec", &[one.clone(), one.clone()]), &[nat(), zero(), motive.clone(), lit(5), bb, c(h)]);
    ok(&mut env, thm("k_ok", &[], eq_nat(cast(zero(), "h00"), lit(5)), refl_nat(lit(5))));
    rejects_in(&env, thm("k_bad", &[], eq_nat(cast(succ(zero()), "h01"), lit(5)), refl_nat(lit(5))), "DeclTypeMismatch");
}

/// Attack: iota must not fire on a non-constructor major (Nat.rec on an
/// axiom); K-like True.rec does reduce on an opaque proof.
#[test]
fn iota_requires_constructor_major() {
    let mut env = base();
    ok(&mut env, axiom("n", &[], nat()));
    let motive = lam("x", nat(), nat());
    let s = lam("k", nat(), lam("ih", nat(), b(0)));
    let r = app(cl("Nat.rec", &[Level::one()]), &[motive, lit(0), s, c("n")]);
    rejects_in(&env, thm("stuck", &[], eq_nat(r, lit(0)), refl_nat(lit(0))), "DeclTypeMismatch");
    // True.rec is K-like: it computes on an opaque proof.
    ok(&mut env, axiom("t", &[], c("True")));
    let tr = app(cl("True.rec", &[Level::one()]), &[lam("x", c("True"), nat()), lit(7), c("t")]);
    ok(&mut env, thm("true_k", &[], eq_nat(tr, lit(7)), refl_nat(lit(7))));
}

/// Attack: Nat literals before `Nat` exists, and with fake `Nat` shapes.
#[test]
fn nat_literals_require_standard_nat() {
    let mut env = Environment::new();
    ok(&mut env, axiom("Foo", &[], ty()));
    rejects(&mut env, axiom("x", &[], app(lam("n", c("Foo"), ty()), &[lit(0)])), "InvalidLiteral");
    // Constructors swapped.
    let mut e1 = Environment::new();
    ok(&mut e1, ind(&[], 0, vec![ity("Nat", ty(), vec![("Nat.succ", arr(nat(), nat())), ("Nat.zero", nat())])]));
    assert!(!e1.extensions().nat);
    rejects(&mut e1, def("x", &[], nat(), lit(3)), "InvalidLiteral");
    // Nat in Prop (literals would then be proofs, all equal).
    let mut e2 = Environment::new();
    ok(&mut e2, ind(&[], 0, vec![ity("Nat", prop(), vec![("Nat.zero", nat()), ("Nat.succ", arr(nat(), nat()))])]));
    assert!(!e2.extensions().nat);
    // A one-constructor Nat, or a binary succ.
    let mut e3 = Environment::new();
    ok(&mut e3, ind(&[], 0, vec![ity("Nat", ty(), vec![("Nat.zero", nat()), ("Nat.succ", arr(nat(), arr(nat(), nat())))])]));
    assert!(!e3.extensions().nat);
    // Universe-polymorphic Nat.
    let mut e4 = Environment::new();
    let nu = cl("Nat", &[lp("u")]);
    ok(&mut e4, ind(&["u"], 0, vec![ity("Nat", ty(), vec![("Nat.zero", nu.clone()), ("Nat.succ", arr(nu.clone(), nu))])]));
    assert!(!e4.extensions().nat);
    // Strings are never accepted.
    rejects(&mut env, axiom("s", &[], app(lam("n", c("Foo"), ty()), &[Expr::str_lit("x")])), "InvalidLiteral");
}

/// Attack: literal arithmetic confusions (off-by-one, big literals, zero).
#[test]
fn nat_literal_conversion() {
    let mut env = base();
    let three = succ(succ(succ(zero())));
    ok(&mut env, thm("l3", &[], eq_nat(lit(3), three.clone()), refl_nat(three.clone())));
    rejects_in(&env, thm("l34", &[], eq_nat(lit(3), lit(4)), refl_nat(lit(3))), "DeclTypeMismatch");
    rejects_in(&env, thm("l3s", &[], eq_nat(lit(3), succ(three.clone())), refl_nat(lit(3))), "DeclTypeMismatch");
    rejects_in(&env, thm("l0", &[], eq_nat(lit(0), succ(zero())), refl_nat(lit(0))), "DeclTypeMismatch");
    ok(&mut env, thm("l0z", &[], eq_nat(lit(0), zero()), refl_nat(zero())));
    let big = BigUint::from(10u32).pow(30);
    let bl = Expr::nat_lit(big.clone());
    let bp = Expr::nat_lit(big.clone() - 1u32);
    let bs = Expr::nat_lit(big + 1u32);
    ok(&mut env, thm("big", &[], eq_nat(bl.clone(), succ(bp.clone())), refl_nat(bl.clone())));
    rejects_in(&env, thm("big2", &[], eq_nat(bl.clone(), bs), refl_nat(bl.clone())), "DeclTypeMismatch");
    rejects_in(&env, thm("big3", &[], eq_nat(bl.clone(), bp), refl_nat(bl)), "DeclTypeMismatch");
    // Nat.rec on a literal: predecessor of 5.
    let pred = |k: Expr| app(cl("Nat.rec", &[Level::one()]), &[lam("x", nat(), nat()), lit(0), lam("m", nat(), lam("ih", nat(), b(1))), k]);
    ok(&mut env, thm("pred5", &[], eq_nat(pred(lit(5)), lit(4)), refl_nat(lit(4))));
    rejects_in(&env, thm("pred5b", &[], eq_nat(pred(lit(5)), lit(5)), refl_nat(lit(5))), "DeclTypeMismatch");
    // succ n vs a literal for a variable n.
    ok(&mut env, axiom("n", &[], nat()));
    rejects_in(&env, thm("sn", &[], eq_nat(succ(c("n")), lit(1)), refl_nat(lit(1))), "DeclTypeMismatch");
}

// ---------------------------------------------------------------------------
// 7. Definitional equality

/// Attack: proof irrelevance must apply only to proofs. Data (Bool) and
/// terms of a polymorphic `Sort u` must not be identified; `Sort (imax u 0)`
/// is Prop and may be.
#[test]
fn proof_irrelevance_scope() {
    let mut env = base();
    rejects_in(&env, thm("tf", &[], eq(Level::one(), bool_(), tt(), ff()), refl(Level::one(), bool_(), tt())), "DeclTypeMismatch");
    ok(&mut env, axiom("P", &[], prop()));
    ok(&mut env, axiom("p1", &[], c("P")));
    ok(&mut env, axiom("p2", &[], c("P")));
    ok(&mut env, thm("pi", &[], eq(Level::zero(), c("P"), c("p1"), c("p2")), refl(Level::zero(), c("P"), c("p1"))));
    // ∀ (α : Sort u) (a b : α), a = b  — false at u = 1.
    let u = lp("u");
    let mk = |l: Level, name: &str| {
        let t = pi("α", sort(l.clone()), pi("a", b(0), pi("b", b(1), eq(l.clone(), b(2), b(1), b(0)))));
        let v = lam("α", sort(l.clone()), lam("a", b(0), lam("b", b(1), refl(l.clone(), b(2), b(1)))));
        thm(name, &["u"], t, v)
    };
    rejects_in(&env, mk(u.clone(), "all_eq"), "DeclTypeMismatch");
    // Sort (imax u 0) = Prop: irrelevant.
    ok(&mut env, mk(Level::imax_core(&u, &Level::zero()), "all_eq_prop"));
    // Two different props are not identified even though both are "proof-like".
    rejects_in(&env, thm("tp", &[], eq(Level::one(), prop(), c("True"), c("False")), refl(Level::one(), prop(), c("True"))), "DeclTypeMismatch");
}

/// Attack: eta must compare the function, not just the binder shape.
#[test]
fn eta_is_not_extensionality() {
    let mut env = base();
    let nn = arr(nat(), nat());
    ok(&mut env, axiom("f", &[], nn.clone()));
    ok(&mut env, axiom("g", &[], nn.clone()));
    let e = |x: Expr, y: Expr| eq(Level::one(), nn.clone(), x, y);
    let r = |x: Expr| refl(Level::one(), nn.clone(), x);
    ok(&mut env, thm("eta", &[], e(lam("x", nat(), app(c("f"), &[b(0)])), c("f")), r(c("f"))));
    ok(&mut env, thm("eta2", &[], e(c("f"), lam("x", nat(), app(c("f"), &[b(0)]))), r(c("f"))));
    rejects_in(&env, thm("eta_bad", &[], e(lam("x", nat(), app(c("g"), &[b(0)])), c("f")), r(c("f"))), "DeclTypeMismatch");
    // Eta with a mismatched binder domain must not fire.
    ok(&mut env, axiom("h", &[], arr(bool_(), nat())));
    let wrong = lam("x", nat(), app(c("f"), &[b(0)]));
    rejects_in(
        &env,
        thm("eta_dom", &[], eq(Level::one(), arr(bool_(), nat()), c("h"), wrong), refl(Level::one(), arr(bool_(), nat()), c("h"))),
        "AppTypeMismatch",
    );
}

/// Attack: let-bound values and zeta-delta, including de Bruijn bookkeeping
/// of lets under binders.
#[test]
fn let_and_zeta_delta() {
    let mut env = base();
    // let x : Bool := 0; …
    rejects_in(&env, def("l", &[], nat(), Expr::let_(n("x"), bool_(), lit(0), lit(0))), "LetTypeMismatch");
    // let x : Nat := 0; refl x  :  x = 1 ?
    let v = Expr::let_(n("x"), nat(), lit(0), refl_nat(b(0)));
    rejects_in(&env, thm("l2", &[], eq_nat(lit(0), lit(1)), v.clone()), "DeclTypeMismatch");
    ok(&mut env, thm("l3", &[], eq_nat(lit(0), lit(0)), v));
    // fun y => let x := succ y; fun z => x   :  Nat → Nat → Nat
    let f = lam("y", nat(), Expr::let_(n("x"), nat(), succ(b(0)), lam("z", nat(), b(1))));
    ok(&mut env, def("f", &[], arr(nat(), arr(nat(), nat())), f));
    let goal = |rhs: Expr| pi("y", nat(), pi("z", nat(), eq_nat(app(c("f"), &[b(1), b(0)]), rhs)));
    ok(&mut env, thm("f_ok", &[], goal(succ(b(1))), lam("y", nat(), lam("z", nat(), refl_nat(succ(b(1)))))));
    rejects_in(&env, thm("f_bad", &[], goal(succ(b(0))), lam("y", nat(), lam("z", nat(), refl_nat(succ(b(0)))))), "DeclTypeMismatch");
    rejects_in(&env, thm("f_bad2", &[], goal(b(1)), lam("y", nat(), lam("z", nat(), refl_nat(b(1))))), "DeclTypeMismatch");
    // A let whose type is not a type.
    rejects_in(&env, def("l4", &[], nat(), Expr::let_(n("x"), zero(), zero(), lit(0))), "TypeExpected");
}

/// Attack: opaque declarations must not unfold; definitions and theorems do.
#[test]
fn opaque_is_not_unfolded() {
    let mut env = base();
    ok(&mut env, opaque("oc", nat(), lit(0)));
    rejects_in(&env, thm("o", &[], eq_nat(c("oc"), lit(0)), refl_nat(lit(0))), "DeclTypeMismatch");
    ok(&mut env, def("dc", &[], nat(), lit(0)));
    ok(&mut env, thm("d", &[], eq_nat(c("dc"), lit(0)), refl_nat(lit(0))));
    // A definition hinted Opaque is still a definition.
    ok(&mut env, Declaration::Definition { name: n("hc"), lparams: vec![], ty: nat(), value: lit(0), hint: Some(kernel::env::ReducibilityHint::Opaque) });
    ok(&mut env, thm("h", &[], eq_nat(c("hc"), lit(0)), refl_nat(lit(0))));
    // An opaque's value must still typecheck.
    rejects_in(&env, opaque("ob", nat(), tt()), "DeclTypeMismatch");
}

// ---------------------------------------------------------------------------
// 8. Projections

#[test]
fn projection_misuse() {
    let mut env = base();
    ok(&mut env, ind(&[], 0, vec![ity("Pair", ty(), vec![("Pair.mk", arr(nat(), arr(bool_(), c("Pair"))))])]));
    ok(&mut env, ind(&[], 0, vec![ity("Pair2", ty(), vec![("Pair2.mk", arr(nat(), arr(bool_(), c("Pair2"))))])]));
    let p = app(c("Pair.mk"), &[lit(3), tt()]);
    ok(&mut env, def("p", &[], c("Pair"), p.clone()));
    // Out of range.
    rejects_in(&env, def("x", &[], nat(), Expr::proj(n("Pair"), 2, c("p"))), "InvalidProj");
    // Wrong structure name (same shape).
    rejects_in(&env, def("x", &[], nat(), Expr::proj(n("Pair2"), 0, c("p"))), "InvalidProj");
    // Non-structure (two constructors).
    rejects_in(&env, def("x", &[], nat(), Expr::proj(n("Nat"), 0, lit(3))), "InvalidProj");
    // Unknown structure.
    rejects_in(&env, def("x", &[], nat(), Expr::proj(n("Nope"), 0, c("p"))), "InvalidProj");
    // Wrong field type.
    rejects_in(&env, def("x", &[], nat(), Expr::proj(n("Pair"), 1, c("p"))), "DeclTypeMismatch");
    // Projection reduces to the right field.
    ok(&mut env, thm("p0", &[], eq_nat(Expr::proj(n("Pair"), 0, c("p")), lit(3)), refl_nat(lit(3))));
    rejects_in(&env, thm("p0b", &[], eq_nat(Expr::proj(n("Pair"), 0, c("p")), lit(4)), refl_nat(lit(4))), "DeclTypeMismatch");
    // Indexed families are not structures.
    ok(&mut env, axiom("e", &[], eq_nat(zero(), zero())));
    rejects_in(&env, def("x", &[], nat(), Expr::proj(n("Eq"), 0, c("e"))), "InvalidProj");
}

// ---------------------------------------------------------------------------
// 9. Declaration-level checks

#[test]
fn declaration_level_checks() {
    let mut env = base();
    rejects(&mut env, thm("t", &[], nat(), lit(0)), "TheoremNotProp");
    rejects(&mut env, thm("t", &[], ty(), nat()), "TheoremNotProp");
    rejects(&mut env, def("lb", &[], nat(), b(0)), "NotClosed");
    rejects(&mut env, def("lb", &[], b(0), lit(0)), "NotClosed");
    rejects(&mut env, axiom("a", &[], zero()), "TypeExpected");
    rejects(&mut env, axiom("Nat", &[], ty()), "AlreadyDeclared");
    rejects(&mut env, def("f", &[], nat(), app(zero(), &[zero()])), "FunctionExpected");
    rejects(&mut env, def("g", &[], nat(), app(c("Nat.succ"), &[tt()])), "AppTypeMismatch");
    rejects(&mut env, def("u", &[], nat(), c("Undefined")), "UnknownConstant");
    // A definition cannot refer to itself.
    rejects(&mut env, def("loop", &[], nat(), c("loop")), "UnknownConstant");
    // Layered environments: a child layer cannot shadow its parent.
    let frozen = env.freeze();
    let mut child = Environment::extend(Arc::clone(&frozen));
    rejects(&mut child, axiom("Nat", &[], ty()), "AlreadyDeclared");
    rejects(&mut child, ind(&[], 0, vec![ity("T", ty(), vec![("Nat.zero", c("T"))])]), "AlreadyDeclared");
    assert!(child.extensions().nat);
    ok(&mut child, def("x", &[], nat(), lit(2)));
}

/// Attack: a rejected inductive must not leave partial constants behind.
#[test]
fn rejected_inductive_leaves_no_trace() {
    let mut env = base();
    let before = env.len();
    rejects(&mut env, bad("Bad", arr(c("Bad"), nat())), "NonPositive");
    rejects(&mut env, ind(&[], 0, vec![ity("Q", ty(), vec![("Q.a", c("Q")), ("Q.a", c("Q"))])]), "AlreadyDeclared");
    assert_eq!(env.len(), before);
    assert!(!env.contains(&n("Bad")) && !env.contains(&n("Q")) && !env.contains(&n("Q.a")));
}

/// Attack: impredicative "strong sums" in Prop. A Prop structure may carry a
/// `Prop` or a `Type` (impredicativity), but projecting or large-eliminating
/// it would give `True = False` via proof irrelevance (`mk True ≡ mk False`)
/// or Coquand's paradox.
#[test]
fn impredicative_prop_structures_are_opaque() {
    let mut env = base();
    // S : Prop := mk (P : Prop)
    ok(&mut env, ind(&[], 0, vec![ity("S", prop(), vec![("S.mk", arr(prop(), c("S")))])]));
    assert!(rec_lparams(&env, "S.rec").is_empty());
    let get = |h: Expr| Expr::proj(n("S"), 0, h);
    rejects_in(&env, def("g", &[], prop(), get(app(c("S.mk"), &[c("True")]))), "InvalidProj");
    let r = app(cl("S.rec", &[Level::of_nat(2)]), &[lam("t", c("S"), prop()), lam("P", prop(), b(0)), app(c("S.mk"), &[c("True")])]);
    rejects_in(&env, def("g2", &[], prop(), r), "WrongNumLevels");
    // Sig : Prop := mk (T : Type) (t : T)
    ok(&mut env, ind(&[], 0, vec![ity("Sig", prop(), vec![("Sig.mk", pi("T", ty(), arr(b(0), c("Sig"))))])]));
    assert!(rec_lparams(&env, "Sig.rec").is_empty());
    ok(&mut env, axiom("hs", &[], c("Sig")));
    rejects_in(&env, def("T", &[], ty(), Expr::proj(n("Sig"), 0, c("hs"))), "InvalidProj");
    rejects_in(&env, axiom("t", &[], Expr::proj(n("Sig"), 1, c("hs"))), "InvalidProj");
}

/// Attack: a field whose type is a parameter living in a too-big universe.
#[test]
fn parameter_typed_field_universe() {
    let env = base();
    let u = lp("u");
    // Box.{u} (α : Sort (u+1)) : Type | mk : α → Box α   — too big for u ≥ 1.
    let bx = |a: Expr| app(cl("Box", std::slice::from_ref(&u)), &[a]);
    let t = pi("α", sort(u.succ()), ty());
    let mk = pi("α", sort(u.succ()), arr(b(0), bx(b(0))));
    rejects_in(&env, ind(&["u"], 1, vec![ity("Box", t, vec![("Box.mk", mk.clone())])]), "UniverseTooBig");
    // ... fine at Type (max 1 (u+1)) = Type (u+1).
    let t = pi("α", sort(u.succ()), sort(Level::max_core(&Level::one(), &u.succ())));
    let mut env2 = env.clone();
    ok(&mut env2, ind(&["u"], 1, vec![ity("Box", t, vec![("Box.mk", mk)])]));
}

/// Attack: hide constructor structure behind a `let` or a definition so the
/// syntactic constructor walk and the real type disagree.
#[test]
fn constructor_type_must_be_syntactic_telescope() {
    let mut env = base();
    // mk : let T := Type; T → U
    let mk = Expr::let_(n("T"), ty1(), ty(), arr(b(0), c("U")));
    rejects_in(&env, ind(&[], 0, vec![ity("U", ty(), vec![("U.mk", mk)])]), "BadConstructor");
    // mk : MyArrow Nat U  where MyArrow A B := A → B (the result isn't syntactically U).
    ok(&mut env, def("MyArrow", &[], arr(ty(), arr(ty(), ty())), lam("A", ty(), lam("B", ty(), arr(b(1), b(0))))));
    let ctor = app(c("MyArrow"), &[nat(), c("U")]);
    rejects_in(&env, ind(&[], 0, vec![ity("U", ty(), vec![("U.mk", ctor)])]), "BadConstructor");
    // A mutual constructor returning the other type of the block.
    let d = ind(&[], 0, vec![ity("A", ty(), vec![("A.mk", c("B"))]), ity("B", ty(), vec![("B.mk", c("B"))])]);
    rejects_in(&env, d, "BadConstructor");
    // An inductive *type* given through a let / definition is unfolded and fine.
    ok(&mut env, def("TypeAlias", &[], ty1(), ty()));
    ok(&mut env, ind(&[], 0, vec![ity("V", c("TypeAlias"), vec![("V.mk", c("V"))])]));
    ok(&mut env, def("v", &[], c("V"), c("V.mk")));
}

/// Attack: undeclared universe parameters in places other than a Pi/lambda
/// domain: a let type, a projection's structure argument, a literal-free
/// Sort deep inside a value.
#[test]
fn undeclared_universe_params_everywhere() {
    let env = base();
    rejects_in(&env, def("l", &[], nat(), Expr::let_(n("x"), ty1(), sort(lp("v")), zero())), "UndeclaredLevelParam");
    let w = app(cl("Exists.intro", &[lp("v")]), &[]);
    rejects_in(&env, axiom("e", &[], app(lam("x", c("True"), c("True")), &[Expr::proj(n("And"), 0, w)])), "UndeclaredLevelParam");
    rejects_in(&env, thm("t", &[], c("True"), app(lam("x", sort(lp("v").succ()), c("True.intro")), &[sort(lp("v"))])), "UndeclaredLevelParam");
    // Inductive constructors too.
    rejects_in(&env, ind(&[], 0, vec![ity("U", ty(), vec![("U.mk", arr(sort(lp("v")), c("U")))])]), "UndeclaredLevelParam");
}

/// Attack: ill-typed subterms in positions whose value never matters (an
/// unused argument, an unused let, a proof argument, a lambda that is never
/// applied, a type annotation) must still be checked; only conversion may
/// use the unchecked `infer_only`.
#[test]
fn irrelevant_positions_are_still_checked() {
    let env = base();
    let ill = app(c("Nat.succ"), &[tt()]);
    let ill_proof = refl_nat(tt());
    // unused argument
    rejects_in(&env, def("a", &[], nat(), app(lam("x", nat(), zero()), std::slice::from_ref(&ill))), "AppTypeMismatch");
    // unused let
    rejects_in(&env, def("b", &[], nat(), Expr::let_(n("x"), nat(), ill.clone(), zero())), "AppTypeMismatch");
    // ill-typed let annotation
    rejects_in(&env, def("b2", &[], nat(), Expr::let_(n("x"), eq_nat(ill.clone(), zero()), c("Nat.zero"), zero())), "AppTypeMismatch");
    // proof argument (proof irrelevance must not excuse an ill-typed proof)
    let k = lam("h", eq_nat(zero(), zero()), zero());
    rejects_in(&env, def("c", &[], nat(), app(k.clone(), &[ill_proof])), "AppTypeMismatch");
    // a proof of a *different* proposition is not accepted via irrelevance
    rejects_in(&env, def("c2", &[], nat(), app(k, &[c("True.intro")])), "AppTypeMismatch");
    // never-applied lambda body
    rejects_in(&env, def("d", &[], arr(nat(), nat()), lam("x", nat(), app(lam("y", nat(), b(1)), std::slice::from_ref(&ill)))), "AppTypeMismatch");
    // inside a Pi in the declared type only
    rejects_in(&env, axiom("e", &[], pi("x", eq_nat(ill.clone(), zero()), nat())), "AppTypeMismatch");
    // inside the type of a theorem whose value is fine
    rejects_in(&env, thm("f", &[], eq_nat(ill.clone(), ill.clone()), refl_nat(ill)), "AppTypeMismatch");
    // inside an inductive's index type / a constructor field that is a proof
    rejects_in(&env, ind(&[], 0, vec![ity("I", arr(eq_nat(app(c("Nat.succ"), &[tt()]), zero()), prop()), vec![])]), "AppTypeMismatch");
}

/// `x₀ = leaf`, `xₙ₊₁ = f xₙ xₙ`: `n` shared nodes, `2ⁿ` paths.
fn doubled(leaf: &str, n: u32) -> Expr {
    let f = Expr::cnst(Name::from("f"), Vec::<Level>::new());
    let mut x = Expr::cnst(Name::from(leaf), Vec::<Level>::new());
    for _ in 0..n {
        x = Expr::app(Expr::app(f.clone(), x.clone()), x);
    }
    x
}

/// Two shared terms built apart have no node in common. Comparing them must
/// not walk every path; 3,000 levels also take the explicit stack.
#[test]
fn equality_of_shared_terms_is_not_exponential() {
    for n in [100, 3000] {
        let (a, b) = (doubled("a", n), doubled("a", n));
        assert!(!a.ptr_eq(&b));
        assert!(a == b);
        assert!(a != doubled("b", n));
    }
}
