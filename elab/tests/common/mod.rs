//! A small test environment and kernel-check helpers shared by the tests.
#![allow(dead_code)]

use elab::{Meta, MetaError};
use kernel::env::Declaration;
use kernel::nat::NatOp;
use kernel::{BinderInfo, Environment, Expr, Level, Name};
use std::sync::OnceLock;

const PRELUDE: &str = r#"
(inductive (u) 2
  (Eq (Pi (α (Sort u)) (a α) (-> α Prop))
    (Eq.refl (Pi (α (Sort u)) (a α) (Eq.{u} α a a)))))
(inductive (u) 1
  (List (Pi (α (Type u)) (Type u))
    (List.nil (Pi (α (Type u)) (List.{u} α)))
    (List.cons (Pi (α (Type u)) (head α) (tail (List.{u} α)) (List.{u} α)))))
(inductive (u v) 2
  (Prod (Pi (α (Type u)) (β (Type v)) (Type (max u v)))
    (Prod.mk (Pi (α (Type u)) (β (Type v)) (fst α) (snd β) (Prod.{u, v} α β)))))
(inductive () 0 (Unit Type (Unit.unit Unit)))
(inductive () 0 (True Prop (True.intro True)))
(def id (u) (Pi (α (Sort u)) (-> α α)) (fun (α (Sort u)) (a α) a))
(def MyNat () Type Nat :abbrev)
(def Nat.double () (-> Nat Nat) (fun (n Nat) (Nat.add n n)))
(axiom f () (-> Nat Nat))
(axiom g () (-> Nat Nat Nat))
(axiom P () (-> Nat Prop))
(axiom p () Prop)
(axiom h1 () p)
(axiom h2 () p)
"#;

const NAT: &str = r#"
(inductive () 0
  (Nat Type
    (Nat.zero Nat)
    (Nat.succ (-> Nat Nat))))
"#;

fn add_source(env: &mut Environment, src: &str) {
    for c in sexp::read_commands(src).expect("test prelude parses") {
        match c {
            sexp::Command::Decl(d) => {
                let n = d.name();
                env.add(d).unwrap_or_else(|e| panic!("test prelude: {n}: {e}"));
            }
            other => panic!("unexpected command {other:?}"),
        }
    }
}

/// Nat (with the kernel's reference `Nat.add`, so it is accelerated), Eq,
/// List, Prod, Unit, True, quotients, `id`, an abbreviation and a few axioms.
pub fn env() -> &'static Environment {
    static ENV: OnceLock<Environment> = OnceLock::new();
    ENV.get_or_init(|| {
        let mut env = Environment::new();
        add_source(&mut env, NAT);
        env.add(Declaration::Definition {
            name: NatOp::Add.name(),
            lparams: vec![],
            ty: NatOp::Add.ref_type(),
            value: NatOp::Add.ref_value(),
            hint: None,
        })
        .expect("Nat.add");
        assert!(env.extensions().nat_op(NatOp::Add), "reference Nat.add must be accelerated");
        add_source(&mut env, PRELUDE);
        env.add(Declaration::QuotInit).expect("quotients");
        env
    })
}

pub fn c(n: &str) -> Expr {
    Expr::cnst(Name::from(n), Vec::<Level>::new())
}
pub fn cl(n: &str, ls: Vec<Level>) -> Expr {
    Expr::cnst(Name::from(n), ls)
}
pub fn app(f: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    Expr::apps(f, args)
}
pub fn nat() -> Expr {
    c("Nat")
}
pub fn lit(k: u32) -> Expr {
    Expr::nat_lit(k.into())
}
pub fn add(a: Expr, b: Expr) -> Expr {
    app(c("Nat.add"), [a, b])
}
pub fn succ(a: Expr) -> Expr {
    app(c("Nat.succ"), [a])
}
pub fn arrow(a: Expr, b: Expr) -> Expr {
    Expr::arrow(a, b)
}
pub fn ty0() -> Expr {
    Expr::sort(Level::one())
}
pub fn lam(n: &str, ty: Expr, body: Expr) -> Expr {
    Expr::lam(Name::from(n), BinderInfo::Default, ty, body)
}
pub fn pi(n: &str, ty: Expr, body: Expr) -> Expr {
    Expr::pi(Name::from(n), BinderInfo::Default, ty, body)
}
pub fn prod_nn() -> Expr {
    app(cl("Prod", vec![Level::zero(), Level::zero()]), [nat(), nat()])
}
pub fn mk_pair(a: Expr, b: Expr) -> Expr {
    app(cl("Prod.mk", vec![Level::zero(), Level::zero()]), [nat(), nat(), a, b])
}
pub fn nm(s: &str) -> Name {
    Name::from(s)
}

/// The kernel accepts `e : ty` (after instantiating metavariables and
/// closing over the current local context).
pub fn kcheck(m: &mut Meta, e: &Expr, ty: &Expr) {
    if let Err(err) = m.kernel_check(e, Some(ty)) {
        panic!("kernel rejected {} : {}: {err}", m.instantiate_mvars(e), m.instantiate_mvars(ty));
    }
}

/// The kernel confirms `a ≡ b`: it accepts `Eq.refl a : a = b`.
pub fn kcheck_eq(m: &mut Meta, a: &Expr, b: &Expr) {
    let a = m.instantiate_mvars(a);
    let b = m.instantiate_mvars(b);
    let t = m.infer_type(&a).expect("infer");
    let l = m.get_level(&t).expect("level");
    let l = m.instantiate_level_mvars(&l);
    let t = m.instantiate_mvars(&t);
    let refl = app(cl("Eq.refl", vec![l.clone()]), [t.clone(), a.clone()]);
    let eq = app(cl("Eq", vec![l]), [t, a.clone(), b.clone()]);
    if let Err(err) = m.kernel_check(&refl, Some(&eq)) {
        panic!("kernel does not confirm {a} ≡ {b}: {err}");
    }
}

/// Unify, assert success, and have the kernel confirm the result if it is
/// already ground (tests that leave metavariables open re-check later).
pub fn unify_ok(m: &mut Meta, a: &Expr, b: &Expr) {
    match m.is_def_eq(a, b) {
        Ok(true) => {}
        Ok(false) => panic!("failed to unify {a} =?= {b}"),
        Err(e) => panic!("error unifying {a} =?= {b}: {e}"),
    }
    let (ai, bi) = (m.instantiate_mvars(a), m.instantiate_mvars(b));
    if !ai.has_mvar() && !bi.has_mvar() && m.mctx.postponed().is_empty() && m.mctx.postponed_levels().is_empty() {
        kcheck_eq(m, a, b);
    }
}

pub fn unify(m: &mut Meta, a: &Expr, b: &Expr) -> bool {
    m.is_def_eq(a, b).unwrap_or_else(|e| panic!("error unifying {a} =?= {b}: {e}"))
}

pub fn expect_stuck(r: Result<(), MetaError>) {
    match r {
        Err(MetaError::Stuck(_) | MetaError::StuckLevels(_) | MetaError::UnificationFailed { .. }) => {}
        other => panic!("expected unsolved constraints, got {other:?}"),
    }
}
