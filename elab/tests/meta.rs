//! `instantiate_mvars`, `mk_lambda_fvars` / `mk_pi_fvars`, `whnf`,
//! `infer_type`. Finished terms are re-checked by the kernel.

mod common;

use common::*;
use elab::{MVarKind, Meta};
use kernel::{BinderInfo, Expr, Level};

fn mvar_id(e: &Expr) -> kernel::expr::MVarId {
    e.as_mvar().expect("mvar")
}

#[test]
fn instantiate_mvars_fully() {
    let mut m = Meta::new(env());
    let a = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
    let b = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
    let fty = arrow(nat(), nat());
    let f = m.mk_fresh_expr_mvar(fty, MVarKind::Natural);
    let (u, v) = (m.mk_fresh_level_mvar(), m.mk_fresh_level_mvar());
    let ui = |l: &Level| match l.kind() {
        kernel::level::LevelKind::MVar(x) => *x,
        _ => unreachable!(),
    };
    m.mctx.assign(mvar_id(&f), lam("x", nat(), app(c("g"), [Expr::bvar(0), b.clone()])));
    m.mctx.assign(mvar_id(&b), app(c("f"), [a.clone()]));
    m.mctx.assign(mvar_id(&a), lit(3));
    m.mctx.assign_level(ui(&u), Level::zero());
    m.mctx.assign_level(ui(&v), Level::zero());
    let pair = app(cl("Prod.mk", vec![u.clone(), v.clone()]), [nat(), nat(), app(f.clone(), [lit(1)]), b.clone()]);
    let r = m.instantiate_mvars(&pair);
    let f3 = app(c("f"), [lit(3)]);
    assert_eq!(r, mk_pair(app(c("g"), [lit(1), f3.clone()]), f3.clone()));
    assert!(!r.has_mvar());
    // Path compression: ?f's assignment no longer mentions ?b.
    assert!(!m.mctx.assignment(mvar_id(&f)).unwrap().has_mvar());
    kcheck(&mut m, &pair, &prod_nn());
    // Under binders, and with a delayed-free head application nested in args.
    let t = lam("y", nat(), app(f.clone(), [app(f.clone(), [Expr::bvar(0)])]));
    let ti = m.instantiate_mvars(&t);
    assert_eq!(ti, lam("y", nat(), app(c("g"), [app(c("g"), [Expr::bvar(0), f3.clone()]), f3])));
    kcheck(&mut m, &t, &arrow(nat(), nat()));
}

#[test]
fn mk_lambda_fvars_with_natural_mvar_in_body() {
    let mut m = Meta::new(env());
    let (lamb, mv) = m.with_local_decl(nm("x"), BinderInfo::Default, nat(), |m, x| {
        let mv = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
        let body = app(c("g"), [x.clone(), mv.clone()]);
        let lamb = m.mk_lambda_fvars(std::slice::from_ref(&x), &body).unwrap();
        // ?m := ?n x with ?n : Nat → Nat in the empty context.
        let val = m.mctx.assignment(mvar_id(&mv)).cloned().expect("?m reverted");
        let (head, args) = val.get_app_fn_args();
        assert_eq!(args, vec![x.clone()]);
        let n = head.as_mvar().expect("?n");
        assert!(m.mctx.decl(n).unwrap().lctx.is_empty());
        assert_eq!(m.mctx.decl(n).unwrap().ty, arrow(nat(), nat()));
        assert_eq!(lamb, lam("x", nat(), app(c("g"), [Expr::bvar(0), app(Expr::mvar(n), [Expr::bvar(0)])])));
        // Solving ?m in x's scope solves ?n.
        unify_ok(m, &mv, &app(c("f"), [x.clone()]));
        (lamb, mv)
    });
    let r = m.instantiate_mvars(&lamb);
    assert_eq!(r, lam("x", nat(), app(c("g"), [Expr::bvar(0), app(c("f"), [Expr::bvar(0)])])));
    kcheck(&mut m, &lamb, &arrow(nat(), nat()));
    assert!(m.mctx.is_assigned(mvar_id(&mv)));
}

#[test]
fn mk_lambda_fvars_instantiates_assigned_mvars_first() {
    let mut m = Meta::new(env());
    let lamb = m.with_local_decl(nm("x"), BinderInfo::Default, nat(), |m, x| {
        let mv = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
        unify_ok(m, &mv, &app(c("f"), [x.clone()]));
        m.mk_lambda_fvars(std::slice::from_ref(&x), &app(c("g"), [x.clone(), mv])).unwrap()
    });
    assert_eq!(lamb, lam("x", nat(), app(c("g"), [Expr::bvar(0), app(c("f"), [Expr::bvar(0)])])));
    kcheck(&mut m, &lamb, &arrow(nat(), nat()));
}

#[test]
fn mk_lambda_fvars_with_synthetic_opaque_uses_delayed_assignment() {
    let mut m = Meta::new(env());
    let (lamb, goal) = m.with_local_decl(nm("x"), BinderInfo::Default, nat(), |m, x| {
        let goal = m.mk_fresh_expr_mvar(nat(), MVarKind::SyntheticOpaque);
        let lamb = m.mk_lambda_fvars(std::slice::from_ref(&x), &app(c("g"), [x.clone(), goal.clone()])).unwrap();
        // The goal itself is untouched; a delayed-assigned ?n stands for it.
        assert!(!m.mctx.is_assigned(mvar_id(&goal)));
        let (_, args) = lamb.binding().map(|(_, _, _, b)| b.get_app_fn_args()).unwrap();
        let n = args[1].get_app_fn().as_mvar().expect("?n x");
        let da = m.mctx.delayed_assignment(n).expect("delayed");
        assert_eq!(da.pending, mvar_id(&goal));
        assert_eq!(da.fvars, vec![x.as_fvar().unwrap()]);
        (lamb, goal)
    });
    // Not instantiated while the goal is open.
    assert!(m.instantiate_mvars(&lamb).has_mvar());
    // A tactic closes the goal in its own context (where `x` is in scope).
    let glctx = m.mctx.decl(mvar_id(&goal)).unwrap().lctx.clone();
    let x = glctx.decls()[0].to_expr();
    m.mctx.assign(mvar_id(&goal), app(c("f"), [x]));
    let r = m.instantiate_mvars(&lamb);
    assert_eq!(r, lam("x", nat(), app(c("g"), [Expr::bvar(0), app(c("f"), [Expr::bvar(0)])])));
    kcheck(&mut m, &lamb, &arrow(nat(), nat()));
}

#[test]
fn delayed_assignment_with_dependent_locals() {
    // x : Nat, h : P x ⊢ ?g : P x (goal); fun x h => ?g, then ?g := h.
    let mut m = Meta::new(env());
    let (lamb, ty) = m.with_local_decl(nm("x"), BinderInfo::Default, nat(), |m, x| {
        m.with_local_decl(nm("h"), BinderInfo::Default, app(c("P"), [x.clone()]), |m, h| {
            let goal = m.mk_fresh_expr_mvar(app(c("P"), [x.clone()]), MVarKind::SyntheticOpaque);
            let lamb = m.mk_lambda_fvars(&[x.clone(), h.clone()], &goal).unwrap();
            let ty = m.mk_pi_fvars(&[x.clone(), h.clone()], &app(c("P"), [x.clone()])).unwrap();
            m.mctx.assign(mvar_id(&goal), h.clone());
            (lamb, ty)
        })
    });
    let r = m.instantiate_mvars(&lamb);
    assert_eq!(r, lam("x", nat(), lam("h", app(c("P"), [Expr::bvar(0)]), Expr::bvar(0))));
    kcheck(&mut m, &lamb, &ty);
}

#[test]
fn mk_lambda_fvars_over_let_local() {
    let mut m = Meta::new(env());
    let (e, mv) = m.with_let_decl(nm("y"), nat(), lit(2), |m, y| {
        let mv = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
        let e = m.mk_lambda_fvars(std::slice::from_ref(&y), &add(y.clone(), mv.clone())).unwrap();
        assert!(matches!(e.kind(), kernel::ExprKind::Let(..)));
        (e, mv)
    });
    // ?m was replaced by a metavariable outside y's scope; solve it there.
    let n = m.mctx.assignment(mvar_id(&mv)).cloned().expect("reverted");
    unify_ok(&mut m, &n, &lit(1));
    kcheck(&mut m, &e, &nat());
    kcheck_eq(&mut m, &e, &lit(3));
}

#[test]
fn mk_pi_fvars_with_mvar_type() {
    let mut m = Meta::new(env());
    let (pi_ty, t) = m.with_local_decl(nm("x"), BinderInfo::Default, nat(), |m, x| {
        let t = m.mk_fresh_expr_mvar(Expr::prop(), MVarKind::Natural);
        let pi_ty = m.mk_pi_fvars(std::slice::from_ref(&x), &t).unwrap();
        unify_ok(m, &t, &app(c("P"), [x.clone()]));
        (pi_ty, t)
    });
    assert!(m.mctx.is_assigned(mvar_id(&t)));
    assert_eq!(m.instantiate_mvars(&pi_ty), pi("x", nat(), app(c("P"), [Expr::bvar(0)])));
    kcheck(&mut m, &pi_ty, &Expr::prop());
}

#[test]
fn infer_types() {
    let mut m = Meta::new(env());
    let f = m.mk_fresh_expr_mvar(arrow(nat(), nat()), MVarKind::Natural);
    assert_eq!(m.infer_type(&app(f, [lit(1)])).unwrap(), nat());
    let gl = lam("x", nat(), app(c("g"), [Expr::bvar(0), Expr::bvar(0)]));
    assert_eq!(m.infer_type(&gl).unwrap(), arrow(nat(), nat()));
    let idt = m.infer_type(&cl("id", vec![Level::one()])).unwrap();
    let w = m.whnf(&idt);
    assert!(w.is_pi());
    assert_eq!(m.infer_type(&Expr::proj(nm("Prod"), 1, mk_pair(lit(1), lit(2)))).unwrap(), nat());
    let le = Expr::let_(nm("y"), nat(), lit(1), app(c("P"), [Expr::bvar(0)]));
    assert_eq!(m.infer_type(&le).unwrap(), Expr::prop());
    // A Π over a domain whose sort is unknown gets a level metavariable.
    let dt = m.mk_fresh_type_mvar();
    let d = m.mk_fresh_expr_mvar(dt, MVarKind::Natural);
    let s = m.infer_type(&pi("x", d.clone(), nat())).unwrap();
    let l = s.as_sort().expect("sort").clone();
    assert!(l.has_mvar());
    unify_ok(&mut m, &d, &c("Unit"));
    let l = m.instantiate_level_mvars(&l);
    assert!(l.is_equiv(&Level::one()), "{l}");
    // fun x => ?m with ?m : ?T in x's context: the type depends on x via ?T' x.
    let ty = m.with_local_decl(nm("x"), BinderInfo::Default, nat(), |m, x| {
        let t = m.mk_fresh_expr_mvar(ty0(), MVarKind::Natural);
        let mv = m.mk_fresh_expr_mvar(t, MVarKind::Natural);
        let e = m.mk_lambda_fvars(std::slice::from_ref(&x), &mv).unwrap();
        m.infer_type(&e).unwrap()
    });
    let (_, _, _, body) = ty.binding().expect("Π");
    assert!(body.get_app_fn().as_mvar().is_some());
}

#[test]
fn whnf_iota_projections_and_literals() {
    let mut m = Meta::new(env());
    let motive = lam("_", nat(), nat());
    let step = lam("_", nat(), lam("ih", nat(), succ(Expr::bvar(0))));
    let rec = app(cl("Nat.rec", vec![Level::one()]), [motive, lit(0), step, lit(3)]);
    assert_eq!(m.whnf(&rec), lit(3));
    let list = |xs: &[u32]| {
        xs.iter().rev().fold(app(cl("List.nil", vec![Level::zero()]), [nat()]), |acc, x| {
            app(cl("List.cons", vec![Level::zero()]), [nat(), lit(*x), acc])
        })
    };
    let len = |l: Expr| {
        app(
            cl("List.rec", vec![Level::one(), Level::zero()]),
            [
                nat(),
                lam("_", app(cl("List", vec![Level::zero()]), [nat()]), nat()),
                lit(0),
                lam("h", nat(), lam("t", app(cl("List", vec![Level::zero()]), [nat()]), lam("ih", nat(), succ(Expr::bvar(0))))),
                l,
            ],
        )
    };
    assert_eq!(m.whnf(&len(list(&[7, 8, 9]))), lit(3));
    kcheck_eq(&mut m, &len(list(&[7, 8, 9])), &lit(3));
    assert_eq!(m.whnf(&Expr::proj(nm("Prod"), 0, mk_pair(lit(1), lit(2)))), lit(1));
    assert_eq!(m.whnf(&succ(lit(4))), lit(5));
    assert_eq!(m.whnf(&add(lit(20), lit(22))), lit(42));
    assert_eq!(m.whnf(&app(c("Nat.double"), [lit(4)])), lit(8));
    // Structure eta in iota: Prod.rec on a variable.
    m.with_local_decl(nm("q"), BinderInfo::Default, prod_nn(), |m, q| {
        let r = app(
            cl("Prod.rec", vec![Level::one(), Level::zero(), Level::zero()]),
            [nat(), nat(), lam("_", prod_nn(), nat()), lam("a", nat(), lam("b", nat(), Expr::bvar(1))), q.clone()],
        );
        assert_eq!(m.whnf(&r), Expr::proj(nm("Prod"), 0, q.clone()));
        kcheck_eq(m, &r, &Expr::proj(nm("Prod"), 0, q.clone()));
    });
    // K-like: Eq.rec on any proof of `a = a` computes.
    m.with_local_decl(nm("e"), BinderInfo::Default, app(cl("Eq", vec![Level::one()]), [nat(), lit(1), lit(1)]), |m, e| {
        let motive = lam(
            "b",
            nat(),
            lam("_", app(cl("Eq", vec![Level::one()]), [nat(), lit(1), Expr::bvar(0)]), nat()),
        );
        let r = app(cl("Eq.rec", vec![Level::one(), Level::one()]), [nat(), lit(1), motive, lit(7), lit(1), e.clone()]);
        assert_eq!(m.whnf(&r), lit(7));
        kcheck_eq(m, &r, &lit(7));
    });
}

#[test]
fn whnf_quot_lift() {
    let mut m = Meta::new(env());
    let rel_ty = arrow(nat(), arrow(nat(), Expr::prop()));
    m.with_local_decl(nm("r"), BinderInfo::Default, rel_ty, |m, r| {
        let eq = |a: Expr, b: Expr| app(cl("Eq", vec![Level::one()]), [nat(), a, b]);
        let fa = |x: Expr| app(c("f"), [x]);
        let hty = pi(
            "a",
            nat(),
            pi("b", nat(), arrow(app(r.clone(), [Expr::bvar(1), Expr::bvar(0)]), eq(fa(Expr::bvar(1)), fa(Expr::bvar(0))))),
        );
        m.with_local_decl(nm("h"), BinderInfo::Default, hty, |m, h| {
            let mk = app(cl("Quot.mk", vec![Level::one()]), [nat(), r.clone(), lit(3)]);
            let lift = app(cl("Quot.lift", vec![Level::one(), Level::one()]), [nat(), r.clone(), nat(), c("f"), h.clone(), mk]);
            assert_eq!(m.whnf(&lift), fa(lit(3)));
            kcheck_eq(m, &lift, &fa(lit(3)));
            // Stuck on a metavariable quotient.
            let qt = app(cl("Quot", vec![Level::one()]), [nat(), r.clone()]);
            let q = m.mk_fresh_expr_mvar(qt, MVarKind::Natural);
            let stuck = app(cl("Quot.lift", vec![Level::one(), Level::one()]), [nat(), r.clone(), nat(), c("f"), h.clone(), q.clone()]);
            let w = m.whnf(&stuck);
            assert_eq!(m.get_stuck_mvar(&w), q.as_mvar());
        });
    });
}

#[test]
fn whnf_stuck_on_mvars() {
    let mut m = Meta::new(env());
    let n = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
    let e = add(lit(2), n.clone());
    let w = m.whnf(&e);
    assert_eq!(m.get_stuck_mvar(&w), n.as_mvar());
    let p = m.mk_fresh_expr_mvar(prod_nn(), MVarKind::Natural);
    let w = m.whnf(&Expr::proj(nm("Prod"), 0, p.clone()));
    assert_eq!(m.get_stuck_mvar(&w), p.as_mvar());
    let f = m.mk_fresh_expr_mvar(arrow(nat(), nat()), MVarKind::Natural);
    let w = m.whnf(&app(f.clone(), [lit(0)]));
    assert_eq!(m.get_stuck_mvar(&w), f.as_mvar());
    // Once assigned, reduction continues.
    unify_ok(&mut m, &n, &lit(3));
    assert_eq!(m.whnf(&e), lit(5));
    unify_ok(&mut m, &f, &lam("x", nat(), succ(Expr::bvar(0))));
    assert_eq!(m.whnf(&app(f, [lit(0)])), lit(1));
    assert_eq!(m.get_stuck_mvar(&lit(1)), None);
}

#[test]
fn insert_and_remove_local_keep_positions() {
    let mut m = Meta::new(env());
    let x = m.push_local(nm("x"), BinderInfo::Default, nat());
    let y = m.push_local(nm("y"), BinderInfo::Default, nat());
    let f = m.insert_local(0, nm("f"), BinderInfo::Default, arrow(nat(), nat()));
    let (xi, yi, fi) = (x.as_fvar().unwrap(), y.as_fvar().unwrap(), f.as_fvar().unwrap());
    assert_eq!(m.lctx().fvars(), vec![fi, xi, yi]);
    assert_eq!((m.lctx().position(fi), m.lctx().position(xi), m.lctx().position(yi)), (Some(0), Some(1), Some(2)));
    m.remove_local(fi);
    assert_eq!(m.lctx().fvars(), vec![xi, yi]);
    assert_eq!((m.lctx().position(fi), m.lctx().position(xi), m.lctx().position(yi)), (None, Some(0), Some(1)));
    // Abstraction still sees the remaining locals.
    let e = m.mk_lambda_fvars(&[x.clone(), y.clone()], &x).unwrap();
    assert_eq!(e, lam("x", nat(), lam("y", nat(), Expr::bvar(1))));
}
