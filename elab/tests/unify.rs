//! Unification tests. Every successful unification is confirmed by the
//! kernel (`unify_ok` / `kcheck` / `kcheck_eq`).

mod common;

use common::*;
use elab::{MVarKind, Meta, MetaError, ReducibilityStatus, Transparency};
use kernel::level::LevelKind;
use kernel::{BinderInfo, Expr, Level};

fn mvar_id(e: &Expr) -> kernel::expr::MVarId {
    e.as_mvar().expect("mvar")
}

#[test]
fn first_order_assignment() {
    let mut m = Meta::new(env());
    let x = m.mk_fresh_expr_mvar(ty0(), MVarKind::Natural);
    unify_ok(&mut m, &x, &nat());
    assert_eq!(m.instantiate_mvars(&x), nat());
    kcheck(&mut m, &x, &ty0());
}

#[test]
fn mvar_type_is_unified_too() {
    // ?x : ?T, ?x =?= 0 assigns ?T := Nat (and the level of ?T's sort).
    let mut m = Meta::new(env());
    let t = m.mk_fresh_type_mvar();
    let x = m.mk_fresh_expr_mvar(t.clone(), MVarKind::Natural);
    unify_ok(&mut m, &x, &lit(0));
    assert_eq!(m.instantiate_mvars(&t), nat());
    kcheck(&mut m, &x, &t);
}

#[test]
fn implicit_argument_and_universe() {
    // @id.{?u} ?α 0 : ?α
    let mut m = Meta::new(env());
    let u = m.mk_fresh_level_mvar();
    let alpha = m.mk_fresh_expr_mvar(Expr::sort(u.clone()), MVarKind::Natural);
    let zt = m.infer_type(&lit(0)).unwrap();
    unify_ok(&mut m, &alpha, &zt);
    assert_eq!(m.instantiate_level_mvars(&u), Level::one());
    let e = app(cl("id", vec![u]), [alpha.clone(), lit(0)]);
    kcheck(&mut m, &e, &alpha);
    kcheck_eq(&mut m, &e, &lit(0));
}

#[test]
fn pattern_unification() {
    let mut m = Meta::new(env());
    let fty = arrow(nat(), nat());
    let f = m.mk_fresh_expr_mvar(fty.clone(), MVarKind::Natural);
    m.with_local_decl(nm("a"), BinderInfo::Default, nat(), |m, a| {
        let lhs = app(f.clone(), [a.clone()]);
        let rhs = app(c("g"), [a.clone(), a.clone()]);
        unify_ok(m, &lhs, &rhs);
    });
    let v = m.instantiate_mvars(&f);
    assert_eq!(v, lam("x", nat(), app(c("g"), [Expr::bvar(0), Expr::bvar(0)])));
    kcheck(&mut m, &f, &fty);
}

#[test]
fn pattern_identity() {
    let mut m = Meta::new(env());
    let fty = arrow(nat(), nat());
    let f = m.mk_fresh_expr_mvar(fty.clone(), MVarKind::Natural);
    m.with_local_decl(nm("a"), BinderInfo::Default, nat(), |m, a| {
        unify_ok(m, &app(f.clone(), [a.clone()]), &a);
    });
    assert_eq!(m.instantiate_mvars(&f), lam("x", nat(), Expr::bvar(0)));
    kcheck(&mut m, &f, &fty);
}

#[test]
fn pattern_two_arguments_swapped() {
    let mut m = Meta::new(env());
    let fty = arrow(nat(), arrow(nat(), nat()));
    let f = m.mk_fresh_expr_mvar(fty.clone(), MVarKind::Natural);
    m.with_local_decl(nm("a"), BinderInfo::Default, nat(), |m, a| {
        m.with_local_decl(nm("b"), BinderInfo::Default, nat(), |m, b| {
            let lhs = app(f.clone(), [a.clone(), b.clone()]);
            let rhs = app(c("g"), [b.clone(), app(c("f"), [a.clone()])]);
            unify_ok(m, &lhs, &rhs);
        })
    });
    let expected = lam("x", nat(), lam("y", nat(), app(c("g"), [Expr::bvar(0), app(c("f"), [Expr::bvar(1)])])));
    assert_eq!(m.instantiate_mvars(&f), expected);
    kcheck(&mut m, &f, &fty);
}

#[test]
fn pattern_with_dependent_binder_types() {
    // ?F : (n : Nat) → P n → P n, ?F n h =?= h  ⇒  ?F := fun n h => h
    let mut m = Meta::new(env());
    let p_n = app(c("P"), [Expr::bvar(0)]);
    let fty = pi("n", nat(), arrow(p_n.clone(), p_n.clone()));
    let f = m.mk_fresh_expr_mvar(fty.clone(), MVarKind::Natural);
    m.with_local_decl(nm("n"), BinderInfo::Default, nat(), |m, n| {
        m.with_local_decl(nm("h"), BinderInfo::Default, app(c("P"), [n.clone()]), |m, h| {
            unify_ok(m, &app(f.clone(), [n.clone(), h.clone()]), &h);
        })
    });
    kcheck(&mut m, &f, &fty);
}

#[test]
fn non_pattern_is_postponed_then_solved() {
    let mut m = Meta::new(env());
    let fty = arrow(nat(), nat());
    let f = m.mk_fresh_expr_mvar(fty.clone(), MVarKind::Natural);
    let lhs0 = app(f.clone(), [lit(0)]);
    let rhs0 = app(c("g"), [lit(0), lit(0)]);
    assert!(unify(&mut m, &lhs0, &rhs0));
    assert_eq!(m.mctx.postponed().len(), 1);
    assert!(!m.mctx.is_assigned(mvar_id(&f)));
    m.with_local_decl(nm("a"), BinderInfo::Default, nat(), |m, a| {
        unify_ok(m, &app(f.clone(), [a.clone()]), &app(c("g"), [a.clone(), a.clone()]));
    });
    m.synthesize_postponed(true).unwrap();
    assert!(m.mctx.postponed().is_empty());
    kcheck_eq(&mut m, &lhs0, &rhs0);
    kcheck(&mut m, &f, &fty);
}

#[test]
fn postponed_constraint_that_becomes_false_is_an_error() {
    let mut m = Meta::new(env());
    let f = m.mk_fresh_expr_mvar(arrow(nat(), nat()), MVarKind::Natural);
    assert!(unify(&mut m, &app(f.clone(), [lit(0)]), &lit(7)));
    m.with_local_decl(nm("a"), BinderInfo::Default, nat(), |m, a| {
        unify_ok(m, &app(f.clone(), [a.clone()]), &a);
    });
    // (fun x => x) 0 =?= 7 is false.
    match m.synthesize_postponed(true) {
        Err(MetaError::UnificationFailed { .. }) => {}
        other => panic!("expected failure, got {other:?}"),
    }
}

#[test]
fn non_pattern_first_order_approximation_in_final_pass() {
    let mut m = Meta::new(env());
    let fty = arrow(nat(), nat());
    let f = m.mk_fresh_expr_mvar(fty.clone(), MVarKind::Natural);
    let lhs = app(f.clone(), [lit(0)]);
    let rhs = app(c("f"), [lit(0)]);
    assert!(unify(&mut m, &lhs, &rhs));
    m.synthesize_postponed(false).unwrap();
    assert_eq!(m.mctx.postponed().len(), 1, "no progress without the final pass");
    m.synthesize_postponed(true).unwrap();
    assert_eq!(m.instantiate_mvars(&f), c("f"));
    kcheck(&mut m, &f, &fty);
    kcheck_eq(&mut m, &lhs, &rhs);
}

#[test]
fn non_pattern_constant_approximation_in_final_pass() {
    let mut m = Meta::new(env());
    let fty = arrow(nat(), nat());
    let f = m.mk_fresh_expr_mvar(fty.clone(), MVarKind::Natural);
    let lhs = app(f.clone(), [lit(0)]);
    assert!(unify(&mut m, &lhs, &lit(5)));
    m.synthesize_postponed(true).unwrap();
    assert_eq!(m.instantiate_mvars(&f), lam("x", nat(), lit(5)));
    kcheck_eq(&mut m, &lhs, &lit(5));
}

#[test]
fn unsolvable_postponed_constraint_is_reported() {
    let mut m = Meta::new(env());
    let f = m.mk_fresh_expr_mvar(arrow(nat(), nat()), MVarKind::Natural);
    assert!(unify(&mut m, &app(f.clone(), [lit(0)]), &app(f.clone(), [lit(1)])));
    expect_stuck(m.synthesize_postponed(true));
}

#[test]
fn without_postponement_non_patterns_use_first_order_approximation() {
    let mut m = Meta::new(env());
    m.config.postpone = false;
    let fty = arrow(nat(), nat());
    let f = m.mk_fresh_expr_mvar(fty.clone(), MVarKind::Natural);
    let lhs = app(f.clone(), [lit(0)]);
    let rhs = app(c("g"), [lit(1), lit(0)]);
    unify_ok(&mut m, &lhs, &rhs);
    assert!(m.mctx.postponed().is_empty());
    assert_eq!(m.instantiate_mvars(&f), app(c("g"), [lit(1)]));
    kcheck(&mut m, &f, &fty);
}

#[test]
fn occurs_check() {
    let mut m = Meta::new(env());
    let x = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
    assert!(!unify(&mut m, &x, &app(c("f"), [x.clone()])));
    assert!(!m.mctx.is_assigned(mvar_id(&x)));
    let f = m.mk_fresh_expr_mvar(arrow(nat(), nat()), MVarKind::Natural);
    m.with_local_decl(nm("a"), BinderInfo::Default, nat(), |m, a| {
        let lhs = app(f.clone(), [a.clone()]);
        let rhs = app(c("g"), [app(f.clone(), [a.clone()]), a.clone()]);
        assert!(!unify(m, &lhs, &rhs));
    });
    assert!(!m.mctx.is_assigned(mvar_id(&f)));
    assert!(m.mctx.postponed().is_empty());
}

#[test]
fn occurs_check_is_avoided_by_reduction() {
    // ?x =?= id Nat (f ?x) fails, but ?x =?= (fun _ => 3) ?x reduces to 3.
    let mut m = Meta::new(env());
    let x = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
    let k = app(lam("y", nat(), lit(3)), [x.clone()]);
    unify_ok(&mut m, &x, &k);
    assert_eq!(m.instantiate_mvars(&x), lit(3));
}

#[test]
fn scope_check() {
    let mut m = Meta::new(env());
    let x = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
    let k = m.mk_fresh_expr_mvar(arrow(nat(), nat()), MVarKind::Natural);
    m.with_local_decl(nm("a"), BinderInfo::Default, nat(), |m, a| {
        // `a` is not in ?x's context.
        assert!(!unify(m, &x, &a));
        assert!(!unify(m, &x, &app(c("f"), [a.clone()])));
        // But it is abstracted in a pattern.
        unify_ok(m, &app(k.clone(), [a.clone()]), &app(c("f"), [a.clone()]));
        unify_ok(m, &x, &app(c("f"), [lit(0)]));
    });
    kcheck(&mut m, &x, &nat());
}

#[test]
fn let_locals_out_of_scope_are_unfolded() {
    let mut m = Meta::new(env());
    let x = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
    m.with_let_decl(nm("y"), nat(), lit(5), |m, y| {
        unify_ok(m, &x, &app(c("f"), [y.clone()]));
    });
    assert_eq!(m.instantiate_mvars(&x), app(c("f"), [lit(5)]));
    kcheck(&mut m, &x, &nat());
}

#[test]
fn context_restriction_of_inner_mvar() {
    // ?x (no locals) =?= f ?n where ?n was created with `a` in scope:
    // ?n is restricted to a fresh ?n' without `a`.
    let mut m = Meta::new(env());
    let x = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
    let n = m.with_local_decl(nm("a"), BinderInfo::Default, nat(), |m, _a| {
        let n = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
        unify_ok(m, &x, &app(c("f"), [n.clone()]));
        n
    });
    let nv = m.mctx.assignment(mvar_id(&n)).cloned().expect("?n restricted");
    let n2 = nv.as_mvar().expect("?n := ?n'");
    assert!(m.mctx.decl(n2).unwrap().lctx.is_empty());
    unify_ok(&mut m, &Expr::mvar(n2), &lit(1));
    kcheck(&mut m, &x, &nat());
    assert_eq!(m.instantiate_mvars(&x), app(c("f"), [lit(1)]));
}

#[test]
fn flex_flex_assigns_the_larger_context() {
    let mut m = Meta::new(env());
    let a = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
    m.with_local_decl(nm("z"), BinderInfo::Default, nat(), |m, _z| {
        let b = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
        unify_ok(m, &a, &b);
        assert!(m.mctx.is_assigned(mvar_id(&b)));
        assert!(!m.mctx.is_assigned(mvar_id(&a)));
        unify_ok(m, &a, &lit(2));
        kcheck(m, &b, &nat());
    });
}

#[test]
fn ill_typed_assignment_is_rejected() {
    let mut m = Meta::new(env());
    let x = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
    assert!(!unify(&mut m, &x, &nat()));
    assert!(!m.mctx.is_assigned(mvar_id(&x)));
}

#[test]
fn level_unification() {
    let mut m = Meta::with_lparams(env(), vec![nm("v")]);
    let v = Level::param(nm("v"));
    let u = m.mk_fresh_level_mvar();
    let rhs = Level::max(&Level::one(), &v);
    unify_ok(&mut m, &Expr::sort(u.clone()), &Expr::sort(rhs.clone()));
    assert_eq!(m.instantiate_level_mvars(&u), rhs);
    kcheck(&mut m, &Expr::sort(u.clone()), &Expr::sort(rhs.succ()));

    // succ ?w =?= succ (succ v)
    let w = m.mk_fresh_level_mvar();
    unify_ok(&mut m, &Expr::sort(w.succ()), &Expr::sort(v.succ().succ()));
    assert_eq!(m.instantiate_level_mvars(&w), v.succ());

    // Type ?w' =?= Prop fails; ?a =?= ?a+1 fails.
    let w2 = m.mk_fresh_level_mvar();
    assert!(!unify(&mut m, &Expr::sort(w2.succ()), &Expr::prop()));
    assert!(!unify(&mut m, &Expr::sort(w2.clone()), &Expr::sort(w2.succ())));
    assert!(m.mctx.postponed_levels().is_empty());

    // ?a =?= max ?a v  ⇒  ?a := max ?b v
    let a = m.mk_fresh_level_mvar();
    let (sa, sav) = (Expr::sort(a.clone()), Expr::sort(Level::max_core(&a, &v)));
    unify_ok(&mut m, &sa, &sav);
    let ai = m.instantiate_level_mvars(&a);
    let LevelKind::Max(w, _) = ai.kind() else { panic!("?a := max ?w v, got {ai}") };
    assert!(m.is_level_def_eq(w, &Level::zero()).unwrap());
    kcheck_eq(&mut m, &sa, &sav);

    // Equal up to commutativity, with metavariables as atoms.
    let c1 = m.mk_fresh_level_mvar();
    let (l1, l2) = (Level::max_core(&c1, &v), Level::max_core(&v, &c1));
    assert!(m.is_level_def_eq(&l1, &l2).unwrap());
    assert!(m.mctx.postponed_levels().is_empty());
    assert!(m.is_level_def_eq(&c1, &Level::zero()).unwrap());
    kcheck_eq(&mut m, &Expr::sort(l1), &Expr::sort(l2));
}

#[test]
fn level_constraints_postponed_and_solved_at_the_end() {
    let mut m = Meta::with_lparams(env(), vec![nm("v")]);
    let v = Level::param(nm("v"));
    let a = m.mk_fresh_level_mvar();
    let b = m.mk_fresh_level_mvar();
    let lhs = Expr::sort(Level::max_core(&a, &b));
    let rhs = Expr::sort(Level::max_core(&Level::one(), &v));
    assert!(unify(&mut m, &lhs, &rhs));
    assert_eq!(m.mctx.postponed_levels().len(), 1);
    assert!(m.is_level_def_eq(&a, &Level::one()).unwrap());
    assert!(m.is_level_def_eq(&b, &v).unwrap());
    m.synthesize_postponed(true).unwrap();
    kcheck_eq(&mut m, &lhs, &rhs);

    // Final-pass approximation: max ?c v =?= max 1 v ⇒ ?c := 1.
    let c1 = m.mk_fresh_level_mvar();
    let lhs = Expr::sort(Level::max_core(&c1, &v));
    assert!(unify(&mut m, &lhs, &rhs));
    m.synthesize_postponed(false).unwrap();
    assert_eq!(m.mctx.postponed_levels().len(), 1);
    m.synthesize_postponed(true).unwrap();
    assert_eq!(m.instantiate_level_mvars(&c1), Level::one());
    kcheck_eq(&mut m, &lhs, &rhs);
}

#[test]
fn delta_and_nat_offsets() {
    let mut m = Meta::new(env());
    // Nat.add 2 ?n =?= 5 (extension: numeral + stuck)
    let n = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
    unify_ok(&mut m, &add(lit(2), n.clone()), &lit(5));
    assert_eq!(m.instantiate_mvars(&n), lit(3));
    // Nat.add ?n 2 =?= 5 (offset form)
    let n = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
    unify_ok(&mut m, &add(n.clone(), lit(2)), &lit(5));
    assert_eq!(m.instantiate_mvars(&n), lit(3));
    // Nat.succ ?n =?= 5
    let n = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
    unify_ok(&mut m, &succ(n.clone()), &lit(5));
    assert_eq!(m.instantiate_mvars(&n), lit(4));
    // Nat.add ?n 3 =?= Nat.add 1 4
    let n = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
    unify_ok(&mut m, &add(n.clone(), lit(3)), &add(lit(1), lit(4)));
    assert_eq!(m.instantiate_mvars(&n), lit(2));
    // succ (succ ?n) =?= succ x
    m.with_local_decl(nm("x"), BinderInfo::Default, nat(), |m, x| {
        let n = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
        assert!(!unify(m, &succ(succ(n.clone())), &succ(x.clone())));
        let k = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
        unify_ok(m, &add(k.clone(), lit(2)), &succ(succ(x.clone())));
        assert_eq!(m.instantiate_mvars(&k), x);
    });
    // Impossible offsets.
    let n = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
    assert!(!unify(&mut m, &add(lit(7), n.clone()), &lit(5)));
    assert!(!unify(&mut m, &add(n.clone(), lit(7)), &lit(5)));
    assert!(!unify(&mut m, &succ(n.clone()), &lit(0)));
    assert!(!m.mctx.is_assigned(mvar_id(&n)));
    // Delta: id Nat ?x =?= 5
    let x = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
    unify_ok(&mut m, &app(cl("id", vec![Level::one()]), [nat(), x.clone()]), &lit(5));
    assert_eq!(m.instantiate_mvars(&x), lit(5));
    // Same head: arguments first, without unfolding.
    let y = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
    unify_ok(&mut m, &app(c("Nat.double"), [y.clone()]), &app(c("Nat.double"), [lit(3)]));
    assert_eq!(m.instantiate_mvars(&y), lit(3));
    // Closed computation.
    unify_ok(&mut m, &app(c("Nat.double"), [lit(21)]), &lit(42));
    assert!(!unify(&mut m, &app(c("Nat.double"), [lit(21)]), &lit(41)));
    assert!(m.mctx.postponed().is_empty());
}

#[test]
fn nat_stuck_problem_is_postponed() {
    let mut m = Meta::new(env());
    let n = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
    assert!(unify(&mut m, &add(n.clone(), n.clone()), &lit(4)));
    assert_eq!(m.mctx.postponed().len(), 1);
    expect_stuck(m.synthesize_postponed(true));
}

#[test]
fn literal_and_constructor_forms() {
    let mut m = Meta::new(env());
    unify_ok(&mut m, &lit(3), &succ(succ(succ(c("Nat.zero")))));
    unify_ok(&mut m, &lit(0), &c("Nat.zero"));
    assert!(!unify(&mut m, &lit(1), &c("Nat.zero")));
    let n = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
    unify_ok(&mut m, &succ(succ(n.clone())), &lit(2));
    assert_eq!(m.instantiate_mvars(&n), lit(0));
}

#[test]
fn eta() {
    let mut m = Meta::new(env());
    let f = c("f");
    let eta_f = lam("x", nat(), app(f.clone(), [Expr::bvar(0)]));
    unify_ok(&mut m, &eta_f, &f);
    unify_ok(&mut m, &f, &eta_f);
    // fun x => ?k x =?= f  ⇒  ?k := fun x => f x
    let k = m.mk_fresh_expr_mvar(arrow(nat(), nat()), MVarKind::Natural);
    let lhs = lam("x", nat(), app(k.clone(), [Expr::bvar(0)]));
    unify_ok(&mut m, &lhs, &f);
    kcheck_eq(&mut m, &k, &f);
    // fun x => ?b =?= fun y => g y 0 fails (?b cannot depend on x)…
    let b = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
    assert!(!unify(&mut m, &lam("x", nat(), b.clone()), &lam("y", nat(), app(c("g"), [Expr::bvar(0), lit(0)]))));
    // …but fun x => ?b =?= fun y => g 1 0 works.
    unify_ok(&mut m, &lam("x", nat(), b.clone()), &lam("y", nat(), app(c("g"), [lit(1), lit(0)])));
}

#[test]
fn structure_eta() {
    let mut m = Meta::new(env());
    m.with_local_decl(nm("p"), BinderInfo::Default, prod_nn(), |m, p| {
        let a = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
        let b = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
        let pair = mk_pair(a.clone(), b.clone());
        unify_ok(m, &pair, &p);
        assert_eq!(m.instantiate_mvars(&a), Expr::proj(nm("Prod"), 0, p.clone()));
        assert_eq!(m.instantiate_mvars(&b), Expr::proj(nm("Prod"), 1, p.clone()));
        let closed = mk_pair(Expr::proj(nm("Prod"), 0, p.clone()), Expr::proj(nm("Prod"), 1, p.clone()));
        unify_ok(m, &p, &closed);
        assert!(!unify(m, &p, &mk_pair(lit(0), Expr::proj(nm("Prod"), 1, p.clone()))));
    });
}

#[test]
fn unit_like_and_proof_irrelevance() {
    let mut m = Meta::new(env());
    m.with_local_decl(nm("u1"), BinderInfo::Default, c("Unit"), |m, u1| {
        unify_ok(m, &u1, &c("Unit.unit"));
        m.with_local_decl(nm("u2"), BinderInfo::Default, c("Unit"), |m, u2| {
            unify_ok(m, &u1, &u2);
        })
    });
    unify_ok(&mut m, &c("h1"), &c("h2"));
    // A proof metavariable is assigned by unification (no irrelevance shortcut).
    let h = m.mk_fresh_expr_mvar(c("p"), MVarKind::Natural);
    unify_ok(&mut m, &h, &c("h1"));
    kcheck(&mut m, &h, &c("p"));
}

#[test]
fn rollback_on_failure() {
    let mut m = Meta::new(env());
    let x = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
    let cp = m.mctx.save();
    // The first argument assigns ?x, the second fails: everything is undone.
    assert!(!unify(&mut m, &app(c("g"), [x.clone(), lit(1)]), &app(c("g"), [lit(0), lit(2)])));
    assert!(!m.mctx.is_assigned(mvar_id(&x)));
    assert!(!m.mctx.changed_since(cp));
    // Postponed constraints are rolled back too.
    let f = m.mk_fresh_expr_mvar(arrow(nat(), nat()), MVarKind::Natural);
    let cp = m.mctx.save();
    let lhs = mk_pair(app(f.clone(), [lit(0)]), lit(1));
    let rhs = mk_pair(app(c("g"), [lit(0), lit(0)]), lit(2));
    assert!(!unify(&mut m, &lhs, &rhs));
    assert!(m.mctx.postponed().is_empty());
    assert!(!m.mctx.changed_since(cp));
}

#[test]
fn save_and_restore() {
    let mut m = Meta::new(env());
    let x = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
    let u = m.mk_fresh_level_mvar();
    let cp = m.mctx.save();
    let y = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
    unify_ok(&mut m, &x, &app(c("f"), [y.clone()]));
    unify_ok(&mut m, &y, &lit(1));
    assert!(m.is_level_def_eq(&u, &Level::one()).unwrap());
    assert_eq!(m.instantiate_mvars(&x), app(c("f"), [lit(1)]));
    m.mctx.restore(cp);
    assert!(!m.mctx.is_assigned(mvar_id(&x)));
    assert!(m.mctx.decl(mvar_id(&y)).is_none());
    assert_eq!(m.instantiate_level_mvars(&u), u);
    // The context is usable again after restoring.
    unify_ok(&mut m, &x, &lit(9));
}

#[test]
fn synthetic_opaque_is_never_assigned_by_unification() {
    let mut m = Meta::new(env());
    m.config.postpone = false;
    let g = m.mk_fresh_expr_mvar(nat(), MVarKind::SyntheticOpaque);
    assert!(!unify(&mut m, &g, &lit(0)));
    assert!(!unify(&mut m, &lit(0), &g));
    // A natural metavariable is assigned to it instead.
    let n = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
    assert!(unify(&mut m, &g, &n));
    assert_eq!(m.instantiate_mvars(&n), g);
    assert!(!m.mctx.is_assigned(mvar_id(&g)));
    // With postponement, the problem is deferred and reported at the end.
    m.config.postpone = true;
    assert!(unify(&mut m, &g, &lit(0)));
    expect_stuck(m.synthesize_postponed(true));
    // A tactic may assign it explicitly.
    let mut m2 = Meta::new(env());
    let g2 = m2.mk_fresh_expr_mvar(nat(), MVarKind::SyntheticOpaque);
    m2.config.assign_synthetic_opaque = true;
    unify_ok(&mut m2, &g2, &lit(0));
}

#[test]
fn outer_depth_mvars_are_not_assignable() {
    let mut m = Meta::new(env());
    m.config.postpone = false;
    let x = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
    let r = m.with_new_mctx_depth(|m| unify(m, &x, &lit(0)));
    assert!(!r);
    unify_ok(&mut m, &x, &lit(0));
}

#[test]
fn transparency_modes() {
    let mut m = Meta::new(env());
    let idn = |e: Expr| app(cl("id", vec![Level::one()]), [nat(), e]);
    m.set_reducibility_status(nm("id"), ReducibilityStatus::Irreducible);
    assert!(!unify(&mut m, &idn(lit(5)), &lit(5)));
    assert!(m.with_transparency(Transparency::All, |m| unify(m, &idn(lit(5)), &lit(5))));
    kcheck_eq(&mut m, &idn(lit(5)), &lit(5));
    m.set_reducibility_status(nm("id"), ReducibilityStatus::Semireducible);
    unify_ok(&mut m, &idn(lit(5)), &lit(5));
    // Reducible transparency unfolds abbreviations only.
    assert_eq!(m.whnf_r(&c("MyNat")), nat());
    assert_eq!(m.whnf_r(&app(c("Nat.double"), [lit(2)])), app(c("Nat.double"), [lit(2)]));
    assert_eq!(m.whnf_d(&app(c("Nat.double"), [lit(2)])), lit(4));
    m.with_transparency(Transparency::Reducible, |m| {
        assert!(unify(m, &c("MyNat"), &nat()));
        assert!(!unify(m, &app(c("Nat.double"), [lit(2)]), &lit(4)));
    });
    m.add_instance(nm("Nat.double"));
    assert_eq!(m.with_transparency(Transparency::Instances, |m| m.whnf(&app(c("Nat.double"), [lit(2)]))), lit(4));
}

#[test]
fn binders_unify_under_fresh_locals() {
    let mut m = Meta::new(env());
    let k = m.mk_fresh_expr_mvar(arrow(nat(), nat()), MVarKind::Natural);
    let lhs = lam("x", nat(), app(k.clone(), [Expr::bvar(0)]));
    let rhs = lam("y", nat(), app(c("g"), [Expr::bvar(0), lit(0)]));
    unify_ok(&mut m, &lhs, &rhs);
    // Π with a metavariable domain.
    let d = m.mk_fresh_expr_mvar(ty0(), MVarKind::Natural);
    let p1 = pi("x", d.clone(), app(c("P"), [Expr::bvar(0)]));
    let p2 = pi("y", nat(), app(c("P"), [Expr::bvar(0)]));
    unify_ok(&mut m, &p1, &p2);
    assert_eq!(m.instantiate_mvars(&d), nat());
}

#[test]
fn kernel_check_rejects_wrong_types() {
    let mut m = Meta::new(env());
    assert!(m.kernel_check(&lit(0), Some(&Expr::prop())).is_err());
    let x = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
    assert!(matches!(m.kernel_check(&x, Some(&nat())), Err(MetaError::UnassignedMVars(_))));
}

#[test]
fn def_eq_no_assign() {
    let mut m = Meta::new(env());
    let x = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
    assert!(!m.is_def_eq_no_assign(&x, &lit(1)).unwrap());
    assert!(!m.mctx.is_assigned(mvar_id(&x)));
    assert!(m.is_def_eq_no_assign(&add(lit(1), lit(1)), &lit(2)).unwrap());
    assert!(m.is_def_eq_no_assign(&app(c("f"), [x.clone()]), &app(c("f"), [x.clone()])).unwrap());
}

#[test]
fn unification_under_let_locals() {
    // let y := 3 ⊢ ?k y =?= Nat.add y 1 is not a pattern (y is let-bound):
    // postponed, then solved by the final pass. First-order approximation
    // fails (y =?= 1), the constant approximation succeeds, with y unfolded
    // because it is not in ?k's context: ?k := fun _ => Nat.add 3 1.
    let mut m = Meta::new(env());
    let k = m.mk_fresh_expr_mvar(arrow(nat(), nat()), MVarKind::Natural);
    m.with_let_decl(nm("y"), nat(), lit(3), |m, y| {
        let lhs = app(k.clone(), [y.clone()]);
        let rhs = add(y.clone(), lit(1));
        assert!(unify(m, &lhs, &rhs));
        m.synthesize_postponed(true).unwrap();
        kcheck_eq(m, &lhs, &rhs);
        unify_ok(m, &lhs, &lit(4));
    });
    assert_eq!(m.instantiate_mvars(&k), lam("x", nat(), add(lit(3), lit(1))));
    kcheck(&mut m, &k, &arrow(nat(), nat()));
}

#[test]
fn same_constant_unifies_levels() {
    let mut m = Meta::new(env());
    let u = m.mk_fresh_level_mvar();
    let lhs = app(cl("id", vec![u.clone()]), [nat(), lit(5)]);
    let rhs = app(cl("id", vec![Level::one()]), [nat(), lit(5)]);
    unify_ok(&mut m, &lhs, &rhs);
    assert_eq!(m.instantiate_level_mvars(&u), Level::one());
    let w = m.mk_fresh_level_mvar();
    unify_ok(&mut m, &cl("List", vec![w.clone()]), &cl("List", vec![Level::zero()]));
    assert_eq!(m.instantiate_level_mvars(&w), Level::zero());
    assert!(!unify(&mut m, &cl("List", vec![Level::one()]), &cl("List", vec![Level::zero()])));
}

#[test]
fn natural_mvars_are_assigned_before_synthetic_ones() {
    let mut m = Meta::new(env());
    let s = m.mk_fresh_expr_mvar(nat(), MVarKind::Synthetic);
    let n = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
    assert!(unify(&mut m, &s, &n));
    assert!(m.mctx.is_assigned(mvar_id(&n)));
    assert!(!m.mctx.is_assigned(mvar_id(&s)));
    // A synthetic metavariable is still assignable by unification.
    unify_ok(&mut m, &s, &lit(2));
    kcheck(&mut m, &n, &nat());
    assert_eq!(m.instantiate_mvars(&n), lit(2));
}

#[test]
fn elaborate_refl_against_expected_type() {
    // `Eq.refl _ : Nat.add 2 ?n = 5`, as the elaborator would do it: the
    // implicit arguments become metavariables and the inferred type is
    // unified with the expected one.
    let mut m = Meta::new(env());
    let n = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
    let expected = app(cl("Eq", vec![Level::one()]), [nat(), add(lit(2), n.clone()), lit(5)]);
    let u = m.mk_fresh_level_mvar();
    let alpha = m.mk_fresh_expr_mvar(Expr::sort(u.clone()), MVarKind::Natural);
    let a = m.mk_fresh_expr_mvar(alpha.clone(), MVarKind::Natural);
    let refl = app(cl("Eq.refl", vec![u.clone()]), [alpha.clone(), a.clone()]);
    let inferred = m.infer_type(&refl).unwrap();
    unify_ok(&mut m, &inferred, &expected);
    m.synthesize_postponed(true).unwrap();
    assert_eq!(m.instantiate_mvars(&n), lit(3));
    assert_eq!(m.instantiate_level_mvars(&u), Level::one());
    kcheck(&mut m, &refl, &expected);
}

#[test]
fn elaborate_list_literal_with_implicit_type() {
    // [1] : List ?γ, with List.cons.{?u} ?α 1 (List.nil.{?v} ?β).
    let mut m = Meta::new(env());
    let (u, v, w) = (m.mk_fresh_level_mvar(), m.mk_fresh_level_mvar(), m.mk_fresh_level_mvar());
    let alpha = m.mk_fresh_expr_mvar(Expr::sort(u.succ()), MVarKind::Natural);
    let beta = m.mk_fresh_expr_mvar(Expr::sort(v.succ()), MVarKind::Natural);
    let gamma = m.mk_fresh_expr_mvar(Expr::sort(w.succ()), MVarKind::Natural);
    let nil = app(cl("List.nil", vec![v.clone()]), [beta.clone()]);
    let cons = app(cl("List.cons", vec![u.clone()]), [alpha.clone(), lit(1), nil.clone()]);
    // Argument types against parameter types, as an app elaborator would.
    let one_ty = m.infer_type(&lit(1)).unwrap();
    unify_ok(&mut m, &alpha, &one_ty);
    let nil_ty = m.infer_type(&nil).unwrap();
    let tail_ty = app(cl("List", vec![u.clone()]), [alpha.clone()]);
    unify_ok(&mut m, &nil_ty, &tail_ty);
    let cons_ty = m.infer_type(&cons).unwrap();
    let expected = app(cl("List", vec![w.clone()]), [gamma.clone()]);
    unify_ok(&mut m, &cons_ty, &expected);
    m.synthesize_postponed(true).unwrap();
    kcheck(&mut m, &cons, &expected);
    assert_eq!(m.instantiate_mvars(&gamma), nat());
}

#[test]
fn nat_add_offsets_agree_with_the_kernel() {
    for a in 0..6u32 {
        for k in 0..8u32 {
            let mut m = Meta::new(env());
            let n = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
            let lhs = add(lit(a), n.clone());
            let ok = unify(&mut m, &lhs, &lit(k));
            assert_eq!(ok, a <= k, "{a} + ?n =?= {k}");
            if ok {
                kcheck_eq(&mut m, &lhs, &lit(k));
            }
            let n2 = m.mk_fresh_expr_mvar(nat(), MVarKind::Natural);
            let lhs2 = add(n2.clone(), lit(a));
            let ok2 = unify(&mut m, &lhs2, &lit(k));
            assert_eq!(ok2, a <= k, "?n + {a} =?= {k}");
            if ok2 {
                kcheck_eq(&mut m, &lhs2, &lit(k));
            }
            assert!(m.mctx.postponed().is_empty());
        }
    }
}
