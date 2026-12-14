//! Built-in quotient types, following Lean 4's `quot.cpp`.
//!
//! ```text
//! Quot.{u}      : {α : Sort u} → (α → α → Prop) → Sort (max 1 u)
//! Quot.mk.{u}   : {α : Sort u} → (r : α → α → Prop) → α → Quot r
//! Quot.lift.{u,v} : {α : Sort u} → {r : α → α → Prop} → {β : Sort v} → (f : α → β)
//!                   → (∀ a b, r a b → f a = f b) → Quot r → β
//! Quot.ind.{u}  : {α : Sort u} → {r : α → α → Prop} → {β : Quot r → Prop}
//!                   → (∀ a, β (Quot.mk r a)) → ∀ q, β q
//! ```
//! `Quot.lift` mentions `Eq`, so `Eq` must exist with exactly Lean's shape
//! (otherwise `f a = f b` could mean something weaker). `Quot.sound` is not
//! built in: it's one of the three allowed axioms, declared by the library.

use crate::env::{ConstantInfo, ConstantVal, Environment, QuotKind, names};
use crate::error::{KResult, KernelError};
use crate::expr::{BinderInfo, Expr};
use crate::level::Level;
use crate::name::Name;
use crate::tc::TypeChecker;

fn invalid(msg: &str) -> KernelError {
    KernelError::InvalidDecl { name: names::quot(), msg: msg.into() }
}

/// `Eq.{u} : {α : Sort u} → α → α → Prop` with the single constructor
/// `Eq.refl.{u} : {α : Sort u} → (a : α) → Eq a a`, no further params.
pub(crate) fn check_eq_shape(env: &Environment) -> KResult<()> {
    let Some(ConstantInfo::Inductive(iv)) = env.get(&names::eq()) else {
        return Err(invalid("`Eq` must be declared as an inductive type before quotients"));
    };
    if iv.cval.lparams.len() != 1 || iv.ctors.len() != 1 || iv.nparams != 2 || iv.nindices != 1 || iv.all.len() != 1 {
        return Err(invalid("`Eq` does not have the expected shape"));
    }
    let u = Level::param(iv.cval.lparams[0].clone());
    let su = Expr::sort(u.clone());
    let bi = BinderInfo::Implicit;
    // Π {α : Sort u}, α → α → Prop
    let eq_ty = Expr::pi(Name::from("α"), bi, su.clone(), Expr::arrow(Expr::bvar(0), Expr::arrow(Expr::bvar(0), Expr::prop())));
    if iv.cval.ty != eq_ty {
        return Err(invalid("`Eq` has an unexpected type"));
    }
    let Some(ConstantInfo::Constructor(cv)) = env.get(&iv.ctors[0]) else {
        return Err(invalid("`Eq` constructor missing"));
    };
    // Π {α : Sort u} (a : α), @Eq.{u} α a a
    let refl_ty = Expr::pi(
        Name::from("α"),
        bi,
        su,
        Expr::pi(
            Name::from("a"),
            BinderInfo::Default,
            Expr::bvar(0),
            Expr::apps(Expr::cnst(names::eq(), vec![u]), [Expr::bvar(1), Expr::bvar(0), Expr::bvar(0)]),
        ),
    );
    if cv.cval.ty != refl_ty || cv.cval.lparams.len() != 1 {
        return Err(invalid("`Eq`'s constructor has an unexpected type"));
    }
    Ok(())
}

pub fn quot_constants(env: &Environment) -> KResult<Vec<ConstantInfo>> {
    if env.extensions().quot {
        return Err(invalid("quotients are already initialized"));
    }
    for n in [names::quot(), names::quot_mk(), names::quot_lift(), names::quot_ind()] {
        if env.contains(&n) {
            return Err(KernelError::AlreadyDeclared(n));
        }
    }
    check_eq_shape(env)?;
    let un = Name::from("u");
    let vn = Name::from("v");
    let u = Level::param(un.clone());
    let v = Level::param(vn.clone());
    let lps_u = vec![un.clone()];
    let lps_uv = vec![un.clone(), vn.clone()];
    let mut tc = TypeChecker::new(env, &lps_uv);
    let imp = BinderInfo::Implicit;
    let def = BinderInfo::Default;

    let alpha = tc.mk_local(Name::from("α"), imp, Expr::sort(u.clone()));
    let rel_ty = Expr::arrow(alpha.clone(), Expr::arrow(alpha.clone(), Expr::prop()));
    let r = tc.mk_local(Name::from("r"), def, rel_ty.clone());
    let quot_ty = tc.mk_pi(&[alpha.clone(), r.clone()], &Expr::sort(Level::max(&Level::one(), &u)));
    let quot_r = Expr::apps(Expr::cnst(names::quot(), vec![u.clone()]), [alpha.clone(), r.clone()]);
    let a = tc.mk_local(Name::from("a"), def, alpha.clone());
    let mk_ty = tc.mk_pi(&[alpha.clone(), r.clone(), a.clone()], &quot_r);

    // r implicit from here on
    let ri = tc.mk_local(Name::from("r"), imp, rel_ty);
    let quot_ri = Expr::apps(Expr::cnst(names::quot(), vec![u.clone()]), [alpha.clone(), ri.clone()]);
    let beta = tc.mk_local(Name::from("β"), imp, Expr::sort(v.clone()));
    let f = tc.mk_local(Name::from("f"), def, Expr::arrow(alpha.clone(), beta.clone()));
    let b = tc.mk_local(Name::from("b"), def, alpha.clone());
    let fa_eq_fb = Expr::apps(
        Expr::cnst(names::eq(), vec![v.clone()]),
        [beta.clone(), Expr::app(f.clone(), a.clone()), Expr::app(f.clone(), b.clone())],
    );
    let sanity = tc.mk_pi(&[a.clone(), b.clone()], &Expr::arrow(Expr::apps(ri.clone(), [a.clone(), b.clone()]), fa_eq_fb));
    let lift_ty = tc.mk_pi(
        &[alpha.clone(), ri.clone(), beta.clone(), f.clone()],
        &Expr::arrow(sanity, Expr::arrow(quot_ri.clone(), beta.clone())),
    );

    let motive = tc.mk_local(Name::from("β"), imp, Expr::arrow(quot_ri.clone(), Expr::prop()));
    let mk_a = Expr::apps(Expr::cnst(names::quot_mk(), vec![u.clone()]), [alpha.clone(), ri.clone(), a.clone()]);
    let all_quot = tc.mk_pi(std::slice::from_ref(&a), &Expr::app(motive.clone(), mk_a));
    let q = tc.mk_local(Name::from("q"), def, quot_ri);
    let ind_body = Expr::pi(Name::from("mk"), def, all_quot, tc.mk_pi(std::slice::from_ref(&q), &Expr::app(motive.clone(), q.clone())).lift_loose_bvars(0, 1));
    let ind_ty = tc.mk_pi(&[alpha, ri, motive], &ind_body);

    let mk = |n: Name, lps: &Vec<Name>, ty: Expr, kind: QuotKind| ConstantInfo::Quot {
        cval: ConstantVal { name: n, lparams: lps.clone(), ty },
        kind,
    };
    let consts = vec![
        mk(names::quot(), &lps_u, quot_ty, QuotKind::Type),
        mk(names::quot_mk(), &lps_u, mk_ty, QuotKind::Mk),
        mk(names::quot_lift(), &lps_uv, lift_ty, QuotKind::Lift),
        mk(names::quot_ind(), &lps_u, ind_ty, QuotKind::Ind),
    ];

    // Defense in depth: every generated type must be a closed, well-formed type.
    let mut env2 = env.clone();
    for c in &consts {
        crate::env::check_closed(c.name(), c.ty())?;
        let mut tc2 = TypeChecker::new(&env2, c.lparams());
        tc2.ensure_type(c.ty()).map_err(|e| invalid(&format!("internal error: generated type ill-formed: {e}")))?;
        env2.insert(c.clone())?;
    }
    Ok(consts)
}
