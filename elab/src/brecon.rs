//! `T.below` and `T.brecOn` (Lean's `mkBelow` / `mkBRecOn`), the
//! course-of-values recursor used by structural recursion on strict
//! subterms (`fib (n+2) = fib n + fib (n+1)`).
//!
//! For a non-mutual, non-nested, non-reflexive recursive inductive `T ps is`
//! whose recursor eliminates into any `Sort u`:
//!
//! ```text
//! T.below.{u} ps {motive : (is) → T ps is → Sort u} {is} (t : T ps is) : Sort (max 1 u) :=
//!   T.rec (motive := fun is t => Sort (max 1 u))
//!     (fun fields ihs => PProd (PProd (motive js₁ a₁) ih₁) (… (PProd (PProd (motive jsₖ aₖ) ihₖ) PUnit)))
//!     … is t
//! ```
//!
//! where `a₁ … aₖ : T ps jsᵢ` are the constructor's recursive fields: the
//! `below` of a value is the tuple of the motive at every strict subterm
//! (each recursive field, then recursively its own `below`). And
//!
//! ```text
//! T.brecOn.{u} ps {motive} {is} (t : T ps is)
//!     (F : (is) → (t : T ps is) → T.below ps motive is t → motive is t) : motive is t :=
//!   (T.rec (motive := fun is t => PProd (motive is t) (T.below ps motive is t))
//!     (fun fields ihs => let b := ⟨ih₁, ⟨…, ⟨ihₖ, PUnit.unit⟩⟩⟩; ⟨F js (c ps fields) b, b⟩) … is t).1
//! ```
//!
//! Each induction hypothesis `ihᵢ : PProd (motive jsᵢ aᵢ) (T.below … aᵢ)` is
//! exactly the `i`-th component of `below (c ps fields)` after unfolding, so
//! the tuple is built from the hypotheses directly. Both are definitions
//! (reducible), checked by the kernel like any other declaration, and
//! reduce by iota: `brecOn` on a constructor computes.

use crate::meta::Meta;
use crate::util::head_beta;
use kernel::env::{ConstantInfo, Declaration, Environment, ReducibilityHint};
use kernel::{BinderInfo, Expr, ExprKind, Level, Name};

/// The universe parameter of the motive, and the inductive's levels.
struct Shape {
    lparams: Vec<Name>,
    u: Level,
    one_u: Level,
    ilv: Vec<Level>,
    np: usize,
    ni: usize,
}

fn shape(env: &Environment, ind: &Name) -> Option<Shape> {
    let Some(ConstantInfo::Inductive(iv)) = env.get(ind) else { return None };
    if iv.all.len() != 1 || iv.nnested > 0 || !iv.is_rec || iv.is_reflexive {
        return None;
    }
    let Some(ConstantInfo::Recursor(rv)) = env.get(&ind.str("rec")) else { return None };
    if rv.cval.lparams.len() != iv.cval.lparams.len() + 1 {
        return None;
    }
    // `PProd.{u, v} (α : Sort u) (β : Sort v)` with `PProd.mk`, and `PUnit.{u}` with `PUnit.unit`.
    match env.get(&Name::from("PProd")) {
        Some(ConstantInfo::Inductive(p))
            if p.nparams == 2 && p.nindices == 0 && p.ctors.len() == 1 && p.cval.lparams.len() == 2 => {}
        _ => return None,
    }
    match env.get(&Name::from_dotted("PProd.mk")) {
        Some(ConstantInfo::Constructor(c)) if c.nfields == 2 => {}
        _ => return None,
    }
    match env.get(&Name::from("PUnit")) {
        Some(ConstantInfo::Inductive(p))
            if p.nparams == 0 && p.nindices == 0 && p.ctors.len() == 1 && p.cval.lparams.len() == 1 => {}
        _ => return None,
    }
    match env.get(&Name::from_dotted("PUnit.unit")) {
        Some(ConstantInfo::Constructor(c)) if c.nfields == 0 => {}
        _ => return None,
    }
    let mut k = 0;
    let uname = loop {
        let n = if k == 0 { Name::from("u") } else { Name::from(format!("u_{k}").as_str()) };
        if !iv.cval.lparams.contains(&n) {
            break n;
        }
        k += 1;
    };
    let mut lparams = vec![uname.clone()];
    lparams.extend(iv.cval.lparams.iter().cloned());
    let u = Level::param(uname);
    let one_u = Level::max(&Level::one(), &u);
    let ilv = iv.cval.lparams.iter().map(|n| Level::param(n.clone())).collect();
    Some(Shape { lparams, u, one_u, ilv, np: iv.nparams as usize, ni: iv.nindices as usize })
}

fn pprod(l1: Level, l2: Level, a: Expr, b: Expr) -> Expr {
    Expr::apps(Expr::cnst(Name::from("PProd"), vec![l1, l2]), [a, b])
}

fn punit(l: Level) -> Expr {
    Expr::cnst(Name::from("PUnit"), vec![l])
}

/// Locals for `ps`, the motive and `is`, `t` (in `m`'s context).
struct Opened {
    ps: Vec<Expr>,
    motive: Expr,
    is: Vec<Expr>,
    t: Expr,
    /// The recursor's type after the parameters, as `Π motive, rest`.
    after_params: Expr,
}

fn open(m: &mut Meta, env: &Environment, ind: &Name, sh: &Shape) -> Option<Opened> {
    let ConstantInfo::Recursor(rv) = env.get(&ind.str("rec"))? else { return None };
    let ConstantInfo::Inductive(iv) = env.get(ind)? else { return None };
    let mut lv = vec![sh.u.clone()];
    lv.extend(sh.ilv.iter().cloned());
    let mut rty = rv.cval.ty.instantiate_lparams(&rv.cval.lparams, &lv);
    let mut ps = Vec::new();
    for _ in 0..sh.np {
        let ExprKind::Pi(n, _, d, b) = rty.kind() else { return None };
        let x = m.push_local(n.clone(), BinderInfo::Implicit, d.clone());
        rty = b.instantiate1(&x);
        ps.push(x);
    }
    let after_params = rty.clone();
    let ExprKind::Pi(_, _, mty, _) = rty.kind() else { return None };
    let motive = m.push_local(Name::from("motive"), BinderInfo::Implicit, mty.clone());
    let mut ity = iv.cval.ty.instantiate_lparams(&iv.cval.lparams, &sh.ilv);
    for p in &ps {
        let ExprKind::Pi(_, _, _, b) = ity.kind() else { return None };
        ity = b.instantiate1(p);
    }
    let mut is = Vec::new();
    for _ in 0..sh.ni {
        let ExprKind::Pi(n, _, d, b) = ity.kind() else { return None };
        let x = m.push_local(n.clone(), BinderInfo::Implicit, d.clone());
        ity = b.instantiate1(&x);
        is.push(x);
    }
    let tty = Expr::apps(Expr::cnst(ind.clone(), sh.ilv.clone()), ps.iter().chain(&is).cloned());
    let t = m.push_local(Name::from("t"), BinderInfo::Default, tty);
    Some(Opened { ps, motive, is, t, after_params })
}

/// The minor premise types of the recursor for motive `mot`.
fn minor_types(after_params: &Expr, mot: &Expr, n: usize) -> Option<Vec<Expr>> {
    let ExprKind::Pi(_, _, _, b) = after_params.kind() else { return None };
    let mut rty = b.instantiate1(mot);
    let mut out = Vec::new();
    for _ in 0..n {
        let ExprKind::Pi(_, _, d, b) = rty.kind() else { return None };
        if d.has_loose_bvars() {
            return None;
        }
        out.push(d.clone());
        rty = b.clone();
    }
    Some(out)
}

fn beta_pis(d: &Expr) -> Expr {
    match d.kind() {
        ExprKind::Pi(n, bi, a, b) => Expr::pi(n.clone(), *bi, a.clone(), beta_pis(b)),
        _ => head_beta(d),
    }
}

/// Open a minor premise type: (fields, recursive fields with their
/// hypotheses, the conclusion's arguments).
#[allow(clippy::type_complexity)]
fn open_minor(m: &mut Meta, ind: &Name, nf: usize, ty: &Expr) -> Option<(Vec<Expr>, Vec<(Expr, Expr)>, Vec<Expr>)> {
    let mut ys = Vec::new();
    let mut t = ty.clone();
    while let ExprKind::Pi(n, bi, d, b) = t.kind() {
        let y = m.push_local(n.clone(), *bi, beta_pis(d));
        t = b.instantiate1(&y);
        ys.push(y);
    }
    let concl = t.get_app_args();
    let fields = ys[..nf.min(ys.len())].to_vec();
    let ihs = &ys[nf.min(ys.len())..];
    let mut rec = Vec::new();
    for a in &fields {
        let aty = m.infer_type(a).ok()?;
        if aty.get_app_fn().is_const_named(ind) {
            let ih = ihs.get(rec.len())?.clone();
            rec.push((a.clone(), ih));
        }
    }
    if rec.len() != ihs.len() {
        return None;
    }
    Some((ys, rec, concl))
}

/// `T.below` (to be added before [`brecon_decl`] is called).
pub(crate) fn below_decl(env: &Environment, ind: &Name) -> Option<Declaration> {
    let sh = shape(env, ind)?;
    if env.contains(&ind.str("below")) || env.contains(&ind.str("brecOn")) {
        return None;
    }
    let ConstantInfo::Inductive(iv) = env.get(ind)? else { return None };
    let ConstantInfo::Recursor(rv) = env.get(&ind.str("rec"))? else { return None };
    let mut m = Meta::with_lparams(env, sh.lparams.clone());
    let o = open(&mut m, env, ind, &sh)?;
    let mut gen_ = o.is.clone();
    gen_.push(o.t.clone());
    let sort = Expr::sort(sh.one_u.clone());
    let bm = m.mk_lambda_fvars(&gen_, &sort).ok()?;
    let mtys = minor_types(&o.after_params, &bm, rv.nminors as usize)?;
    let mut minors = Vec::new();
    for (c, mty) in iv.ctors.iter().zip(&mtys) {
        let ConstantInfo::Constructor(cv) = env.get(c)? else { return None };
        let len = m.num_locals();
        let (ys, rec, _) = open_minor(&mut m, ind, cv.nfields as usize, mty)?;
        let mut tuple = punit(sh.one_u.clone());
        for (a, ih) in rec.iter().rev() {
            let aty = m.infer_type(a).ok()?;
            let js = aty.get_app_args()[sh.np..].to_vec();
            let ma = Expr::apps(Expr::apps(o.motive.clone(), js), [a.clone()]);
            let comp = pprod(sh.u.clone(), sh.one_u.clone(), ma, ih.clone());
            tuple = pprod(sh.one_u.clone(), sh.one_u.clone(), comp, tuple);
        }
        let minor = m.mk_lambda_fvars(&ys, &tuple).ok()?;
        m.pop_locals_to(len);
        minors.push(minor);
    }
    let mut rl = vec![sh.one_u.succ()];
    rl.extend(sh.ilv.iter().cloned());
    let mut args = o.ps.clone();
    args.push(bm);
    args.extend(minors);
    args.extend(gen_.iter().cloned());
    let body = Expr::apps(Expr::cnst(ind.str("rec"), rl), args);
    let mut xs = o.ps.clone();
    xs.push(o.motive.clone());
    xs.extend(gen_);
    let value = m.mk_lambda_fvars(&xs, &body).ok()?;
    let ty = m.mk_pi_fvars(&xs, &sort).ok()?;
    Some(Declaration::Definition {
        name: ind.str("below"),
        lparams: sh.lparams,
        ty,
        value,
        hint: Some(ReducibilityHint::Abbrev),
    })
}

/// `T.brecOn` (`T.below` must be in `env`).
pub(crate) fn brecon_decl(env: &Environment, ind: &Name) -> Option<Declaration> {
    let sh = shape(env, ind)?;
    if !env.contains(&ind.str("below")) || env.contains(&ind.str("brecOn")) {
        return None;
    }
    let ConstantInfo::Inductive(iv) = env.get(ind)? else { return None };
    let ConstantInfo::Recursor(rv) = env.get(&ind.str("rec"))? else { return None };
    let mut m = Meta::with_lparams(env, sh.lparams.clone());
    let o = open(&mut m, env, ind, &sh)?;
    let mut blv = vec![sh.u.clone()];
    blv.extend(sh.ilv.iter().cloned());
    let below_c = Expr::cnst(ind.str("below"), blv);
    let below_app = |js: &[Expr], t: &Expr| {
        let mut a = o.ps.clone();
        a.push(o.motive.clone());
        a.extend(js.iter().cloned());
        a.push(t.clone());
        Expr::apps(below_c.clone(), a)
    };
    let motive_app = |js: &[Expr], t: &Expr| Expr::app(Expr::apps(o.motive.clone(), js.iter().cloned()), t.clone());
    // F : (is) → (t : T ps is) → T.below ps motive is t → motive is t
    let mut gen_ = o.is.clone();
    gen_.push(o.t.clone());
    let fty = m.mk_pi_fvars(&gen_, &Expr::arrow(below_app(&o.is, &o.t), motive_app(&o.is, &o.t))).ok()?;
    let f = m.push_local(Name::from("F"), BinderInfo::Default, fty);
    let gm_body = pprod(sh.u.clone(), sh.one_u.clone(), motive_app(&o.is, &o.t), below_app(&o.is, &o.t));
    let gm = m.mk_lambda_fvars(&gen_, &gm_body).ok()?;
    let mtys = minor_types(&o.after_params, &gm, rv.nminors as usize)?;
    let mut minors = Vec::new();
    for (c, mty) in iv.ctors.iter().zip(&mtys) {
        let ConstantInfo::Constructor(cv) = env.get(c)? else { return None };
        let len = m.num_locals();
        let (ys, rec, concl) = open_minor(&mut m, ind, cv.nfields as usize, mty)?;
        let (js, capp) = concl.split_at(concl.len().checked_sub(1)?);
        let capp = capp[0].clone();
        let mut b = Expr::cnst(Name::from_dotted("PUnit.unit"), vec![sh.one_u.clone()]);
        let mut bty = punit(sh.one_u.clone());
        for (_, ih) in rec.iter().rev() {
            let ihty = m.infer_type(ih).ok()?;
            b = Expr::apps(
                Expr::cnst(Name::from_dotted("PProd.mk"), vec![sh.one_u.clone(), sh.one_u.clone()]),
                [ihty.clone(), bty.clone(), ih.clone(), b],
            );
            bty = pprod(sh.one_u.clone(), sh.one_u.clone(), ihty, bty);
        }
        let fapp = Expr::apps(f.clone(), js.iter().cloned().chain([capp.clone(), b.clone()]));
        let pair = Expr::apps(
            Expr::cnst(Name::from_dotted("PProd.mk"), vec![sh.u.clone(), sh.one_u.clone()]),
            [motive_app(js, &capp), below_app(js, &capp), fapp, b],
        );
        let minor = m.mk_lambda_fvars(&ys, &pair).ok()?;
        m.pop_locals_to(len);
        minors.push(minor);
    }
    let mut rl = vec![sh.one_u.clone()];
    rl.extend(sh.ilv.iter().cloned());
    let mut args = o.ps.clone();
    args.push(gm);
    args.extend(minors);
    args.extend(gen_.iter().cloned());
    let body = Expr::proj(Name::from("PProd"), 0, Expr::apps(Expr::cnst(ind.str("rec"), rl), args));
    let mut xs = o.ps.clone();
    xs.push(o.motive.clone());
    xs.extend(gen_.iter().cloned());
    xs.push(f);
    let value = m.mk_lambda_fvars(&xs, &body).ok()?;
    let ty = m.mk_pi_fvars(&xs, &motive_app(&o.is, &o.t)).ok()?;
    Some(Declaration::Definition {
        name: ind.str("brecOn"),
        lparams: sh.lparams,
        ty,
        value,
        hint: Some(ReducibilityHint::Abbrev),
    })
}
