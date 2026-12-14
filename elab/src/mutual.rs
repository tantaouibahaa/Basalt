//! Mutual structural recursion (`mutual def f … def g … end`).
//!
//! The functions `fᵢ : (x : I) → Rᵢ x` must all recurse structurally on
//! their first argument, of the same inductive type `I`. They are compiled
//! into one auxiliary function returning all the results at once,
//!
//! ```text
//! f₁._mutual : (x : I) → PProd (R₁ x) (PProd (R₂ x) …)
//! f₁._mutual x := ⟨body₁ x, ⟨body₂ x, …⟩⟩      -- fⱼ a ↦ (f₁._mutual a).j
//! ```
//!
//! defined by ordinary structural recursion (`structural.rs`), and
//! `fᵢ x := (f₁._mutual x).i`. The definitions reduce in the kernel, so
//! `rfl` / `decide` evaluate them; `simp [f]` unfolds them on constructors
//! (the projections of the auxiliary function are folded back into calls
//! of `fⱼ`, see `State::mutual_folds`).

use crate::command::{DeclOut, decl_namespaces, generalize_levels};
use crate::diag::{EResult, ElabError};
use crate::state::State;
use crate::tactic_hook::TacticRunner;
use crate::term::Elab;
use crate::util::{beta, has_any_fvar, head_beta};
use kernel::env::{ConstantInfo, Declaration, Environment};
use kernel::{BinderInfo, Expr, ExprKind, FVarId, Level, Name};
use syntax::{Decl, DeclKind, DeclValue, Span, Term, TermKind};

pub(crate) fn elab_mutual_defs(
    env: &Environment,
    st: &State,
    tactics: Option<&dyn TacticRunner>,
    ds: &[(&Decl, Name)],
    span: Span,
) -> DeclOut {
    let mut out = DeclOut::default();
    let mut el = Elab::new(env, st);
    el.tactics = tactics;
    el.namespaces = decl_namespaces(st, ds.first().map(|(_, n)| n));
    if let Err(e) = mutual_core(&mut el, ds, span, &mut out) {
        el.report(e);
    }
    out.errors.extend(el.errors.clone());
    if !out.errors.is_empty() {
        out.decls.clear();
        out.mutual_folds.clear();
    }
    out
}

fn mutual_core(el: &mut Elab, ds: &[(&Decl, Name)], span: Span, out: &mut DeclOut) -> EResult<()> {
    if !el.env().contains(&Name::from("PProd")) {
        return Err(ElabError::new(span, "mutual recursion needs `PProd`, which is not declared"));
    }
    let mut explicit: Vec<Name> = Vec::new();
    for (d, _) in ds {
        for u in &d.univ_params {
            let n = crate::state::kname(u);
            if !explicit.contains(&n) {
                explicit.push(n);
            }
        }
        if !matches!(d.kind, DeclKind::Def | DeclKind::Abbrev) {
            return Err(ElabError::new(d.span, "only `def`s are supported in mutual recursion"));
        }
        if d.termination_by.is_some() || d.decreasing_by.is_some() || !d.where_decls.is_empty() {
            return Err(ElabError::new(d.span, "mutual recursion: `termination_by`, `decreasing_by` and `where` are not supported"));
        }
    }
    el.level_names = explicit.clone();
    // Headers.
    let mut tys = Vec::new();
    for (d, _) in ds {
        let Some(t) = &d.ty else {
            return Err(ElabError::new(d.span, "mutual recursion: the type of each function must be given"));
        };
        let len = el.meta.num_locals();
        let xs = el.elab_binders(&d.binders)?;
        let ty = el.elab_type(t)?;
        el.synthesize(true, d.span)?;
        let fty = el.meta.mk_pi_fvars(&xs, &ty).map_err(|e| el.merr(d.span, e))?;
        el.meta.pop_locals_to(len);
        let fty = el.instantiate(&fty);
        if !el.check_unsolved(&fty, d.span) {
            return Ok(());
        }
        tys.push((fty, xs.len()));
    }
    // The functions as locals.
    let len0 = el.meta.num_locals();
    let mut fs = Vec::new();
    for ((_, n), (t, _)) in ds.iter().zip(&tys) {
        let f = el.meta.push_local(n.clone(), BinderInfo::Default, t.clone());
        el.pending_consts.push((n.clone(), f.clone()));
        fs.push(f);
    }
    let r = mutual_bodies(el, ds, &tys, &fs, span, &explicit, out);
    el.pending_consts.truncate(el.pending_consts.len() - ds.len());
    el.meta.pop_locals_to(len0);
    r
}

#[allow(clippy::too_many_arguments)]
fn mutual_bodies(
    el: &mut Elab,
    ds: &[(&Decl, Name)],
    tys: &[(Expr, usize)],
    fs: &[Expr],
    span: Span,
    explicit: &[Name],
    out: &mut DeclOut,
) -> EResult<()> {
    // Bodies, as closed lambdas (over the locals `fs`).
    let mut vals = Vec::new();
    for ((d, _), (t, nb)) in ds.iter().zip(tys) {
        let len = el.meta.num_locals();
        let mut xs = Vec::new();
        let mut cur = t.clone();
        for b in d.binders.iter().flat_map(binder_names).take(*nb) {
            let w = el.whnf(&cur);
            let ExprKind::Pi(_, bi, dom, body) = w.kind() else { break };
            let x = el.meta.push_local(b, *bi, dom.clone());
            cur = body.instantiate1(&x);
            xs.push(x);
        }
        let v = match &d.value {
            DeclValue::Term(tm) => el.elab_term_ensuring(tm, Some(&cur)),
            DeclValue::Equations(alts) => el.elab_equations(alts, &cur, d.span),
            DeclValue::Where(fields) => {
                let tm = Term::new(TermKind::StructInst { base: None, fields: fields.clone() }, d.span);
                el.elab_term_ensuring(&tm, Some(&cur))
            }
            DeclValue::None => Err(ElabError::new(d.span, "`def` needs a value (`:= …`)")),
        };
        let v = match v {
            Ok(v) => v,
            Err(e) => {
                el.meta.pop_locals_to(len);
                return Err(e);
            }
        };
        el.synthesize(true, d.span)?;
        if !el.errors.is_empty() {
            el.meta.pop_locals_to(len);
            return Ok(());
        }
        let v = el.instantiate(&v);
        if !el.check_unsolved(&v, d.span) {
            el.meta.pop_locals_to(len);
            return Ok(());
        }
        let v = el.meta.mk_lambda_fvars(&xs, &v).map_err(|e| el.merr(span, e))?;
        el.meta.pop_locals_to(len);
        vals.push(v);
    }
    // The common structural argument: the first one, of a closed inductive type.
    let mut ind: Option<Expr> = None;
    let mut rs = Vec::new();
    for ((d, _), (t, _)) in ds.iter().zip(tys) {
        let w = el.whnf(t);
        let ExprKind::Pi(_, _, dom, body) = w.kind() else {
            return Err(ElabError::new(d.span, "mutual recursion: each function needs an argument to recurse on"));
        };
        let is_ind = matches!(dom.get_app_fn().as_const().and_then(|(n, _)| el.env().get(n)), Some(ConstantInfo::Inductive(_)));
        if !is_ind || dom.has_loose_bvars() {
            return Err(ElabError::new(
                d.span,
                "mutual recursion: the first argument of each function must be of an inductive type (the recursion is structural on it)",
            ));
        }
        match &ind {
            None => ind = Some(dom.clone()),
            Some(i) => {
                if !el.is_def_eq(i, dom, d.span)? {
                    return Err(ElabError::new(d.span, "mutual recursion: all functions must recurse on a first argument of the same type"));
                }
            }
        }
        rs.push(body.clone());
    }
    let ind = ind.expect("nonempty");
    let len = el.meta.num_locals();
    let x = el.meta.push_local(Name::from("x"), BinderInfo::Default, ind.clone());
    let comps: Vec<Expr> = rs.iter().map(|r| r.instantiate1(&x)).collect();
    let mut levels = Vec::new();
    for c in &comps {
        levels.push(el.get_level(c, span)?);
    }
    // P x := PProd R₁ (PProd R₂ …), with its level.
    let k = comps.len();
    let mut p_ty = comps[k - 1].clone();
    let mut p_lvl = levels[k - 1].clone();
    let mut nested = Vec::new();
    for i in (0..k - 1).rev() {
        nested.push((levels[i].clone(), p_lvl.clone(), p_ty.clone()));
        p_ty = Expr::apps(Expr::cnst(Name::from("PProd"), vec![levels[i].clone(), p_lvl.clone()]), [comps[i].clone(), p_ty]);
        p_lvl = Level::max(&Level::max(&Level::one(), &levels[i]), &p_lvl);
    }
    nested.reverse();
    let g_ty = el.meta.mk_pi_fvars(std::slice::from_ref(&x), &p_ty).map_err(|e| el.merr(span, e))?;
    let gname = ds[0].1.append(&Name::from("_mutual"));
    let g = el.meta.push_local(gname.clone(), BinderInfo::Default, g_ty.clone());
    let gid = g.as_fvar().expect("local");
    let fids: Vec<FVarId> = fs.iter().map(|f| f.as_fvar().expect("local")).collect();
    // Component j of `g a`.
    let proj = |j: usize, e: Expr| -> Expr {
        let mut e = e;
        for _ in 0..j.min(k - 1) {
            e = Expr::proj(Name::from("PProd"), 1, e);
        }
        if j < k - 1 { Expr::proj(Name::from("PProd"), 0, e) } else { e }
    };
    let mut bodies = Vec::new();
    for v in &vals {
        let b = head_beta(&beta(v, std::slice::from_ref(&x)));
        let b = replace_calls(&b, &fids, &g, &proj, &ind);
        if has_any_fvar(&b, &fids) {
            return Err(ElabError::new(span, "mutual recursion: unsupported occurrence of a function of the block"));
        }
        bodies.push(b);
    }
    let mut body = bodies[k - 1].clone();
    for i in (0..k - 1).rev() {
        let (u, v, rest_ty) = nested[i].clone();
        body = Expr::apps(
            Expr::cnst(Name::from_dotted("PProd.mk"), vec![u, v]),
            [comps[i].clone(), rest_ty, bodies[i].clone(), body],
        );
    }
    let gbody = if has_any_fvar(&body, &[gid]) {
        el.structural(&g, std::slice::from_ref(&x), &body, &p_ty, span, None).map_err(|e| {
            ElabError::new(e.span, format!("mutual recursion: {}", e.msg.replace("fail to show termination: ", "")))
        })?
    } else {
        body
    };
    let gval = el.meta.mk_lambda_fvars(std::slice::from_ref(&x), &gbody).map_err(|e| el.merr(span, e))?;
    el.meta.pop_locals_to(len);
    // fᵢ := fun x => (g x).i
    let gc = Expr::cnst(gname.clone(), Vec::new());
    let mut all_tys = vec![g_ty];
    let mut all_vals = vec![gval];
    for (i, (t, _)) in tys.iter().enumerate() {
        let v = Expr::lam(Name::from("x"), BinderInfo::Default, ind.clone(), proj(i, Expr::app(gc.clone(), Expr::bvar(0))));
        all_tys.push(t.clone());
        all_vals.push(v);
    }
    let (lparams, tys2, vals2) = generalize_levels(el, &all_tys, &all_vals, explicit);
    let lvls: Vec<Level> = lparams.iter().map(|n| Level::param(n.clone())).collect();
    let fix = |e: &Expr| {
        e.replace(&mut |s, _| match s.kind() {
            ExprKind::Const(c, _) if *c == gname => Some(Expr::cnst(c.clone(), lvls.clone())),
            _ => None,
        })
    };
    out.decls.push(Declaration::Definition {
        name: gname.clone(),
        lparams: lparams.clone(),
        ty: tys2[0].clone(),
        value: vals2[0].clone(),
        hint: None,
    });
    for (i, (_, n)) in ds.iter().enumerate() {
        out.decls.push(Declaration::Definition {
            name: n.clone(),
            lparams: lparams.clone(),
            ty: tys2[i + 1].clone(),
            value: fix(&vals2[i + 1]),
            hint: None,
        });
    }
    out.mutual_folds.push((gname, ds.iter().map(|(_, n)| n.clone()).collect()));
    Ok(())
}

fn binder_names(b: &syntax::Binder) -> Vec<Name> {
    if b.names.is_empty() {
        return vec![Name::from("inst✝")];
    }
    b.names.iter().map(crate::state::kname).collect()
}

/// Replace `fⱼ a rest…` by `(g a).j rest…` (and a bare `fⱼ` by
/// `fun x => (g x).j`).
fn replace_calls(e: &Expr, fids: &[FVarId], g: &Expr, proj: &dyn Fn(usize, Expr) -> Expr, ind: &Expr) -> Expr {
    e.replace(&mut |s, _| {
        let (h, args) = s.get_app_fn_args();
        let j = fids.iter().position(|f| h.as_fvar() == Some(*f))?;
        if args.is_empty() {
            return Some(Expr::lam(Name::from("x"), BinderInfo::Default, ind.clone(), proj(j, Expr::app(g.clone(), Expr::bvar(0)))));
        }
        let rest: Vec<Expr> = args[1..].iter().map(|a| replace_calls(a, fids, g, proj, ind)).collect();
        let a0 = replace_calls(&args[0], fids, g, proj, ind);
        Some(Expr::apps(proj(j, Expr::app(g.clone(), a0)), rest))
    })
}
