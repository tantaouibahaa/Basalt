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
        if !matches!(d.kind, DeclKind::Def | DeclKind::Abbrev | DeclKind::Theorem | DeclKind::Lemma) {
            return Err(ElabError::new(d.span, "only `def`s and `theorem`s are supported in mutual recursion"));
        }
        if !d.where_decls.is_empty() {
            return Err(ElabError::new(d.span, "mutual recursion: `where` is not supported"));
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
    // `termination_by` / `decreasing_by` on any function: well-founded
    // recursion for the whole block (`mutual_wf.rs`).
    let wf = ds.iter().any(|(d, _)| d.termination_by.is_some() || d.decreasing_by.is_some());
    let r = if wf {
        crate::mutual_wf::mutual_wf(el, ds, &tys, &fs, span, &explicit, out)
    } else {
        mutual_bodies(el, ds, &tys, &fs, span, &explicit, out)
    };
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
    // As in Lean, the block is split into strongly connected components of
    // its call graph, compiled callees first (the other functions stay
    // locals until the end).
    let len_b = el.meta.num_locals();
    let fn_tys: Vec<Expr> = tys.iter().map(|(t, _)| t.clone()).collect();
    let fids: Vec<FVarId> = fs.iter().map(|f| f.as_fvar().expect("local")).collect();
    let comps = crate::mutual_block::sccs(&vals, &fids);
    if comps.len() > 1 {
        let r = split_block(el, ds, &fn_tys, fs, &vals, &comps, explicit, out, span);
        el.meta.pop_locals_to(len_b);
        return r;
    }
    // Structural recursion over a mutual or nested block (`mutual_block.rs`).
    if let Some((values, opened)) = el.block_structural(fs, &fn_tys, &vals, span)? {
        let opened: Vec<Option<crate::mutual_block::Opened>> = opened.into_iter().map(Some).collect();
        let r = finish_block(el, ds, &fn_tys, fs, &values, &opened, explicit, out, span);
        el.meta.pop_locals_to(len_b);
        return r;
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
    for (i, (d, n)) in ds.iter().enumerate() {
        out.decls.push(mk_decl(d, n.clone(), lparams.clone(), tys2[i + 1].clone(), fix(&vals2[i + 1])));
    }
    out.mutual_folds.push((gname, ds.iter().map(|(_, n)| n.clone()).collect()));
    Ok(())
}

fn mk_decl(d: &Decl, name: Name, lparams: Vec<Name>, ty: Expr, value: Expr) -> Declaration {
    match d.kind {
        DeclKind::Theorem | DeclKind::Lemma => Declaration::Theorem { name, lparams, ty, value },
        _ => Declaration::Definition { name, lparams, ty, value, hint: None },
    }
}

/// A block whose call graph has several components: each is compiled on
/// its own (by structural recursion over a mutual or nested block, by
/// single-function structural recursion, or not at all if it is not
/// recursive), callees first.
#[allow(clippy::too_many_arguments)]
fn split_block(
    el: &mut Elab,
    ds: &[(&Decl, Name)],
    tys: &[Expr],
    fs: &[Expr],
    vals: &[Expr],
    comps: &[Vec<usize>],
    explicit: &[Name],
    out: &mut DeclOut,
    span: Span,
) -> EResult<()> {
    let n = fs.len();
    let fids: Vec<FVarId> = fs.iter().map(|f| f.as_fvar().expect("local")).collect();
    let mut values: Vec<Option<Expr>> = vec![None; n];
    let mut opened: Vec<Option<crate::mutual_block::Opened>> = (0..n).map(|_| None).collect();
    let mut order = Vec::new();
    for c in comps {
        order.extend(c.iter().copied());
        let cf: Vec<FVarId> = c.iter().map(|j| fids[*j]).collect();
        if c.len() == 1 && !has_any_fvar(&vals[c[0]], &cf) {
            values[c[0]] = Some(vals[c[0]].clone());
            continue;
        }
        let cfs: Vec<Expr> = c.iter().map(|j| fs[*j].clone()).collect();
        let ctys: Vec<Expr> = c.iter().map(|j| tys[*j].clone()).collect();
        let cvals: Vec<Expr> = c.iter().map(|j| vals[*j].clone()).collect();
        if let Some((vs, os)) = el.block_structural(&cfs, &ctys, &cvals, span)? {
            for ((j, v), o) in c.iter().zip(vs).zip(os) {
                values[*j] = Some(v);
                opened[*j] = Some(o);
            }
            continue;
        }
        if c.len() > 1 {
            return Err(ElabError::new(
                span,
                "mutual recursion: a group of functions calling each other must recurse on the same type, or on types of one mutual or nested block",
            ));
        }
        let j = c[0];
        let arity = crate::mutual_block::call_arity(&cvals, fids[j]);
        let o = el.open_fn(&tys[j], &vals[j], arity, &[]);
        el.brecon_used = false;
        let body = el.structural(&fs[j], &o.args, &o.body, &o.result, ds[j].0.span, None)?;
        values[j] = Some(el.meta.mk_lambda_fvars(&o.args, &body).map_err(|e| el.merr(span, e))?);
        if el.brecon_used {
            opened[j] = Some(o);
        }
    }
    // Declarations in dependency order.
    let ds2: Vec<(&Decl, Name)> = order.iter().map(|j| ds[*j].clone()).collect();
    let tys2: Vec<Expr> = order.iter().map(|j| tys[*j].clone()).collect();
    let fs2: Vec<Expr> = order.iter().map(|j| fs[*j].clone()).collect();
    let values2: Vec<Expr> = order.iter().map(|j| values[*j].clone().expect("compiled")).collect();
    let mut opened2 = Vec::new();
    for j in &order {
        opened2.push(opened[*j].take());
    }
    finish_block(el, &ds2, &tys2, &fs2, &values2, &opened2, explicit, out, span)
}

/// The declarations of a block compiled by `Elab::block_structural`, and the
/// unfolding equations `fⱼ.eq_def : ∀ args, fⱼ args = body` of its
/// definitions (proved once they are declared, see
/// `Frontend::prove_eq_jobs`).
#[allow(clippy::too_many_arguments)]
fn finish_block(
    el: &mut Elab,
    ds: &[(&Decl, Name)],
    tys: &[Expr],
    fs: &[Expr],
    values: &[Expr],
    opened: &[Option<crate::mutual_block::Opened>],
    explicit: &[Name],
    out: &mut DeclOut,
    span: Span,
) -> EResult<()> {
    let fids: Vec<FVarId> = fs.iter().map(|f| f.as_fvar().expect("local")).collect();
    let consts: Vec<Expr> = ds.iter().map(|(_, n)| Expr::cnst(n.clone(), Vec::new())).collect();
    let to_consts = |e: &Expr| {
        e.replace(&mut |s, _| s.as_fvar().and_then(|x| fids.iter().position(|f| *f == x)).map(|j| consts[j].clone()))
    };
    // The functions of other components are still locals in the values.
    let values: Vec<Expr> = values.iter().map(|v| to_consts(&el.instantiate(v))).collect();
    let values = &values[..];
    let mut stmts = Vec::new();
    for (j, o) in opened.iter().enumerate() {
        let Some(o) = o else { continue };
        if matches!(ds[j].0.kind, DeclKind::Theorem | DeclKind::Lemma) {
            continue;
        }
        let result = el.instantiate(&o.result);
        let Ok(lvl) = el.meta.get_level(&result) else { continue };
        let lvl = el.meta.instantiate_level_mvars(&lvl);
        let lhs = Expr::apps(fs[j].clone(), o.args.iter().cloned());
        let body = el.instantiate(&o.body);
        let eq = Expr::apps(Expr::cnst(Name::from("Eq"), vec![lvl]), [result, lhs, body]);
        let Ok(stmt) = el.meta.mk_pi_fvars(&o.args, &eq) else { continue };
        stmts.push((j, to_consts(&stmt)));
    }
    let mut all_tys: Vec<Expr> = tys.to_vec();
    all_tys.extend(stmts.iter().map(|(_, s)| s.clone()));
    let (lparams, tys2, vals2) = generalize_levels(el, &all_tys, values, explicit);
    let lvls: Vec<Level> = lparams.iter().map(|n| Level::param(n.clone())).collect();
    let names: Vec<Name> = ds.iter().map(|(_, n)| n.clone()).collect();
    let fix = |e: &Expr| {
        e.replace(&mut |s, _| match s.kind() {
            ExprKind::Const(c, _) if names.contains(c) => Some(Expr::cnst(c.clone(), lvls.clone())),
            _ => None,
        })
    };
    for e in tys2.iter().chain(&vals2) {
        if crate::util::has_expr_mvar(e) || e.has_mvar() {
            return Err(ElabError::new(span, "internal: metavariables left after elaboration"));
        }
    }
    for (j, (d, n)) in ds.iter().enumerate() {
        out.decls.push(mk_decl(d, n.clone(), lparams.clone(), tys2[j].clone(), vals2[j].clone()));
    }
    for (k, (j, _)) in stmts.iter().enumerate() {
        let stmt = fix(&tys2[ds.len() + k]);
        if crate::util::has_expr_mvar(&stmt) || stmt.has_mvar() {
            continue;
        }
        let n = &names[*j];
        out.eq_jobs.push((n.clone(), n.append(&Name::from("eq_def")), lparams.clone(), stmt));
    }
    Ok(())
}

pub(crate) fn binder_names(b: &syntax::Binder) -> Vec<Name> {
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
