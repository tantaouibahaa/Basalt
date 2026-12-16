//! Well-founded recursion in `mutual` blocks (`termination_by` /
//! `decreasing_by` on the functions of a block), on `Nat` measures.
//!
//! The functions `fᵢ Aᵢ : Bᵢ` with measures `μᵢ Aᵢ : Nat` are compiled
//! together, as one well-founded recursion (`wf.rs`) whose motive is the
//! tuple of the functions' motives:
//!
//! ```text
//! C m := PProd (Π A₁, μ₁ A₁ = m → B₁) (PProd (Π A₂, μ₂ A₂ = m → B₂) …)
//! F n rec := ⟨fun A₁ h => body₁', ⟨fun A₂ h => body₂', …⟩⟩
//! fᵢ Aᵢ := (WellFounded.fix Nat.lt_wfRel C F (μᵢ Aᵢ)).i Aᵢ rfl
//! ```
//!
//! where each body is elaborated with `n : Nat` and `h : μᵢ Aᵢ = n` in
//! context, and each call `fⱼ as` becomes `(rec (μⱼ as) p).j as rfl` with
//! `p : μⱼ as < n` proved by the `decreasing_by` tactic of the function
//! the call is in (default: as for a single function). Each `fᵢ.eq_def :
//! fᵢ Aᵢ = bodyᵢ[n := μᵢ Aᵢ, h := rfl]` is proved by `WellFounded.fix_eq`.
//! As in Lean, the definitions do not reduce in the kernel (`fix` is
//! stuck on its accessibility proof); `simp [f]`, `rw [f]` and `unfold f`
//! use the equations.

use crate::command::{DeclOut, generalize_levels};
use crate::diag::{EResult, ElabError};
use crate::term::Elab;
use crate::util::{beta, has_any_fvar, head_beta};
use crate::wf::{WfCtx, WfTarget, c0, default_decreasing_tactic, eq_nat, nat, pprod_proj, refl_nat};
use kernel::env::Declaration;
use kernel::{BinderInfo, Expr, ExprKind, FVarId, Level, Name};
use syntax::{Decl, DeclKind, DeclValue, Span};

/// `Sort u` level helper: `PProd.{u, v} : Sort u → Sort v → Sort (max (max 1 u) v)`.
fn pprod_level(u: &Level, v: &Level) -> Level {
    Level::max_core(&Level::max_core(&Level::one(), u), v)
}

struct Fun {
    mu_lam: Expr,
    nargs: usize,
}

/// Open the arguments of `fᵢ`: its `nb` binders and the patterns of its
/// equations; the locals and the result type.
fn open_args(el: &mut Elab, d: &Decl, ty: &Expr, nb: usize, span: Span) -> EResult<(Vec<Expr>, Vec<Expr>, Expr)> {
    let npat = match &d.value {
        DeclValue::Equations(alts) => alts.first().and_then(|a| a.pats.first()).map_or(0, |p| p.len()),
        DeclValue::Term(_) => 0,
        _ => return Err(ElabError::new(d.span, "well-founded recursion: unsupported definition body")),
    };
    let names: Vec<Name> = d.binders.iter().flat_map(crate::mutual::binder_names).collect();
    let mut xs = Vec::new();
    let mut ys = Vec::new();
    let mut cur = ty.clone();
    for i in 0..nb + npat {
        let w = el.whnf(&cur);
        let ExprKind::Pi(nm, bi, dom, b) = w.kind() else {
            return Err(ElabError::new(span, "too many patterns"));
        };
        let name = if i < nb {
            names.get(i).cloned().unwrap_or_else(|| nm.clone())
        } else if nm.is_anon() {
            Name::from("x✝")
        } else {
            Name::from(format!("{nm}✝").as_str())
        };
        let x = el.meta.push_local(name, *bi, dom.clone());
        cur = b.instantiate1(&x);
        if i < nb { xs.push(x) } else { ys.push(x) }
    }
    Ok((xs, ys, cur))
}

/// The measure of `d` over `args`: its `termination_by`, else its first
/// `Nat` argument.
fn measure(el: &mut Elab, d: &Decl, args: &[Expr]) -> EResult<Expr> {
    if let Some(tb) = &d.termination_by {
        return el.elab_measure(tb, args);
    }
    for a in args {
        let aty = el.meta.infer_type(a).map_err(|e| el.merr(d.span, e))?;
        if el.whnf(&aty).is_const_named(&Name::from("Nat")) {
            return Ok(a.clone());
        }
    }
    Err(ElabError::new(
        d.span,
        "well-founded recursion: no `Nat` argument to use as the decreasing measure (use `termination_by`)",
    ))
}

/// Compile the block `ds` (the functions are the locals `fs`, of types
/// `tys` with `nb` binders each) by well-founded recursion.
pub(crate) fn mutual_wf(
    el: &mut Elab,
    ds: &[(&Decl, Name)],
    tys: &[(Expr, usize)],
    fs: &[Expr],
    span: Span,
    explicit: &[Name],
    out: &mut DeclOut,
) -> EResult<()> {
    for c in ["WellFounded.fix", "WellFounded.fix_eq", "Nat.lt_wfRel", "PProd", "congrArg", "Eq.subst"] {
        if !el.env().contains(&Name::from_dotted(c)) {
            return Err(ElabError::new(span, format!("well-founded recursion needs `{c}`, which is not declared")));
        }
    }
    if el.tactics.is_none() {
        return Err(ElabError::new(span, "well-founded recursion needs the tactic framework"));
    }
    for (d, _) in ds {
        if !matches!(d.kind, DeclKind::Def | DeclKind::Abbrev) {
            return Err(ElabError::new(d.span, "well-founded recursion in a `mutual` block: only `def`s are supported"));
        }
    }
    let k = ds.len();
    let len0 = el.meta.num_locals();
    let r = mutual_wf_core(el, ds, tys, fs, span, explicit, out, k);
    el.meta.pop_locals_to(len0);
    r
}

#[allow(clippy::too_many_arguments)]
fn mutual_wf_core(
    el: &mut Elab,
    ds: &[(&Decl, Name)],
    tys: &[(Expr, usize)],
    fs: &[Expr],
    span: Span,
    explicit: &[Name],
    out: &mut DeclOut,
    k: usize,
) -> EResult<()> {
    let len0 = el.meta.num_locals();
    // The motive `C m`, and each function's component `cᵢ m`.
    let m = el.meta.push_local(Name::from("m"), BinderInfo::Default, nat());
    let mut funs = Vec::new();
    let mut comps = Vec::new();
    for ((d, _), (ty, nb)) in ds.iter().zip(tys) {
        let len = el.meta.num_locals();
        let (xs, ys, b) = open_args(el, d, ty, *nb, span)?;
        let args: Vec<Expr> = xs.iter().chain(&ys).cloned().collect();
        let mu = measure(el, d, &args)?;
        let mu_lam = el.meta.mk_lambda_fvars(&args, &mu).map_err(|e| el.merr(span, e))?;
        let arrow = Expr::pi(Name::from("h"), BinderInfo::Default, eq_nat(mu, m.clone()), b);
        let c = el.meta.mk_pi_fvars(&args, &arrow).map_err(|e| el.merr(span, e))?;
        let lvl = el.get_level(&c, span)?;
        el.meta.pop_locals_to(len);
        funs.push(Fun { mu_lam, nargs: args.len() });
        comps.push((c, lvl));
    }
    // Right-nested `PProd` of the components.
    let (mut c_body, mut c_lvl) = comps.last().cloned().expect("nonempty block");
    for (c, l) in comps[..k - 1].iter().rev() {
        let pp = Expr::cnst(Name::from("PProd"), vec![l.clone(), c_lvl.clone()]);
        c_body = Expr::apps(pp, [c.clone(), c_body]);
        c_lvl = pprod_level(l, &c_lvl);
    }
    let v_level = c_lvl;
    let c_lam = el.meta.mk_lambda_fvars(std::slice::from_ref(&m), &c_body).map_err(|e| el.merr(span, e))?;
    let comp_lams: Vec<(Expr, Level)> = comps
        .iter()
        .map(|(c, l)| Ok((el.meta.mk_lambda_fvars(std::slice::from_ref(&m), c).map_err(|e| el.merr(span, e))?, l.clone())))
        .collect::<EResult<_>>()?;
    el.meta.pop_locals_to(len0);

    // `n`, `rec : Π m, m < n → C m`, and the bodies.
    let nat_lt = |a: Expr, b: Expr| Expr::apps(c0("Nat.lt"), [a, b]);
    let n = el.meta.push_local(Name::from("n✝"), BinderInfo::Default, nat());
    let rec_ty = Expr::pi(
        Name::from("m"),
        BinderInfo::Default,
        nat(),
        Expr::arrow(nat_lt(Expr::bvar(0), n.clone()), head_beta(&Expr::app(c_lam.clone(), Expr::bvar(0)))),
    );
    let rec = el.meta.push_local(Name::from("rec✝"), BinderInfo::Default, rec_ty);
    let fids: Vec<FVarId> = fs.iter().map(|f| f.as_fvar().expect("local")).collect();
    let mut fvals = Vec::new();
    let mut rhss = Vec::new();
    for (i, ((d, _), (ty, nb))) in ds.iter().zip(tys).enumerate() {
        let len = el.meta.num_locals();
        let (xs, ys, b) = open_args(el, d, ty, *nb, span)?;
        let args: Vec<Expr> = xs.iter().chain(&ys).cloned().collect();
        let mu = head_beta(&beta(&funs[i].mu_lam, &args));
        let h = el.meta.push_local(Name::from("h✝"), BinderInfo::Default, eq_nat(mu.clone(), n.clone()));
        let nerr = el.errors.len();
        let body = match &d.value {
            DeclValue::Equations(alts) => el.match_core(ys.clone(), alts, b.clone(), d.span)?,
            DeclValue::Term(t) => el.elab_term_ensuring(t, Some(&b))?,
            _ => unreachable!("checked in open_args"),
        };
        el.synthesize(true, d.span)?;
        if el.errors.len() > nerr {
            return Err(el.errors[nerr].clone());
        }
        let body = el.instantiate(&body);
        let tactics = match &d.decreasing_by {
            Some(t) => t.clone(),
            None => default_decreasing_tactic().ok_or_else(|| ElabError::new(span, "internal: default tactic"))?,
        };
        let targets = funs
            .iter()
            .enumerate()
            .map(|(j, f)| WfTarget { f: fids[j], nargs: f.nargs, mu_lam: f.mu_lam.clone(), proj: Some((j, k)) })
            .collect();
        let mut cx = WfCtx {
            targets,
            rec: rec.clone(),
            n: n.clone(),
            tactics,
            user_tactic: d.decreasing_by.is_some(),
            span: d.span,
        };
        let body2 = el.wf_replace(&mut cx, &body)?;
        let body2 = el.instantiate(&body2);
        if has_any_fvar(&body2, &fids) {
            return Err(ElabError::new(
                d.span,
                "unsupported recursive occurrence (recursive calls must be applied to all arguments)",
            ));
        }
        let mut lam_args = args.clone();
        lam_args.push(h.clone());
        fvals.push(el.meta.mk_lambda_fvars(&lam_args, &body2).map_err(|e| el.merr(span, e))?);
        // The right-hand side of `fᵢ.eq_def`, over `args` (calls to the
        // `fⱼ` as locals).
        let nh = el.meta.mk_lambda_fvars(&[n.clone(), h.clone()], &body).map_err(|e| el.merr(span, e))?;
        let rhs = head_beta(&beta(&nh, &[mu.clone(), refl_nat(mu)]));
        let rhs = el.meta.mk_lambda_fvars(&args, &rhs).map_err(|e| el.merr(span, e))?;
        rhss.push(rhs);
        el.meta.pop_locals_to(len);
    }
    // `F := fun n rec => ⟨F₁, ⟨F₂, …⟩⟩`.
    let comp_at_n: Vec<(Expr, Level)> = comp_lams.iter().map(|(c, l)| (head_beta(&Expr::app(c.clone(), n.clone())), l.clone())).collect();
    let (mut pack, mut pack_ty, mut pack_lvl) = {
        let (c, l) = comp_at_n.last().cloned().expect("nonempty");
        (fvals.last().cloned().expect("nonempty"), c, l)
    };
    for i in (0..k - 1).rev() {
        let (c, l) = &comp_at_n[i];
        let mk = Expr::cnst(Name::from_dotted("PProd.mk"), vec![l.clone(), pack_lvl.clone()]);
        pack = Expr::apps(mk, [c.clone(), pack_ty.clone(), fvals[i].clone(), pack]);
        pack_ty = Expr::apps(Expr::cnst(Name::from("PProd"), vec![l.clone(), pack_lvl.clone()]), [c.clone(), pack_ty]);
        pack_lvl = pprod_level(l, &pack_lvl);
    }
    let ff = el.meta.mk_lambda_fvars(&[n.clone(), rec.clone()], &pack).map_err(|e| el.merr(span, e))?;
    el.meta.pop_locals_to(len0);

    // The values `fᵢ := fun Aᵢ => (fix … (μᵢ Aᵢ)).i Aᵢ rfl` and the proofs
    // of the equations.
    let hwf = c0("Nat.lt_wfRel");
    let fix_args = |x: Expr| [nat(), c_lam.clone(), c0("Nat.lt"), hwf.clone(), ff.clone(), x];
    let fix_at = |x: Expr| Expr::apps(Expr::cnst(Name::from_dotted("WellFounded.fix"), vec![Level::one(), v_level.clone()]), fix_args(x));
    let mut values = Vec::new();
    let mut stmts = Vec::new();
    let mut proofs = Vec::new();
    for (i, ((d, _), (ty, nb))) in ds.iter().zip(tys).enumerate() {
        let len = el.meta.num_locals();
        let (xs, ys, b) = open_args(el, d, ty, *nb, span)?;
        let args: Vec<Expr> = xs.iter().chain(&ys).cloned().collect();
        let mu = head_beta(&beta(&funs[i].mu_lam, &args));
        let apply = |t: Expr| Expr::app(Expr::apps(pprod_proj(t, i, k), args.iter().cloned()), refl_nat(mu.clone()));
        let val = apply(fix_at(mu.clone()));
        values.push(el.meta.mk_lambda_fvars(&args, &val).map_err(|e| el.merr(span, e))?);
        // fᵢ.eq_def : Π Aᵢ, fᵢ Aᵢ = rhsᵢ, by `congrArg (fun t => t.i Aᵢ rfl) (fix_eq …)`.
        let b_lvl = el.get_level(&b, span)?;
        let lhs = Expr::apps(fs[i].clone(), args.iter().cloned());
        let rhs = head_beta(&beta(&rhss[i], &args));
        let eq = Expr::apps(Expr::cnst(Name::from("Eq"), vec![b_lvl.clone()]), [b.clone(), lhs, rhs]);
        stmts.push(el.meta.mk_pi_fvars(&args, &eq).map_err(|e| el.merr(span, e))?);
        let lam_y = Expr::lam(
            Name::from("y"),
            BinderInfo::Default,
            nat(),
            Expr::lam(Name::from("x✝"), BinderInfo::Default, nat_lt(Expr::bvar(0), mu.clone()), fix_at(Expr::bvar(1))),
        );
        let fix_eq = Expr::apps(
            Expr::cnst(Name::from_dotted("WellFounded.fix_eq"), vec![Level::one(), v_level.clone()]),
            fix_args(mu.clone()),
        );
        let c_mu = head_beta(&Expr::app(c_lam.clone(), mu.clone()));
        let t = el.meta.push_local(Name::from("t"), BinderInfo::Default, c_mu.clone());
        let fun_t = el.meta.mk_lambda_fvars(std::slice::from_ref(&t), &apply(t.clone())).map_err(|e| el.merr(span, e))?;
        el.meta.pop_locals_to(len + args.len());
        let a1 = fix_at(mu.clone());
        let a2 = Expr::apps(ff.clone(), [mu.clone(), lam_y]);
        let pf = Expr::apps(
            Expr::cnst(Name::from("congrArg"), vec![v_level.clone(), b_lvl]),
            [c_mu, b.clone(), a1, a2, fun_t, fix_eq],
        );
        proofs.push(el.meta.mk_lambda_fvars(&args, &pf).map_err(|e| el.merr(span, e))?);
        el.meta.pop_locals_to(len);
    }

    // Declarations: the functions, then their equations (with the locals
    // `fⱼ` replaced by the constants).
    let consts: Vec<Expr> = ds.iter().map(|(_, n)| Expr::cnst(n.clone(), Vec::new())).collect();
    let to_consts = |e: &Expr| {
        e.replace(&mut |s, _| s.as_fvar().and_then(|x| fids.iter().position(|f| *f == x)).map(|j| consts[j].clone()))
    };
    let mut all_tys: Vec<Expr> = tys.iter().map(|(t, _)| el.instantiate(t)).collect();
    all_tys.extend(stmts.iter().map(|s| to_consts(&el.instantiate(s))));
    let mut all_vals: Vec<Expr> = values.iter().map(|v| to_consts(&el.instantiate(v))).collect();
    all_vals.extend(proofs.iter().map(|p| to_consts(&el.instantiate(p))));
    let (lparams, tys2, vals2) = generalize_levels(el, &all_tys, &all_vals, explicit);
    let lvls: Vec<Level> = lparams.iter().map(|n| Level::param(n.clone())).collect();
    let names: Vec<Name> = ds.iter().map(|(_, n)| n.clone()).collect();
    let fix_lvls = |e: &Expr| {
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
    for (j, (_, n)) in ds.iter().enumerate() {
        out.decls.push(Declaration::Definition {
            name: n.clone(),
            lparams: lparams.clone(),
            ty: tys2[j].clone(),
            value: vals2[j].clone(),
            hint: None,
        });
    }
    for (j, (_, n)) in ds.iter().enumerate() {
        let eqn = n.append(&Name::from("eq_def"));
        out.decls.push(Declaration::Theorem {
            name: eqn.clone(),
            lparams: lparams.clone(),
            ty: fix_lvls(&tys2[k + j]),
            value: fix_lvls(&vals2[k + j]),
        });
        out.eqns.push((n.clone(), eqn));
    }
    Ok(())
}
