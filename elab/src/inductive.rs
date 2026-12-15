//! `inductive` (also `mutual`) and `structure` / `class` (Lean's
//! `Lean.Elab.Inductive` / `Structure`).
//!
//! The types of the block are locals while the constructors are
//! elaborated; parameters are the binders before the colon (shared by the
//! block); the constructors get them as implicit binders. The result
//! universe of a type declared `Type _` / `Sort _` (or without a type,
//! which means `Type _`) is inferred as in Lean: the least level above the
//! universes of all constructor fields (recursive occurrences excluded).
//! Any explicit universe is left to the kernel to check, as are
//! positivity and the other inductive-type rules.
//!
//! A `structure` is a one-constructor inductive (constructor `mk` unless
//! renamed) plus one projection function per field, `S.f : {ps} → (self :
//! S ps) → T := fun ps self => self.i` (kernel projections; later field
//! types mention the earlier projections). `extends B` adds a field `toB`
//! whose fields are reachable by field notation and structure instances.

use crate::command::{DeclOut, decl_namespaces, generalize_levels, used_variables};
use crate::diag::ElabError;
use crate::state::{State, StructInfo, kname, last_part};
use crate::term::Elab;
use kernel::env::{ConstantInfo, InductiveDecl, ReducibilityHint};
use kernel::level::LevelKind;
use kernel::{BinderInfo, Constructor, Declaration, Environment, Expr, ExprKind, InductiveType, Level, Name};
use syntax::{Ctor, Decl, DeclKind, Span};

/// Elaborate a block of inductive types (one, or a `mutual` block).
pub(crate) fn elab_inductives(env: &Environment, st: &State, decls: &[(&Decl, &Vec<Ctor>)], span: Span) -> DeclOut {
    let mut out = DeclOut::default();
    let names: Vec<Name> = decls.iter().map(|(d, _)| full_name(st, d)).collect();
    let mut el = Elab::new(env, st);
    el.namespaces = decl_namespaces(st, names.first());
    match elab_inductives_core(&mut el, decls, &names, span) {
        Ok(Some(d)) => out.decls.push(d),
        Ok(None) => {}
        Err(e) => el.report(e),
    }
    out.errors.extend(el.errors.clone());
    if !out.errors.is_empty() {
        out.decls.clear();
    }
    out
}

fn full_name(st: &State, d: &Decl) -> Name {
    let n = d.name.as_ref().map(kname).unwrap_or_else(|| Name::from("_anonymous"));
    let ns = st.namespace();
    if ns.is_anon() { n } else { ns.append(&n) }
}

/// A type's result sort level (after its `Π`s).
fn result_level(el: &mut Elab, ty: &Expr, span: Span) -> Result<Level, ElabError> {
    let len = el.meta.num_locals();
    let mut t = el.whnf(ty);
    while let ExprKind::Pi(n, bi, d, b) = t.kind() {
        let x = el.meta.push_local(n.clone(), *bi, d.clone());
        let b = b.instantiate1(&x);
        t = el.whnf(&b);
    }
    el.meta.pop_locals_to(len);
    match t.as_sort() {
        Some(l) => Ok(l.clone()),
        None => Err(ElabError::new(
            span,
            format!("invalid inductive type: the type must end in a sort, got\n  {}", el.pp(&t)),
        )),
    }
}

/// The default type for an inductive without one: `Type ?u`.
fn default_type(el: &mut Elab) -> Expr {
    Expr::sort(el.meta.mk_fresh_level_mvar().succ())
}

fn elab_inductives_core(
    el: &mut Elab,
    decls: &[(&Decl, &Vec<Ctor>)],
    names: &[Name],
    span: Span,
) -> Result<Option<Declaration>, ElabError> {
    let (d0, _) = decls[0];
    let explicit: Vec<Name> = d0.univ_params.iter().map(kname).collect();
    el.level_names = explicit.clone();
    el.auto_bound_levels = true;
    let vars = el.elab_binders(&el.st.scope().variables.clone())?;
    for (d, _) in &decls[1..] {
        if d.binders.len() != d0.binders.len() {
            return Err(ElabError::new(d.span, "all types of a mutual block must have the same parameters"));
        }
    }
    // The parameters and the types (auto-bound implicits become parameters).
    let (autos, (params, tys)) = el.with_auto_bound(|el| {
        let params = el.elab_binders(&d0.binders)?;
        let mut tys = Vec::new();
        for (d, _) in decls {
            let t = match &d.ty {
                Some(t) => el.elab_type(t)?,
                None => default_type(el),
            };
            result_level(el, &t, d.span)?;
            tys.push(t);
        }
        Ok((params, tys))
    })?;
    let params: Vec<Expr> = autos.into_iter().chain(params).collect();
    let mut ind_locals = Vec::new();
    for (k, t) in tys.iter().enumerate() {
        let full = el.meta.mk_pi_fvars(&params, t).map_err(|e| el.merr(span, e))?;
        let x = el.meta.push_local(names[k].clone(), BinderInfo::Default, full);
        el.pending_consts.push((names[k].clone(), x.clone()));
        ind_locals.push(x);
    }
    // The constructors.
    let mut ctor_tys: Vec<Vec<(Name, Expr, Span)>> = Vec::new();
    for (k, (_, ctors)) in decls.iter().enumerate() {
        let mut v = Vec::new();
        for c in ctors.iter() {
            let len = el.meta.num_locals();
            let r = el
                .with_auto_bound(|el| {
                    let xs = el.elab_binders(&c.binders)?;
                    let ty = match &c.ty {
                        Some(t) => el.elab_type(t)?,
                        None => Expr::apps(ind_locals[k].clone(), params.iter().cloned()),
                    };
                    Ok((xs, ty))
                })
                .and_then(|(autos, (xs, ty))| {
                    let xs: Vec<Expr> = autos.into_iter().chain(xs).collect();
                    el.meta.mk_pi_fvars(&xs, &ty).map_err(|e| el.merr(c.span, e))
                });
            el.meta.pop_locals_to(len);
            let cty = r?;
            v.push((names[k].append(&kname(&c.name)), cty, c.span));
        }
        ctor_tys.push(v);
    }
    el.synthesize(true, span)?;
    if !el.errors.is_empty() {
        return Ok(None);
    }
    // Constructor results: `I params indices`.
    for (k, cs) in ctor_tys.iter().enumerate() {
        for (cn, cty, cspan) in cs {
            let len = el.meta.num_locals();
            let mut t = el.instantiate(cty);
            while let ExprKind::Pi(n, bi, d, b) = t.kind() {
                let x = el.meta.push_local(n.clone(), *bi, d.clone());
                t = b.instantiate1(&x);
            }
            let (h, args) = t.get_app_fn_args();
            let ok = *h == ind_locals[k] && args.len() >= params.len() && args[..params.len()] == params[..];
            let shown = el.pp(&t);
            el.meta.pop_locals_to(len);
            if !ok {
                return Err(ElabError::new(
                    *cspan,
                    format!(
                        "unexpected resulting type for constructor `{cn}`: expected `{} …` applied to the parameters, got\n  {shown}",
                        names[k]
                    ),
                ));
            }
        }
    }
    // Universe inference.
    let mut field_levels = Vec::new();
    for cs in &ctor_tys {
        for (_, cty, cspan) in cs {
            field_levels.extend(collect_field_levels(el, cty, &ind_locals, *cspan)?);
        }
    }
    for t in &tys {
        let r = result_level(el, t, span)?;
        infer_universe(el, &r, &field_levels);
    }
    for (k, t) in tys.iter().enumerate() {
        if !el.check_unsolved(t, decls[k].0.span) {
            return Ok(None);
        }
    }
    for cs in &ctor_tys {
        for (_, cty, cspan) in cs {
            if !el.check_unsolved(cty, *cspan) {
                return Ok(None);
            }
        }
    }
    // Close over the parameters (and the section variables used).
    let mut all: Vec<&Expr> = tys.iter().collect();
    for cs in &ctor_tys {
        for (_, cty, _) in cs {
            all.push(cty);
        }
    }
    let used = used_variables(el, &vars, &all);
    let mut block_params = used.clone();
    block_params.extend(params.iter().cloned());
    let mut closed_tys = Vec::new();
    for t in &tys {
        let t = el.meta.mk_pi_fvars(&params, t).map_err(|e| el.merr(span, e))?;
        closed_tys.push(el.meta.mk_pi_fvars(&used, &t).map_err(|e| el.merr(span, e))?);
    }
    let mut closed_ctors: Vec<Vec<Expr>> = Vec::new();
    for cs in &ctor_tys {
        let mut v = Vec::new();
        for (_, cty, _) in cs {
            // Replace the type locals by `I used` (to be turned into the
            // constants once the universe parameters are known).
            let c = el.instantiate(cty);
            let c = el.meta.mk_pi_fvars(&params, &c).map_err(|e| el.merr(span, e))?;
            let c = el.meta.mk_pi_fvars(&used, &c).map_err(|e| el.merr(span, e))?;
            v.push(implicit_prefix(&c, block_params.len()));
        }
        closed_ctors.push(v);
    }
    let flat_ctors: Vec<Expr> = closed_ctors.iter().flatten().cloned().collect();
    let mut tys_and_ctors = closed_tys.clone();
    tys_and_ctors.extend(flat_ctors.iter().cloned());
    let (lparams, gen_, _) = generalize_levels(el, &tys_and_ctors, &[], &explicit);
    let lvls: Vec<Level> = lparams.iter().map(|n| Level::param(n.clone())).collect();
    let consts: Vec<Expr> = names.iter().map(|n| Expr::cnst(n.clone(), lvls.clone())).collect();
    let ind_ids: Vec<kernel::FVarId> = ind_locals.iter().filter_map(|x| x.as_fvar()).collect();
    // `I_k` (a local over the declared params) becomes `I_k used`.
    let replace_inds = |e: &Expr| -> Expr {
        e.replace(&mut |s, off| {
            let id = s.as_fvar()?;
            let k = ind_ids.iter().position(|x| *x == id)?;
            // `used` are bound outermost: under `off` binders, the j-th
            // used variable is BVar(off + (total - 1 - j)) — but they are
            // abstracted already, so rebuild from the binder depth.
            let _ = off;
            Some(Expr::apps(consts[k].clone(), Vec::<Expr>::new()))
        })
    };
    let mut types = Vec::new();
    let mut idx = tys.len();
    for (k, (_, ctors)) in decls.iter().enumerate() {
        let mut cs = Vec::new();
        for (j, _) in ctors.iter().enumerate() {
            let c = &gen_[idx];
            idx += 1;
            let c = apply_used(&replace_inds(c), &ind_ids, &consts, used.len());
            cs.push(Constructor { name: ctor_tys[k][j].0.clone(), ty: c });
        }
        types.push(InductiveType { name: names[k].clone(), ty: gen_[k].clone(), ctors: cs });
    }
    let np = block_params.len();
    let extra = fixed_indices(&types, np, names);
    Ok(Some(Declaration::Inductive(InductiveDecl { lparams, nparams: (np + extra) as u32, types })))
}

/// Lean's `fixedIndicesToParams`: the leading indices that every
/// constructor takes as its first binders (after the parameters), returns
/// unchanged, and passes unchanged to every recursive occurrence, become
/// parameters (so `inductive Eq : α → α → Prop | refl (a : α) : Eq a a`
/// has parameters `α` and `a`, as in Lean). The constructors keep the
/// binder infos the user wrote for them.
fn fixed_indices(types: &[InductiveType], np: usize, names: &[Name]) -> usize {
    let count_pis = |e: &Expr| {
        let mut n: usize = 0;
        let mut t = e;
        while let ExprKind::Pi(_, _, _, b) = t.kind() {
            n += 1;
            t = b;
        }
        n
    };
    let mut k = types.iter().map(|t| count_pis(&t.ty).saturating_sub(np)).min().unwrap_or(0);
    for t in types {
        for c in &t.ctors {
            let total = count_pis(&c.ty);
            if total < np {
                return 0;
            }
            let m = total - np;
            let mut concl = &c.ty;
            while let ExprKind::Pi(_, _, _, b) = concl.kind() {
                concl = b;
            }
            let args = concl.get_app_args();
            let mut j = 0;
            while j < k && j < m {
                // The conclusion's index j is the binder y_j (level np + j).
                if args.get(np + j) != Some(&Expr::bvar((m - 1 - j) as u32)) {
                    break;
                }
                if !uniform_occurrences(&c.ty, names, np + j, 0) {
                    break;
                }
                j += 1;
            }
            k = k.min(j);
        }
    }
    k
}

/// Every application of a block type in `e` (at binder depth `depth`
/// from the constructor type's root) has, at argument `pos`, the variable
/// bound at level `pos`.
fn uniform_occurrences(e: &Expr, names: &[Name], pos: usize, depth: usize) -> bool {
    match e.kind() {
        ExprKind::App(..) => {
            let (h, args) = e.get_app_fn_args();
            if let Some((n, _)) = h.as_const()
                && names.contains(n)
                && depth > pos
                && args.get(pos) != Some(&Expr::bvar((depth - 1 - pos) as u32))
            {
                return false;
            }
            let head_ok = match h.as_const() {
                Some((n, _)) if names.contains(n) => args.len() > pos,
                _ => uniform_occurrences(h, names, pos, depth),
            };
            head_ok && args.iter().all(|a| uniform_occurrences(a, names, pos, depth))
        }
        ExprKind::Const(n, _) => !names.contains(n),
        ExprKind::Pi(_, _, d, b) | ExprKind::Lam(_, _, d, b) => {
            uniform_occurrences(d, names, pos, depth) && uniform_occurrences(b, names, pos, depth + 1)
        }
        ExprKind::Let(_, t, v, b) => {
            uniform_occurrences(t, names, pos, depth)
                && uniform_occurrences(v, names, pos, depth)
                && uniform_occurrences(b, names, pos, depth + 1)
        }
        ExprKind::Proj(_, _, x) => uniform_occurrences(x, names, pos, depth),
        _ => true,
    }
}

/// In a constructor type whose first `nused` binders are the used section
/// variables, every occurrence of a block constant `I` (which stood for
/// the local `I : Π params, …`) must also be applied to those variables:
/// `I` ↦ `I v₁ … vₙ` with `vⱼ` the corresponding bound variables.
fn apply_used(e: &Expr, _ids: &[kernel::FVarId], consts: &[Expr], nused: usize) -> Expr {
    if nused == 0 {
        return e.clone();
    }
    fn go(e: &Expr, consts: &[Expr], nused: usize, depth: u32) -> Expr {
        match e.kind() {
            ExprKind::Const(..) if consts.contains(e) => {
                // Under `depth` binders; the used variables are the outermost
                // `nused` binders: BVar(depth - 1 - j) for j < nused.
                let args: Vec<Expr> = (0..nused as u32).map(|j| Expr::bvar(depth - 1 - j)).collect();
                Expr::apps(e.clone(), args)
            }
            ExprKind::App(f, a) => Expr::app(go(f, consts, nused, depth), go(a, consts, nused, depth)),
            ExprKind::Lam(n, bi, t, b) => {
                Expr::lam(n.clone(), *bi, go(t, consts, nused, depth), go(b, consts, nused, depth + 1))
            }
            ExprKind::Pi(n, bi, t, b) => {
                Expr::pi(n.clone(), *bi, go(t, consts, nused, depth), go(b, consts, nused, depth + 1))
            }
            ExprKind::Let(n, t, v, b) => Expr::let_(
                n.clone(),
                go(t, consts, nused, depth),
                go(v, consts, nused, depth),
                go(b, consts, nused, depth + 1),
            ),
            ExprKind::Proj(s, i, x) => Expr::proj(s.clone(), *i, go(x, consts, nused, depth)),
            _ => e.clone(),
        }
    }
    go(e, consts, nused, 0)
}

/// Make the first `n` `Π` binders implicit (constructor parameters),
/// keeping instance-implicit ones.
fn implicit_prefix(e: &Expr, n: usize) -> Expr {
    if n == 0 {
        return e.clone();
    }
    match e.kind() {
        ExprKind::Pi(nm, bi, d, b) => {
            let bi = if *bi == BinderInfo::InstImplicit { *bi } else { BinderInfo::Implicit };
            Expr::pi(nm.clone(), bi, d.clone(), implicit_prefix(b, n - 1))
        }
        _ => e.clone(),
    }
}

/// Universe levels of the fields of a constructor type (recursive
/// occurrences contribute only their binder domains).
fn collect_field_levels(el: &mut Elab, cty: &Expr, inds: &[Expr], span: Span) -> Result<Vec<Level>, ElabError> {
    let len = el.meta.num_locals();
    let r = (|| {
        let mut out = Vec::new();
        let mut t = el.instantiate(cty);
        while let ExprKind::Pi(n, bi, d, b) = t.kind() {
            let mut conc = el.whnf(d);
            let mut doms = Vec::new();
            let l2 = el.meta.num_locals();
            while let ExprKind::Pi(n2, bi2, d2, b2) = conc.kind() {
                doms.push(d2.clone());
                let y = el.meta.push_local(n2.clone(), *bi2, d2.clone());
                let b2 = b2.instantiate1(&y);
                conc = el.whnf(&b2);
            }
            let recursive = inds.contains(conc.get_app_fn());
            if recursive {
                // Levels of the binder domains, in their contexts.
                el.meta.pop_locals_to(l2);
                let mut c = el.whnf(d);
                while let ExprKind::Pi(n2, bi2, d2, b2) = c.kind() {
                    out.push(el.get_level(d2, span)?);
                    let y = el.meta.push_local(n2.clone(), *bi2, d2.clone());
                    let b2 = b2.instantiate1(&y);
                    c = el.whnf(&b2);
                }
            } else {
                el.meta.pop_locals_to(l2);
                out.push(el.get_level(d, span)?);
            }
            el.meta.pop_locals_to(l2);
            let x = el.meta.push_local(n.clone(), *bi, d.clone());
            t = b.instantiate1(&x);
            let _ = &doms;
        }
        Ok(out)
    })();
    el.meta.pop_locals_to(len);
    r
}

fn max_components(l: &Level, out: &mut Vec<Level>) {
    match l.kind() {
        LevelKind::Max(a, b) => {
            max_components(a, out);
            max_components(b, out);
        }
        _ => out.push(l.clone()),
    }
}

/// If the result level is `?u + k` with `?u` unassigned, assign the least
/// `?u` such that every field level is `≤ ?u + k`.
fn infer_universe(el: &mut Elab, r: &Level, fields: &[Level]) {
    let r = el.meta.instantiate_level_mvars(r);
    let (base, k) = r.offset();
    let LevelKind::MVar(u) = base.kind() else {
        return;
    };
    let u = *u;
    if el.meta.mctx.is_level_assigned(u) {
        return;
    }
    let mut acc: Option<Level> = None;
    for f in fields {
        let f = el.meta.instantiate_level_mvars(f);
        let mut comps = Vec::new();
        max_components(&f, &mut comps);
        for c in comps {
            let (b, j) = c.offset();
            if let LevelKind::MVar(m) = b.kind()
                && *m == u
            {
                continue;
            }
            let contrib = if b.is_explicit_zero() {
                if j > k { Some(Level::of_nat((j - k) as u32)) } else { None }
            } else if j >= k {
                let mut x = b.clone();
                for _ in 0..(j - k) {
                    x = x.succ();
                }
                Some(x)
            } else {
                Some(b.clone())
            };
            if let Some(c) = contrib {
                acc = Some(match acc {
                    None => c,
                    Some(a) => Level::max(&a, &c),
                });
            }
        }
    }
    el.meta.mctx.assign_level(u, acc.unwrap_or_else(Level::zero));
}

/// Elaborate a `structure` / `class`. Returns the inductive declaration
/// and, on success, the structure's metadata (projections are added by
/// the caller once the inductive is in the environment).
pub(crate) fn elab_structure(
    env: &Environment,
    st: &State,
    d: &Decl,
    name: Option<Name>,
    span: Span,
) -> (DeclOut, Option<(Name, StructInfo, bool)>) {
    let mut out = DeclOut::default();
    let Some(name) = name else {
        out.errors.push(ElabError::new(span, "structure needs a name"));
        return (out, None);
    };
    let mut el = Elab::new(env, st);
    el.namespaces = decl_namespaces(st, Some(&name));
    let r = elab_structure_core(&mut el, d, &name, span);
    let mut info = None;
    match r {
        Ok(Some((decl, si, is_class))) => {
            out.decls.push(decl);
            info = Some((name, si, is_class));
        }
        Ok(None) => {}
        Err(e) => el.report(e),
    }
    out.errors.extend(el.errors.clone());
    if !out.errors.is_empty() {
        out.decls.clear();
        info = None;
    }
    (out, info)
}

fn elab_structure_core(
    el: &mut Elab,
    d: &Decl,
    name: &Name,
    span: Span,
) -> Result<Option<(Declaration, StructInfo, bool)>, ElabError> {
    let DeclKind::Structure { is_class, extends, ctor, fields } = &d.kind else { unreachable!() };
    let explicit: Vec<Name> = d.univ_params.iter().map(kname).collect();
    el.level_names = explicit.clone();
    el.auto_bound_levels = true;
    let vars = el.elab_binders(&el.st.scope().variables.clone())?;
    if !vars.is_empty() {
        // Keep it simple: section variables are not supported in structures.
        el.meta.pop_locals_to(0);
    }
    let params = el.elab_binders(&d.binders)?;
    let ty = match &d.ty {
        Some(t) => el.elab_type(t)?,
        None => default_type(el),
    };
    let full = el.meta.mk_pi_fvars(&params, &ty).map_err(|e| el.merr(span, e))?;
    let s_local = el.meta.push_local(name.clone(), BinderInfo::Default, full);
    el.pending_consts.push((name.clone(), s_local.clone()));
    let mut field_locals = Vec::new();
    let mut field_names: Vec<Name> = Vec::new();
    let mut parents = Vec::new();
    for e in extends {
        let pty = el.elab_type(e)?;
        let w = el.whnf(&pty);
        let Some((pn, _)) = w.get_app_fn().as_const() else {
            return Err(ElabError::new(e.span, "`extends` expects a structure"));
        };
        let pn = pn.clone();
        if !el.st.structures.contains_key(&pn) {
            return Err(ElabError::new(e.span, format!("`{pn}` is not a structure")));
        }
        let fname = Name::from(format!("to{}", last_part(&pn)).as_str());
        let x = el.meta.push_local(fname.clone(), BinderInfo::Default, pty);
        // The parent's fields are in scope for the later fields.
        let mut pfields = Vec::new();
        parent_fields(el.st, &pn, &mut pfields);
        for pf in pfields {
            let v = el.elab_field_chain(
                x.clone(),
                &[crate::app::FieldLV::Name(pf.clone(), e.span)],
                Vec::new(),
                Vec::new(),
                None,
                e.span,
            )?;
            let base = el.meta.num_locals();
            el.ctx.aliases.push((pf, v, base));
        }
        field_locals.push(x);
        field_names.push(fname.clone());
        parents.push((fname, pn));
    }
    let mut defaults = Vec::new();
    for f in fields {
        if let Some(dv) = &f.default {
            if !f.binders.is_empty() {
                return Err(ElabError::new(f.span, "default values of fields with binders are not supported"));
            }
            for n in &f.names {
                defaults.push((kname(n), dv.clone()));
            }
        }
        let Some(fty_stx) = &f.ty else {
            return Err(ElabError::new(f.span, "structure fields need a type"));
        };
        for n in &f.names {
            let len = el.meta.num_locals();
            let r = (|| {
                let xs = el.elab_binders(&f.binders)?;
                let t = el.elab_type(fty_stx)?;
                el.meta.mk_pi_fvars(&xs, &t).map_err(|e| el.merr(f.span, e))
            })();
            el.meta.pop_locals_to(len);
            let t = r?;
            let fname = kname(n);
            if field_names.contains(&fname) {
                return Err(ElabError::new(n.span, format!("field `{fname}` has already been declared")));
            }
            let bi = crate::binders::binfo(f.kind);
            let x = el.meta.push_local(fname.clone(), bi, t);
            field_locals.push(x);
            field_names.push(fname);
        }
    }
    let result = Expr::apps(s_local.clone(), params.iter().cloned());
    let cty = el.meta.mk_pi_fvars(&field_locals, &result).map_err(|e| el.merr(span, e))?;
    el.synthesize(true, span)?;
    if !el.errors.is_empty() {
        return Ok(None);
    }
    let field_levels = collect_field_levels(el, &cty, std::slice::from_ref(&s_local), span)?;
    let r = result_level(el, &ty, span)?;
    infer_universe(el, &r, &field_levels);
    if !el.check_unsolved(&ty, span) || !el.check_unsolved(&cty, span) {
        return Ok(None);
    }
    let sty = el.meta.mk_pi_fvars(&params, &ty).map_err(|e| el.merr(span, e))?;
    let c = el.instantiate(&cty);
    let c = el.meta.mk_pi_fvars(&params, &c).map_err(|e| el.merr(span, e))?;
    let c = implicit_prefix(&c, params.len());
    let (lparams, gen_, _) = generalize_levels(el, &[sty, c], &[], &explicit);
    let lvls: Vec<Level> = lparams.iter().map(|n| Level::param(n.clone())).collect();
    let sconst = Expr::cnst(name.clone(), lvls);
    let sid = s_local.as_fvar().expect("local");
    let c = gen_[1].replace(&mut |s, _| {
        if s.as_fvar() == Some(sid) { Some(sconst.clone()) } else { None }
    });
    let ctor_name = name.append(&ctor.as_ref().map(kname).unwrap_or_else(|| Name::from("mk")));
    let decl = Declaration::Inductive(InductiveDecl {
        lparams,
        nparams: params.len() as u32,
        types: vec![InductiveType {
            name: name.clone(),
            ty: gen_[0].clone(),
            ctors: vec![Constructor { name: ctor_name.clone(), ty: c }],
        }],
    });
    let info = StructInfo { ctor: ctor_name, nparams: params.len(), fields: field_names, parents, defaults };
    Ok(Some((decl, info, *is_class)))
}

/// The fields of structure `s`, including those of its parents.
fn parent_fields(st: &State, s: &Name, out: &mut Vec<String>) {
    let Some(si) = st.structures.get(s) else { return };
    for (f, p) in &si.parents {
        out.push(f.to_string());
        parent_fields(st, p, out);
    }
    for f in &si.fields {
        let f = f.to_string();
        if !out.contains(&f) {
            out.push(f);
        }
    }
}

/// The projection functions of a structure already in `env`.
pub(crate) fn projections(
    env: &Environment,
    s: &Name,
    info: &StructInfo,
    is_class: bool,
) -> Result<Vec<Declaration>, String> {
    let Some(ConstantInfo::Inductive(iv)) = env.get(s) else {
        return Err(format!("`{s}` not found"));
    };
    let Some(ConstantInfo::Constructor(cv)) = env.get(&info.ctor) else {
        return Err(format!("`{}` not found", info.ctor));
    };
    let lparams = iv.cval.lparams.clone();
    let lvls: Vec<Level> = lparams.iter().map(|n| Level::param(n.clone())).collect();
    let np = iv.nparams as usize;
    let mut m = crate::meta::Meta::new(env);
    let mut out = Vec::new();
    let ctor_ty = cv.cval.ty.clone();
    let mut params = Vec::new();
    let mut t = ctor_ty;
    for _ in 0..np {
        let ExprKind::Pi(n, bi, d, b) = t.kind() else {
            return Err("bad constructor type".into());
        };
        let bi = if *bi == BinderInfo::InstImplicit { *bi } else { BinderInfo::Implicit };
        let x = m.push_local(n.clone(), bi, d.clone());
        t = b.instantiate1(&x);
        params.push(x);
    }
    let self_ty = Expr::apps(Expr::cnst(s.clone(), lvls.clone()), params.iter().cloned());
    let self_bi = if is_class { BinderInfo::InstImplicit } else { BinderInfo::Default };
    let this = m.push_local(Name::from("self"), self_bi, self_ty);
    let mut projs: Vec<Expr> = Vec::new();
    for (i, f) in info.fields.iter().enumerate() {
        let ExprKind::Pi(_, _, d, b) = t.kind() else {
            return Err("bad constructor type".into());
        };
        let fty = d.clone();
        let pname = s.append(f);
        let mut xs = params.clone();
        xs.push(this.clone());
        let ty = m.mk_pi_fvars(&xs, &fty).map_err(|e| e.to_string())?;
        let val = m.mk_lambda_fvars(&xs, &Expr::proj(s.clone(), i as u32, this.clone())).map_err(|e| e.to_string())?;
        out.push(Declaration::Definition {
            name: pname.clone(),
            lparams: lparams.clone(),
            ty,
            value: val,
            hint: Some(ReducibilityHint::Abbrev),
        });
        let papp =
            Expr::apps(Expr::cnst(pname, lvls.clone()), params.iter().cloned().chain(std::iter::once(this.clone())));
        t = b.instantiate1(&papp);
        projs.push(papp);
    }
    Ok(out)
}
