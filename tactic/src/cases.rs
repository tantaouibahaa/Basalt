//! Elimination tactics: `cases`, `induction`, `rcases`/`obtain`, `subst`,
//! `injection` and `contradiction`.
//!
//! **`cases`/`induction`** (Lean's `Lean.Meta.Tactic.Cases`/`Induction`,
//! simplified). For a major premise `h : I ps is` in goal `Γ ⊢ G`:
//! 1. indices that are distinct local variables (not occurring in the
//!    parameters) are abstracted directly; any other index `t` is
//!    generalized: the motive gets a fresh `j` and an equation `j = t`
//!    (only for `cases`; `induction` requires variable indices);
//! 2. the hypotheses depending on `h` or on the index variables, plus the
//!    `generalizing` ones, are reverted: `G' := Π deps, G`;
//! 3. the motive is `fun js h' => Π (eqs), G'[is := js, h := h']` and the
//!    goal is assigned `I.rec ps motive ?m₁ … ?mₙ is h (Eq.refl t)… deps`;
//! 4. each minor premise `?mₖ` (in the context without `h`, the index
//!    variables and the reverted hypotheses) gets its fields and induction
//!    hypotheses introduced, then the equations are solved one by one
//!    (`unify_eq`: delete `a = a`, substitute a variable, injection on equal
//!    constructors, close the goal on different constructors), and the
//!    reverted hypotheses are re-introduced with their names.
//!
//! **Mutual and nested types.** Their recursors have a motive per type of
//! the block (and per nested occurrence). `cases` (and injection, no
//! confusion, `rcases`) makes the other motives the constant `PUnit` and
//! their minor premises `fun … => PUnit.unit`, as Lean's `casesOn` does.
//! `induction` needs the other motives: `induction h using I.rec
//! (motive_2 := M)` (Lean 4's form; plain `induction h` is rejected, as in
//! Lean), with a case per minor premise of the recursor.
//!
//! Injection and "no confusion" are derived on the fly from the recursor
//! (no `noConfusion` declarations needed): for `c as = c bs` the `i`-th
//! field equation is `congrArg (fun x => I.rec … (fun fields => fieldᵢ) … x) h`,
//! and for `c₁ … = c₂ …` the proof of `False` is
//! `Eq.mp (congrArg (fun x => I.rec (motive := fun _ => Prop) … x) h) True.intro`
//! with the minor premise of `c₁` returning `True` and the others `False`.

use crate::core::kname;
use crate::raw::RPat;
use crate::tacm::{TacM, c0, err, inaccessible};
use elab::util::{const_minor, const_motive, has_any_fvar, rec_layout};
use elab::{EResult, LocalContext};
use kernel::env::{ConstantInfo, InductiveVal, RecursorVal};
use kernel::expr::MVarId;
use kernel::{BinderInfo, Expr, ExprKind, FVarId, Level, Name};
use num_traits::Zero;
use std::sync::Arc;
use syntax::{InductionAlt, InductionKind, Term, TermKind};

/// Nested case splits tried by `contradiction` on hypotheses of indexed
/// families (Lean's `Contradiction.Config.searchFuel`).
const CONTRADICTION_SEARCH_FUEL: usize = 16;

/// One goal produced by an elimination.
#[derive(Clone, Debug)]
pub struct CaseGoal {
    pub ctor: Name,
    /// `None` if the case was closed (contradictory equations).
    pub goal: Option<MVarId>,
    /// The introduced fields (and induction hypotheses).
    pub fields: Vec<FVarId>,
    /// Which of the (remaining) fields are explicit.
    pub explicit: Vec<bool>,
}

/// Beta-reduce every redex whose head is a lambda.
pub fn beta_all(e: &Expr) -> Expr {
    match e.kind() {
        ExprKind::App(..) => {
            let (f, args) = e.get_app_fn_args();
            let args: Vec<Expr> = args.iter().map(beta_all).collect();
            let f2 = beta_all(f);
            if f2.is_lambda() {
                beta_all(&elab::util::beta(&f2, &args))
            } else {
                Expr::apps(f2, args)
            }
        }
        ExprKind::Lam(n, bi, t, b) => Expr::lam(n.clone(), *bi, beta_all(t), beta_all(b)),
        ExprKind::Pi(n, bi, t, b) => Expr::pi(n.clone(), *bi, beta_all(t), beta_all(b)),
        ExprKind::Let(n, t, v, b) => Expr::let_(n.clone(), beta_all(t), beta_all(v), beta_all(b)),
        ExprKind::Proj(s, i, x) => Expr::proj(s.clone(), *i, beta_all(x)),
        _ => e.clone(),
    }
}

/// Replace the locals `xs` by `vs` in `e`.
pub fn replace_fvars(e: &Expr, xs: &[FVarId], vs: &[Expr]) -> Expr {
    e.abstract_fvars(xs).instantiate_rev(vs)
}

impl<'e, 'a> TacM<'e, 'a> {
    /// For each field of the constructor: is its binder explicit?
    pub fn ctor_field_explicit(&self, cv: &kernel::env::ConstructorVal) -> Vec<bool> {
        let mut t = cv.cval.ty.clone();
        let mut out = Vec::new();
        let mut i = 0;
        while let ExprKind::Pi(_, bi, _, b) = t.kind() {
            if i >= cv.nparams as usize {
                out.push(*bi == BinderInfo::Default);
            }
            i += 1;
            t = b.clone();
        }
        out.truncate(cv.nfields as usize);
        out
    }

    pub fn recursor(&self, iv: &InductiveVal) -> EResult<RecursorVal> {
        let rn = iv.cval.name.str("rec");
        match self.env().get(&rn) {
            Some(ConstantInfo::Recursor(rv)) => Ok(rv.clone()),
            _ => err(self.span, format!("`{rn}` not found")),
        }
    }

    /// Levels of `I.rec` for a motive of level `motive_level`.
    pub fn rec_levels(&self, iv: &InductiveVal, rv: &RecursorVal, ls: &[Level], motive_level: &Level) -> EResult<Vec<Level>> {
        if rv.cval.lparams.len() == iv.cval.lparams.len() + 1 {
            let mut v = vec![motive_level.clone()];
            v.extend(ls.iter().cloned());
            Ok(v)
        } else if motive_level.is_zero() {
            Ok(ls.to_vec())
        } else {
            err(
                self.span,
                format!("`{}` is a proposition: it can only be eliminated into `Prop`", iv.cval.name),
            )
        }
    }

    /// `I.rec.{ls} ps motive minors…` with the minor premises computed by
    /// `minor(k, minor_type, n_binders)` for the constructors `k` of `I`;
    /// `n_binders` is the number of fields plus induction hypotheses of
    /// constructor `k`. For a mutual or nested `I`, the motives of the other
    /// types are constant (`PUnit`) and so are their minor premises, as in
    /// Lean's `casesOn`. Must run in the context where `ps` and `motive`
    /// live.
    pub fn mk_rec_app(
        &mut self,
        rv: &RecursorVal,
        rec_ls: &[Level],
        ps: &[Expr],
        motive: &Expr,
        minor: &mut dyn FnMut(&mut Self, usize, Expr, usize) -> EResult<Expr>,
    ) -> EResult<Expr> {
        let Some(layout) = rec_layout(rv) else { return err(self.span, "bad recursor type") };
        let mut motives = vec![None; rv.nmotives as usize];
        motives[layout.own] = Some(motive.clone());
        let mut own_idx = Vec::new();
        let mut k = 0;
        for (j, _) in &layout.minors {
            own_idx.push((*j == layout.own).then(|| {
                k += 1;
                k - 1
            }));
        }
        self.mk_rec_app_multi(rv, rec_ls, ps, &motives, &mut |tm, m, mt, n| {
            minor(tm, own_idx[m].expect("a minor premise of the major's type"), mt, n)
        })
    }

    /// `I.rec.{ls} ps motives… minors…` for a recursor with any number of
    /// motives: `motives[j] = None` makes motive `j` the constant `PUnit`
    /// and its minor premises `fun … => PUnit.unit`; the other minor
    /// premises (index `m` in the recursor) are `minor(m, minor_type,
    /// n_binders)`.
    pub fn mk_rec_app_multi(
        &mut self,
        rv: &RecursorVal,
        rec_ls: &[Level],
        ps: &[Expr],
        motives: &[Option<Expr>],
        minor: &mut dyn FnMut(&mut Self, usize, Expr, usize) -> EResult<Expr>,
    ) -> EResult<Expr> {
        let Some(layout) = rec_layout(rv) else { return err(self.span, "bad recursor type") };
        let mut ty = rv.cval.ty.instantiate_lparams(&rv.cval.lparams, rec_ls);
        let mut head = Expr::cnst(rv.cval.name.clone(), rec_ls.to_vec());
        for p in ps {
            let ExprKind::Pi(_, _, _, b) = ty.kind() else { return err(self.span, "bad recursor type") };
            ty = b.instantiate1(p);
            head = Expr::app(head, p.clone());
        }
        // Count binders with opaque motives first.
        let len = self.el.meta.num_locals();
        let mut tm_ = ty.clone();
        let mut tr = ty;
        for j in 0..rv.nmotives as usize {
            let (ExprKind::Pi(_, _, _, bm), ExprKind::Pi(_, _, d, b)) = (tm_.kind(), tr.kind()) else {
                self.el.meta.pop_locals_to(len);
                return err(self.span, "bad recursor type");
            };
            let mv = match motives.get(j).cloned().flatten() {
                Some(m) => m,
                None => match const_motive(d) {
                    Some(m) => m,
                    None => {
                        self.el.meta.pop_locals_to(len);
                        return err(self.span, "bad recursor type");
                    }
                },
            };
            let mfv = self.el.meta.push_local(Name::from("motive✝"), BinderInfo::Default, Expr::prop());
            let (nb, nbm) = (b.instantiate1(&mv), bm.instantiate1(&mfv));
            head = Expr::app(head, mv);
            tr = nb;
            tm_ = nbm;
        }
        let r = (|| {
            for (k, (owner, _)) in layout.minors.iter().enumerate() {
                let (ExprKind::Pi(_, _, dm, bm), ExprKind::Pi(_, _, d, b)) = (tm_.kind(), tr.kind()) else {
                    return err(self.span, "bad recursor type");
                };
                let mut n = 0;
                let mut t = dm.clone();
                while let ExprKind::Pi(_, _, _, b2) = t.kind() {
                    n += 1;
                    t = b2.clone();
                }
                let mt = beta_all(d);
                let v = if motives.get(*owner).is_some_and(|m| m.is_some()) {
                    minor(self, k, mt, n)?
                } else {
                    match const_minor(&mt, n) {
                        Some(v) => v,
                        None => return err(self.span, "bad recursor type"),
                    }
                };
                head = Expr::app(head, v.clone());
                let (nb, nbm) = (b.instantiate1(&v), bm.instantiate1(&v));
                tr = nb;
                tm_ = nbm;
            }
            Ok(head)
        })();
        self.el.meta.pop_locals_to(len);
        r
    }

    /// Generalize the term `e` in goal `g`: a new local `x` replaces every
    /// occurrence of `e`.
    pub fn generalize_term(&mut self, g: MVarId, e: &Expr, name: Name) -> EResult<(FVarId, MVarId)> {
        if let Some(x) = e.as_fvar() {
            return Ok((x, g));
        }
        let target = self.goal_type(g)?;
        let lctx = self.goal_lctx(g)?;
        let ng = self.in_lctx(lctx.clone(), |tm| {
            let ety = tm.infer(e)?;
            let abst = tm.kabstract(&target, e)?;
            let new_ty = Expr::pi(name.clone(), BinderInfo::Default, ety, abst);
            let ng = tm.mk_goal(lctx.clone(), new_ty, tm.goal_tag(g));
            tm.assign(g, Expr::app(Expr::mvar(ng), e.clone()));
            Ok(ng)
        })?;
        self.intro1(ng, Some(name))
    }

    /// `cases h : e`: a new local `x` replaces every occurrence of `e` in
    /// the goal, with `h : e = x`. Returns `x` and the new goal.
    pub fn generalize_term_eq(&mut self, g: MVarId, e: &Expr, name: Name, hname: Name) -> EResult<(FVarId, MVarId)> {
        let target = self.goal_type(g)?;
        let lctx = self.goal_lctx(g)?;
        let ng = self.in_lctx(lctx.clone(), |tm| {
            let ety = tm.infer(e)?;
            let u = tm.get_level(&ety)?;
            let abst = if let Some(x) = e.as_fvar() { target.abstract_fvars(&[x]) } else { tm.kabstract(&target, e)? };
            // Abstracting may break typing (a term whose type mentions `e`
            // through a hypothesis); then `e` stays in the goal and only `h`
            // records it.
            let motive = tm.instantiate(&Expr::lam(name.clone(), BinderInfo::Default, ety.clone(), abst.clone()));
            let abst = if !elab::util::has_expr_mvar(&motive)
                && let Err(elab::MetaError::Kernel(
                    kernel::KernelError::AppTypeMismatch { .. }
                    | kernel::KernelError::LetTypeMismatch { .. }
                    | kernel::KernelError::TypeExpected { .. }
                    | kernel::KernelError::FunctionExpected { .. },
                )) = tm.el.meta.kernel_check(&motive, None)
            {
                target.lift_loose_bvars(0, 1)
            } else {
                abst
            };
            // `∀ x, e = x → G[x]`
            let eq = Expr::apps(Expr::cnst(Name::from("Eq"), vec![u.clone()]), [ety.clone(), e.clone(), Expr::bvar(0)]);
            let body = Expr::pi(hname.clone(), BinderInfo::Default, eq, abst.lift_loose_bvars(0, 1));
            let new_ty = Expr::pi(name.clone(), BinderInfo::Default, ety.clone(), body);
            let ng = tm.mk_goal(lctx.clone(), new_ty, tm.goal_tag(g));
            let refl = Expr::apps(Expr::cnst(Name::from("Eq.refl"), vec![u]), [ety, e.clone()]);
            tm.assign(g, Expr::apps(Expr::mvar(ng), [e.clone(), refl]));
            Ok(ng)
        })?;
        let (x, ng) = self.intro1(ng, Some(name))?;
        let (_, ng) = self.intro1(ng, Some(hname))?;
        Ok((x, ng))
    }

    /// The core elimination; see the module docs. `names(k)` gives the
    /// user names for the fields (and, for `induction`, the induction
    /// hypotheses) of constructor `k`.
    pub fn eliminate(
        &mut self,
        g: MVarId,
        major: FVarId,
        induction: bool,
        generalizing: &[FVarId],
        names: &dyn Fn(usize) -> Vec<Option<Name>>,
    ) -> EResult<Vec<CaseGoal>> {
        self.eliminate_with(g, major, induction, generalizing, &[], names)
    }

    /// [`Self::eliminate`] with the motives of the other types of a mutual
    /// or nested block given (`induction h using I.rec (motive_2 := M)`, by
    /// the recursor's motive names). Then there is a case for every minor
    /// premise of the recursor, in its order (`names(k)` for the `k`-th),
    /// and the cases of the other types prove their motive; otherwise
    /// (`cases`) the other motives are constant and there is a case per
    /// constructor of the major's type.
    pub fn eliminate_with(
        &mut self,
        g: MVarId,
        major: FVarId,
        induction: bool,
        generalizing: &[FVarId],
        user_motives: &[(Name, &Term)],
        names: &dyn Fn(usize) -> Vec<Option<Name>>,
    ) -> EResult<Vec<CaseGoal>> {
        let lctx = self.goal_lctx(g)?;
        let target = self.goal_type(g)?;
        let Some(mdecl) = lctx.get(major).cloned() else {
            return err(self.span, "unknown major premise");
        };
        if mdecl.is_let() {
            return err(self.span, format!("cannot eliminate the let-bound `{}`", mdecl.name));
        }
        let mty = self.instantiate(&mdecl.ty);
        let ind = self.in_lctx(lctx.clone(), |tm| Ok(tm.inductive_app(&mty)))?;
        let Some((iv, ls, args)) = ind else {
            let p = self.pp_g(g, &mty);
            return err(self.span, format!("`{}` is not of an inductive type\n  {} : {p}", mdecl.name, mdecl.name));
        };
        let rv = self.recursor(&iv)?;
        let Some(layout) = rec_layout(&rv) else { return err(self.span, "unsupported recursor") };
        // The motives given by the user, by index.
        let mut given: Vec<Option<&Term>> = vec![None; rv.nmotives as usize];
        for (n, t) in user_motives {
            let Some(j) = layout.motive_names.iter().position(|m| m == n) else {
                let ms: Vec<String> = layout.motive_names.iter().map(|m| format!("`{m}`")).collect();
                return err(t.span, format!("`{}` has no motive `{n}` (its motives: {})", rv.cval.name, ms.join(", ")));
            };
            if j == layout.own {
                return err(t.span, format!("the motive `{n}` (of the major premise) is computed from the goal"));
            }
            given[j] = Some(*t);
        }
        if induction && rv.nmotives > 1 {
            let missing: Vec<String> = (0..rv.nmotives as usize)
                .filter(|j| *j != layout.own && given[*j].is_none())
                .map(|j| format!("({} := …)", layout.motive_names[j]))
                .collect();
            if !missing.is_empty() {
                let what = if iv.all.len() > 1 { "mutually inductive" } else { "a nested inductive type" };
                return err(
                    self.span,
                    format!(
                        "induction: `{}` is {what}: give the motives of the other types, \
                         `induction {} using {} {}`, or use `cases`",
                        iv.cval.name,
                        mdecl.name,
                        rv.cval.name,
                        missing.join(" ")
                    ),
                );
            }
        }
        let np = iv.nparams as usize;
        let ni = iv.nindices as usize;
        let ps = args[..np].to_vec();
        let idx = args[np..np + ni].to_vec();
        // Variable indices.
        let mut var_idx: Vec<Option<FVarId>> = Vec::new();
        for (i, t) in idx.iter().enumerate() {
            let ok = match t.as_fvar() {
                Some(x) => {
                    let is_let = lctx.get(x).is_none_or(|d| d.is_let());
                    let in_ps = ps.iter().any(|p| has_any_fvar(p, &[x]));
                    let dup = idx.iter().enumerate().any(|(j, u)| j != i && has_any_fvar(u, &[x]));
                    let earlier = var_idx.contains(&Some(x));
                    !is_let && !in_ps && !dup && !earlier && x != major
                }
                None => false,
            };
            var_idx.push(if ok { t.as_fvar() } else { None });
        }
        if induction && var_idx.iter().any(|v| v.is_none()) {
            let p = self.pp_g(g, &mty);
            return err(
                self.span,
                format!("induction: the indices of the major premise must be distinct variables\n  {} : {p}", mdecl.name),
            );
        }
        let mut elim: Vec<FVarId> = var_idx.iter().flatten().copied().collect();
        elim.push(major);
        let mut revert_from = elim.clone();
        revert_from.extend(generalizing.iter().copied());
        let deps: Vec<FVarId> =
            self.dependents(&lctx, &revert_from).into_iter().filter(|x| !elim.contains(x)).collect();
        let (deps, aux) = self.split_aux(deps, &target)?;
        let has_eqs = var_idx.iter().any(|v| v.is_none());
        let dep_names: Vec<Name> = crate::tacm::reintro_names(&lctx, &deps);
        let base_lctx = {
            let mut rm = elim.clone();
            rm.extend(deps.iter().copied());
            rm.extend(aux.iter().copied());
            Arc::new(lctx.without(&rm))
        };
        let (value, minors) = self.in_lctx(lctx.clone(), |tm| {
            let dep_e: Vec<Expr> = deps.iter().map(|x| Expr::fvar(*x)).collect();
            let t0 = tm.el.meta.mk_pi_fvars(&dep_e, &target).map_err(|e| tm.el.merr(tm.span, e))?;
            if has_eqs && has_any_fvar(&t0, &[major]) {
                return err(
                    tm.span,
                    "cases: the goal depends on the major premise, whose indices are not variables (not supported)",
                );
            }
            // Fresh index locals and major.
            let len = tm.el.meta.num_locals();
            let ity = iv.cval.ty.instantiate_lparams(&iv.cval.lparams, &ls);
            let mut t = ity;
            for p in &ps {
                let w = tm.whnf(&t);
                let ExprKind::Pi(_, _, _, b) = w.kind() else { return err(tm.span, "bad inductive type") };
                t = b.instantiate1(p);
            }
            let mut js = Vec::new();
            for i in 0..ni {
                let w = tm.whnf(&t);
                let ExprKind::Pi(n, _, d, b) = w.kind() else { return err(tm.span, "bad inductive type") };
                let j = tm.el.meta.push_local(n.clone(), BinderInfo::Default, d.clone());
                if var_idx[i].is_none() {
                    // homogeneous equation only
                    let it = tm.infer(&idx[i])?;
                    if !tm.is_def_eq(&it, d)? {
                        tm.el.meta.pop_locals_to(len);
                        return err(tm.span, "cases: dependent index types are not supported");
                    }
                }
                t = b.instantiate1(&j);
                js.push(j);
            }
            let hty = Expr::apps(Expr::cnst(iv.cval.name.clone(), ls.clone()), ps.iter().chain(js.iter()).cloned());
            let h2 = tm.el.meta.push_local(mdecl.name.clone(), BinderInfo::Default, hty);
            let mut from: Vec<FVarId> = Vec::new();
            let mut to: Vec<Expr> = Vec::new();
            for (i, v) in var_idx.iter().enumerate() {
                if let Some(x) = v {
                    from.push(*x);
                    to.push(js[i].clone());
                }
            }
            from.push(major);
            to.push(h2.clone());
            let mut t1 = replace_fvars(&t0, &from, &to);
            for i in (0..ni).rev() {
                if var_idx[i].is_none() {
                    let it = tm.infer(&js[i])?;
                    let u = tm.get_level(&it)?;
                    let eq = Expr::apps(Expr::cnst(Name::from("Eq"), vec![u]), [it, js[i].clone(), idx[i].clone()]);
                    t1 = Expr::pi(Name::from("h✝"), BinderInfo::Default, eq, t1);
                }
            }
            let mut xs = js.clone();
            xs.push(h2.clone());
            let motive_level = tm.get_level(&t1)?;
            let motive = tm.el.meta.mk_lambda_fvars(&xs, &t1).map_err(|e| tm.el.merr(tm.span, e))?;
            tm.el.meta.pop_locals_to(len);
            let rec_ls = tm.rec_levels(&iv, &rv, &ls, &motive_level)?;
            // The other motives, elaborated against their types (in the
            // context without the major premise and what depends on it).
            let mut motives: Vec<Option<Expr>> = vec![None; rv.nmotives as usize];
            motives[layout.own] = Some(motive.clone());
            if given.iter().any(|t| t.is_some()) {
                let mut rty = rv.cval.ty.instantiate_lparams(&rv.cval.lparams, &rec_ls);
                for p in &ps {
                    let ExprKind::Pi(_, _, _, b) = rty.kind() else { return err(tm.span, "bad recursor type") };
                    rty = b.instantiate1(p);
                }
                let mut removed = elim.clone();
                removed.extend(deps.iter().copied());
                removed.extend(aux.iter().copied());
                for (j, t) in given.iter().enumerate() {
                    let ExprKind::Pi(_, _, d, b) = rty.kind() else { return err(tm.span, "bad recursor type") };
                    // Motive types depend on the parameters only.
                    let d = d.clone();
                    rty = b.instantiate1(&Expr::sort(Level::zero()));
                    let Some(t) = t else { continue };
                    let e = tm.in_lctx(base_lctx.clone(), |tm| tm.elab_here(t, Some(&d)))?;
                    let e = tm.instantiate(&e);
                    if elab::util::has_expr_mvar(&e) || has_any_fvar(&e, &removed) {
                        let p = tm.el.pp(&e);
                        return err(
                            t.span,
                            format!("the motive `{}` must not mention the eliminated variables or contain holes\n  {p}", layout.motive_names[j]),
                        );
                    }
                    motives[j] = Some(e);
                }
            }
            let mut minors: Vec<(MVarId, usize, usize)> = Vec::new();
            let minor_ctors: Vec<Name> = layout.minors.iter().map(|(_, c)| c.clone()).collect();
            let rec = tm.mk_rec_app_multi(&rv, &rec_ls, &ps, &motives, &mut |tm, k, mt, n| {
                let tag = Some(Name::anon().str(&elab::state::last_part(&minor_ctors[k])));
                let m = tm.mk_goal(base_lctx.clone(), mt, tag);
                minors.push((m, n, k));
                Ok(Expr::mvar(m))
            })?;
            let mut v = Expr::apps(rec, idx.iter().cloned());
            v = Expr::app(v, Expr::fvar(major));
            for i in 0..ni {
                if var_idx[i].is_none() {
                    let it = tm.infer(&idx[i])?;
                    let u = tm.get_level(&it)?;
                    v = Expr::app(v, Expr::apps(Expr::cnst(Name::from("Eq.refl"), vec![u]), [it, idx[i].clone()]));
                }
            }
            v = Expr::apps(v, dep_e);
            Ok((v, minors))
        })?;
        self.assign(g, value);
        let n_eqs = var_idx.iter().filter(|v| v.is_none()).count();
        let mut out = Vec::new();
        for (k, (m, nb, mi)) in minors.into_iter().enumerate() {
            let (owner, ctor) = layout.minors[mi].clone();
            let own = owner == layout.own;
            let cv = self.ctor_val(&ctor).expect("ctor");
            let nf = cv.nfields as usize;
            let user = names(k);
            // Binder names of the minor premise.
            let mt = self.goal_type(m)?;
            let mut bnames = Vec::new();
            let mut t = mt.clone();
            for _ in 0..nb {
                if let ExprKind::Pi(n, _, _, b) = t.kind() {
                    bnames.push(n.clone());
                    t = b.clone();
                }
            }
            // User names go to the explicit fields (then the induction
            // hypotheses); implicit fields get inaccessible names.
            let explicit = self.ctor_field_explicit(&cv);
            let mut ns: Vec<Option<Name>> = Vec::new();
            let mut ui = 0;
            for (i, bn) in bnames.iter().enumerate() {
                let is_explicit = if i < nf { explicit.get(i).copied().unwrap_or(true) } else { induction };
                let given = if is_explicit {
                    ui += 1;
                    user.get(ui - 1).cloned().flatten()
                } else {
                    None
                };
                ns.push(Some(given.unwrap_or_else(|| inaccessible(bn))));
            }
            let (xs, mut cg) = self.intro_n(m, &ns)?;
            if !induction {
                for x in xs[nf..].iter().rev() {
                    cg = self.try_clear(cg, *x);
                }
            }
            let fields: Vec<FVarId> = if induction { xs.clone() } else { xs[..nf.min(xs.len())].to_vec() };
            let mut open = Some(cg);
            // The equations and reverted hypotheses are in the major's motive.
            let (n_eqs, dep_names) = if own { (n_eqs, &dep_names[..]) } else { (0, &[][..]) };
            for _ in 0..n_eqs {
                let Some(gq) = open else { break };
                let (e, gq) = self.intro1(gq, Some(Name::from("h✝")))?;
                open = self.unify_eq(gq, e)?;
            }
            if let Some(gq) = open {
                let ns: Vec<Option<Name>> = dep_names.iter().map(|n| Some(n.clone())).collect();
                let (_, gq) = self.intro_n(gq, &ns)?;
                open = Some(gq);
            }
            // Fields may have been substituted away by the equations, or
            // reverted and reintroduced (same name, new local).
            let mut fs = Vec::new();
            let mut ex = Vec::new();
            if let Some(gq) = open {
                let l = self.goal_lctx(gq)?;
                for (i, x) in fields.iter().enumerate() {
                    let e = explicit.get(i).copied().unwrap_or(true);
                    if l.contains(*x) {
                        fs.push(*x);
                        ex.push(e);
                    } else if let Some(n) = ns.get(i).cloned().flatten()
                        && let Some(d) = l.decls().iter().rev().find(|d| d.name == n)
                    {
                        fs.push(d.fvar);
                        ex.push(e);
                    }
                }
            }
            out.push(CaseGoal { ctor, goal: open, fields: fs, explicit: ex });
        }
        Ok(out)
    }

    // ------------------------------------------------------------------
    // Equations

    /// Solve the equation hypothesis `h : a = b` in `g` (see the module
    /// docs). Returns the remaining goal, or `None` if it was closed.
    pub fn unify_eq(&mut self, g: MVarId, h: FVarId) -> EResult<Option<MVarId>> {
        let lctx = self.goal_lctx(g)?;
        let Some(d) = lctx.get(h).cloned() else { return Ok(Some(g)) };
        let ty = self.instantiate(&d.ty);
        let ty = self.in_lctx(lctx.clone(), |tm| Ok(tm.whnf_r(&ty)))?;
        let (f, args) = ty.get_app_fn_args();
        if !f.is_const_named(&Name::from("Eq")) || args.len() != 3 {
            return Ok(Some(g));
        }
        let (a, b) = (args[1].clone(), args[2].clone());
        let same = self.in_lctx(lctx.clone(), |tm| tm.el.meta.is_def_eq_no_assign(&a, &b).map_err(|e| tm.el.merr(tm.span, e)))?;
        if same {
            return Ok(Some(self.try_clear(g, h)));
        }
        let is_var = |e: &Expr, other: &Expr| -> bool {
            e.as_fvar().is_some_and(|x| lctx.get(x).is_some_and(|d| !d.is_let()) && !has_any_fvar(other, &[x]))
        };
        if is_var(&b, &a) {
            return self.subst_core(g, h, true).map(Some);
        }
        if is_var(&a, &b) {
            return self.subst_core(g, h, false).map(Some);
        }
        // Constructor applications.
        let evals = elab::depth::open_nat_evals();
        let ca = self.in_lctx(lctx.clone(), |tm| Ok(tm.ctor_app(&a)))?;
        let cb = self.in_lctx(lctx.clone(), |tm| Ok(tm.ctor_app(&b)))?;
        // Found with arithmetic on terms with locals, which the kernels
        // would redo in unary (DESIGN.md §9a): close the sides first, if
        // possible (see below).
        if elab::depth::open_nat_evals() != evals
            && let Some(t2) = self.in_lctx(lctx.clone(), |tm| Ok(tm.close_consts(&ty)))?
        {
            let (h2, g2) = self.replace_hyp(g, h, t2, Expr::fvar(h))?;
            return self.unify_eq(g2, h2);
        }
        if let (Some((c1, _, _)), Some((c2, _, _))) = (&ca, &cb) {
            if c1.cval.name != c2.cval.name {
                let pf = self.in_lctx(lctx.clone(), |tm| tm.discriminate(&Expr::fvar(h), &a, &b))?;
                self.close_with_false(g, pf)?;
                return Ok(None);
            }
            let (eqs, g2) = self.injection_core(g, h, &[])?;
            let mut open = Some(g2);
            // The new equations are the last hypotheses; solve them in order.
            for e in eqs {
                let Some(gq) = open else { break };
                let l = self.goal_lctx(gq)?;
                if !l.contains(e) {
                    continue;
                }
                open = self.unify_eq(gq, e)?;
            }
            return Ok(open);
        }
        // Literals.
        let evals = elab::depth::open_nat_evals();
        let na = self.in_lctx(lctx.clone(), |tm| Ok(tm.el.meta.whnf(&a)))?;
        let nb = self.in_lctx(lctx.clone(), |tm| Ok(tm.el.meta.whnf(&b)))?;
        if elab::depth::open_nat_evals() != evals
            && let Some(t2) = self.in_lctx(lctx.clone(), |tm| Ok(tm.close_consts(&ty)))?
        {
            let (h2, g2) = self.replace_hyp(g, h, t2, Expr::fvar(h))?;
            return self.unify_eq(g2, h2);
        }
        if let (Some(x), Some(y)) = (lit(&na), lit(&nb))
            && x != y
        {
            let pf = self.in_lctx(lctx.clone(), |tm| tm.nat_lit_ne(&Expr::fvar(h), &a, &b))?;
            self.close_with_false(g, pf)?;
            return Ok(None);
        }
        // Sides that mention locals only where it does not matter
        // (`bitsVal (pageLo ⟨true, x⟩) &&& 1 = 0`, where `pageLo` ignores
        // `x`): close them (`decide.rs`), so that they evaluate with big
        // integers, and try again on the equivalent hypothesis.
        if a.has_fvar() || b.has_fvar() {
            let closed = self.in_lctx(lctx.clone(), |tm| Ok(tm.close_consts(&ty)))?;
            if let Some(t2) = closed {
                let (h2, g2) = self.replace_hyp(g, h, t2, Expr::fvar(h))?;
                return self.unify_eq(g2, h2);
            }
        }
        let (pa, pb) = (self.pp_g(g, &a), self.pp_g(g, &b));
        err(self.span, format!("dependent elimination failed, failed to solve equation\n  {pa} = {pb}"))
    }

    /// `h : a = b` with `b` (if `rhs_var`) or `a` a local variable not
    /// occurring on the other side: substitute it everywhere.
    pub fn subst_core(&mut self, g: MVarId, h: FVarId, rhs_var: bool) -> EResult<MVarId> {
        let lctx = self.goal_lctx(g)?;
        let target = self.goal_type(g)?;
        let hd = lctx.get(h).cloned().expect("hyp");
        let hty = self.in_lctx(lctx.clone(), |tm| Ok(tm.whnf_r(&hd.ty)))?;
        let args = hty.get_app_args();
        let eq_lvls: Vec<Level> = hty.get_app_fn().as_const().map(|(_, l)| l.to_vec()).unwrap_or_default();
        let (alpha, a, b) = (args[0].clone(), args[1].clone(), args[2].clone());
        let (val, var) = if rhs_var { (a, b) } else { (b, a) };
        let x = var.as_fvar().expect("variable");
        let deps: Vec<FVarId> = self.dependents(&lctx, &[x, h]).into_iter().filter(|y| *y != x && *y != h).collect();
        let (deps, aux) = self.split_aux(deps, &target)?;
        let dep_names: Vec<Name> = crate::tacm::reintro_names(&lctx, &deps);
        let base = {
            let mut rm = vec![x, h];
            rm.extend(deps.iter().copied());
            rm.extend(aux.iter().copied());
            Arc::new(lctx.without(&rm))
        };
        let tag = self.goal_tag(g);
        let m = self.in_lctx(lctx.clone(), |tm| {
            let dep_e: Vec<Expr> = deps.iter().map(|y| Expr::fvar(*y)).collect();
            let t0 = tm.el.meta.mk_pi_fvars(&dep_e, &target).map_err(|e| tm.el.merr(tm.span, e))?;
            let len = tm.el.meta.num_locals();
            let x2 = tm.el.meta.push_local(Name::from("x✝"), BinderInfo::Default, alpha.clone());
            let eqt = Expr::apps(Expr::cnst(Name::from("Eq"), eq_lvls.clone()), [alpha.clone(), val.clone(), x2.clone()]);
            let h2 = tm.el.meta.push_local(Name::from("h✝"), BinderInfo::Default, eqt);
            // `h` itself: `h2` (b var) or `Eq.symm h2` (a var).
            let hval = if rhs_var {
                h2.clone()
            } else {
                Expr::apps(Expr::cnst(Name::from("Eq.symm"), eq_lvls.clone()), [alpha.clone(), val.clone(), x2.clone(), h2.clone()])
            };
            let t1 = replace_fvars(&t0, &[x, h], &[x2.clone(), hval]);
            let lvl = tm.get_level(&t1)?;
            let motive = tm.el.meta.mk_lambda_fvars(&[x2, h2], &t1).map_err(|e| tm.el.merr(tm.span, e))?;
            tm.el.meta.pop_locals_to(len);
            let refl = Expr::apps(Expr::cnst(Name::from("Eq.refl"), eq_lvls.clone()), [alpha.clone(), val.clone()]);
            let mty = beta_all(&Expr::apps(motive.clone(), [val.clone(), refl]));
            let m = tm.mk_goal(base.clone(), mty, tag.clone());
            let mut rl = vec![lvl];
            rl.extend(eq_lvls.iter().cloned());
            let major = if rhs_var {
                Expr::fvar(h)
            } else {
                Expr::apps(Expr::cnst(Name::from("Eq.symm"), eq_lvls.clone()), [alpha.clone(), var.clone(), val.clone(), Expr::fvar(h)])
            };
            let v = Expr::apps(
                Expr::cnst(Name::from("Eq.rec"), rl),
                [alpha.clone(), val.clone(), motive, Expr::mvar(m), Expr::fvar(x), major],
            );
            tm.assign(g, Expr::apps(v, dep_e));
            Ok(m)
        })?;
        let ns: Vec<Option<Name>> = dep_names.into_iter().map(Some).collect();
        let (_, m) = self.intro_n(m, &ns)?;
        Ok(m)
    }

    /// `subst h` (`h : a = b`, `b` or `a` a variable) or `subst x` (find
    /// an equation `x = e` / `e = x`).
    pub fn subst_named(&mut self, g: MVarId, h: FVarId) -> EResult<MVarId> {
        let lctx = self.goal_lctx(g)?;
        let d = lctx.get(h).cloned().expect("hyp");
        let ty = self.in_lctx(lctx.clone(), |tm| Ok(tm.whnf_r(&d.ty)))?;
        let (f, args) = ty.get_app_fn_args();
        if f.is_const_named(&Name::from("Eq")) && args.len() == 3 {
            let (a, b) = (&args[1], &args[2]);
            let var_ok = |e: &Expr, o: &Expr| e.as_fvar().is_some_and(|x| lctx.get(x).is_some_and(|d| !d.is_let()) && !has_any_fvar(o, &[x]));
            if var_ok(b, a) {
                return self.subst_core(g, h, true);
            }
            if var_ok(a, b) {
                return self.subst_core(g, h, false);
            }
            let p = self.pp_g(g, &ty);
            return err(self.span, format!("subst: neither side of the equation is a free variable\n  {p}"));
        }
        // `h` is a variable: look for an equation mentioning it.
        for e in lctx.decls().iter().rev() {
            let t = self.in_lctx(lctx.clone(), |tm| Ok(tm.whnf_r(&e.ty)))?;
            let (f, args) = t.get_app_fn_args();
            if f.is_const_named(&Name::from("Eq")) && args.len() == 3 {
                if args[2].as_fvar() == Some(h) && !has_any_fvar(&args[1], &[h]) {
                    return self.subst_core(g, e.fvar, true);
                }
                if args[1].as_fvar() == Some(h) && !has_any_fvar(&args[2], &[h]) {
                    return self.subst_core(g, e.fvar, false);
                }
            }
        }
        err(self.span, format!("subst: `{}` is not an equation or a variable with an equation", d.name))
    }

    /// Substitute every equation `x = e` / `e = x` with a variable side.
    pub fn subst_vars(&mut self, mut g: MVarId) -> EResult<MVarId> {
        for _ in 0..1000 {
            let lctx = self.goal_lctx(g)?;
            let mut done = true;
            for d in lctx.decls() {
                if self.is_aux(d.fvar) {
                    continue;
                }
                let t = self.in_lctx(lctx.clone(), |tm| Ok(tm.whnf_r(&d.ty)))?;
                let (f, args) = t.get_app_fn_args();
                if !(f.is_const_named(&Name::from("Eq")) && args.len() == 3) {
                    continue;
                }
                let s = self.save();
                match self.subst_named(g, d.fvar) {
                    Ok(ng) => {
                        g = ng;
                        done = false;
                        break;
                    }
                    Err(_) => self.restore(&s),
                }
            }
            if done {
                break;
            }
        }
        Ok(g)
    }

    // ------------------------------------------------------------------
    // Injection and no-confusion

    /// The recursor-based projection `fun x : T => I.rec … x` returning
    /// field `i` of constructor `c` and `default` for the other
    /// constructors. `T` must have no indices.
    fn field_proj(&mut self, t: &Expr, c: &Name, i: usize, fty: &Expr, default: &Expr) -> EResult<Expr> {
        let Some((iv, ls, args)) = self.inductive_app(t) else { return err(self.span, "not an inductive type") };
        if iv.nindices != 0 {
            return err(self.span, "injection on indexed families is not supported");
        }
        let rv = self.recursor(&iv)?;
        let lvl = self.get_level(fty)?;
        let rec_ls = self.rec_levels(&iv, &rv, &ls, &lvl)?;
        let ps = args[..iv.nparams as usize].to_vec();
        let motive = Expr::lam(Name::from("x"), BinderInfo::Default, t.clone(), fty.clone());
        let ctors = iv.ctors.clone();
        let rec = self.mk_rec_app(&rv, &rec_ls, &ps, &motive, &mut |_, k, mt, n| {
            let mut body = if ctors[k] == *c && i < n { Expr::bvar((n - 1 - i) as u32) } else { default.clone() };
            Ok({
                let mut doms = Vec::new();
                let mut t = mt.clone();
                for _ in 0..n {
                    if let ExprKind::Pi(nm, bi, d, b) = t.kind() {
                        doms.push((nm.clone(), *bi, d.clone()));
                        t = b.clone();
                    }
                }
                for (nm, bi, d) in doms.into_iter().rev() {
                    body = Expr::lam(nm, bi, d, body);
                }
                body
            })
        })?;
        Ok(Expr::lam(Name::from("x"), BinderInfo::Default, t.clone(), Expr::app(rec.lift_loose_bvars(0, 1), Expr::bvar(0))))
    }

    /// `h : c as = c bs`: add the field equations. Returns them and the goal.
    pub fn injection_core(&mut self, g: MVarId, h: FVarId, names: &[Option<String>]) -> EResult<(Vec<FVarId>, MVarId)> {
        let lctx = self.goal_lctx(g)?;
        let d = lctx.get(h).cloned().expect("hyp");
        let (eqs, mut g2) = self.injection_expr(g, &Expr::fvar(h), &d.ty, names)?;
        g2 = self.try_clear(g2, h);
        Ok((eqs, g2))
    }

    fn injection_expr(&mut self, g: MVarId, pf: &Expr, pty: &Expr, names: &[Option<String>]) -> EResult<(Vec<FVarId>, MVarId)> {
        let lctx = self.goal_lctx(g)?;
        let info = self.in_lctx(lctx.clone(), |tm| {
            let ty = tm.whnf_r(pty);
            let (f, args) = ty.get_app_fn_args();
            if !f.is_const_named(&Name::from("Eq")) || args.len() != 3 {
                let p = tm.el.pp(pty);
                return err(tm.span, format!("injection: equality expected\n  {p}"));
            }
            let (t, a, b) = (args[0].clone(), args[1].clone(), args[2].clone());
            let (Some((c1, _, xa)), Some((c2, _, xb))) = (tm.ctor_app(&a), tm.ctor_app(&b)) else {
                let (pa, pb) = (tm.el.pp(&a), tm.el.pp(&b));
                return err(tm.span, format!("injection: both sides must be constructor applications\n  {pa} = {pb}"));
            };
            if c1.cval.name != c2.cval.name {
                return err(tm.span, "injection: the constructors are different (use `contradiction`)");
            }
            let np = c1.nparams as usize;
            let levels: Vec<Level> = tm.whnf(&a).get_app_fn().as_const().map(|(_, l)| l.to_vec()).unwrap_or_default();
            let levels = if levels.len() == c1.cval.lparams.len() { levels } else { vec![Level::zero(); c1.cval.lparams.len()] };
            let mut raw = c1.cval.ty.instantiate_lparams(&c1.cval.lparams, &levels);
            for p in &xa[..np] {
                let ExprKind::Pi(_, _, _, b) = raw.kind() else { return err(tm.span, "bad constructor type") };
                raw = b.instantiate1(p);
            }
            let mut out = Vec::new();
            for i in 0..c1.nfields as usize {
                let ExprKind::Pi(_, _, d, b) = raw.kind() else { break };
                let dependent = d.has_loose_bvars();
                let fty = d.clone();
                raw = b.clone();
                if dependent {
                    continue;
                }
                let (x, y) = (xa[np + i].clone(), xb[np + i].clone());
                if tm.is_prop(&fty) {
                    continue;
                }
                let proj = tm.field_proj(&t, &c1.cval.name, i, &fty, &x)?;
                let eq_pf = tm.mk_app("congrArg", &[proj, pf.clone()])?;
                let u = tm.get_level(&fty)?;
                let (x2, y2) = (tm.el.meta.whnf_core(&x), tm.el.meta.whnf_core(&y));
                let eq_ty = Expr::apps(Expr::cnst(Name::from("Eq"), vec![u]), [fty.clone(), x2, y2]);
                out.push((eq_ty, eq_pf));
            }
            Ok(out)
        })?;
        let mut g2 = g;
        let mut eqs = Vec::new();
        for (k, (ty, p)) in info.into_iter().enumerate() {
            let n = match names.get(k) {
                Some(Some(s)) => kname(s),
                _ => Name::from("h✝"),
            };
            let (x, ng) = self.assert_hyp(g2, n, ty, p)?;
            eqs.push(x);
            g2 = ng;
        }
        Ok((eqs, g2))
    }

    /// The `injection` tactic.
    pub fn injection(&mut self, g: MVarId, e: &Expr, names: &[Option<String>]) -> EResult<Option<MVarId>> {
        let ty = self.in_goal(g, |tm| tm.infer(e))?;
        // Different constructors: the goal is closed (no confusion).
        let mism = self.in_goal(g, |tm| {
            let t = tm.whnf_r(&ty);
            let (f, args) = t.get_app_fn_args();
            if !f.is_const_named(&Name::from("Eq")) || args.len() != 3 {
                return Ok(None);
            }
            let (a, b) = (args[1].clone(), args[2].clone());
            match (tm.ctor_app(&a), tm.ctor_app(&b)) {
                (Some((c1, _, _)), Some((c2, _, _))) if c1.cval.name != c2.cval.name => {
                    Ok(Some(tm.discriminate(e, &a, &b)?))
                }
                _ => Ok(None),
            }
        })?;
        if let Some(pf) = mism {
            self.close_with_false(g, pf)?;
            return Ok(None);
        }
        let (_, g2) = self.injection_expr(g, e, &ty, names)?;
        Ok(Some(g2))
    }

    /// A proof of `False` from `h : a = b` where `a`, `b` are applications
    /// of different constructors.
    pub fn discriminate(&mut self, h: &Expr, a: &Expr, b: &Expr) -> EResult<Expr> {
        let (Some((c1, _, _)), Some(_)) = (self.ctor_app(a), self.ctor_app(b)) else {
            return err(self.span, "no constructor mismatch");
        };
        let t = self.infer(a)?;
        let Some((iv, ls, args)) = self.inductive_app(&t) else { return err(self.span, "not an inductive type") };
        if iv.nindices != 0 {
            return err(self.span, "no-confusion on indexed families is not supported");
        }
        let rv = self.recursor(&iv)?;
        let rec_ls = self.rec_levels(&iv, &rv, &ls, &Level::one())?;
        let ps = args[..iv.nparams as usize].to_vec();
        let motive = Expr::lam(Name::from("x"), BinderInfo::Default, t.clone(), Expr::prop());
        let ctors = iv.ctors.clone();
        let c1n = c1.cval.name.clone();
        let rec = self.mk_rec_app(&rv, &rec_ls, &ps, &motive, &mut |_, k, mt, n| {
            let mut body = if ctors[k] == c1n { c0("True") } else { c0("False") };
            // `fun fields ihs => body` (body is closed).
            let mut doms = Vec::new();
            let mut t = mt.clone();
            for _ in 0..n {
                if let ExprKind::Pi(nm, bi, d, b) = t.kind() {
                    doms.push((nm.clone(), *bi, d.clone()));
                    t = b.clone();
                }
            }
            for (nm, bi, d) in doms.into_iter().rev() {
                body = Expr::lam(nm, bi, d, body);
            }
            Ok(body)
        })?;
        let f = Expr::lam(Name::from("x"), BinderInfo::Default, t.clone(), Expr::app(rec.lift_loose_bvars(0, 1), Expr::bvar(0)));
        let cg = self.mk_app("congrArg", &[f, h.clone()])?;
        let cg_ty = self.infer(&cg)?;
        let args = cg_ty.get_app_args();
        Ok(Expr::apps(Expr::cnst(Name::from("Eq.mp"), vec![Level::zero()]), [args[1].clone(), args[2].clone(), cg, c0("True.intro")]))
    }

    /// A proof of `False` from `h : a = b` with different Nat numerals.
    pub fn nat_lit_ne(&mut self, h: &Expr, a: &Expr, b: &Expr) -> EResult<Expr> {
        if !self.has_const("Nat.ne_of_beq_eq_false") {
            return err(self.span, "`Nat.ne_of_beq_eq_false` is needed but not declared");
        }
        let refl = Expr::apps(Expr::cnst(Name::from("Eq.refl"), vec![Level::one()]), [c0("Bool"), c0("Bool.false")]);
        Ok(Expr::app(Expr::apps(c0("Nat.ne_of_beq_eq_false"), [a.clone(), b.clone(), refl]), h.clone()))
    }

    // ------------------------------------------------------------------
    // contradiction
    //
    // As Lean's default `contradiction`: `False` (or an empty inductive
    // type), `¬p` next to `p`, `a ≠ a`, an equation between different
    // constructors or literals, and indexed families with no matching
    // constructor. Closed decidable hypotheses are not evaluated (Lean's
    // `useDecide := false`); use `decide` or `simp at h` for those.

    pub fn contradiction(&mut self, g: MVarId) -> EResult<()> {
        let hyps = self.hyps(g)?;
        let lctx = self.goal_lctx(g)?;
        let pf = self.in_lctx(lctx, |tm| {
            let hyps: Vec<_> = hyps
                .iter()
                .map(|d| {
                    let mut d = d.clone();
                    d.ty = tm.instantiate(&d.ty);
                    d
                })
                .collect();
            for d in hyps.iter().rev() {
                let t = tm.whnf(&d.ty);
                let h = Expr::fvar(d.fvar);
                if t.is_const_named(&Name::from("False")) {
                    return Ok(Some(h));
                }
                // Empty inductive types.
                if let Some((iv, _, _)) = tm.inductive_app(&t)
                    && iv.ctors.is_empty()
                    && iv.cval.name == Name::from("False")
                {
                    return Ok(Some(h));
                }
                // `¬p` with `p` among the hypotheses, `a ≠ a`.
                if let ExprKind::Pi(_, _, dom, body) = t.kind()
                    && !body.has_loose_bvars()
                    && tm.whnf(body).is_const_named(&Name::from("False"))
                {
                    for d2 in hyps.iter() {
                        if d2.fvar != d.fvar && tm.el.meta.is_def_eq_no_assign(&d2.ty, dom).unwrap_or(false) {
                            return Ok(Some(Expr::app(h.clone(), Expr::fvar(d2.fvar))));
                        }
                    }
                    let dw = tm.whnf_r(dom);
                    let (f, args) = dw.get_app_fn_args();
                    if f.is_const_named(&Name::from("Eq")) && args.len() == 3 && tm.el.meta.is_def_eq_no_assign(&args[1], &args[2]).unwrap_or(false) {
                        let ls = f.as_const().map(|(_, l)| l.to_vec()).unwrap_or_default();
                        let refl = Expr::apps(Expr::cnst(Name::from("Eq.refl"), ls), [args[0].clone(), args[1].clone()]);
                        return Ok(Some(Expr::app(h.clone(), refl)));
                    }
                }
                // Constructor mismatch / different literals.
                let tw = tm.whnf_r(&d.ty);
                let (f, args) = tw.get_app_fn_args();
                if f.is_const_named(&Name::from("Eq")) && args.len() == 3 {
                    let (a, b) = (args[1].clone(), args[2].clone());
                    let s = tm.save();
                    if let (Some((c1, _, _)), Some((c2, _, _))) = (tm.ctor_app(&a), tm.ctor_app(&b))
                        && c1.cval.name != c2.cval.name
                        && let Ok(p) = tm.discriminate(&h, &a, &b)
                    {
                        return Ok(Some(p));
                    }
                    tm.restore(&s);
                    let (na, nb) = (tm.el.meta.whnf(&a), tm.el.meta.whnf(&b));
                    if let (Some(x), Some(y)) = (lit(&na), lit(&nb))
                        && x != y
                        && let Ok(p) = tm.nat_lit_ne(&h, &a, &b)
                    {
                        return Ok(Some(p));
                    }
                }
            }
            Ok(None)
        })?;
        if let Some(p) = pf {
            return self.close_with_false(g, p);
        }
        // Hypotheses of an empty inductive type, or of an indexed family
        // none of whose constructors can produce the indices.
        for d in hyps.iter().rev() {
            if matches!(self.elim_empty_inductive(g, d.fvar, CONTRADICTION_SEARCH_FUEL), Ok(true)) {
                return Ok(());
            }
        }
        let s = self.pp_goal(g);
        err(self.span, format!("contradiction failed: no contradictory hypotheses\n{s}"))
    }

    /// Lean's `elimEmptyInductive`: if `x` has an inductive type with no
    /// constructors or with indices, case on it and require every
    /// remaining case to be closed the same way through one of its fields
    /// (within `fuel` nested case splits). On success `g` is solved;
    /// otherwise the state is unchanged.
    fn elim_empty_inductive(&mut self, g: MVarId, x: FVarId, fuel: usize) -> EResult<bool> {
        if fuel == 0 {
            return Ok(false);
        }
        let lctx = self.goal_lctx(g)?;
        let Some(d) = lctx.get(x).cloned() else { return Ok(false) };
        if d.is_let() {
            return Ok(false);
        }
        let ty = self.instantiate(&d.ty);
        let candidate = self.in_lctx(lctx, |tm| {
            Ok(tm.inductive_app(&ty).is_some_and(|(iv, _, _)| iv.ctors.is_empty() || iv.nindices > 0))
        })?;
        if !candidate {
            return Ok(false);
        }
        let s = self.save();
        let ok = (|| -> EResult<bool> {
            let cases = self.eliminate(g, x, false, &[], &|_| Vec::new())?;
            for c in cases {
                let Some(cg) = c.goal else { continue };
                let mut found = false;
                for f in c.fields {
                    if self.elim_empty_inductive(cg, f, fuel - 1)? {
                        found = true;
                        break;
                    }
                }
                if !found {
                    return Ok(false);
                }
            }
            Ok(true)
        })();
        match ok {
            Ok(true) => Ok(true),
            _ => {
                self.restore(&s);
                Ok(false)
            }
        }
    }

    // ------------------------------------------------------------------
    // The tactics

    pub fn induction_tac(
        &mut self,
        kind: InductionKind,
        targets: &[Term],
        target_hyps: &[Option<syntax::Name>],
        using: Option<&Term>,
        generalizing: &[syntax::Name],
        alts: &[InductionAlt],
    ) -> EResult<()> {
        // `using r` / `using r (motive_k := M) …`: only the recursor of the
        // major's type, with named motives (Lean's `elimTarget`).
        let (using_name, user_motives): (Option<&syntax::Name>, Vec<(Name, &Term)>) = match using.map(|u| &u.kind) {
            None => (None, Vec::new()),
            Some(TermKind::Ident { name, univs: None }) => (Some(name), Vec::new()),
            Some(TermKind::App { func, args }) if matches!(func.kind, TermKind::Ident { univs: None, .. }) => {
                let TermKind::Ident { name, .. } = &func.kind else { unreachable!() };
                let mut ms = Vec::new();
                for a in args {
                    match a {
                        syntax::Arg::Named { name: n, val, .. } => ms.push((kname(&n.dotted()), val)),
                        syntax::Arg::Pos(t) => {
                            return err(t.span, "`using`: only named arguments `(motive_k := M)` are supported");
                        }
                    }
                }
                (Some(name), ms)
            }
            Some(_) => return err(using.expect("using").span, "`using`: expected an eliminator name"),
        };
        if targets.len() != 1 {
            return err(self.span, "only one target is supported in `induction`/`cases`");
        }
        let induction = kind == InductionKind::Induction;
        let g = self.main_goal()?;
        let t = &targets[0];
        let hyp = target_hyps.first().cloned().flatten();
        let (x, g) = match &t.kind {
            // `cases h : e`
            _ if hyp.is_some() => {
                let h = hyp.expect("hyp");
                let e = self.elab_in(g, t, None)?;
                self.generalize_term_eq(g, &e, Name::from("x✝"), kname(&h.dotted()))?
            }
            TermKind::Ident { name, univs: None } if name.parts.len() == 1 && self.find_hyp(g, &kname(&name.parts[0])).is_ok() => {
                (self.find_hyp(g, &kname(&name.parts[0]))?.fvar, g)
            }
            _ => {
                let e = self.elab_in(g, t, None)?;
                self.generalize_term(g, &e, Name::from("x✝"))?
            }
        };
        let mut gens = Vec::new();
        for n in generalizing {
            gens.push(self.find_hyp(g, &kname(&n.dotted()))?.fvar);
        }
        // Constructors (for matching alternatives).
        let lctx = self.goal_lctx(g)?;
        let xty = lctx.get(x).map(|d| d.ty.clone()).expect("major");
        let ind = self.in_lctx(lctx, |tm| Ok(tm.inductive_app(&xty)))?;
        let Some((iv, _, _)) = ind else {
            let p = self.pp_g(g, &xty);
            return err(self.span, format!("`{}` target is not of an inductive type\n  {p}", if induction { "induction" } else { "cases" }));
        };
        let rv = self.recursor(&iv)?;
        // Any other eliminator (and `cases … using`): Lean's custom
        // eliminators.
        if let Some(u) = using_name {
            let c = match self.el.resolve_global(&Name::from_dotted(&u.dotted())) {
                Some(elab::app::Resolved::Const(c)) => c,
                _ => return err(u.span, format!("`using {}`: unknown constant", u.dotted())),
            };
            if c != rv.cval.name || !induction {
                if !user_motives.is_empty() {
                    return err(u.span, "`using`: named arguments are only supported with the recursor of the major premise's type");
                }
                return self.induction_using(g, x, &c, &gens, alts, u.span);
            }
        }
        if let Some(u) = using_name {
            let rn = rv.cval.name.clone();
            match self.el.resolve_global(&Name::from_dotted(&u.dotted())) {
                Some(elab::app::Resolved::Const(c)) if c == rn => {}
                _ => {
                    return err(
                        u.span,
                        format!("`using {}`: only the recursor `{rn}` of the major premise's type is supported", u.dotted()),
                    );
                }
            }
        }
        // The cases: one per constructor, or, with the other motives of a
        // mutual or nested block given, one per minor premise.
        let ctors: Vec<Name> = if user_motives.is_empty() {
            iv.ctors.clone()
        } else {
            match rec_layout(&rv) {
                Some(l) => l.minors.into_iter().map(|(_, c)| c).collect(),
                None => return err(self.span, "unsupported recursor"),
            }
        };
        let short = |c: &Name| elab::state::last_part(c);
        let mut alt_of: Vec<Option<&InductionAlt>> = vec![None; ctors.len()];
        let mut wildcard = None;
        for a in alts {
            let an = a.ctor.dotted();
            if an == "_" {
                wildcard = Some(a);
                continue;
            }
            let matches: Vec<usize> = (0..ctors.len())
                .filter(|k| {
                    let c = &ctors[*k];
                    short(c) == an || c.to_string() == an || c.to_string().ends_with(&format!(".{an}"))
                })
                .collect();
            if matches.len() > 1 {
                let qs: Vec<String> = matches.iter().map(|k| format!("`{}`", ctors[*k])).collect();
                return err(a.ctor.span, format!("ambiguous alternative name `{an}`: write one of {}", qs.join(", ")));
            }
            match matches.first().copied() {
                Some(k) => {
                    if alt_of[k].is_some() {
                        return err(a.span, format!("duplicate alternative `{an}`"));
                    }
                    alt_of[k] = Some(a);
                }
                None => {
                    return err(a.ctor.span, format!("invalid alternative name `{an}`: `{}` has no such constructor", iv.cval.name));
                }
            }
        }
        if let Some(w) = wildcard {
            for a in alt_of.iter_mut() {
                if a.is_none() {
                    *a = Some(w);
                }
            }
        }
        let names = |k: usize| -> Vec<Option<Name>> {
            match alt_of.get(k).copied().flatten() {
                Some(a) => a.args.iter().map(|n| if n.is_hole() { None } else { Some(kname(&n.dotted())) }).collect(),
                None => Vec::new(),
            }
        };
        let cases = self.eliminate_with(g, x, induction, &gens, &user_motives, &names)?;
        if alts.is_empty() {
            let gs: Vec<MVarId> = cases.iter().filter_map(|c| c.goal).collect();
            self.replace_main(gs);
            return Ok(());
        }
        self.replace_main(vec![]);
        let rest = std::mem::take(&mut self.goals);
        for (k, c) in cases.iter().enumerate() {
            let Some(cg) = c.goal else { continue };
            let Some(a) = alt_of[k] else {
                self.goals = rest;
                return err(self.span, format!("alternative `{}` has not been provided", short(&ctors[k])));
            };
            self.goals = vec![cg];
            self.eval_seq(&a.body)?;
            self.done(a.span)?;
        }
        self.goals = rest;
        Ok(())
    }

    /// `induction x using e` / `cases x using e` with a custom eliminator
    /// `e : ∀ … {motive : ∀ targets, Sort u} …, motive targets` (Lean's
    /// `ElimInfo`): the explicit target is `x`, implicit targets (indices)
    /// are found by unification and must be distinct variables, the motive
    /// is the goal abstracted over the targets (with the hypotheses that
    /// depend on them, and `generalizing` ones, reverted), and each
    /// argument whose type concludes with the motive is a case, named after
    /// its binder.
    fn induction_using(
        &mut self,
        g: MVarId,
        x: FVarId,
        c: &Name,
        gens: &[FVarId],
        alts: &[InductionAlt],
        uspan: syntax::Span,
    ) -> EResult<()> {
        let lctx = self.goal_lctx(g)?;
        let target = self.goal_type(g)?;
        let (elim, ms, alt_idx, alt_names, nys, tvars, deps) = self.in_lctx(lctx.clone(), |tm| {
            let e = tm.mk_const(c)?;
            let ety = tm.infer(&e)?;
            // Binder names and the number of syntactic Π-binders of each.
            let mut names = Vec::new();
            let mut doms = Vec::new();
            let mut t = &ety;
            while let ExprKind::Pi(n, _, d, b) = t.kind() {
                names.push(n.clone());
                doms.push(d.clone());
                t = b;
            }
            let (ms, bis, concl) = tm.forall_meta_core(&ety, names.len(), false)?;
            let (h, targs) = concl.get_app_fn_args();
            let Some(motive_i) = ms.iter().position(|m| m == h) else {
                return err(uspan, format!("`{c}` is not an eliminator: its conclusion is not an application of a motive argument"));
            };
            let tpos: Vec<usize> = targs.iter().filter_map(|a| ms.iter().position(|m| m == a)).collect();
            if tpos.len() != targs.len() {
                return err(uspan, format!("`{c}` is not an eliminator: the motive's arguments in its conclusion are not arguments of it"));
            }
            // The major premise is the last target; the others (indices,
            // explicit in a recursor) are found by unification.
            let explicit: Vec<usize> = tpos.last().copied().into_iter().collect();
            if explicit.is_empty() || bis[explicit[0]] != BinderInfo::Default {
                return err(uspan, format!("`{c}` is not an eliminator: its last target is not an explicit argument"));
            }
            // The cases: the other arguments whose type concludes with the motive.
            let mut alt_idx = Vec::new();
            let mut nys = Vec::new();
            for (i, dom) in doms.iter().enumerate().take(ms.len()) {
                if i == motive_i || tpos.contains(&i) {
                    continue;
                }
                let mut t = dom.clone();
                let mut k = 0;
                while let ExprKind::Pi(_, _, _, b) = t.kind() {
                    t = b.clone();
                    k += 1;
                }
                let refers = match t.get_app_fn().kind() {
                    ExprKind::BVar(b) => (i + k).checked_sub(1 + motive_i) == Some(*b as usize),
                    _ => false,
                };
                if refers {
                    alt_idx.push(i);
                    nys.push(k);
                }
            }
            let alt_names: Vec<Name> = alt_idx.iter().map(|i| names[*i].clone()).collect();
            // The explicit target.
            let xe = Expr::fvar(x);
            let mt = tm.infer(&ms[explicit[0]])?;
            let xt = tm.infer(&xe)?;
            if !tm.is_def_eq(&mt, &xt)? || !tm.is_def_eq(&ms[explicit[0]], &xe)? {
                let p = tm.el.pp(&xt);
                return err(uspan, format!("`{c}` does not apply to the target, of type\n  {p}"));
            }
            // The implicit targets must now be distinct variables.
            let mut tvars = Vec::new();
            for i in &tpos {
                let v = tm.instantiate(&ms[*i]);
                match v.as_fvar() {
                    Some(y) if !tvars.contains(&y) && lctx.get(y).is_some_and(|d| !d.is_let()) => tvars.push(y),
                    _ => {
                        let p = tm.el.pp(&v);
                        return err(uspan, format!("`{c}`: the target `{p}` must be a variable"));
                    }
                }
            }
            // Revert what depends on the targets (and `generalizing`).
            let mut from = tvars.clone();
            from.extend(gens.iter().copied());
            let deps: Vec<FVarId> = tm.dependents(&lctx, &from).into_iter().filter(|y| !tvars.contains(y)).collect();
            let (deps, _aux) = tm.split_aux(deps, &target)?;
            let dep_e: Vec<Expr> = deps.iter().map(|y| Expr::fvar(*y)).collect();
            let body = tm.el.meta.mk_pi_fvars(&dep_e, &target).map_err(|e| tm.el.merr(tm.span, e))?;
            let tv_e: Vec<Expr> = tvars.iter().map(|y| Expr::fvar(*y)).collect();
            let motive = tm.el.meta.mk_lambda_fvars(&tv_e, &body).map_err(|e| tm.el.merr(tm.span, e))?;
            let mty = tm.infer(&ms[motive_i])?;
            let mty2 = tm.infer(&motive)?;
            if !tm.is_def_eq(&mty, &mty2)? || !tm.is_def_eq(&ms[motive_i], &motive)? {
                let p = tm.el.pp(&target);
                return err(uspan, format!("`{c}`: its motive cannot be the goal\n  {p}\n(its universe does not fit?)"));
            }
            // Everything else must be determined.
            for (i, m) in ms.iter().enumerate() {
                if alt_idx.contains(&i) {
                    continue;
                }
                let v = tm.instantiate(m);
                if bis[i] == BinderInfo::InstImplicit && v.as_mvar().is_some() {
                    tm.synth_inst_mvar(&v)?;
                }
                if elab::util::has_expr_mvar(&tm.instantiate(m)) {
                    return err(uspan, format!("`{c}`: could not determine its argument `{}`", names[i]));
                }
            }
            let elim = tm.instantiate(&Expr::apps(e, ms.iter().cloned()));
            Ok((elim, ms, alt_idx, alt_names, nys, tvars, deps))
        })?;
        // The cases' goals, without the targets and reverted hypotheses.
        let mut rm: Vec<FVarId> = deps.clone();
        rm.extend(tvars.iter().copied());
        let base = Arc::new(lctx.without(&rm));
        let dep_names = crate::tacm::reintro_names(&lctx, &deps);
        let alt_of = |n: &Name| -> Option<&InductionAlt> {
            let short = elab::state::last_part(n);
            alts.iter()
                .find(|a| a.ctor.dotted() == short)
                .or_else(|| alts.iter().find(|a| a.ctor.dotted() == "_"))
        };
        for a in alts {
            let an = a.ctor.dotted();
            if an != "_" && !alt_names.iter().any(|n| elab::state::last_part(n) == an) {
                let ns: Vec<String> = alt_names.iter().map(|n| format!("`{n}`")).collect();
                return err(a.ctor.span, format!("invalid alternative name `{an}`: the cases of `{c}` are {}", ns.join(", ")));
            }
        }
        let mut cases = Vec::new();
        for (k, i) in alt_idx.iter().enumerate() {
            let aty = self.el.meta.mvar_type(ms[*i].as_mvar().expect("mvar")).map_err(|e| self.el.merr(self.span, e))?;
            let aty = beta_all(&self.instantiate(&aty));
            let ng = self.mk_goal(base.clone(), aty, Some(alt_names[k].clone()));
            self.assign(ms[*i].as_mvar().expect("mvar"), Expr::mvar(ng));
            let mut names: Vec<Option<Name>> = match alt_of(&alt_names[k]) {
                Some(a) => a.args.iter().map(|n| if n.is_hole() { None } else { Some(kname(&n.dotted())) }).collect(),
                None => Vec::new(),
            };
            names.resize(nys[k], None);
            names.truncate(nys[k]);
            names.extend(dep_names.iter().cloned().map(Some));
            let (_, ng) = self.intro_n(ng, &names)?;
            cases.push((alt_names[k].clone(), ng));
        }
        let dep_args: Vec<Expr> =
            deps.iter().filter(|y| lctx.get(**y).is_some_and(|d| !d.is_let())).map(|y| Expr::fvar(*y)).collect();
        let elim = self.instantiate(&elim);
        self.assign(g, Expr::apps(elim, dep_args));
        if alts.is_empty() {
            self.replace_main(cases.iter().map(|c| c.1).collect());
            return Ok(());
        }
        self.replace_main(vec![]);
        let rest = std::mem::take(&mut self.goals);
        for (n, cg) in &cases {
            let Some(a) = alt_of(n) else {
                self.goals = rest;
                return err(self.span, format!("alternative `{}` has not been provided", elab::state::last_part(n)));
            };
            self.goals = vec![*cg];
            self.eval_seq(&a.body)?;
            self.done(a.span)?;
        }
        self.goals = rest;
        Ok(())
    }

    // ------------------------------------------------------------------
    // rcases / obtain

    pub fn obtain(&mut self, p: RPat, ty: Option<&Term>, val: Option<&Term>) -> EResult<()> {
        let g = self.main_goal()?;
        match val {
            Some(v) => {
                let mark = self.mvar_mark();
                let t = match ty {
                    Some(t) => Some(self.elab_type_in(g, t)?),
                    None => None,
                };
                let e = self.elab_in(g, v, t.as_ref())?;
                self.no_new_holes(&e, mark, v.span)?;
                self.rcases_expr(g, &e, &p)
            }
            None => {
                let Some(t) = ty else { return err(self.span, "`obtain` needs a type or a value") };
                let t = self.elab_type_in(g, t)?;
                let lctx = self.goal_lctx(g)?;
                let pg = self.mk_goal(lctx, t, None);
                self.rcases_expr(g, &Expr::mvar(pg), &p)?;
                self.goals.insert(0, pg);
                Ok(())
            }
        }
    }

    pub fn rcases_term(&mut self, t: &Term, p: &RPat) -> EResult<()> {
        let g = self.main_goal()?;
        if let TermKind::Ident { name, univs: None } = &t.kind
            && name.parts.len() == 1
            && let Ok(d) = self.find_hyp(g, &kname(&name.parts[0]))
        {
            return self.rcases_fvar(g, d.fvar, p);
        }
        let mark = self.mvar_mark();
        let e = self.elab_in(g, t, None)?;
        self.no_new_holes(&e, mark, t.span)?;
        self.rcases_expr(g, &e, p)
    }

    /// `obtain`/`rcases` on a term: a `?_` hole in it is an error, as in
    /// Lean. Unlike Lean, an unsolved `_` is still allowed (a later
    /// unification may solve it; the formalization in `selfcheck/` relies
    /// on this); any left at the end is reported with the declaration.
    fn no_new_holes(&mut self, e: &Expr, mark: u64, span: syntax::Span) -> EResult<()> {
        let holes: Vec<MVarId> = self.collect_goals(e).into_iter().filter(|m| m.0 >= mark).collect();
        for m in holes {
            if self.el.meta.mctx.decl(m).is_some_and(|d| d.kind == elab::MVarKind::SyntheticOpaque) {
                let sp = self.el.mvar_origin(m).map_or(span, |o| o.0);
                let ctx = self.pp_goal(m);
                return err(sp, format!("don't know how to synthesize placeholder\ncontext:\n{ctx}"));
            }
        }
        Ok(())
    }

    fn rcases_expr(&mut self, g: MVarId, e: &Expr, p: &RPat) -> EResult<()> {
        if let Some(x) = e.as_fvar() {
            return self.rcases_fvar(g, x, p);
        }
        let ty = self.in_goal(g, |tm| tm.infer(e))?;
        let (x, ng) = self.assert_hyp(g, Name::from("h✝"), ty, e.clone())?;
        self.replace_main(vec![ng]);
        self.rcases_fvar(ng, x, p)
    }

    /// Run the pattern on hypothesis `x` of the main goal `g`.
    pub fn rcases_fvar(&mut self, g: MVarId, x: FVarId, p: &RPat) -> EResult<()> {
        let gs = self.rcases_core(g, x, p)?;
        self.replace_main(gs);
        Ok(())
    }

    fn rename_hyp(&mut self, g: MVarId, x: FVarId, n: Name) -> EResult<MVarId> {
        let lctx = self.goal_lctx(g)?;
        let mut nl = LocalContext::new();
        for d in lctx.decls() {
            let mut d = d.clone();
            if d.fvar == x {
                d.name = n.clone();
            }
            nl.push(d);
        }
        let ty = self.goal_type(g)?;
        let tag = self.goal_tag(g);
        let ng = self.mk_goal(Arc::new(nl), ty, tag);
        self.assign(g, Expr::mvar(ng));
        Ok(ng)
    }

    fn rcases_core(&mut self, g: MVarId, x: FVarId, p: &RPat) -> EResult<Vec<MVarId>> {
        match p {
            RPat::Name(Some(n), _) => Ok(vec![self.rename_hyp(g, x, kname(n))?]),
            RPat::Name(None, _) => Ok(vec![g]),
            RPat::Clear(_) => Ok(vec![self.clear(g, x)?]),
            RPat::Rfl(_) => Ok(vec![self.subst_named(g, x)?]),
            RPat::Tuple(ps, sp) | RPat::Alts(ps, sp) => {
                let lctx = self.goal_lctx(g)?;
                let xty = lctx.get(x).map(|d| d.ty.clone()).expect("hyp");
                let ind = self.in_lctx(lctx, |tm| Ok(tm.inductive_app(&xty)))?;
                let Some((iv, _, _)) = ind else {
                    let pt = self.pp_g(g, &xty);
                    return err(*sp, format!("rcases: not an inductive type\n  {pt}"));
                };
                let nctors = iv.ctors.len();
                // Per-constructor patterns.
                let per: Vec<RPat> = match p {
                    RPat::Tuple(..) if nctors == 1 => vec![p.clone()],
                    RPat::Tuple(..) => {
                        let mut v = vec![p.clone()];
                        v.resize(nctors, RPat::Name(None, *sp));
                        v
                    }
                    _ => {
                        let mut v = ps.clone();
                        if v.len() > nctors && nctors > 0 {
                            let tail = RPat::Alts(v[nctors - 1..].to_vec(), *sp);
                            v.truncate(nctors - 1);
                            v.push(tail);
                        }
                        v.resize(nctors, RPat::Name(None, *sp));
                        v
                    }
                };
                // Field patterns for each constructor (explicit fields only).
                let mut field_pats: Vec<Vec<RPat>> = Vec::new();
                for (k, cp) in per.iter().enumerate() {
                    let cv = self.ctor_val(&iv.ctors[k]).expect("ctor");
                    let nf = self.ctor_field_explicit(&cv).iter().filter(|e| **e).count();
                    let mut fs = match cp {
                        RPat::Tuple(qs, _) => qs.clone(),
                        other => vec![other.clone()],
                    };
                    if fs.len() > nf && nf > 0 {
                        let tail = RPat::Tuple(fs[nf - 1..].to_vec(), *sp);
                        fs.truncate(nf - 1);
                        fs.push(tail);
                    }
                    fs.resize(nf, RPat::Name(None, *sp));
                    field_pats.push(fs);
                }
                let fp = field_pats.clone();
                let names = move |k: usize| -> Vec<Option<Name>> {
                    fp[k].iter().map(|q| match q { RPat::Name(Some(n), _) => Some(kname(n)), _ => None }).collect()
                };
                let cases = self.eliminate(g, x, false, &[], &names)?;
                let mut out = Vec::new();
                for (k, c) in cases.into_iter().enumerate() {
                    let Some(cg) = c.goal else { continue };
                    let mut gs = vec![];
                    let mut pending: Vec<(FVarId, RPat)> = Vec::new();
                    let exp_fields: Vec<FVarId> =
                        c.fields.iter().zip(c.explicit.iter()).filter(|(_, e)| **e).map(|(f, _)| *f).collect();
                    for (f, q) in exp_fields.iter().zip(field_pats[k].iter()) {
                        if !matches!(q, RPat::Name(..)) {
                            pending.push((*f, q.clone()));
                        }
                    }
                    // Process nested patterns left to right; each may split.
                    let mut work = vec![(cg, pending)];
                    while let Some((g1, mut pend)) = work.pop() {
                        if pend.is_empty() {
                            gs.push(g1);
                            continue;
                        }
                        let (f, q) = pend.remove(0);
                        let l = self.goal_lctx(g1)?;
                        if !l.contains(f) {
                            work.push((g1, pend));
                            continue;
                        }
                        let sub = self.rcases_core(g1, f, &q)?;
                        for s in sub.into_iter().rev() {
                            work.push((s, pend.clone()));
                        }
                    }
                    out.extend(gs);
                }
                Ok(out)
            }
        }
    }
}

fn lit(e: &Expr) -> Option<num_bigint::BigUint> {
    match e.kind() {
        ExprKind::Lit(kernel::Literal::Nat(n)) => Some((**n).clone()),
        ExprKind::Const(n, _) if *n == Name::from("Nat.zero") => Some(num_bigint::BigUint::zero()),
        _ => None,
    }
}
