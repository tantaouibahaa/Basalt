//! The tactic monad (Lean's `TacticM` on top of `TermElabM`/`MetaM`).
//!
//! A [`TacM`] borrows the term elaborator and holds the list of goals. A
//! goal is a metavariable (synthetic-opaque for goals created by tactics,
//! natural for the argument goals of `apply`); its declaration carries the
//! local context and the target, and its user name is the case tag. Goals
//! that get assigned (by unification or by another tactic) are pruned.
//!
//! Every tactic either succeeds, leaving the goal list updated, or fails
//! with an error. Combinators that recover from failure (`first`, `try`,
//! `repeat`, `any_goals`, …) restore a [`Saved`] state, which is an
//! [`ElabSnapshot`] (metavariable context checkpoint, pending problems,
//! errors) plus the goal list.
//!
//! Tactics only *build terms*: closing a goal assigns its metavariable.
//! The finished proof term is checked by the kernel when the declaration
//! is added, so a buggy tactic can fail to prove something but can never
//! make the kernel accept a false statement.

use elab::{EResult, Elab, ElabError, ElabSnapshot, LocalContext, LocalDecl, MVarKind};
use kernel::env::ConstantInfo;
use kernel::expr::MVarId;
use kernel::{BinderInfo, Expr, ExprKind, FVarId, Level, Name};
use std::sync::Arc;
use syntax::{Span, Term};

/// A saved tactic state.
#[derive(Clone)]
pub struct Saved {
    snap: ElabSnapshot,
    goals: Vec<MVarId>,
}

pub struct TacM<'e, 'a> {
    pub el: &'e mut Elab<'a>,
    pub goals: Vec<MVarId>,
    /// Span of the tactic being run (for errors raised deep inside).
    pub span: Span,
    /// Recursion depth of nested tactic blocks (guards `repeat` & co).
    pub depth: usize,
}

pub fn err<T>(span: Span, msg: impl Into<String>) -> EResult<T> {
    Err(ElabError::new(span, msg))
}

/// Mark a user name inaccessible (`n✝`).
pub fn inaccessible(n: &Name) -> Name {
    let s = n.to_string();
    let base = if s.is_empty() || n.is_anon() { "a".to_string() } else { s.trim_end_matches('✝').to_string() };
    Name::anon().str(&format!("{base}✝"))
}

/// The names under which the locals `xs` of `lctx` are introduced again
/// after being reverted: their own names, except that a local shadowed by
/// a later local of the same name gets an inaccessible name. Reintroduced
/// at the end of the context, it would otherwise shadow the local that
/// shadowed it, and its name would silently refer to the older hypothesis
/// (Lean keeps such locals inaccessible).
pub fn reintro_names(lctx: &elab::LocalContext, xs: &[kernel::FVarId]) -> Vec<Name> {
    let decls = lctx.decls();
    xs.iter()
        .map(|x| {
            let i = decls.iter().position(|d| d.fvar == *x).expect("local of the context");
            let n = &decls[i].name;
            if !is_inaccessible(n) && decls[i + 1..].iter().any(|d| d.name == *n) { inaccessible(n) } else { n.clone() }
        })
        .collect()
}

pub fn is_inaccessible(n: &Name) -> bool {
    n.to_string().ends_with('✝')
}

pub fn c0(n: &str) -> Expr {
    Expr::cnst(Name::from_dotted(n), Vec::<Level>::new())
}

impl<'e, 'a> TacM<'e, 'a> {
    pub fn new(el: &'e mut Elab<'a>, goals: Vec<MVarId>, span: Span) -> TacM<'e, 'a> {
        TacM { el, goals, span, depth: 0 }
    }

    // ------------------------------------------------------------------
    // State

    pub fn save(&self) -> Saved {
        Saved { snap: self.el.snapshot(), goals: self.goals.clone() }
    }

    pub fn restore(&mut self, s: &Saved) {
        self.el.restore_snapshot(&s.snap);
        self.goals = s.goals.clone();
    }

    /// Run `f`; on failure restore the state from before.
    pub fn attempt<T>(&mut self, f: impl FnOnce(&mut Self) -> EResult<T>) -> EResult<T> {
        let s = self.save();
        match f(self) {
            Ok(v) => Ok(v),
            Err(e) => {
                self.restore(&s);
                Err(e)
            }
        }
    }

    pub fn is_assigned(&self, g: MVarId) -> bool {
        self.el.meta.mctx.is_assigned(g) || self.el.meta.mctx.is_delayed_assigned(g)
    }

    /// Drop assigned goals (and duplicates).
    pub fn prune(&mut self) {
        let mut seen = Vec::new();
        let gs = std::mem::take(&mut self.goals);
        for g in gs {
            if !self.is_assigned(g) && !seen.contains(&g) {
                seen.push(g);
            }
        }
        self.goals = seen;
    }

    pub fn main_goal(&mut self) -> EResult<MVarId> {
        self.prune();
        match self.goals.first() {
            Some(g) => Ok(*g),
            None => err(self.span, "no goals to be proved"),
        }
    }

    /// Replace the main goal (the first goal, as returned by the last
    /// `main_goal`; it may have been assigned since) by `new`.
    pub fn replace_main(&mut self, new: Vec<MVarId>) {
        if !self.goals.is_empty() {
            self.goals.remove(0);
        }
        let mut v = new;
        v.extend(std::mem::take(&mut self.goals));
        self.goals = v;
        self.prune();
    }

    // ------------------------------------------------------------------
    // Goals

    pub fn goal_lctx(&self, g: MVarId) -> EResult<Arc<LocalContext>> {
        match self.el.meta.mctx.decl(g) {
            Some(d) => Ok(d.lctx.clone()),
            None => err(self.span, format!("unknown goal ?m.{}", g.0)),
        }
    }

    pub fn goal_type(&mut self, g: MVarId) -> EResult<Expr> {
        let t = match self.el.meta.mctx.decl(g) {
            Some(d) => d.ty.clone(),
            None => return err(self.span, format!("unknown goal ?m.{}", g.0)),
        };
        Ok(self.el.instantiate(&t))
    }

    pub fn goal_tag(&self, g: MVarId) -> Option<Name> {
        self.el.meta.mctx.decl(g).and_then(|d| d.user_name.clone())
    }

    /// A fresh goal `?g : ty` in `lctx`.
    pub fn mk_goal(&mut self, lctx: Arc<LocalContext>, ty: Expr, tag: Option<Name>) -> MVarId {
        self.el.meta.mctx.mk_expr_mvar(lctx, ty, MVarKind::SyntheticOpaque, tag)
    }

    /// Run `f` in the local context of goal `g`.
    pub fn in_goal<T>(&mut self, g: MVarId, f: impl FnOnce(&mut Self) -> EResult<T>) -> EResult<T> {
        let lctx = self.goal_lctx(g)?;
        self.in_lctx(lctx, f)
    }

    pub fn in_lctx<T>(&mut self, lctx: Arc<LocalContext>, f: impl FnOnce(&mut Self) -> EResult<T>) -> EResult<T> {
        let saved = self.el.meta.lctx_arc();
        self.el.set_lctx(lctx);
        let r = f(self);
        self.el.set_lctx(saved);
        r
    }

    /// `g := v`.
    pub fn assign(&mut self, g: MVarId, v: Expr) {
        self.el.meta.mctx.assign(g, v);
    }

    /// Is the local an auxiliary declaration (the function being defined)?
    pub fn is_aux(&self, x: FVarId) -> bool {
        self.el.pending_consts.iter().any(|(_, e)| e.as_fvar() == Some(x))
    }

    /// The (non-auxiliary) hypotheses of a goal.
    pub fn hyps(&self, g: MVarId) -> EResult<Vec<LocalDecl>> {
        let l = self.goal_lctx(g)?;
        Ok(l.decls().iter().filter(|d| !self.is_aux(d.fvar)).cloned().collect())
    }

    /// Find a hypothesis by user name (the most recent one).
    pub fn find_hyp(&self, g: MVarId, n: &Name) -> EResult<LocalDecl> {
        let l = self.goal_lctx(g)?;
        match l.decls().iter().rev().find(|d| &d.name == n && !self.is_aux(d.fvar)) {
            Some(d) => Ok(d.clone()),
            None => err(self.span, format!("unknown hypothesis `{n}`")),
        }
    }

    // ------------------------------------------------------------------
    // Printing

    pub fn pp_in(&mut self, lctx: &LocalContext, e: &Expr) -> String {
        let e = self.el.instantiate(e);
        elab::pp::Printer::new(self.el.env(), lctx, self.el.st).print(&e)
    }

    pub fn pp_g(&mut self, g: MVarId, e: &Expr) -> String {
        match self.goal_lctx(g) {
            Ok(l) => self.pp_in(&l, e),
            Err(_) => self.el.pp(e),
        }
    }

    pub fn pp_goal(&mut self, g: MVarId) -> String {
        let Ok(lctx) = self.goal_lctx(g) else { return String::new() };
        let mut out = String::new();
        if let Some(t) = self.goal_tag(g) {
            out.push_str(&format!("case {t}\n"));
        }
        for d in lctx.decls() {
            if self.is_aux(d.fvar) {
                continue;
            }
            let ty = self.pp_in(&lctx, &d.ty);
            match &d.value {
                Some(v) => {
                    let v = self.pp_in(&lctx, v);
                    out.push_str(&format!("{} : {ty} := {v}\n", d.name));
                }
                None => out.push_str(&format!("{} : {ty}\n", d.name)),
            }
        }
        let t = self.goal_type(g).unwrap_or_else(|_| Expr::prop());
        let t = self.pp_in(&lctx, &t);
        out.push_str(&format!("⊢ {t}"));
        out
    }

    pub fn pp_goals(&mut self, gs: &[MVarId]) -> String {
        let v: Vec<String> = gs.iter().map(|g| self.pp_goal(*g)).collect();
        v.join("\n\n")
    }

    // ------------------------------------------------------------------
    // Meta helpers (in the current local context)

    pub fn instantiate(&mut self, e: &Expr) -> Expr {
        self.el.instantiate(e)
    }

    pub fn infer(&mut self, e: &Expr) -> EResult<Expr> {
        let span = self.span;
        let t = self.el.infer(e, span)?;
        Ok(self.el.instantiate(&t))
    }

    pub fn whnf(&mut self, e: &Expr) -> Expr {
        self.el.whnf(e)
    }

    pub fn whnf_r(&mut self, e: &Expr) -> Expr {
        let e = self.el.instantiate(e);
        self.el.meta.whnf_r(&e)
    }

    pub fn is_def_eq(&mut self, a: &Expr, b: &Expr) -> EResult<bool> {
        let span = self.span;
        self.el.is_def_eq(a, b, span)
    }

    pub fn is_def_eq_r(&mut self, a: &Expr, b: &Expr) -> EResult<bool> {
        let span = self.span;
        let r = self.el.meta.with_transparency(elab::Transparency::Reducible, |m| m.is_def_eq(a, b));
        r.map_err(|e| self.el.merr(span, e))
    }

    pub fn get_level(&mut self, ty: &Expr) -> EResult<Level> {
        let span = self.span;
        let l = self.el.get_level(ty, span)?;
        Ok(self.el.meta.instantiate_level_mvars(&l))
    }

    pub fn is_prop(&mut self, ty: &Expr) -> bool {
        self.el.meta.is_prop(ty).unwrap_or(false)
    }

    pub fn env(&self) -> &'a kernel::Environment {
        self.el.env()
    }

    pub fn has_const(&self, n: &str) -> bool {
        self.el.env().contains(&Name::from_dotted(n))
    }

    /// `c.{?u…}` with fresh level metavariables.
    pub fn mk_const(&mut self, n: &Name) -> EResult<Expr> {
        let span = self.span;
        self.el.mk_const(n, None, span)
    }

    /// Lean's `mkAppM`: `c` applied to the explicit `args`, implicit
    /// arguments solved by unification and instance arguments by instance
    /// resolution.
    pub fn mk_app(&mut self, c: &str, args: &[Expr]) -> EResult<Expr> {
        let n = Name::from_dotted(c);
        if !self.el.env().contains(&n) {
            return err(self.span, format!("`{c}` is needed here but is not declared"));
        }
        let f = self.mk_const(&n)?;
        self.mk_app_e(f, args)
    }

    pub fn mk_app_e(&mut self, f: Expr, args: &[Expr]) -> EResult<Expr> {
        let mut ty = self.infer(&f)?;
        let mut e = f.clone();
        let mut insts = Vec::new();
        let mut i = 0;
        loop {
            let w = match ty.kind() {
                ExprKind::Pi(..) => ty.clone(),
                _ => {
                    if i >= args.len() {
                        break;
                    }
                    self.whnf(&ty)
                }
            };
            let ExprKind::Pi(_, bi, d, b) = w.kind() else {
                let pf = self.el.pp(&f);
                return err(self.span, format!("mk_app: too many arguments for {pf}"));
            };
            if *bi == BinderInfo::Default {
                if i >= args.len() {
                    break;
                }
                let a = &args[i];
                i += 1;
                let at = self.infer(a)?;
                if !self.is_def_eq(&at, d)? {
                    let (pa, pt, pd, pf) = (self.el.pp(a), self.el.pp(&at), self.el.pp(d), self.el.pp(&f));
                    return err(
                        self.span,
                        format!("application type mismatch in {pf}: argument\n  {pa}\nhas type\n  {pt}\nbut is expected to have type\n  {pd}"),
                    );
                }
                e = Expr::app(e, a.clone());
                ty = b.instantiate1(a);
            } else {
                let kind = if *bi == BinderInfo::InstImplicit { MVarKind::Synthetic } else { MVarKind::Natural };
                let m = self.el.meta.mk_fresh_expr_mvar(d.clone(), kind);
                if *bi == BinderInfo::InstImplicit {
                    insts.push(m.clone());
                }
                e = Expr::app(e, m.clone());
                ty = b.instantiate1(&m);
            }
        }
        for m in insts {
            self.synth_inst_mvar(&m)?;
        }
        Ok(self.instantiate(&e))
    }

    /// Solve an instance metavariable by instance resolution.
    pub fn synth_inst_mvar(&mut self, m: &Expr) -> EResult<()> {
        let m = self.instantiate(m);
        let Some(id) = m.as_mvar() else { return Ok(()) };
        let ty = self.el.meta.mvar_type(id).map_err(|e| self.el.merr(self.span, e))?;
        let ty = self.instantiate(&ty);
        let mut steps = 0;
        match self.el.synth_instance(&ty, 0, &mut steps) {
            Some(v) => {
                if self.is_def_eq(&m, &v)? {
                    Ok(())
                } else {
                    let p = self.el.pp(&ty);
                    err(self.span, format!("synthesized instance does not match\n  {p}"))
                }
            }
            None => {
                let p = self.el.pp(&ty);
                err(self.span, format!("failed to synthesize instance\n  {p}"))
            }
        }
    }

    /// Unassigned metavariables of `e`, following delayed assignments to
    /// their pending goals (Lean's `getMVarsNoDelayed`), in order.
    pub fn collect_goals(&mut self, e: &Expr) -> Vec<MVarId> {
        let mut out = Vec::new();
        let mut seen = Vec::new();
        self.collect_goals_rec(e, &mut out, &mut seen);
        out
    }

    fn collect_goals_rec(&mut self, e: &Expr, out: &mut Vec<MVarId>, seen: &mut Vec<MVarId>) {
        let e = self.instantiate(e);
        for m in elab::util::collect_mvars(&e) {
            if seen.contains(&m) {
                continue;
            }
            seen.push(m);
            if self.el.meta.mctx.is_assigned(m) {
                continue;
            }
            if let Some(da) = self.el.meta.mctx.delayed_assignment(m).cloned() {
                self.collect_goals_rec(&Expr::mvar(da.pending), out, seen);
                continue;
            }
            out.push(m);
        }
    }

    // ------------------------------------------------------------------
    // Elaboration of terms inside tactics

    /// Elaborate `t` in the context of goal `g` (against `expected`),
    /// synthesizing everything pending (including nested `by` blocks).
    pub fn elab_in(&mut self, g: MVarId, t: &Term, expected: Option<&Expr>) -> EResult<Expr> {
        let lctx = self.goal_lctx(g)?;
        self.in_lctx(lctx, |tm| tm.elab_here(t, expected))
    }

    /// Elaborate `t` in the current local context.
    pub fn elab_here(&mut self, t: &Term, expected: Option<&Expr>) -> EResult<Expr> {
        let nerr = self.el.errors.len();
        let r = (|| {
            let e = match expected {
                Some(ty) => self.el.elab_term_ensuring(t, Some(ty))?,
                None => self.el.elab_term(t, None)?,
            };
            self.el.synthesize(true, t.span)?;
            Ok(e)
        })();
        if self.el.errors.len() > nerr {
            let first = self.el.errors[nerr].clone();
            self.el.errors.truncate(nerr);
            return Err(first);
        }
        let e = r?;
        Ok(self.instantiate(&e))
    }

    /// Elaborate `t` in goal `g`'s context, leaving instance problems that
    /// still have metavariables pending (and tactic blocks unrun), as Lean's
    /// `elabTerm (mayPostpone := true)` inside `withSynthesize`: a later
    /// unification (the rewrite's, for `rw`) may determine them. [`Self::finish_elab`]
    /// completes them.
    pub fn elab_in_postponing(&mut self, g: MVarId, t: &Term) -> EResult<Expr> {
        let lctx = self.goal_lctx(g)?;
        self.in_lctx(lctx, |tm| {
            let nerr = tm.el.errors.len();
            let r = (|| {
                let e = tm.el.elab_term(t, None)?;
                tm.el.synthesize_keeping_instances(t.span)?;
                Ok(e)
            })();
            if tm.el.errors.len() > nerr {
                let first = tm.el.errors[nerr].clone();
                tm.el.errors.truncate(nerr);
                return Err(first);
            }
            let e = r?;
            Ok(tm.instantiate(&e))
        })
    }

    /// Complete the problems left by [`Self::elab_in_postponing`].
    pub fn finish_elab(&mut self, span: Span) -> EResult<()> {
        let nerr = self.el.errors.len();
        let r = self.el.synthesize(true, span);
        if self.el.errors.len() > nerr {
            let first = self.el.errors[nerr].clone();
            self.el.errors.truncate(nerr);
            return Err(first);
        }
        r
    }

    /// Elaborate a type in goal `g`'s context.
    pub fn elab_type_in(&mut self, g: MVarId, t: &Term) -> EResult<Expr> {
        self.elab_type_in_core(g, t, false)
    }

    /// [`Self::elab_type_in`], leaving instance problems (and tactic
    /// blocks) pending until [`Self::finish_elab`], so that they can be
    /// solved by unification first (`show`, `change`).
    pub fn elab_type_in_postponing(&mut self, g: MVarId, t: &Term) -> EResult<Expr> {
        self.elab_type_in_core(g, t, true)
    }

    fn elab_type_in_core(&mut self, g: MVarId, t: &Term, postponing: bool) -> EResult<Expr> {
        let lctx = self.goal_lctx(g)?;
        self.in_lctx(lctx, |tm| {
            let nerr = tm.el.errors.len();
            let r = (|| {
                let e = tm.el.elab_type(t)?;
                if postponing {
                    tm.el.synthesize_keeping_instances(t.span)?;
                } else {
                    tm.el.synthesize(true, t.span)?;
                }
                Ok(e)
            })();
            if tm.el.errors.len() > nerr {
                let first = tm.el.errors[nerr].clone();
                tm.el.errors.truncate(nerr);
                return Err(first);
            }
            let e = r?;
            Ok(tm.instantiate(&e))
        })
    }

    /// The id the next metavariable will get (metavariables created later
    /// have larger ids).
    pub fn mvar_mark(&self) -> u64 {
        elab::MetaCtx::peek_next_id()
    }

    // ------------------------------------------------------------------
    // Basic goal operations

    /// Introduce one binder of goal `g` (`Π` or `let`, after whnf if
    /// needed). Returns the new local and the new goal.
    pub fn intro1(&mut self, g: MVarId, name: Option<Name>) -> EResult<(FVarId, MVarId)> {
        let ty = self.goal_type(g)?;
        let lctx = self.goal_lctx(g)?;
        let tag = self.goal_tag(g);
        self.in_lctx(lctx, |tm| {
            let ty = match ty.kind() {
                ExprKind::Pi(..) | ExprKind::Let(..) => ty.clone(),
                _ => {
                    let w = tm.whnf(&ty);
                    match w.kind() {
                        ExprKind::Pi(..) | ExprKind::Let(..) => w,
                        _ => {
                            let p = tm.el.pp(&ty);
                            return err(tm.span, format!("no additional binders to introduce in goal\n  ⊢ {p}"));
                        }
                    }
                }
            };
            let (x, body) = match ty.kind() {
                ExprKind::Pi(n, bi, d, b) => {
                    let nm = name.unwrap_or_else(|| inaccessible(n));
                    let x = tm.el.meta.push_local(nm, *bi, d.clone());
                    (x.clone(), b.instantiate1(&x))
                }
                ExprKind::Let(n, t, v, b) => {
                    let nm = name.unwrap_or_else(|| inaccessible(n));
                    let x = tm.el.meta.push_let(nm, t.clone(), v.clone());
                    (x.clone(), b.instantiate1(&x))
                }
                _ => unreachable!("checked above"),
            };
            let new_lctx = tm.el.meta.lctx_arc();
            let ng = tm.mk_goal(new_lctx, body, tag);
            let v = tm.el.meta.mk_lambda_fvars(std::slice::from_ref(&x), &Expr::mvar(ng));
            let v = v.map_err(|e| tm.el.merr(tm.span, e))?;
            tm.assign(g, v);
            Ok((x.as_fvar().expect("local"), ng))
        })
    }

    /// `intro` for each name, in order.
    pub fn intro_n(&mut self, mut g: MVarId, names: &[Option<Name>]) -> EResult<(Vec<FVarId>, MVarId)> {
        let mut xs = Vec::new();
        for n in names {
            let (x, ng) = self.intro1(g, n.clone())?;
            xs.push(x);
            g = ng;
        }
        Ok((xs, g))
    }

    /// The locals of `lctx` after (and including) the first of `xs` that
    /// depend on one of `xs` (transitively), in context order, `xs`
    /// included.
    pub fn dependents(&mut self, lctx: &LocalContext, xs: &[FVarId]) -> Vec<FVarId> {
        let mut out: Vec<FVarId> = Vec::new();
        for d in lctx.decls() {
            if xs.contains(&d.fvar) {
                out.push(d.fvar);
                continue;
            }
            if out.is_empty() {
                continue;
            }
            let ty = self.instantiate(&d.ty);
            let mut dep = elab::util::has_any_fvar(&ty, &out);
            if let Some(v) = &d.value {
                let v = self.instantiate(v);
                dep |= elab::util::has_any_fvar(&v, &out);
            }
            if dep {
                out.push(d.fvar);
            }
        }
        out
    }

    /// Separate the declaration being defined (the local for recursive
    /// calls, whose type may mention section variables) from locals to
    /// revert: as in Lean, it is cleared instead, unless `target`
    /// mentions it.
    pub fn split_aux(&mut self, deps: Vec<FVarId>, target: &Expr) -> EResult<(Vec<FVarId>, Vec<FVarId>)> {
        let (aux, deps): (Vec<FVarId>, Vec<FVarId>) = deps.into_iter().partition(|x| self.is_aux(*x));
        let t = self.instantiate(target);
        if aux.iter().any(|a| t.has_fvar_id(*a)) {
            return err(self.span, "cannot revert the declaration being defined");
        }
        Ok((deps, aux))
    }

    /// Revert `xs` (and everything depending on them) from goal `g`:
    /// returns the reverted locals (in order) and the new goal
    /// `Π reverted, target`.
    pub fn revert(&mut self, g: MVarId, xs: &[FVarId]) -> EResult<(Vec<FVarId>, MVarId)> {
        let lctx = self.goal_lctx(g)?;
        let target = self.goal_type(g)?;
        let tag = self.goal_tag(g);
        let all = self.dependents(&lctx, xs);
        if all.is_empty() {
            return Ok((all, g));
        }
        if xs.iter().any(|x| self.is_aux(*x)) {
            return err(self.span, "cannot revert the declaration being defined");
        }
        let (all, aux) = self.split_aux(all, &target)?;
        let fv: Vec<Expr> = all.iter().map(|x| Expr::fvar(*x)).collect();
        let new_ty = self.in_lctx(lctx.clone(), |tm| tm.el.meta.mk_pi_fvars(&fv, &target).map_err(|e| tm.el.merr(tm.span, e)))?;
        let removed: Vec<FVarId> = all.iter().chain(aux.iter()).copied().collect();
        let new_lctx = Arc::new(lctx.without(&removed));
        let ng = self.mk_goal(new_lctx, new_ty, tag);
        let args: Vec<Expr> =
            all.iter().filter(|x| lctx.get(**x).is_some_and(|d| !d.is_let())).map(|x| Expr::fvar(*x)).collect();
        self.assign(g, Expr::apps(Expr::mvar(ng), args));
        Ok((all, ng))
    }

    /// Remove hypothesis `x` from goal `g`.
    pub fn clear(&mut self, g: MVarId, x: FVarId) -> EResult<MVarId> {
        let lctx = self.goal_lctx(g)?;
        let target = self.goal_type(g)?;
        let name = lctx.get(x).map(|d| d.name.clone()).unwrap_or_else(Name::anon);
        if elab::util::has_any_fvar(&target, &[x]) {
            return err(self.span, format!("cannot clear `{name}`: the goal depends on it"));
        }
        for d in lctx.decls() {
            if d.fvar == x {
                continue;
            }
            let ty = self.instantiate(&d.ty);
            let dv = d.value.as_ref().map(|v| self.instantiate(v));
            if elab::util::has_any_fvar(&ty, &[x]) || dv.is_some_and(|v| elab::util::has_any_fvar(&v, &[x])) {
                return err(self.span, format!("cannot clear `{name}`: `{}` depends on it", d.name));
            }
        }
        let tag = self.goal_tag(g);
        let ng = self.mk_goal(Arc::new(lctx.without(&[x])), target, tag);
        self.assign(g, Expr::mvar(ng));
        Ok(ng)
    }

    /// Try to clear; keep the goal if impossible.
    pub fn try_clear(&mut self, g: MVarId, x: FVarId) -> MVarId {
        let s = self.save();
        match self.clear(g, x) {
            Ok(ng) => ng,
            Err(_) => {
                self.restore(&s);
                g
            }
        }
    }

    /// Change the target of `g` to the definitionally equal `ty`.
    pub fn change_target(&mut self, g: MVarId, ty: Expr) -> EResult<MVarId> {
        let lctx = self.goal_lctx(g)?;
        let tag = self.goal_tag(g);
        let ng = self.mk_goal(lctx, ty, tag);
        self.assign(g, Expr::mvar(ng));
        Ok(ng)
    }

    /// Add `name : ty := proof`-like hypothesis (`have`): the new goal has
    /// `name : ty` and `g := (fun name => ?new) proof`.
    pub fn assert_hyp(&mut self, g: MVarId, name: Name, ty: Expr, proof: Expr) -> EResult<(FVarId, MVarId)> {
        let target = self.goal_type(g)?;
        let lctx = self.goal_lctx(g)?;
        let tag = self.goal_tag(g);
        self.in_lctx(lctx, |tm| {
            let x = tm.el.meta.push_local(name, BinderInfo::Default, ty);
            let nl = tm.el.meta.lctx_arc();
            let ng = tm.mk_goal(nl, target, tag);
            let lam = tm.el.meta.mk_lambda_fvars(std::slice::from_ref(&x), &Expr::mvar(ng));
            let lam = lam.map_err(|e| tm.el.merr(tm.span, e))?;
            tm.assign(g, Expr::app(lam, proof));
            Ok((x.as_fvar().expect("local"), ng))
        })
    }

    /// Replace hypothesis `x` by `x' : ty` proved by `proof` (which may
    /// mention `x`); `x` is cleared if possible. The new hypothesis keeps
    /// the name.
    pub fn replace_hyp(&mut self, g: MVarId, x: FVarId, ty: Expr, proof: Expr) -> EResult<(FVarId, MVarId)> {
        let lctx = self.goal_lctx(g)?;
        let name = lctx.get(x).map(|d| d.name.clone()).unwrap_or_else(|| Name::from("h"));
        let (y, ng) = self.assert_hyp(g, name, ty, proof)?;
        let ng = self.try_clear(ng, x);
        Ok((y, ng))
    }

    /// Close `g` with a proof of `False`.
    pub fn close_with_false(&mut self, g: MVarId, pf: Expr) -> EResult<()> {
        let target = self.goal_type(g)?;
        let lctx = self.goal_lctx(g)?;
        let v = self.in_lctx(lctx, |tm| {
            let u = tm.get_level(&target)?;
            Ok(Expr::apps(Expr::cnst(Name::from("False.elim"), vec![u]), [target.clone(), pf]))
        })?;
        self.assign(g, v);
        Ok(())
    }

    // ------------------------------------------------------------------
    // Inductive types

    /// `(I, levels, args)` if `ty` reduces to an application of an
    /// inductive type.
    pub fn inductive_app(&mut self, ty: &Expr) -> Option<(kernel::env::InductiveVal, Vec<Level>, Vec<Expr>)> {
        let w = self.whnf(ty);
        let (h, args) = w.get_app_fn_args();
        let (n, ls) = h.as_const()?;
        match self.env().get(n) {
            Some(ConstantInfo::Inductive(iv)) => Some((iv.clone(), ls.to_vec(), args)),
            _ => None,
        }
    }

    pub fn ctor_val(&self, c: &Name) -> Option<kernel::env::ConstructorVal> {
        match self.env().get(c) {
            Some(ConstantInfo::Constructor(cv)) => Some(cv.clone()),
            _ => None,
        }
    }

    /// If `e` (after whnf) is a constructor application: the constructor,
    /// its levels, and its arguments (params then fields). Nat literals are
    /// turned into `Nat.zero` / `Nat.succ`.
    pub fn ctor_app(&mut self, e: &Expr) -> Option<(kernel::env::ConstructorVal, Vec<Level>, Vec<Expr>)> {
        // `a + k` (a literal `k > 0`) is `Nat.succ (a + (k - 1))`, keeping the
        // field readable (whnf would unfold the addition).
        let p = crate::canon::nat_prim(e).unwrap_or_else(|| e.clone());
        if let (h, pa) = p.get_app_fn_args()
            && h.is_const_named(&Name::from("Nat.add"))
            && pa.len() == 2
            && let Some(k) = crate::linnorm::nat_lit_value(&pa[1])
            && k > num_traits::Zero::zero()
            && let Some(cv) = self.ctor_val(&Name::from("Nat.succ"))
        {
            let k1 = k - 1u32;
            let field = if num_traits::Zero::is_zero(&k1) {
                pa[0].clone()
            } else {
                elab::util::mk_nat_hadd(self.env(), pa[0].clone(), Expr::nat_lit(k1.clone()))
                    .unwrap_or_else(|| Expr::apps(c0("Nat.add"), [pa[0].clone(), Expr::nat_lit(k1.clone())]))
            };
            return Some((cv, Vec::new(), vec![field]));
        }
        let w = self.whnf(e);
        let w = match w.kind() {
            ExprKind::Lit(kernel::Literal::Nat(n)) => {
                use num_traits::Zero;
                if n.is_zero() {
                    c0("Nat.zero")
                } else {
                    Expr::app(c0("Nat.succ"), Expr::nat_lit((**n).clone() - 1u32))
                }
            }
            _ => w,
        };
        let (h, args) = w.get_app_fn_args();
        let (n, ls) = h.as_const()?;
        let cv = self.ctor_val(n)?;
        if args.len() != (cv.nparams + cv.nfields) as usize {
            return None;
        }
        Some((cv, ls.to_vec(), args))
    }
}
