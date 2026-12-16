//! Synthesis of pending metavariables (Lean's `synthesizeSyntheticMVars`)
//! and the final "everything solved" check.
//!
//! Loop, until nothing changes:
//! 1. resume postponed terms whose expected type is now known;
//! 2. solve instance problems whose goal has no metavariables;
//! 3. re-check postponed unification constraints.
//!
//! When stuck (only at the end of a declaration): force the first
//! postponed term (elaborating it with whatever type is known; numerals
//! default to `Nat`), then instance problems with metavariables, then the
//! final unification pass (first-order / constant approximation), and
//! finally run the tactic blocks, which see fully elaborated goals.

use crate::diag::{EResult, ElabError};
use crate::term::{Elab, Origin};
use crate::util::{collect_mvars, has_expr_mvar};
use kernel::Expr;
use rustc_hash::FxHashSet;
use syntax::Span;

impl<'a> Elab<'a> {
    pub fn synthesize(&mut self, final_pass: bool, span: Span) -> EResult<()> {
        for _ in 0..100_000 {
            let mut progress = self.resume_postponed(false)?;
            match self.synth_instances_from(0, false) {
                Ok(p) => progress |= p,
                Err(e) => {
                    self.report(e);
                    self.drop_failed_instances();
                }
            }
            if let Err(e) = self.meta.synthesize_postponed(false) {
                return Err(self.merr(span, e));
            }
            if progress {
                continue;
            }
            if !final_pass {
                return Ok(());
            }
            if self.apply_default_instances()? {
                continue;
            }
            if self.resume_postponed(true)? {
                continue;
            }
            match self.meta.fo_approx_one_postponed() {
                Ok(true) => continue,
                Ok(false) => {}
                Err(e) => return Err(self.merr(span, e)),
            }
            match self.synth_instances_from(0, true) {
                Ok(true) => continue,
                Ok(false) => {}
                Err(e) => {
                    self.report(e);
                    self.drop_failed_instances();
                    continue;
                }
            }
            if let Err(e) = self.meta.synthesize_postponed(true) {
                if !self.errors.is_empty() {
                    // Most likely a consequence of an error already reported.
                    return Err(ElabError::new(span, ""));
                }
                return Err(self.merr(span, e));
            }
            if self.run_tactics() {
                continue;
            }
            return Ok(());
        }
        Err(ElabError::new(span, "elaboration did not terminate"))
    }

    /// `synthesize` short of its final pass for instances: postponed terms
    /// are elaborated (forced if need be: numerals default to `Nat`), but
    /// instance problems whose goal still has metavariables stay pending
    /// (no default instances, no approximations, no tactic blocks), for a
    /// later unification to determine them; `synthesize(true, …)` finishes.
    pub fn synthesize_keeping_instances(&mut self, span: Span) -> EResult<()> {
        loop {
            self.synthesize(false, span)?;
            if !self.resume_postponed(true)? {
                return Ok(());
            }
        }
    }

    fn drop_failed_instances(&mut self) {
        let failed: Vec<_> = self.origins.iter().filter(|o| o.2 == Origin::Error).map(|o| o.0).collect();
        self.inst_problems.retain(|p| !failed.contains(&p.mvar));
    }

    /// Resume postponed terms: those whose expected type is known, or
    /// (with `force`) the first one regardless.
    pub(crate) fn resume_postponed(&mut self, force: bool) -> EResult<bool> {
        let ps = std::mem::take(&mut self.postponed);
        let mut keep = Vec::new();
        let mut progress = false;
        for p in ps {
            if progress && force {
                keep.push(p);
                continue;
            }
            // (A postponed term abstracted over locals, `?m := ?n xs`, is
            // still elaborated, and unified with that value.)
            if self.meta.mctx.is_assigned(p.mvar) && !has_expr_mvar(&self.instantiate(&Expr::mvar(p.mvar))) {
                progress = true;
                continue;
            }
            let saved_lctx = std::mem::replace(&mut self.meta.lctx, p.lctx.clone());
            let exp = self.instantiate(&p.expected);
            let stuck = self.is_stuck_type(&exp);
            if stuck && !force {
                self.meta.lctx = saved_lctx;
                keep.push(p);
                continue;
            }
            progress = true;
            let saved_ctx = std::mem::replace(&mut self.ctx, p.ctx.clone());
            let saved_mp = self.may_postpone;
            self.may_postpone = !force;
            let r = self.elab_term_ensuring(&p.term, Some(&exp));
            self.may_postpone = saved_mp;
            self.ctx = saved_ctx;
            self.meta.lctx = saved_lctx;
            let r = match r {
                Ok(v) if self.meta.mctx.is_assigned(p.mvar) => {
                    let saved_lctx = std::mem::replace(&mut self.meta.lctx, p.lctx.clone());
                    let ok = self.meta.is_def_eq(&Expr::mvar(p.mvar), &v).unwrap_or(false);
                    self.meta.lctx = saved_lctx;
                    if ok { Ok(None) } else { Err(ElabError::new(p.term.span, "could not assign postponed term")) }
                }
                Ok(v) => Ok(Some(v)),
                Err(e) => Err(e),
            };
            match r {
                Ok(None) => {}
                Ok(Some(v)) => self.meta.mctx.assign(p.mvar, v),
                Err(e) => {
                    self.report(e);
                    if let Some(o) = self.origins.iter_mut().find(|o| o.0 == p.mvar) {
                        o.2 = Origin::Error;
                    }
                }
            }
        }
        let newer = std::mem::take(&mut self.postponed);
        keep.extend(newer);
        self.postponed = keep;
        Ok(progress)
    }

    /// Run pending tactic blocks. Returns whether there were any.
    fn run_tactics(&mut self) -> bool {
        let ps = std::mem::take(&mut self.tactic_problems);
        if ps.is_empty() {
            return false;
        }
        for p in ps {
            if self.meta.mctx.is_assigned(p.mvar) {
                continue;
            }
            match self.tactics {
                Some(runner) => {
                    let lctx = self.meta.mctx.decl(p.mvar).map(|d| d.lctx.clone());
                    let saved = lctx.map(|l| std::mem::replace(&mut self.meta.lctx, l));
                    let r = runner.run(self, p.mvar, &p.tactics);
                    if let Some(s) = saved {
                        self.meta.lctx = s;
                    }
                    if let Err(e) = r {
                        self.report(e);
                    }
                }
                None => {
                    let goal = self.meta.mvar_type(p.mvar).map(|t| self.pp(&t)).unwrap_or_default();
                    self.report(ElabError::new(
                        p.span,
                        format!("tactics are not implemented yet; cannot solve goal\n  ⊢ {goal}"),
                    ));
                }
            }
            if !self.meta.mctx.is_assigned(p.mvar)
                && let Some(o) = self.origins.iter_mut().find(|o| o.0 == p.mvar)
            {
                o.2 = Origin::Error;
            }
        }
        true
    }

    /// Where and why the unassigned metavariable `m` was created: the first
    /// recorded origin whose metavariable is (or was assigned to an
    /// application headed by) `m`.
    pub fn mvar_origin(&mut self, m: kernel::expr::MVarId) -> Option<(Span, Origin)> {
        let origins = self.origins.clone();
        origins.into_iter().find_map(|(o, sp, kind)| {
            let v = self.instantiate(&Expr::mvar(o));
            (v.get_app_fn().as_mvar() == Some(m)).then_some((sp, kind))
        })
    }

    /// Report unsolved metavariables of `e` (with the origin of each, when
    /// known). Returns `true` if `e` is complete.
    pub fn check_unsolved(&mut self, e: &Expr, span: Span) -> bool {
        let e = self.instantiate(e);
        if !has_expr_mvar(&e) {
            return true;
        }
        let ms: FxHashSet<_> = collect_mvars(&e).into_iter().collect();
        let mut seen = FxHashSet::default();
        let mut reported = false;
        let mut silent = false;
        let origins = self.origins.clone();
        for (m, sp, kind) in origins {
            let v = self.instantiate(&Expr::mvar(m));
            let Some(root) = v.get_app_fn().as_mvar() else {
                continue;
            };
            if !ms.contains(&root) || !seen.insert(root) {
                continue;
            }
            let ty = self.meta.mvar_type(m).map(|t| self.pp(&t)).unwrap_or_default();
            let msg = match kind {
                Origin::Hole => {
                    format!("don't know how to synthesize placeholder\n  expected type: {ty}")
                }
                Origin::SyntheticHole => {
                    let name = self.meta.mctx.decl(m).and_then(|d| d.user_name.clone());
                    match name {
                        Some(n) => format!("unsolved goal ?{n}\n  ⊢ {ty}"),
                        None => format!("unsolved goal ?_\n  ⊢ {ty}"),
                    }
                }
                Origin::ImplicitArg => {
                    format!("don't know how to synthesize implicit argument of type\n  {ty}")
                }
                Origin::Instance => format!("failed to synthesize instance\n  {ty}"),
                Origin::Postponed => {
                    format!("could not elaborate term: its expected type is unknown\n  {ty}")
                }
                Origin::Tactic | Origin::Error => {
                    silent = true;
                    continue;
                }
            };
            self.report(ElabError::new(sp, msg));
            reported = true;
        }
        if !reported && !silent {
            let s = self.pp(&e);
            self.report(ElabError::new(span, format!("unsolved metavariables in\n  {s}")));
        }
        false
    }
}
