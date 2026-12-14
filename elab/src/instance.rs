//! Instance resolution: a depth-limited depth-first search over local
//! instances (locals whose type is headed by the class) and the global
//! `instance` declarations of the class (most recent and highest priority
//! first). A candidate's type is instantiated with fresh metavariables, its
//! conclusion unified with the goal, and its instance-implicit arguments
//! solved recursively; on failure every assignment is rolled back.
//!
//! A goal that still contains metavariables is postponed; at the end of
//! elaboration it is tried anyway (the solution may then assign them, as
//! Lean's default instances / out-params would).

use crate::diag::{EResult, ElabError};
use crate::mctx::MVarKind;
use crate::term::{Elab, Origin};
use crate::util::has_expr_mvar;
use kernel::expr::MVarId;
use kernel::{BinderInfo, Expr, ExprKind, Name};
use syntax::Span;

const MAX_DEPTH: usize = 32;
const MAX_STEPS: usize = 20_000;

impl<'a> Elab<'a> {
    /// Try the instance problems from index `start`. Returns whether one
    /// was solved.
    pub(crate) fn synth_instances_from(&mut self, start: usize, allow_mvars: bool) -> EResult<bool> {
        let mut progress = false;
        let mut i = start;
        while i < self.inst_problems.len() {
            let p = self.inst_problems[i].clone();
            if self.try_synth(p.mvar, p.span, allow_mvars)? {
                self.inst_problems.remove(i);
                progress = true;
            } else {
                i += 1;
            }
        }
        Ok(progress)
    }

    /// `Ok(true)`: solved; `Ok(false)`: postponed; `Err`: no instance.
    fn try_synth(&mut self, m: MVarId, span: Span, allow_mvars: bool) -> EResult<bool> {
        if self.meta.mctx.is_assigned(m) {
            return Ok(true);
        }
        let Some(decl) = self.meta.mctx.decl(m).cloned() else {
            return Ok(true);
        };
        let goal = self.instantiate(&decl.ty);
        if has_expr_mvar(&goal) && !allow_mvars {
            return Ok(false);
        }
        let saved = std::mem::replace(&mut self.meta.lctx, decl.lctx.clone());
        let mut steps = 0;
        let r = self.synth_instance(&goal, 0, &mut steps);
        self.meta.lctx = saved;
        match r {
            Some(v) => {
                if self.is_def_eq(&Expr::mvar(m), &v, span)? {
                    Ok(true)
                } else {
                    Err(ElabError::new(span, format!("synthesized instance does not match\n  {}", self.pp(&v))))
                }
            }
            None if has_expr_mvar(&goal) && !allow_mvars => Ok(false),
            None => {
                if let Some(o) = self.origins.iter_mut().find(|o| o.0 == m) {
                    o.2 = Origin::Error;
                }
                Err(ElabError::new(span, format!("failed to synthesize instance\n  {}", self.pp(&goal))))
            }
        }
    }

    /// Find an instance of `goal` (in the current local context).
    pub fn synth_instance(&mut self, goal: &Expr, depth: usize, steps: &mut usize) -> Option<Expr> {
        if depth > MAX_DEPTH || *steps > MAX_STEPS {
            return None;
        }
        *steps += 1;
        let goal = self.instantiate(goal);
        // Π-goals: introduce the binders.
        if let ExprKind::Pi(..) = goal.kind() {
            let len = self.meta.num_locals();
            let mut xs = Vec::new();
            let mut t = goal.clone();
            while let ExprKind::Pi(n, bi, d, b) = t.kind() {
                let x = self.meta.push_local(n.clone(), *bi, d.clone());
                t = b.instantiate1(&x);
                xs.push(x);
            }
            let r = self.synth_instance(&t, depth + 1, steps).and_then(|v| self.meta.mk_lambda_fvars(&xs, &v).ok());
            self.meta.pop_locals_to(len);
            return r;
        }
        let class = goal.get_app_fn().as_const().map(|(n, _)| n.clone())?;
        let mut cands: Vec<Expr> = Vec::new();
        let decls = self.meta.lctx().decls().to_vec();
        for d in decls.iter().rev() {
            let mut t = self.instantiate(&d.ty);
            while let ExprKind::Pi(_, _, _, b) = t.kind() {
                t = b.clone();
            }
            if t.get_app_fn().is_const_named(&class) {
                cands.push(d.to_expr());
            }
        }
        let globals: Vec<Name> = self.st.instances_of(&class).iter().map(|i| i.name.clone()).collect();
        for g in globals {
            if let Ok(c) = self.mk_const(&g, None, Span::default()) {
                cands.push(c);
            }
        }
        let saved_postpone = self.meta.config.postpone;
        self.meta.config.postpone = false;
        let mut result = None;
        for cand in cands {
            let cp = self.meta.mctx.save();
            if let Some(v) = self.try_instance(&cand, &goal, depth, steps) {
                result = Some(v);
                break;
            }
            self.meta.mctx.restore(cp);
        }
        self.meta.config.postpone = saved_postpone;
        result
    }

    fn try_instance(&mut self, cand: &Expr, goal: &Expr, depth: usize, steps: &mut usize) -> Option<Expr> {
        let mut val = cand.clone();
        let mut ty = self.meta.infer_type(cand).ok()?;
        let mut subgoals = Vec::new();
        loop {
            let t = self.instantiate(&ty);
            let ExprKind::Pi(_, bi, d, b) = t.kind() else {
                break;
            };
            let kind = if *bi == BinderInfo::InstImplicit { MVarKind::Synthetic } else { MVarKind::Natural };
            let m = self.meta.mk_fresh_expr_mvar(d.clone(), kind);
            if *bi == BinderInfo::InstImplicit {
                subgoals.push(m.clone());
            }
            val = Expr::app(val, m.clone());
            ty = b.instantiate1(&m);
        }
        if !self.meta.is_def_eq(&ty, goal).unwrap_or(false) {
            return None;
        }
        for sg in subgoals {
            let id = sg.as_mvar()?;
            if self.meta.mctx.is_assigned(id) {
                continue;
            }
            let sgty = self.meta.mvar_type(id).ok()?;
            let v = self.synth_instance(&sgty, depth + 1, steps)?;
            if !self.meta.is_def_eq(&sg, &v).unwrap_or(false) {
                return None;
            }
        }
        Some(self.instantiate(&val))
    }
}
