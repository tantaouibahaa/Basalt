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
        // An instance metavariable abstracted over locals (`?m := ?n xs`,
        // see `elim_mvar_deps`) must still be synthesized.
        if self.meta.mctx.is_assigned(m) && !has_expr_mvar(&self.instantiate(&Expr::mvar(m))) {
            return Ok(true);
        }
        let Some(decl) = self.meta.mctx.decl(m).cloned() else {
            return Ok(true);
        };
        let goal = self.instantiate(&decl.ty);
        if self.inputs_have_mvars(&goal) && !allow_mvars {
            return Ok(false);
        }
        let saved = std::mem::replace(&mut self.meta.lctx, decl.lctx.clone());
        let r = self.synth_and_assign(m, &goal, span);
        self.meta.lctx = saved;
        match r? {
            Some(true) => Ok(true),
            Some(false) => {
                self.mark_error(m);
                let v = self.instantiate(&Expr::mvar(m));
                Err(ElabError::new(span, format!("synthesized instance does not match\n  {}", self.pp(&v))))
            }
            None => {
                self.mark_error(m);
                Err(ElabError::new(span, format!("failed to synthesize instance\n  {}", self.pp(&goal))))
            }
        }
    }

    fn mark_error(&mut self, m: MVarId) {
        if let Some(o) = self.origins.iter_mut().find(|o| o.0 == m) {
            o.2 = Origin::Error;
        }
    }

    /// Search an instance of `goal` (in the current local context) and
    /// assign it to `m`. `None`: no instance; `Some(false)`: it does not
    /// match `m`'s current value. Out-params are replaced by fresh
    /// metavariables for the search: the instance found determines them.
    fn synth_and_assign(&mut self, m: MVarId, goal: &Expr, span: Span) -> EResult<Option<bool>> {
        let (search, outs) = self.abstract_out_params(goal);
        let mut steps = 0;
        let Some(v) = self.synth_instance(&search, 0, &mut steps) else { return Ok(None) };
        if outs {
            let found = self.instantiate(&search);
            if !self.is_def_eq(goal, &found, span)? {
                return Ok(None);
            }
        }
        Ok(Some(self.is_def_eq(&Expr::mvar(m), &v, span)?))
    }

    /// Whether the arguments of `goal` other than out-params have
    /// metavariables.
    fn inputs_have_mvars(&self, goal: &Expr) -> bool {
        let (f, args) = goal.get_app_fn_args();
        let outs = f.as_const().and_then(|(c, _)| self.st.out_params.get(c));
        match outs {
            Some(pos) => args.iter().enumerate().any(|(i, a)| !pos.contains(&i) && has_expr_mvar(a)),
            None => has_expr_mvar(goal),
        }
    }

    /// `goal` with its out-param arguments replaced by fresh metavariables
    /// (and whether there were any).
    fn abstract_out_params(&mut self, goal: &Expr) -> (Expr, bool) {
        let (f, args) = goal.get_app_fn_args();
        let Some((c, _)) = f.as_const() else { return (goal.clone(), false) };
        let Some(pos) = self.st.out_params.get(c).cloned() else { return (goal.clone(), false) };
        let mut args: Vec<Expr> = args.to_vec();
        for i in pos {
            if i < args.len() {
                let Ok(ty) = self.meta.infer_type(&args[i]) else { return (goal.clone(), false) };
                args[i] = self.meta.mk_fresh_expr_mvar(ty, MVarKind::Natural);
            }
        }
        (Expr::apps(f.clone(), args), true)
    }

    /// Lean's default instances (`@[default_instance]`): when elaboration
    /// is stuck, an instance problem whose goal still has metavariables is
    /// solved by a default instance of its class, highest priority first;
    /// the default instance's own instance arguments become new problems.
    /// Returns whether one was applied.
    pub(crate) fn apply_default_instances(&mut self) -> EResult<bool> {
        if self.st.default_instances.is_empty() {
            return Ok(false);
        }
        let mut prios: Vec<u32> = self.st.default_instances.iter().map(|d| d.2).collect();
        prios.sort_unstable_by(|a, b| b.cmp(a));
        prios.dedup();
        for prio in prios {
            for i in 0..self.inst_problems.len() {
                let p = self.inst_problems[i].clone();
                if self.meta.mctx.is_assigned(p.mvar) && !has_expr_mvar(&self.instantiate(&Expr::mvar(p.mvar))) {
                    continue;
                }
                let Some(decl) = self.meta.mctx.decl(p.mvar).cloned() else { continue };
                let goal = self.instantiate(&decl.ty);
                if !has_expr_mvar(&goal) {
                    continue;
                }
                let Some((class, _)) = goal.get_app_fn().as_const() else { continue };
                let class = class.clone();
                let cands: Vec<Name> = self
                    .st
                    .default_instances
                    .iter()
                    .filter(|d| d.0 == class && d.2 == prio)
                    .map(|d| d.1.clone())
                    .collect();
                for inst in cands {
                    let saved = std::mem::replace(&mut self.meta.lctx, decl.lctx.clone());
                    let cp = self.meta.mctx.save();
                    let r = self.try_default_instance(&inst, &goal, p.span);
                    self.meta.lctx = saved;
                    match r {
                        Some((v, subgoals)) if self.meta.is_def_eq(&Expr::mvar(p.mvar), &v).unwrap_or(false) => {
                            self.inst_problems.remove(i);
                            for sg in subgoals {
                                self.origins.push((sg, p.span, Origin::Instance));
                                self.inst_problems.push(crate::term::InstProblem { mvar: sg, span: p.span });
                            }
                            return Ok(true);
                        }
                        _ => self.meta.mctx.restore(cp),
                    }
                }
            }
        }
        Ok(false)
    }

    fn try_default_instance(&mut self, inst: &Name, goal: &Expr, span: Span) -> Option<(Expr, Vec<MVarId>)> {
        let cand = self.mk_const(inst, None, span).ok()?;
        let mut val = cand.clone();
        let mut ty = self.meta.infer_type(&cand).ok()?;
        let mut subgoals = Vec::new();
        loop {
            let mut t = self.instantiate(&ty);
            if !t.is_pi() {
                t = self.meta.whnf_r(&t);
            }
            let ExprKind::Pi(_, bi, d, b) = t.kind() else {
                break;
            };
            let kind = if *bi == BinderInfo::InstImplicit { MVarKind::Synthetic } else { MVarKind::Natural };
            let m = self.meta.mk_fresh_expr_mvar(d.clone(), kind);
            if *bi == BinderInfo::InstImplicit {
                subgoals.push(m.as_mvar()?);
            }
            val = Expr::app(val, m.clone());
            ty = b.instantiate1(&m);
        }
        if !self.meta.is_def_eq(&ty, goal).unwrap_or(false) {
            return None;
        }
        Some((self.instantiate(&val), subgoals))
    }

    /// Find an instance of `goal` (in the current local context).
    pub fn synth_instance(&mut self, goal: &Expr, depth: usize, steps: &mut usize) -> Option<Expr> {
        if depth > MAX_DEPTH || *steps > MAX_STEPS {
            return None;
        }
        *steps += 1;
        let mut goal = self.instantiate(goal);
        // `DecidableEq α` is reducible to a Π-goal.
        if !goal.is_pi() && !goal.get_app_fn().as_const().is_some_and(|(c, _)| self.st.is_class(c)) {
            goal = self.meta.whnf_r(&goal);
        }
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
            // The definitions being elaborated (recursive references) are
            // not local instances.
            if self.pending_consts.iter().any(|(_, x)| x.as_fvar() == Some(d.fvar)) {
                continue;
            }
            let mut t = self.instantiate(&d.ty);
            loop {
                if let ExprKind::Pi(_, _, _, b) = t.kind() {
                    t = b.clone();
                    continue;
                }
                // `[DecidableEq α]`: unfold reducible abbreviations.
                if !t.has_loose_bvars() {
                    let w = self.meta.whnf_r(&t);
                    if w != t {
                        t = w;
                        continue;
                    }
                }
                break;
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
        // As in Lean, a candidate's conclusion is first matched against the
        // goal unfolding only reducible definitions and instances, so that
        // e.g. `Decidable (8 ≤ x)` is solved by `Nat.decLe 8 x` and not by
        // `Nat.decLt 7 x` (through `n < m := n + 1 ≤ m`, which would also
        // force evaluating the bound). Only if no candidate matches that
        // way are they tried again with default transparency.
        'outer: for strict in [true, false] {
            for cand in &cands {
                let cp = self.meta.mctx.save();
                if let Some(v) = self.try_instance(cand, &goal, depth, steps, strict) {
                    result = Some(v);
                    break 'outer;
                }
                self.meta.mctx.restore(cp);
            }
        }
        self.meta.config.postpone = saved_postpone;
        result
    }

    fn try_instance(&mut self, cand: &Expr, goal: &Expr, depth: usize, steps: &mut usize, strict: bool) -> Option<Expr> {
        let mut val = cand.clone();
        let mut ty = self.meta.infer_type(cand).ok()?;
        let mut subgoals = Vec::new();
        loop {
            let mut t = self.instantiate(&ty);
            if !t.is_pi() {
                t = self.meta.whnf_r(&t);
            }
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
        let ok = if strict {
            self.meta.with_transparency(crate::meta::Transparency::Instances, |m| m.is_def_eq(&ty, goal).unwrap_or(false))
        } else {
            self.meta.is_def_eq(&ty, goal).unwrap_or(false)
        };
        if !ok {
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
