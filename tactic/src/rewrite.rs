//! `rw`/`rewrite`/`rwa` (Lean's `Lean.MVarId.rewrite`).
//!
//! For a rule `h : ∀ xs, l = r` the arguments `xs` become metavariables;
//! `kabstract` finds the instances of `l` in the target (pre-order, left
//! to right, up to instances-transparency defeq; the first match fixes the
//! metavariables, later ones must match the instantiated pattern; if no
//! subterm matches and the pattern has metavariables, the candidates with
//! the pattern's head are compared again with default transparency) and
//! replaces them by a bound variable, giving the motive `fun x => e[x]`.
//! The new goal is `e[r]` and the old one is closed by
//! `Eq.mpr (congrArg motive h) ?new`. For a hypothesis the new hypothesis is
//! `Eq.mp (congrArg motive h) hyp`. `↔` rules go through `propext`, and a
//! rule proving some other proposition `p` rewrites `p` to `True`
//! (`eq_true`). After all rules, `rfl` is tried with reducible
//! transparency, as Lean's `rw` does.

use crate::tacm::{TacM, c0, err};
use elab::{EResult, Transparency};
use kernel::expr::MVarId;
use kernel::{BinderInfo, Expr, ExprKind, FVarId, Level, Name};
use syntax::{Location, RwRule};

/// An instantiated rewrite rule `heq : lhs = rhs`.
pub struct RwEq {
    pub heq: Expr,
    pub lhs: Expr,
    pub rhs: Expr,
    pub alpha: Expr,
    pub level: Level,
    /// The rule's argument metavariables.
    pub mvars: Vec<Expr>,
}

fn same_head(a: &Expr, b: &Expr) -> bool {
    match (a.kind(), b.kind()) {
        (ExprKind::Const(n, _), ExprKind::Const(m, _)) => n == m,
        (ExprKind::FVar(x), ExprKind::FVar(y)) => x == y,
        (ExprKind::MVar(x), ExprKind::MVar(y)) => x == y,
        (ExprKind::Proj(s, i, _), ExprKind::Proj(t, j, _)) => s == t && i == j,
        (ExprKind::Lit(x), ExprKind::Lit(y)) => x == y,
        (ExprKind::Sort(_), ExprKind::Sort(_)) => true,
        (ExprKind::BVar(i), ExprKind::BVar(j)) => i == j,
        (ExprKind::Lam(..), ExprKind::Lam(..)) | (ExprKind::Pi(..), ExprKind::Pi(..)) => true,
        _ => false,
    }
}

impl<'e, 'a> TacM<'e, 'a> {
    /// Abstract the instances of `p` in `e` (see the module docs). The
    /// result has a loose bound variable 0 where `p` was.
    pub fn kabstract(&mut self, e: &Expr, p: &Expr) -> EResult<Expr> {
        let p = self.instantiate(p);
        let e = self.instantiate(e);
        let (n, _) = self.kabstract_count(&e, &p)?;
        Ok(n)
    }

    pub fn kabstract_count(&mut self, e: &Expr, p: &Expr) -> EResult<(Expr, usize)> {
        self.kabstract_count_tr(e, p, Transparency::Instances)
    }

    /// [`Self::kabstract_count`] with candidates compared at transparency
    /// `tr`.
    pub fn kabstract_count_tr(&mut self, e: &Expr, p: &Expr, tr: Transparency) -> EResult<(Expr, usize)> {
        if let Some(x) = p.as_fvar() {
            let n = if e.has_fvar_id(x) { 1 } else { 0 };
            return Ok((e.abstract_fvars(&[x]), n));
        }
        let ph = p.get_app_fn().clone();
        let pn = p.get_app_num_args();
        let mut count = 0;
        let r = self.kabs(e, p, &ph, pn, 0, &mut count, tr)?;
        Ok((r, count))
    }

    #[allow(clippy::too_many_arguments)]
    fn kabs(&mut self, e: &Expr, p: &Expr, ph: &Expr, pn: usize, off: u32, count: &mut usize, tr: Transparency) -> EResult<Expr> {
        if !e.has_loose_bvars() && e.get_app_num_args() == pn && same_head(e.get_app_fn(), ph) {
            // A candidate matches now or not at all: a constraint stuck on
            // a pending instance (`2 ^ ?n =?= 4096` while `?n`'s type is
            // unknown) must not be postponed and accepted tentatively.
            let ok = self
                .el
                .meta
                .with_transparency(tr, |m| {
                    let saved = m.config.postpone;
                    m.config.postpone = false;
                    let r = m.is_def_eq(e, p);
                    m.config.postpone = saved;
                    r
                })
                .map_err(|x| self.el.merr(self.span, x))?;
            if ok {
                *count += 1;
                return Ok(Expr::bvar(off));
            }
        }
        Ok(match e.kind() {
            ExprKind::App(f, a) => {
                let f2 = self.kabs(f, p, ph, pn, off, count, tr)?;
                let a2 = self.kabs(a, p, ph, pn, off, count, tr)?;
                Expr::app(f2, a2)
            }
            ExprKind::Lam(n, bi, t, b) => {
                let t2 = self.kabs(t, p, ph, pn, off, count, tr)?;
                let b2 = self.kabs(b, p, ph, pn, off + 1, count, tr)?;
                Expr::lam(n.clone(), *bi, t2, b2)
            }
            ExprKind::Pi(n, bi, t, b) => {
                let t2 = self.kabs(t, p, ph, pn, off, count, tr)?;
                let b2 = self.kabs(b, p, ph, pn, off + 1, count, tr)?;
                Expr::pi(n.clone(), *bi, t2, b2)
            }
            ExprKind::Let(n, t, v, b) => {
                let t2 = self.kabs(t, p, ph, pn, off, count, tr)?;
                let v2 = self.kabs(v, p, ph, pn, off, count, tr)?;
                let b2 = self.kabs(b, p, ph, pn, off + 1, count, tr)?;
                Expr::let_(n.clone(), t2, v2, b2)
            }
            ExprKind::Proj(s, i, x) => Expr::proj(s.clone(), *i, self.kabs(x, p, ph, pn, off, count, tr)?),
            _ => e.clone(),
        })
    }

    /// Turn the proof `e` of `∀ xs, l = r` / `l ↔ r` / `p` into an
    /// instantiated equation (in the current context).
    pub fn rw_eq(&mut self, e: &Expr, rev: bool) -> EResult<RwEq> {
        let ty = self.infer(e)?;
        let (ms, _, concl) = self.forall_meta(&ty, usize::MAX)?;
        let mut heq = Expr::apps(e.clone(), ms.iter().cloned());
        let concl = self.instantiate(&concl);
        let c = {
            let (f, args) = concl.get_app_fn_args();
            if (f.is_const_named(&Name::from("Eq")) && args.len() == 3) || (f.is_const_named(&Name::from("Iff")) && args.len() == 2) {
                concl.clone()
            } else {
                let w = self.whnf_r(&concl);
                let (f, args) = w.get_app_fn_args();
                if (f.is_const_named(&Name::from("Eq")) && args.len() == 3) || (f.is_const_named(&Name::from("Iff")) && args.len() == 2) {
                    w
                } else {
                    concl.clone()
                }
            }
        };
        let (f, args) = c.get_app_fn_args();
        let (alpha, level, mut lhs, mut rhs) = if f.is_const_named(&Name::from("Eq")) && args.len() == 3 {
            let lv = f.as_const().map(|(_, l)| l[0].clone()).unwrap_or_else(Level::one);
            (args[0].clone(), lv, args[1].clone(), args[2].clone())
        } else if f.is_const_named(&Name::from("Iff")) && args.len() == 2 {
            if !self.has_const("propext") {
                return err(self.span, "rewriting with `↔` needs the `propext` axiom, which is not declared");
            }
            heq = Expr::apps(c0("propext"), [args[0].clone(), args[1].clone(), heq]);
            (Expr::prop(), Level::one(), args[0].clone(), args[1].clone())
        } else if self.is_prop(&c) {
            if !self.has_const("eq_true") {
                let p = self.el.pp(&c);
                return err(self.span, format!("equality or iff proof expected\n  {p}"));
            }
            heq = Expr::apps(c0("eq_true"), [c.clone(), heq]);
            (Expr::prop(), Level::one(), c.clone(), c0("True"))
        } else {
            let p = self.el.pp(&c);
            return err(self.span, format!("equality or iff proof expected\n  {p}"));
        };
        if rev {
            heq = Expr::apps(Expr::cnst(Name::from("Eq.symm"), vec![level.clone()]), [alpha.clone(), lhs.clone(), rhs.clone(), heq]);
            std::mem::swap(&mut lhs, &mut rhs);
        }
        Ok(RwEq { heq, lhs, rhs, alpha, level, mvars: ms })
    }

    /// Rewrite `e` (a type) with `eq`: returns `e'` and a proof of `e = e'`.
    pub fn rewrite_expr(&mut self, e: &Expr, eq: &RwEq) -> EResult<(Expr, Expr)> {
        let lhs = self.instantiate(&eq.lhs);
        if lhs.get_app_fn().as_mvar().is_some() {
            let p = self.el.pp(&lhs);
            return err(self.span, format!("motive is not type correct: the pattern is a metavariable\n  {p}"));
        }
        let (abst, n) = {
            let e = self.instantiate(e);
            let (abst, n) = self.kabstract_count(&e, &lhs)?;
            if n == 0 && lhs.has_mvar() {
                // Not found up to instances: the rule's arguments may be
                // determined only by unfolding. `if_pos rfl` has the pattern
                // `ite (?a = ?a) …`, and matching it with
                // `ite ((!false) = true) …` needs `!false ≡ true`, which
                // unfolds `not`. Where the instances-transparency search
                // finds nothing (an error otherwise), the same-head
                // candidates are compared with default transparency.
                self.kabstract_count_tr(&e, &lhs, Transparency::Default)?
            } else {
                (abst, n)
            }
        };
        if n == 0 {
            let (pl, pe) = (self.el.pp(&lhs), self.el.pp(e));
            return err(
                self.span,
                format!("tactic 'rewrite' failed, did not find instance of the pattern in the target expression\n  {pl}\nin\n  {pe}"),
            );
        }
        let alpha = self.instantiate(&eq.alpha);
        let rhs = self.instantiate(&eq.rhs);
        let motive = Expr::lam(Name::from("x"), BinderInfo::Default, alpha.clone(), abst.clone());
        let motive = self.instantiate(&motive);
        // Only genuine typing errors count (the declaration's universe
        // parameters are not known to the checker yet).
        if !elab::util::has_expr_mvar(&motive)
            && let Err(elab::MetaError::Kernel(
                kernel::KernelError::AppTypeMismatch { .. }
                | kernel::KernelError::LetTypeMismatch { .. }
                | kernel::KernelError::TypeExpected { .. }
                | kernel::KernelError::FunctionExpected { .. },
            )) = self.el.meta.kernel_check(&motive, None)
        {
            let p = self.el.pp(&motive);
            return err(self.span, format!("motive is not type correct\n  {p}"));
        }
        let new_e = abst.instantiate1(&rhs);
        let e_ty = self.infer(e)?;
        let e_ty = self.whnf(&e_ty);
        let v = match e_ty.as_sort() {
            Some(l) => l.succ(),
            None => return err(self.span, "rewrite: not a type"),
        };
        let heq = self.instantiate(&eq.heq);
        let lhs = self.instantiate(&eq.lhs);
        let pf = Expr::apps(
            Expr::cnst(Name::from("congrArg"), vec![eq.level.clone(), v]),
            [alpha, e_ty, lhs, rhs, motive, heq],
        );
        Ok((new_e, pf))
    }

    /// Rewrite the target of `g`; returns the new goal and the leftover
    /// argument goals of the rule.
    pub fn rewrite_target(&mut self, g: MVarId, rule: &Expr, rev: bool) -> EResult<(MVarId, Vec<MVarId>)> {
        let target = self.goal_type(g)?;
        let lctx = self.goal_lctx(g)?;
        let tag = self.goal_tag(g);
        self.in_lctx(lctx.clone(), |tm| {
            let eq = tm.rw_eq(rule, rev)?;
            let (new_t, pf) = tm.rewrite_expr(&target, &eq)?;
            let new_t = tm.instantiate(&new_t);
            let ng = tm.mk_goal(lctx.clone(), new_t.clone(), tag);
            let u = tm.get_level(&target)?;
            let v = Expr::apps(Expr::cnst(Name::from("Eq.mpr"), vec![u]), [target.clone(), new_t, pf, Expr::mvar(ng)]);
            tm.assign(g, v);
            let extra = tm.leftover(&eq.mvars)?;
            Ok((ng, extra))
        })
    }

    /// Unassigned rule arguments (instances are synthesized) become goals.
    fn leftover(&mut self, ms: &[Expr]) -> EResult<Vec<MVarId>> {
        let mut out = Vec::new();
        for m in ms {
            let mi = self.instantiate(m);
            let Some(id) = mi.as_mvar() else { continue };
            if self.el.meta.mctx.decl(id).is_some_and(|d| d.kind == elab::MVarKind::Synthetic) {
                self.synth_inst_mvar(&mi)?;
                continue;
            }
            self.el.meta.mctx.set_kind(id, elab::MVarKind::SyntheticOpaque);
            out.push(id);
        }
        Ok(out)
    }

    /// Rewrite hypothesis `h` of `g`.
    pub fn rewrite_hyp(&mut self, g: MVarId, h: FVarId, rule: &Expr, rev: bool) -> EResult<(MVarId, Vec<MVarId>)> {
        let lctx = self.goal_lctx(g)?;
        let hty = lctx.get(h).map(|d| d.ty.clone()).expect("hyp");
        let (new_t, pf, extra) = self.in_lctx(lctx.clone(), |tm| {
            let eq = tm.rw_eq(rule, rev)?;
            let (new_t, pf) = tm.rewrite_expr(&hty, &eq)?;
            let extra = tm.leftover(&eq.mvars)?;
            Ok((tm.instantiate(&new_t), pf, extra))
        })?;
        let u = self.in_lctx(lctx, |tm| tm.get_level(&hty))?;
        let proof = Expr::apps(Expr::cnst(Name::from("Eq.mp"), vec![u]), [hty, new_t.clone(), pf, Expr::fvar(h)]);
        let (_, ng) = self.replace_hyp(g, h, new_t, proof)?;
        Ok((ng, extra))
    }

    pub fn rewrite_tac(&mut self, variant: &str, rules: &[RwRule], loc: Option<&Location>) -> EResult<()> {
        for r in rules {
            let saved = self.span;
            self.span = r.span;
            let res = self.rewrite_rule(r, loc);
            self.span = saved;
            res?;
        }
        // `rw` tries `rfl` with reducible transparency afterwards, as Lean's
        // `rw` does (`try (with_reducible rfl)`). Not more: `i + 0 = i`
        // needs `Nat.add` unfolded, so Lean's `rw` leaves it open too
        // (`tests/lean/tactics/reject/rw_rfl.lean`).
        if variant != "rewrite"
            && let Ok(g) = self.main_goal()
        {
            let s = self.save();
            match self.rfl(g, Transparency::Reducible) {
                Ok(()) => self.replace_main(vec![]),
                Err(_) => self.restore(&s),
            }
        }
        if variant == "rwa" {
            let g = self.main_goal()?;
            self.assumption(g)?;
            self.replace_main(vec![]);
        }
        Ok(())
    }

    /// `rw [f]` with a definition `f`: unfold it (by its equations, i.e.
    /// smart unfolding). `Ok(false)` if `r` is not a definition name.
    fn rewrite_unfold(&mut self, g: MVarId, r: &RwRule, loc: Option<&Location>) -> EResult<bool> {
        let syntax::TermKind::Ident { name, univs: None } = &r.term.kind else { return Ok(false) };
        if name.parts.len() == 1 && self.find_hyp(g, &crate::core::kname(&name.dotted())).is_ok() {
            return Ok(false);
        }
        let Some(elab::app::Resolved::Const(c)) = self.el.resolve_global(&Name::from_dotted(&name.dotted())) else {
            return Ok(false);
        };
        let Some(info) = self.env().get(&c) else { return Ok(false) };
        if !matches!(info, kernel::env::ConstantInfo::Definition { .. }) || self.el.meta.is_prop(info.ty()).unwrap_or(true) {
            return Ok(false);
        }
        // A definition by well-founded recursion: unfold with `f.eq_def` where
        // the unfolded body reduces (a decided `if`, a `match` on a
        // constructor), else rewrite with `f.eq_def`.
        if let Some(eqn) = self.el.st.eqn_lemmas.get(&c).cloned() {
            if loc.is_none() {
                let cfg = crate::simp::SimpCfg { unfold: vec![c.clone()], builtins: true, ..Default::default() };
                let s = self.save();
                match self.simp_target(g, &cfg) {
                    Ok((ng, true)) => {
                        self.replace_main(ng.into_iter().collect());
                        return Ok(true);
                    }
                    _ => self.restore(&s),
                }
            }
            let rule = self.mk_const(&eqn)?;
            let mut cur = g;
            let mut extra_all = Vec::new();
            if let Some(l) = loc {
                for h in &l.hyps {
                    let d = self.find_hyp(cur, &crate::core::kname(&h.dotted()))?;
                    let (ng, extra) = self.rewrite_hyp(cur, d.fvar, &rule, false)?;
                    cur = ng;
                    extra_all.extend(extra);
                }
            }
            if loc.is_none_or(|l| l.goal) {
                let (ng, extra) = self.rewrite_target(cur, &rule, false)?;
                cur = ng;
                extra_all.extend(extra);
            }
            let mut gs = vec![cur];
            gs.extend(extra_all);
            self.replace_main(gs);
            return Ok(true);
        }
        let cfg = crate::simp::SimpCfg { unfold: vec![c.clone()], ..Default::default() };
        let mut cur = Some(g);
        let mut progress = false;
        if let Some(l) = loc {
            for h in &l.hyps {
                let Some(gq) = cur else { break };
                let d = self.find_hyp(gq, &crate::core::kname(&h.dotted()))?;
                let (ng, p) = self.simp_hyp(gq, d.fvar, &cfg)?;
                progress |= p;
                cur = ng;
            }
        }
        if loc.is_none_or(|l| l.goal)
            && let Some(gq) = cur
        {
            let (ng, p) = self.simp_target(gq, &cfg)?;
            progress |= p;
            cur = ng;
        }
        if !progress {
            return err(r.span, format!("failed to rewrite using equation theorems for `{c}`"));
        }
        self.replace_main(cur.into_iter().collect());
        Ok(true)
    }

    fn rewrite_rule(&mut self, r: &RwRule, loc: Option<&Location>) -> EResult<()> {
        let g = self.main_goal()?;
        if !r.rev && self.rewrite_unfold(g, r, loc)? {
            return Ok(());
        }
        // A bare local or constant is used as is; other terms are elaborated.
        // Instance arguments that are not determined yet (`if_pos rfl`:
        // `Decidable (?a = ?a)`) come from unifying with the goal, as in
        // Lean (`Term.withSynthesize` around elaboration and rewrite).
        let rule = self.elab_in_postponing(g, &r.term)?;
        let res = self.rewrite_rule_with(r, loc, g, &rule);
        res?;
        self.finish_elab(r.span)
    }

    fn rewrite_rule_with(&mut self, r: &RwRule, loc: Option<&Location>, g: MVarId, rule: &Expr) -> EResult<()> {
        let rule = rule.clone();
        let (hyps, goal, wildcard) = match loc {
            None => (Vec::new(), true, false),
            Some(l) => (l.hyps.iter().map(|h| h.dotted()).collect::<Vec<_>>(), l.goal, l.wildcard),
        };
        if wildcard {
            let mut any = false;
            let mut g = g;
            for d in self.hyps(g)? {
                if rule.as_fvar() == Some(d.fvar) || !self.is_prop(&d.ty) {
                    continue;
                }
                let s = self.save();
                match self.rewrite_hyp(g, d.fvar, &rule, r.rev) {
                    Ok((ng, extra)) => {
                        any = true;
                        self.replace_main(std::iter::once(ng).chain(extra).collect());
                        g = ng;
                    }
                    Err(_) => self.restore(&s),
                }
            }
            let s = self.save();
            match self.rewrite_target(g, &rule, r.rev) {
                Ok((ng, extra)) => {
                    any = true;
                    self.replace_main(std::iter::once(ng).chain(extra).collect());
                }
                Err(_) => self.restore(&s),
            }
            if !any {
                return err(r.span, "rewrite failed: the pattern was not found anywhere");
            }
            return Ok(());
        }
        let mut g = g;
        for h in hyps {
            let d = self.find_hyp(g, &Name::anon().str(&h))?;
            let (ng, extra) = self.rewrite_hyp(g, d.fvar, &rule, r.rev)?;
            self.replace_main(std::iter::once(ng).chain(extra).collect());
            g = ng;
        }
        if goal {
            let (ng, extra) = self.rewrite_target(g, &rule, r.rev)?;
            self.replace_main(std::iter::once(ng).chain(extra).collect());
        }
        Ok(())
    }
}
