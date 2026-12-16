//! The tactic interpreter: combinators (`first`, `try`, `<;>`, `repeat`,
//! `all_goals`, `any_goals`, bullets, `case`, `next`) and the basic
//! tactics (`intro`, `exact`, `apply`, `refine`, `rfl`, `assumption`,
//! `constructor`, `have`, `show`, …). Elimination, rewriting, `simp`,
//! `decide` and `omega` live in their own modules.

use crate::raw::{self, RPat};
use crate::tacm::{TacM, c0, err, is_inaccessible};
use elab::{EResult, ElabError, LocalContext, MVarKind};
use kernel::expr::MVarId;
use kernel::env::ConstantInfo;
use kernel::{BinderInfo, Expr, ExprKind, FVarId, Level, Name};
use std::sync::Arc;
use syntax::{
    FunBinder, LetDecl, LetLhs, MatchAlt, Span, Tactic, TacticKind, TacticSeq, Term, TermKind, TokenTree,
};

const MAX_DEPTH: usize = 400;
const MAX_REPEAT: usize = 2000;

/// How `refine`-like elaboration treats new metavariables.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum NewMVars {
    /// `exact`: none may remain.
    None,
    /// `refine`: `?_` holes become goals, `_` must be solved.
    Synthetic,
    /// `refine'`/`apply`: every unassigned one becomes a goal.
    All,
}

fn simple_name(t: &Term) -> Option<String> {
    match &t.kind {
        TermKind::Ident { name, univs: None } if name.parts.len() == 1 => Some(name.parts[0].clone()),
        TermKind::Paren(x) => simple_name(x),
        _ => None,
    }
}

/// One alternative tried by `trivial`.
type Attempt<'x, T> = &'x dyn Fn(&mut T) -> EResult<()>;

pub fn kname(s: &str) -> Name {
    Name::anon().str(s)
}

impl<'e, 'a> TacM<'e, 'a> {
    pub fn eval_seq(&mut self, s: &TacticSeq) -> EResult<()> {
        for t in &s.tactics {
            self.eval(t)?;
        }
        Ok(())
    }

    pub fn eval(&mut self, t: &Tactic) -> EResult<()> {
        if self.depth > MAX_DEPTH {
            return err(t.span, "maximum tactic recursion depth reached");
        }
        self.depth += 1;
        let rec = crate::info::before(self, t.span);
        let saved = self.span;
        self.span = t.span;
        let r = self.eval_core(t);
        self.span = saved;
        self.depth -= 1;
        self.prune();
        if let Some(before) = rec {
            crate::info::after(self, t.span, t.name(), false, before, &r);
        }
        r
    }

    /// Fail with "unsolved goals" if goals remain.
    pub fn done(&mut self, span: Span) -> EResult<()> {
        self.prune();
        if self.goals.is_empty() {
            return Ok(());
        }
        let gs = self.goals.clone();
        let s = self.pp_goals(&gs);
        err(span, format!("unsolved goals\n{s}"))
    }

    /// Run `f` on the main goal alone; the goals it leaves come first.
    pub fn focus(&mut self, f: impl FnOnce(&mut Self) -> EResult<()>) -> EResult<()> {
        let g = self.main_goal()?;
        let rest: Vec<MVarId> = self.goals[1..].to_vec();
        self.goals = vec![g];
        let r = f(self);
        self.prune();
        let mut gs = std::mem::take(&mut self.goals);
        gs.extend(rest);
        self.goals = gs;
        self.prune();
        r
    }

    fn eval_core(&mut self, t: &Tactic) -> EResult<()> {
        let span = t.span;
        match &t.kind {
            TacticKind::Intro(args) => self.intro_tac(args),
            TacticKind::Exact(e) => {
                let g = self.main_goal()?;
                self.exact(g, e, NewMVars::None)
            }
            TacticKind::Refine(e) => {
                let g = self.main_goal()?;
                self.exact(g, e, NewMVars::Synthetic)
            }
            TacticKind::Apply(e) => {
                let g = self.main_goal()?;
                let mark = self.mvar_mark();
                // As Lean's `apply`: tactic blocks and undetermined instances
                // in `e` wait for the unification with the goal
                // (`apply f (by decide)` decides `3 < 10`, not `?n < 10`).
                let f = self.elab_in_postponing(g, e)?;
                let gs = self.apply_expr(g, &f, mark)?;
                self.finish_elab(e.span)?;
                let gs: Vec<MVarId> = gs.into_iter().filter(|m| !self.is_assigned(*m)).collect();
                self.replace_main(gs);
                Ok(())
            }
            TacticKind::ExactQuestion => err(span, "`exact?` is not supported"),
            TacticKind::Show(ty) => self.show_tac(ty),
            TacticKind::Have(d) => self.have_tac(d, false),
            TacticKind::Let(d) => self.have_tac(d, true),
            TacticKind::Obtain { pat, ty, val } => {
                let p = raw::term_to_rpat(pat)?;
                self.obtain(p, ty.as_ref(), val.as_ref())
            }
            TacticKind::Induction { kind, targets, target_hyps, using, generalizing, alts } => {
                self.induction_tac(*kind, targets, target_hyps, using.as_ref(), generalizing, alts)
            }
            TacticKind::Rewrite { variant, rules, loc } => self.rewrite_tac(variant, rules, loc.as_ref()),
            TacticKind::Simp { variant, only, args, loc, using } => {
                self.simp_tac(variant, *only, args, loc.as_ref(), using.as_ref())
            }
            TacticKind::Calc(c) => {
                let g = self.main_goal()?;
                self.calc_tac(g, c)
            }
            TacticKind::Match { discrs, alts, motive } => {
                let g = self.main_goal()?;
                let alts: Vec<MatchAlt> = alts
                    .iter()
                    .map(|a| MatchAlt {
                        pats: a.pats.clone(),
                        rhs: Term::new(TermKind::By(a.body.clone()), a.body.span),
                        span: a.span,
                    })
                    .collect();
                let term = Term::new(TermKind::Match { discrs: discrs.clone(), alts, motive: motive.clone().map(Box::new) }, span);
                self.exact(g, &term, NewMVars::None)
            }
            TacticKind::If { .. } => err(span, "tactic `if … then … else` is not supported (use `by_cases`)"),
            TacticKind::Atomic(n) => self.atomic(n),
            TacticKind::Bullet(seq) => self.focus(|tm| {
                tm.eval_seq(seq)?;
                tm.done(span)
            }),
            TacticKind::Then(a, b) => self.focus(|tm| {
                tm.eval(a)?;
                let gs = tm.goals.clone();
                let mut out = Vec::new();
                for g in gs {
                    if tm.is_assigned(g) {
                        continue;
                    }
                    tm.goals = vec![g];
                    tm.eval(b)?;
                    out.extend(tm.goals.clone());
                }
                tm.goals = out;
                Ok(())
            }),
            TacticKind::First(alts) => {
                let mut last = ElabError::new(span, "first: no alternative applies");
                for a in alts {
                    let s = self.save();
                    match self.eval_seq(a) {
                        Ok(()) => return Ok(()),
                        Err(e) => {
                            self.restore(&s);
                            last = e;
                        }
                    }
                }
                Err(last)
            }
            TacticKind::Repeat(seq) => {
                for _ in 0..MAX_REPEAT {
                    self.prune();
                    if self.goals.is_empty() {
                        break;
                    }
                    let s = self.save();
                    let before = self.goals.clone();
                    match self.eval_seq(seq) {
                        Ok(()) => {
                            self.prune();
                            if self.goals == before {
                                break;
                            }
                        }
                        Err(_) => {
                            self.restore(&s);
                            break;
                        }
                    }
                }
                Ok(())
            }
            TacticKind::Try(seq) => {
                let s = self.save();
                if self.eval_seq(seq).is_err() {
                    self.restore(&s);
                }
                Ok(())
            }
            TacticKind::AllGoals(seq) => {
                self.prune();
                let gs = self.goals.clone();
                let mut out = Vec::new();
                for g in gs {
                    if self.is_assigned(g) {
                        continue;
                    }
                    self.goals = vec![g];
                    self.eval_seq(seq)?;
                    out.extend(self.goals.clone());
                }
                self.goals = out;
                Ok(())
            }
            TacticKind::AnyGoals(seq) => {
                self.prune();
                let gs = self.goals.clone();
                let mut out = Vec::new();
                let mut any = false;
                let mut last = None;
                for g in gs {
                    if self.is_assigned(g) {
                        continue;
                    }
                    let s = self.save();
                    self.goals = vec![g];
                    match self.eval_seq(seq) {
                        Ok(()) => {
                            any = true;
                            out.extend(self.goals.clone());
                        }
                        Err(e) => {
                            self.restore(&s);
                            last = Some(e);
                            out.push(g);
                        }
                    }
                }
                self.goals = out;
                if any { Ok(()) } else { Err(last.unwrap_or_else(|| ElabError::new(span, "any_goals: no goals"))) }
            }
            TacticKind::Paren(seq) => self.eval_seq(seq),
            TacticKind::Case { tag, args, body } => {
                let names: Vec<Option<String>> =
                    args.iter().map(|a| if a.is_hole() { None } else { Some(a.dotted()) }).collect();
                self.case_tac(Some(&tag.dotted()), &names, body, span)
            }
            TacticKind::Next { args, body } => {
                let names: Vec<Option<String>> =
                    args.iter().map(|a| if a.is_hole() { None } else { Some(a.dotted()) }).collect();
                self.case_tac(None, &names, body, span)
            }
            TacticKind::Raw { name, args } => self.raw_tac(name, args),
            TacticKind::Error => err(span, ""),
        }
    }

    // ------------------------------------------------------------------
    // case / next / rename_i

    fn case_tac(&mut self, tag: Option<&str>, names: &[Option<String>], body: &TacticSeq, span: Span) -> EResult<()> {
        self.prune();
        let g = match tag {
            None | Some("_") => self.main_goal()?,
            Some(t) => {
                let found = self.goals.iter().copied().find(|g| {
                    self.goal_tag(*g).is_some_and(|n| {
                        let s = n.to_string();
                        s == t || s.ends_with(&format!(".{t}")) || elab::state::last_part(&n) == t
                    })
                });
                match found {
                    Some(g) => g,
                    None => {
                        let tags: Vec<String> =
                            self.goals.iter().filter_map(|g| self.goal_tag(*g)).map(|n| n.to_string()).collect();
                        return err(span, format!("case tag `{t}` not found; available tags: {}", tags.join(", ")));
                    }
                }
            }
        };
        let g2 = self.rename_inaccessibles(g, names)?;
        let rest: Vec<MVarId> = self.goals.iter().copied().filter(|x| *x != g).collect();
        self.goals = vec![g2];
        let r = self.eval_seq(body).and_then(|_| self.done(span));
        self.goals = rest;
        r
    }

    /// Give the last `names.len()` inaccessible hypotheses of `g` the
    /// given names (`None` keeps a name).
    pub fn rename_inaccessibles(&mut self, g: MVarId, names: &[Option<String>]) -> EResult<MVarId> {
        if names.is_empty() {
            return Ok(g);
        }
        let lctx = self.goal_lctx(g)?;
        let inacc: Vec<usize> = lctx
            .decls()
            .iter()
            .enumerate()
            .filter(|(_, d)| is_inaccessible(&d.name) && !self.is_aux(d.fvar))
            .map(|(i, _)| i)
            .collect();
        if names.len() > inacc.len() {
            return err(self.span, "too many variable names provided");
        }
        let chosen = &inacc[inacc.len() - names.len()..];
        let mut nl = LocalContext::new();
        for (i, d) in lctx.decls().iter().enumerate() {
            let mut d = d.clone();
            if let Some(k) = chosen.iter().position(|j| *j == i)
                && let Some(n) = &names[k]
            {
                d.name = kname(n);
            }
            nl.push(d);
        }
        let ty = self.goal_type(g)?;
        let tag = self.goal_tag(g);
        let ng = self.mk_goal(Arc::new(nl), ty, tag);
        self.assign(g, Expr::mvar(ng));
        Ok(ng)
    }

    // ------------------------------------------------------------------
    // intro

    fn intro_tac(&mut self, args: &[Term]) -> EResult<()> {
        if args.is_empty() {
            let g = self.main_goal()?;
            let (_, ng) = self.intro1(g, None)?;
            self.replace_main(vec![ng]);
            return Ok(());
        }
        for a in args {
            let g = self.main_goal()?;
            match &a.kind {
                TermKind::Hole => {
                    let (_, ng) = self.intro1(g, None)?;
                    self.replace_main(vec![ng]);
                }
                _ if simple_name(a).is_some() => {
                    let n = simple_name(a).expect("name");
                    let (_, ng) = self.intro1(g, Some(kname(&n)))?;
                    self.replace_main(vec![ng]);
                }
                TermKind::Ascription { term, ty } if simple_name(term).is_some() => {
                    let n = simple_name(term).expect("name");
                    let (x, ng) = self.intro1(g, Some(kname(&n)))?;
                    let t = self.elab_type_in(ng, ty)?;
                    let xt = self.goal_lctx(ng)?.get(x).map(|d| d.ty.clone()).expect("local");
                    let ok = self.in_goal(ng, |tm| tm.is_def_eq(&xt, &t))?;
                    if !ok {
                        return err(ty.span, "type mismatch in `intro` binder annotation");
                    }
                    let ng = self.change_hyp_type(ng, x, t)?;
                    self.replace_main(vec![ng]);
                }
                _ => {
                    let p = raw::term_to_rpat(a)?;
                    let (x, ng) = self.intro1(g, Some(Name::from("h✝")))?;
                    self.replace_main(vec![ng]);
                    self.rcases_fvar(ng, x, &p)?;
                }
            }
        }
        Ok(())
    }

    /// Change the type of hypothesis `x` to the defeq `ty`.
    pub fn change_hyp_type(&mut self, g: MVarId, x: kernel::FVarId, ty: Expr) -> EResult<MVarId> {
        let lctx = self.goal_lctx(g)?;
        let mut nl = LocalContext::new();
        for d in lctx.decls() {
            let mut d = d.clone();
            if d.fvar == x {
                d.ty = ty.clone();
            }
            nl.push(d);
        }
        let target = self.goal_type(g)?;
        let tag = self.goal_tag(g);
        let ng = self.mk_goal(Arc::new(nl), target, tag);
        self.assign(g, Expr::mvar(ng));
        Ok(ng)
    }

    fn intros_tac(&mut self, args: &[TokenTree]) -> EResult<()> {
        let g = self.main_goal()?;
        if args.is_empty() {
            let mut g = g;
            loop {
                let ty = self.goal_type(g)?;
                if !matches!(ty.kind(), ExprKind::Pi(..) | ExprKind::Let(..)) {
                    break;
                }
                let (_, ng) = self.intro1(g, None)?;
                g = ng;
            }
            self.replace_main(vec![g]);
            return Ok(());
        }
        let names = raw::names(args)?;
        let names: Vec<Option<Name>> = names.into_iter().map(|n| n.map(|s| kname(&s))).collect();
        let (_, ng) = self.intro_n(g, &names)?;
        self.replace_main(vec![ng]);
        Ok(())
    }

    // ------------------------------------------------------------------
    // exact / refine / apply

    pub fn exact(&mut self, g: MVarId, t: &Term, mode: NewMVars) -> EResult<()> {
        let target = self.goal_type(g)?;
        let mark = self.mvar_mark();
        let e = self.elab_in(g, t, Some(&target))?;
        let goals = self.new_holes(&[&e], mark, mode, t.span)?;
        self.assign(g, e);
        self.replace_main(goals);
        Ok(())
    }

    /// The metavariables that the terms `es` leave unassigned and that were
    /// created since `mark`, as goals, following Lean's `exact`/`refine`:
    /// with [`NewMVars::Synthetic`], `?_` and `?x` holes become goals (in
    /// order) and must not be assigned by later unification; any other one
    /// is reported at `span` as "don't know how to synthesize placeholder"
    /// (an unsolved `_`, implicit argument or instance). With
    /// [`NewMVars::All`] every one becomes a goal.
    pub fn new_holes(&mut self, es: &[&Expr], mark: u64, mode: NewMVars, span: Span) -> EResult<Vec<MVarId>> {
        let mut new = Vec::new();
        for e in es {
            for m in self.collect_goals(e) {
                if m.0 >= mark && !new.contains(&m) {
                    new.push(m);
                }
            }
        }
        for &m in &new {
            let kind = self.el.meta.mctx.decl(m).map(|d| d.kind);
            match (mode, kind) {
                (NewMVars::All, _) | (NewMVars::Synthetic, Some(MVarKind::SyntheticOpaque)) => {}
                _ => {
                    let ctx = self.pp_goal(m);
                    let ctx = ctx.strip_prefix("case ").map_or(ctx.as_str(), |c| c.split_once('\n').map_or(c, |x| x.1));
                    let (sp, what) = match self.el.mvar_origin(m) {
                        Some((sp, elab::Origin::ImplicitArg)) => (sp, "don't know how to synthesize implicit argument"),
                        Some((sp, elab::Origin::Instance)) => (sp, "failed to synthesize instance"),
                        Some((sp, _)) => (sp, "don't know how to synthesize placeholder"),
                        None => (span, "don't know how to synthesize placeholder"),
                    };
                    return err(sp, format!("{what}\ncontext:\n{ctx}"));
                }
            }
        }
        for m in &new {
            // Goals of `refine` must not be assigned by later unification.
            self.el.meta.mctx.set_kind(*m, MVarKind::SyntheticOpaque);
        }
        Ok(new)
    }

    /// Open `n` leading Π-binders of `ty` with fresh metavariables (named
    /// after the binders), reducing to expose binders.
    pub fn forall_meta(&mut self, ty: &Expr, n: usize) -> EResult<(Vec<Expr>, Vec<BinderInfo>, Expr)> {
        self.forall_meta_core(ty, n, true)
    }

    /// Like [`Self::forall_meta`]; with `reduce = false` only syntactic
    /// Π-binders are opened (`a ≠ b` stays a conclusion).
    pub fn forall_meta_core(&mut self, ty: &Expr, n: usize, reduce: bool) -> EResult<(Vec<Expr>, Vec<BinderInfo>, Expr)> {
        let mut ty = ty.clone();
        let mut ms = Vec::new();
        let mut bis = Vec::new();
        while ms.len() < n {
            if !ty.is_pi() {
                if !reduce {
                    break;
                }
                let w = self.whnf(&ty);
                if !w.is_pi() {
                    break;
                }
                ty = w;
            }
            let ExprKind::Pi(name, bi, d, b) = ty.kind() else { break };
            let kind = if *bi == BinderInfo::InstImplicit { MVarKind::Synthetic } else { MVarKind::Natural };
            let lctx = self.el.meta.lctx_arc();
            let m = Expr::mvar(self.el.meta.mctx.mk_expr_mvar(lctx, d.clone(), kind, Some(name.clone())));
            bis.push(*bi);
            let b = b.instantiate1(&m);
            ms.push(m);
            ty = b;
        }
        Ok((ms, bis, ty))
    }

    fn count_pis(&mut self, ty: &Expr) -> usize {
        let s = self.save();
        let n = self.forall_meta(ty, usize::MAX).map(|r| r.0.len()).unwrap_or(0);
        self.restore(&s);
        n
    }

    /// `apply f`: unify the conclusion of `f`'s type with the goal; the
    /// arguments that remain unassigned become new goals (non-dependent
    /// ones first, as Lean). `mark`: metavariables of `f` created after it
    /// are goals too.
    pub fn apply_expr(&mut self, g: MVarId, f: &Expr, mark: u64) -> EResult<Vec<MVarId>> {
        let target = self.goal_type(g)?;
        let lctx = self.goal_lctx(g)?;
        self.in_lctx(lctx, |tm| {
            let fty = tm.infer(f)?;
            let nf = tm.count_pis(&fty);
            let nt = tm.count_pis(&target);
            let mut order: Vec<usize> = Vec::new();
            if nf >= nt {
                order.push(nf - nt);
            }
            for i in 0..=nf {
                if !order.contains(&i) {
                    order.push(i);
                }
            }
            for i in order {
                let s = tm.save();
                let (ms, bis, concl) = tm.forall_meta(&fty, i)?;
                if tm.is_def_eq(&concl, &target)? {
                    for (m, bi) in ms.iter().zip(&bis) {
                        if *bi == BinderInfo::InstImplicit {
                            let mi = tm.instantiate(m);
                            if mi.as_mvar().is_some() {
                                tm.synth_inst_mvar(m)?;
                            }
                        }
                    }
                    let v = Expr::apps(f.clone(), ms.iter().cloned());
                    tm.assign(g, v);
                    // New goals: non-dependent first.
                    let mut open = Vec::new();
                    for m in &ms {
                        let mi = tm.instantiate(m);
                        if let Some(id) = mi.as_mvar()
                            && !tm.is_assigned(id)
                            && !open.contains(&id)
                        {
                            open.push(id);
                        }
                    }
                    let mut nondep = Vec::new();
                    let mut dep = Vec::new();
                    for m in &open {
                        let used = open.iter().any(|o| {
                            o != m && {
                                let t = tm.el.meta.mvar_type(*o).unwrap_or_else(|_| Expr::prop());
                                let t = tm.instantiate(&t);
                                elab::util::collect_mvars(&t).contains(m)
                            }
                        });
                        if used { dep.push(*m) } else { nondep.push(*m) }
                    }
                    nondep.extend(dep);
                    let fi = tm.instantiate(f);
                    for m in tm.collect_goals(&fi) {
                        if m.0 >= mark && !nondep.contains(&m) {
                            nondep.push(m);
                        }
                    }
                    return Ok(nondep);
                }
                tm.restore(&s);
            }
            let (pf, pt, pg) = (tm.el.pp(f), tm.el.pp(&fty), tm.el.pp(&target));
            err(tm.span, format!("apply failed: could not unify the conclusion of\n  {pf} : {pt}\nwith the goal\n  ⊢ {pg}"))
        })
    }

    /// `apply c` for a constant.
    pub fn apply_const(&mut self, g: MVarId, c: &str) -> EResult<Vec<MVarId>> {
        let mark = self.mvar_mark();
        let f = self.in_goal(g, |tm| tm.mk_const(&Name::from_dotted(c)))?;
        self.apply_expr(g, &f, mark)
    }

    // ------------------------------------------------------------------
    // show / change / have / let / suffices

    fn show_tac(&mut self, ty: &Term) -> EResult<()> {
        self.prune();
        let gs = self.goals.clone();
        let mut first_err = None;
        for g in gs {
            let s = self.save();
            let r = (|| {
                // Instances in `ty` come from the goal when they can (as in
                // Lean, where they are synthesized after unification).
                let t = self.elab_type_in_postponing(g, ty)?;
                let target = self.goal_type(g)?;
                if !self.in_goal(g, |tm| tm.is_def_eq(&t, &target))? {
                    let (pt, pg) = (self.pp_g(g, &t), self.pp_g(g, &target));
                    return err(ty.span, format!("type mismatch: `show`\n  {pt}\nis not definitionally equal to the goal\n  {pg}"));
                }
                self.finish_elab(ty.span)?;
                let t = self.instantiate(&t);
                self.change_target(g, t)
            })();
            match r {
                Ok(ng) => {
                    self.goals.retain(|x| *x != g);
                    self.goals.insert(0, ng);
                    return Ok(());
                }
                Err(e) => {
                    self.restore(&s);
                    first_err.get_or_insert(e);
                }
            }
        }
        Err(first_err.unwrap_or_else(|| ElabError::new(ty.span, "no goals")))
    }

    fn change_tac(&mut self, args: &[TokenTree]) -> EResult<()> {
        let (tts, at) = match raw::find(args, "at") {
            Some(i) => (&args[..i], Some(&args[i + 1..])),
            None => (args, None),
        };
        let ty = raw::parse_term(tts)?;
        match at {
            None => self.show_tac(&ty),
            Some(hs) => {
                let mut g = self.main_goal()?;
                for h in raw::names(hs)? {
                    let Some(h) = h else { continue };
                    let d = self.find_hyp(g, &kname(&h))?;
                    let t = self.elab_type_in(g, &ty)?;
                    if !self.in_goal(g, |tm| tm.is_def_eq(&t, &d.ty))? {
                        return err(ty.span, format!("type mismatch: `change` at `{h}`"));
                    }
                    let t = self.instantiate(&t);
                    g = self.change_hyp_type(g, d.fvar, t)?;
                }
                self.replace_main(vec![g]);
                Ok(())
            }
        }
    }

    /// The type and value syntax of `have x (bs) : T := v`.
    fn have_parts(d: &LetDecl) -> (Option<Term>, Option<Term>) {
        let ty = d.ty.as_ref().map(|t| {
            if d.binders.is_empty() {
                (**t).clone()
            } else {
                Term::new(
                    TermKind::Pi { binders: d.binders.clone(), body: t.clone(), style: syntax::PiStyle::Forall },
                    t.span,
                )
            }
        });
        let val = d.val.as_ref().map(|v| {
            if d.binders.is_empty() {
                (**v).clone()
            } else {
                Term::new(
                    TermKind::Fun {
                        binders: d.binders.iter().cloned().map(FunBinder::Binder).collect(),
                        body: v.clone(),
                    },
                    v.span,
                )
            }
        });
        (ty, val)
    }

    fn have_tac(&mut self, d: &LetDecl, is_let: bool) -> EResult<()> {
        let g = self.main_goal()?;
        let (ty, val) = Self::have_parts(d);
        if let LetLhs::Pattern(p) = &d.lhs {
            let p = raw::term_to_rpat(p)?;
            return self.obtain(p, ty.as_ref(), val.as_ref());
        }
        let name = match &d.lhs {
            LetLhs::Name(n) => kname(&n.dotted()),
            _ => Name::from("this"),
        };
        let mark = self.mvar_mark();
        let t = match &ty {
            Some(t) => Some(self.elab_type_in(g, t)?),
            None => None,
        };
        let (t, v, extra) = match &val {
            Some(v) => {
                let e = self.elab_in(g, v, t.as_ref())?;
                let t = match t {
                    Some(t) => t,
                    None => self.in_goal(g, |tm| tm.infer(&e))?,
                };
                // As Lean's `have x : t := e` (`refine_lift`): `?_` holes
                // become goals after the main one; an unsolved `_` is an
                // error here, not a goal.
                let t = self.instantiate(&t);
                let holes = self.new_holes(&[&t, &e], mark, NewMVars::Synthetic, v.span)?;
                (t, e, holes)
            }
            None => {
                let Some(t) = t else {
                    return err(d.span, "`have` needs a type or a value");
                };
                let lctx = self.goal_lctx(g)?;
                let p = self.mk_goal(lctx, t.clone(), Some(name.clone()));
                (t, Expr::mvar(p), vec![p])
            }
        };
        let ng = if is_let {
            let target = self.goal_type(g)?;
            let lctx = self.goal_lctx(g)?;
            let tag = self.goal_tag(g);
            self.in_lctx(lctx, |tm| {
                let x = tm.el.meta.push_let(name.clone(), t.clone(), v.clone());
                let nl = tm.el.meta.lctx_arc();
                let ng = tm.mk_goal(nl, target, tag);
                let e = tm.el.meta.mk_lambda_fvars(std::slice::from_ref(&x), &Expr::mvar(ng));
                let e = e.map_err(|e| tm.el.merr(tm.span, e))?;
                tm.assign(g, e);
                Ok(ng)
            })?
        } else {
            self.assert_hyp(g, name, t, v)?.1
        };
        let gs = match &val {
            Some(_) => std::iter::once(ng).chain(extra).collect(),
            None => extra.into_iter().chain(std::iter::once(ng)).collect(),
        };
        self.replace_main(gs);
        Ok(())
    }

    /// `calc` with `=`, `≤`, `<` (on `Nat`) and `↔` steps.
    fn calc_tac(&mut self, g: MVarId, c: &syntax::Calc) -> EResult<()> {
        fn rel(e: &Expr) -> Option<(String, Expr, Expr)> {
            // `a ≤ b` / `a < b` at `Nat` chain as `Nat.le` / `Nat.lt`.
            if let Some(p) = crate::canon::nat_prim(e)
                && let Some((n, _)) = p.get_app_fn().as_const()
                && (n.to_string() == "Nat.le" || n.to_string() == "Nat.lt")
            {
                let (_, args) = p.get_app_fn_args();
                return Some((n.to_string(), args[0].clone(), args[1].clone()));
            }
            let (f, args) = e.get_app_fn_args();
            let (n, _) = f.as_const()?;
            if args.len() < 2 {
                return None;
            }
            Some((n.to_string(), args[args.len() - 2].clone(), args[args.len() - 1].clone()))
        }
        let target = self.goal_type(g)?;
        let mut acc: Option<(Expr, Expr)> = None;
        for step in &c.steps {
            let saved = self.span;
            self.span = step.span;
            let Some(proof) = &step.proof else {
                return err(step.span, "calc: a bare first term is not supported");
            };
            let ty = self.elab_type_in(g, &step.term)?;
            let ty = self.instantiate(&ty);
            let Some((r2, l2, _)) = rel(&ty) else {
                let p = self.pp_g(g, &ty);
                return err(step.span, format!("calc: invalid step, relation expected\n  {p}"));
            };
            if let Some((_, pty)) = &acc {
                let (_, _, prev_r) = rel(pty).expect("relation");
                if !self.in_goal(g, |tm| tm.is_def_eq(&prev_r, &l2))? {
                    let (a, b) = (self.pp_g(g, &l2), self.pp_g(g, &prev_r));
                    return err(step.span, format!("calc: step starts with {a} but the previous step ends with {b}"));
                }
            }
            let ty = self.instantiate(&ty);
            let p = self.elab_in(g, proof, Some(&ty))?;
            acc = Some(match acc {
                None => (p, ty),
                Some((p0, t0)) => {
                    let (r1, _, _) = rel(&t0).expect("relation");
                    let lemma = match (r1.as_str(), r2.as_str()) {
                        ("Eq", "Eq") => Some(("Eq.trans", vec![p0.clone(), p.clone()])),
                        ("Iff", "Iff") => Some(("Iff.trans", vec![p0.clone(), p.clone()])),
                        ("Nat.le", "Nat.le") | ("Nat.lt", "Nat.le") => Some(("Nat.le_trans", vec![p0.clone(), p.clone()])),
                        _ => None,
                    };
                    let r = match lemma {
                        Some((l, args)) => self.in_goal(g, |tm| tm.mk_app(l, &args))?,
                        None => self.in_goal(g, |tm| -> EResult<Expr> {
                            match (r1.as_str(), r2.as_str()) {
                                ("Nat.le", "Nat.lt") => {
                                    let s1 = tm.mk_app("Nat.succ_le_succ", std::slice::from_ref(&p0))?;
                                    tm.mk_app("Nat.le_trans", &[s1, p.clone()])
                                }
                                ("Nat.lt", "Nat.lt") => {
                                    let (_, _, b) = rel(&t0).expect("relation");
                                    let s1 = tm.mk_app("Nat.le_succ", &[b])?;
                                    let s2 = tm.mk_app("Nat.le_trans", &[s1, p.clone()])?;
                                    tm.mk_app("Nat.le_trans", &[p0.clone(), s2])
                                }
                                (_, "Eq") => {
                                    // R a b, b = c ⊢ R a c
                                    let (_, _, b) = rel(&t0).expect("relation");
                                    let (_, _, c2) = rel(&ty).expect("relation");
                                    let alpha = tm.infer(&b)?;
                                    let u = tm.get_level(&alpha)?;
                                    let body = replace_rel_sides(&t0, &rel(&t0).expect("relation").1, &Expr::bvar(0)).expect("rel");
                                    let motive = Expr::lam(Name::from("x"), BinderInfo::Default, alpha.clone(), body);
                                    Ok(Expr::apps(
                                        Expr::cnst(Name::from("Eq.subst"), vec![u]),
                                        [alpha, motive, b, c2, p.clone(), p0.clone()],
                                    ))
                                }
                                ("Eq", _) => {
                                    // a = b, R b c ⊢ R a c
                                    let (_, a, b) = rel(&t0).expect("relation");
                                    let (_, _, c2) = rel(&ty).expect("relation");
                                    let alpha = tm.infer(&b)?;
                                    let u = tm.get_level(&alpha)?;
                                    let body = replace_rel_sides(&ty, &Expr::bvar(0), &c2).expect("rel");
                                    let motive = Expr::lam(Name::from("x"), BinderInfo::Default, alpha.clone(), body);
                                    let sy = Expr::apps(
                                        Expr::cnst(Name::from("Eq.symm"), vec![u.clone()]),
                                        [alpha.clone(), a.clone(), b.clone(), p0.clone()],
                                    );
                                    Ok(Expr::apps(Expr::cnst(Name::from("Eq.subst"), vec![u]), [alpha, motive, b, a, sy, p.clone()]))
                                }
                                _ => err(step.span, format!("calc: cannot chain `{r1}` and `{r2}`")),
                            }
                        })?,
                    };
                    let rt = self.in_goal(g, |tm| tm.infer(&r))?;
                    let rt = self.instantiate(&rt);
                    // Normalize the type: `R a c`.
                    let (_, a0, _) = rel(&t0).expect("relation");
                    let (_, _, c1) = rel(&ty).expect("relation");
                    let res_rel = match (r1.as_str(), r2.as_str()) {
                        ("Eq", _) => ty.clone(),
                        (_, "Eq") => t0.clone(),
                        ("Nat.lt", _) | (_, "Nat.lt") => Expr::apps(c0("Nat.lt"), [a0.clone(), c1.clone()]),
                        _ => rt.clone(),
                    };
                    let res = replace_rel_sides(&res_rel, &a0, &c1).unwrap_or(rt);
                    (r, res)
                }
            });
            self.span = saved;
        }
        let Some((p, ty)) = acc else { return err(c.span, "empty calc") };
        if !self.in_goal(g, |tm| tm.is_def_eq(&ty, &target))? {
            let (a, b) = (self.pp_g(g, &ty), self.pp_g(g, &target));
            return err(c.span, format!("calc: the relation proved\n  {a}\ndoes not match the goal\n  {b}"));
        }
        self.assign(g, p);
        self.replace_main(vec![]);
        Ok(())
    }

    fn suffices_tac(&mut self, args: &[TokenTree]) -> EResult<()> {
        let g = self.main_goal()?;
        let (name, rest) = if args.len() >= 2 && raw::is_ident(&args[0]) && raw::is_leaf(&args[1], ":") {
            (kname(raw::leaf(&args[0]).expect("leaf")), &args[2..])
        } else {
            (Name::from("this"), args)
        };
        let (ty_t, tail) = match rest.iter().position(|t| raw::is_leaf(t, "from") || raw::is_leaf(t, "by")) {
            Some(i) => (&rest[..i], Some(&rest[i..])),
            None => (rest, None),
        };
        let ty = raw::parse_term(ty_t)?;
        let t = self.elab_type_in(g, &ty)?;
        let lctx = self.goal_lctx(g)?;
        let p = self.mk_goal(lctx, t.clone(), None);
        let (_, ng) = self.assert_hyp(g, name, t, Expr::mvar(p))?;
        match tail {
            None => self.replace_main(vec![ng, p]),
            Some(tl) => {
                let body = if raw::is_leaf(&tl[0], "from") {
                    raw::parse_term(&tl[1..])?
                } else {
                    let text = raw::trees_text(tl);
                    let (term, diags) = syntax::parse_term(&text);
                    if let Some(d) = diags.iter().find(|d| d.severity == syntax::Severity::Error) {
                        return err(d.span, d.message.clone());
                    }
                    term
                };
                self.replace_main(vec![ng, p]);
                let g2 = self.main_goal()?;
                self.exact(g2, &body, NewMVars::None)?;
            }
        }
        Ok(())
    }

    // ------------------------------------------------------------------
    // Atomic tactics

    fn atomic(&mut self, n: &str) -> EResult<()> {
        let span = self.span;
        match n {
            "skip" => Ok(()),
            "done" => self.done(span),
            "sorry" => err(span, "`sorry` is not supported (there is no `sorryAx` axiom)"),
            "rfl" | "rfl'" => {
                let g = self.main_goal()?;
                self.rfl(g, elab::Transparency::Default)?;
                self.replace_main(vec![]);
                Ok(())
            }
            "assumption" => {
                let g = self.main_goal()?;
                self.assumption(g)?;
                self.replace_main(vec![]);
                Ok(())
            }
            "trivial" => self.trivial(0),
            "contradiction" => {
                let g = self.main_goal()?;
                self.contradiction(g)?;
                self.replace_main(vec![]);
                Ok(())
            }
            "exfalso" => {
                let g = self.main_goal()?;
                let ng = self.exfalso(g)?;
                self.replace_main(vec![ng]);
                Ok(())
            }
            "constructor" => {
                let g = self.main_goal()?;
                let gs = self.constructor(g, None)?;
                self.replace_main(gs);
                Ok(())
            }
            "left" | "right" => {
                let g = self.main_goal()?;
                let gs = self.constructor(g, Some(if n == "left" { 0 } else { 1 }))?;
                self.replace_main(gs);
                Ok(())
            }
            "decide" => {
                let g = self.main_goal()?;
                self.decide(g)?;
                self.replace_main(vec![]);
                Ok(())
            }
            "omega" | "linarith" => {
                let g = self.main_goal()?;
                self.omega(g)?;
                self.replace_main(vec![]);
                Ok(())
            }
            "ring" => {
                let g = self.main_goal()?;
                self.ring(g, false)
            }
            "infer_instance" => {
                let g = self.main_goal()?;
                let t = self.goal_type(g)?;
                let v = self.in_goal(g, |tm| {
                    let mut steps = 0;
                    Ok(tm.el.synth_instance(&t, 0, &mut steps))
                })?;
                match v {
                    Some(v) => {
                        self.assign(g, v);
                        self.replace_main(vec![]);
                        Ok(())
                    }
                    None => {
                        let p = self.pp_g(g, &t);
                        err(span, format!("failed to synthesize instance\n  {p}"))
                    }
                }
            }
            "funext" => {
                let g = self.main_goal()?;
                let gs = self.apply_const(g, "funext")?;
                self.replace_main(gs);
                let g = self.main_goal()?;
                let (_, ng) = self.intro1(g, None)?;
                self.replace_main(vec![ng]);
                Ok(())
            }
            "subst_vars" => {
                let g = self.main_goal()?;
                let g = self.subst_vars(g)?;
                self.replace_main(vec![g]);
                Ok(())
            }
            "split" => self.split_tac(),
            other => err(span, format!("tactic `{other}` is not supported")),
        }
    }

    /// `rfl`: close `a = b` (`Eq.refl`), `a ↔ b` (`Iff.refl`) or `a ≤ b`
    /// on Nat (`Nat.le.refl`) when both sides are definitionally equal.
    ///
    /// The proof chosen is checked with the kernel's limits
    /// (`TacM::kernel_precheck`): an evaluation too deep for the kernel
    /// fails here rather than in the declaration's kernel check.
    pub fn rfl(&mut self, g: MVarId, tr: elab::Transparency) -> EResult<()> {
        let target = self.goal_type(g)?;
        let target = self.instantiate(&target);
        let s0 = self.save();
        self.rfl_core(g, tr)?;
        let pf = self.instantiate(&Expr::mvar(g));
        let Err(e) = self.in_goal(g, |tm| tm.kernel_precheck(&pf, &target, "The rfl tactic")) else {
            return Ok(());
        };
        // Too deep for the kernel: the target with the subterms that mention
        // locals only where it does not matter closed may not be.
        let closed = if tr != elab::Transparency::Reducible && target.has_fvar() && !elab::util::has_expr_mvar(&target) {
            self.in_goal(g, |tm| Ok(tm.close_consts(&target)))?
        } else {
            None
        };
        self.restore(&s0);
        if let Some(t2) = closed
            && self.rfl_on(g, &t2, tr).is_ok()
        {
            let pf2 = self.instantiate(&Expr::mvar(g));
            if self.in_goal(g, |tm| tm.kernel_precheck(&pf2, &t2, "The rfl tactic")).is_ok() {
                return Ok(());
            }
            self.restore(&s0);
        }
        Err(e)
    }

    fn rfl_core(&mut self, g: MVarId, tr: elab::Transparency) -> EResult<()> {
        let target = self.goal_type(g)?;
        let target = self.instantiate(&target);
        let trips = elab::depth::trips();
        let evals = elab::depth::open_nat_evals();
        let s0 = self.save();
        match self.rfl_on(g, &target, tr) {
            Ok(()) if elab::depth::open_nat_evals() == evals || !target.has_fvar() => Ok(()),
            Ok(()) => {
                // The comparison evaluated arithmetic on terms with locals,
                // which the kernels would redo in unary: prefer the target
                // with the subterms that mention locals only where it does
                // not matter closed, if that works too.
                let closed = if tr != elab::Transparency::Reducible && !elab::util::has_expr_mvar(&target) {
                    self.in_goal(g, |tm| Ok(tm.close_consts(&target)))?
                } else {
                    None
                };
                let Some(t2) = closed else { return Ok(()) };
                let s1 = self.save();
                self.restore(&s0);
                if self.rfl_on(g, &t2, tr).is_err() {
                    self.restore(&s1);
                }
                Ok(())
            }
            Err(e) => {
                // If the comparison ran out of depth, retry with the
                // subterms that mention locals only where it does not matter
                // closed (`decide.rs`): `(PAGE_SIZE c - 1).toNat = 4095` is
                // then evaluated with big integers.
                let retry = elab::depth::trips() != trips && tr != elab::Transparency::Reducible;
                let closed = if retry && target.has_fvar() && !elab::util::has_expr_mvar(&target) {
                    self.in_goal(g, |tm| Ok(tm.close_consts(&target)))?
                } else {
                    None
                };
                match closed {
                    Some(t2) => {
                        let s = self.save();
                        self.rfl_on(g, &t2, tr).map_err(|_| {
                            self.restore(&s);
                            e
                        })
                    }
                    None => Err(e),
                }
            }
        }
    }

    /// `rfl` on `g`, whose goal is (definitionally) `target`.
    fn rfl_on(&mut self, g: MVarId, target: &Expr, tr: elab::Transparency) -> EResult<()> {
        let target = target.clone();
        let lctx = self.goal_lctx(g)?;
        self.in_lctx(lctx, |tm| {
            let mut t = target.clone();
            for step in 0..2 {
                let (f, args) = t.get_app_fn_args();
                if let Some((n, ls)) = f.as_const() {
                    let ns = n.to_string();
                    let rel = match (ns.as_str(), args.len()) {
                        ("Eq", 3) => Some((args[1].clone(), args[2].clone())),
                        ("Iff", 2) | ("Nat.le", 2) => Some((args[0].clone(), args[1].clone())),
                        ("HEq", 4) => Some((args[1].clone(), args[3].clone())),
                        _ => None,
                    };
                    if let Some((a, b)) = rel {
                        let ok = tm.el.meta.with_transparency(tr, |m| m.is_def_eq(&a, &b));
                        let ok = ok.map_err(|e| tm.el.merr(tm.span, e))?;
                        if !ok {
                            let (pa, pb) = (tm.el.pp(&a), tm.el.pp(&b));
                            return err(
                                tm.span,
                                format!(
                                    "The rfl tactic failed: the left-hand side\n  {pa}\nis not definitionally equal to the right-hand side\n  {pb}"
                                ),
                            );
                        }
                        let ls = ls.to_vec();
                        let v = match ns.as_str() {
                            "Eq" => Expr::apps(Expr::cnst(Name::from("Eq.refl"), ls), [args[0].clone(), a]),
                            "Iff" => Expr::app(c0("Iff.refl"), a),
                            "HEq" => Expr::apps(Expr::cnst(Name::from("HEq.refl"), ls), [args[0].clone(), a]),
                            _ => Expr::app(c0("Nat.le.refl"), a),
                        };
                        tm.assign(g, v);
                        return Ok(());
                    }
                }
                if step == 0 {
                    t = tm.el.meta.with_transparency(tr, |m| m.whnf(&t));
                }
            }
            let p = tm.el.pp(&target);
            err(tm.span, format!("The rfl tactic failed: the goal is not a reflexive relation\n  ⊢ {p}"))
        })
    }

    pub fn assumption(&mut self, g: MVarId) -> EResult<()> {
        let target = self.goal_type(g)?;
        let hyps = self.hyps(g)?;
        let lctx = self.goal_lctx(g)?;
        let found = self.in_lctx(lctx, |tm| {
            for d in hyps.iter().rev() {
                if tm.is_def_eq(&d.ty, &target)? {
                    return Ok(Some(d.fvar));
                }
            }
            Ok(None)
        })?;
        match found {
            Some(x) => {
                self.assign(g, Expr::fvar(x));
                Ok(())
            }
            None => {
                let p = self.pp_goal(g);
                err(self.span, format!("assumption failed: no hypothesis matches the goal\n{p}"))
            }
        }
    }

    pub fn exfalso(&mut self, g: MVarId) -> EResult<MVarId> {
        let lctx = self.goal_lctx(g)?;
        let f = self.mk_goal(lctx, c0("False"), self.goal_tag(g));
        self.close_with_false(g, Expr::mvar(f))?;
        Ok(f)
    }

    /// `constructor` (`which = None`: the first constructor that applies)
    /// or `left`/`right`.
    pub fn constructor(&mut self, g: MVarId, which: Option<usize>) -> EResult<Vec<MVarId>> {
        let target = self.goal_type(g)?;
        let ind = self.in_goal(g, |tm| Ok(tm.inductive_app(&target)))?;
        let Some((iv, _, _)) = ind else {
            let p = self.pp_g(g, &target);
            return err(self.span, format!("constructor failed: the goal is not an inductive type\n  ⊢ {p}"));
        };
        let ctors: Vec<Name> = match which {
            None => iv.ctors.clone(),
            Some(k) => {
                if iv.ctors.len() != 2 {
                    return err(
                        self.span,
                        format!("`left`/`right` need an inductive type with two constructors, `{}` has {}", iv.cval.name, iv.ctors.len()),
                    );
                }
                vec![iv.ctors[k].clone()]
            }
        };
        let mut last = None;
        for c in ctors {
            let s = self.save();
            match self.apply_const(g, &c.to_string()) {
                Ok(gs) => {
                    // Tag the new goals with the constructor's field names.
                    return Ok(gs);
                }
                Err(e) => {
                    self.restore(&s);
                    last = Some(e);
                }
            }
        }
        Err(last.unwrap_or_else(|| ElabError::new(self.span, "constructor failed")))
    }

    fn trivial(&mut self, depth: usize) -> EResult<()> {
        let g = self.main_goal()?;
        let attempts: [Attempt<'_, Self>; 5] = [
            &|tm: &mut Self| tm.assumption(g),
            &|tm: &mut Self| tm.rfl(g, elab::Transparency::Default),
            &|tm: &mut Self| {
                let t = tm.goal_type(g)?;
                let t = tm.in_goal(g, |tm| Ok(tm.whnf(&t)))?;
                if t.is_const_named(&Name::from("True")) {
                    tm.assign(g, c0("True.intro"));
                    Ok(())
                } else {
                    err(tm.span, "not True")
                }
            },
            &|tm: &mut Self| tm.contradiction(g),
            &|tm: &mut Self| tm.decide(g),
        ];
        for f in attempts {
            let s = self.save();
            if f(self).is_ok() {
                self.replace_main(vec![]);
                return Ok(());
            }
            self.restore(&s);
        }
        if depth < 8 {
            let s = self.save();
            let t = self.goal_type(g)?;
            let t = self.in_goal(g, |tm| Ok(tm.whnf(&t)))?;
            if t.get_app_fn().is_const_named(&Name::from("And")) {
                let r = (|| -> EResult<()> {
                    let gs = self.apply_const(g, "And.intro")?;
                    self.replace_main(gs.clone());
                    for _ in 0..gs.len() {
                        self.trivial(depth + 1)?;
                    }
                    Ok(())
                })();
                if r.is_ok() {
                    return Ok(());
                }
                self.restore(&s);
            }
        }
        let p = self.pp_goal(g);
        err(self.span, format!("trivial failed\n{p}"))
    }

    // ------------------------------------------------------------------
    // Raw tactics

    fn raw_tac(&mut self, name: &str, args: &[TokenTree]) -> EResult<()> {
        let span = self.span;
        match name {
            "intros" => self.intros_tac(args),
            "exists" | "use" | "existsi" => {
                let mut ts = Vec::new();
                for part in raw::split(args, ",") {
                    ts.push(raw::parse_term(part)?);
                }
                let hole = Term::new(TermKind::SyntheticHole(None), Span::point(span.end));
                ts.push(hole);
                let t = Term::new(TermKind::AnonCtor(ts), span);
                let g = self.main_goal()?;
                self.exact(g, &t, NewMVars::Synthetic)?;
                // `try trivial` (and for `use`, `rfl`).
                let s = self.save();
                if self.trivial(0).is_err() {
                    self.restore(&s);
                }
                Ok(())
            }
            "refine'" => {
                let g = self.main_goal()?;
                let t = raw::parse_term(args)?;
                self.exact(g, &t, NewMVars::All)
            }
            "rcases" => {
                let Some(i) = raw::find(args, "with") else {
                    let t = raw::parse_term(args)?;
                    return self.rcases_term(&t, &RPat::Name(None, span));
                };
                let t = raw::parse_term(&args[..i])?;
                let p = raw::parse_rpat(&args[i + 1..])?;
                self.rcases_term(&t, &p)
            }
            "funext" => {
                let ns = raw::names(args)?;
                for n in ns {
                    let g = self.main_goal()?;
                    let gs = self.apply_const(g, "funext")?;
                    self.replace_main(gs);
                    let g = self.main_goal()?;
                    let (_, ng) = self.intro1(g, n.as_deref().map(kname))?;
                    self.replace_main(vec![ng]);
                }
                Ok(())
            }
            "rintro" | "rintros" => {
                if args.is_empty() {
                    return self.intros_tac(&[]);
                }
                for t in args {
                    let p = raw::parse_rpat(std::slice::from_ref(t))?;
                    let g = self.main_goal()?;
                    match &p {
                        RPat::Name(n, _) => {
                            let name = n.as_deref().map(kname).unwrap_or_else(|| crate::tacm::inaccessible(&Name::from("a")));
                            let (_, ng) = self.intro1(g, Some(name))?;
                            self.replace_main(vec![ng]);
                        }
                        _ => {
                            let (x, ng) = self.intro1(g, Some(Name::from("h✝")))?;
                            self.replace_main(vec![ng]);
                            self.rcases_fvar(ng, x, &p)?;
                        }
                    }
                }
                Ok(())
            }
            "obtain" => {
                let Some(i) = raw::find(args, ":=") else {
                    return err(span, "`obtain pat := e` expected");
                };
                // `obtain pat : ty := e`
                let j = raw::find(&args[..i], ":").unwrap_or(i);
                let p = raw::parse_rpat(&args[..j])?;
                let ty = if j < i { Some(raw::parse_term(&args[j + 1..i])?) } else { None };
                let v = raw::parse_term(&args[i + 1..])?;
                self.obtain(p, ty.as_ref(), Some(&v))
            }
            "specialize" => {
                let t = raw::parse_term(args)?;
                let mut head = &t;
                while let TermKind::App { func, .. } = &head.kind {
                    head = func;
                }
                let Some(h) = simple_name(head) else {
                    return err(t.span, "`specialize` expects a hypothesis applied to arguments");
                };
                let g = self.main_goal()?;
                let d = self.find_hyp(g, &kname(&h))?;
                let v = self.elab_in(g, &t, None)?;
                let ty = self.in_goal(g, |tm| tm.infer(&v))?;
                let (_, ng) = self.replace_hyp(g, d.fvar, ty, v)?;
                self.replace_main(vec![ng]);
                Ok(())
            }
            "revert" => {
                let g = self.main_goal()?;
                let mut xs = Vec::new();
                for n in raw::names(args)?.into_iter().flatten() {
                    xs.push(self.find_hyp(g, &kname(&n))?.fvar);
                }
                let (_, ng) = self.revert(g, &xs)?;
                self.replace_main(vec![ng]);
                Ok(())
            }
            "clear" => {
                let mut g = self.main_goal()?;
                let names: Vec<String> = raw::names(args)?.into_iter().flatten().collect();
                for n in names.iter().rev() {
                    let x = self.find_hyp(g, &kname(n))?.fvar;
                    g = self.clear(g, x)?;
                }
                self.replace_main(vec![g]);
                Ok(())
            }
            "subst" => {
                let mut g = self.main_goal()?;
                for n in raw::names(args)?.into_iter().flatten() {
                    let d = self.find_hyp(g, &kname(&n))?;
                    g = self.subst_named(g, d.fvar)?;
                }
                self.replace_main(vec![g]);
                Ok(())
            }
            "unfold" | "delta" | "dsimp_only" => {
                let (ns, at) = match raw::find(args, "at") {
                    Some(i) => (&args[..i], Some(&args[i + 1..])),
                    None => (args, None),
                };
                let names: Vec<String> = raw::names(ns)?.into_iter().flatten().collect();
                self.unfold_tac(&names, at)
            }
            "change" => self.change_tac(args),
            "injection" => {
                let (h, with) = match raw::find(args, "with") {
                    Some(i) => (&args[..i], raw::names(&args[i + 1..])?),
                    None => (args, Vec::new()),
                };
                let t = raw::parse_term(h)?;
                let g = self.main_goal()?;
                let e = self.elab_in(g, &t, None)?;
                let old: Vec<FVarId> = self.hyps(g)?.iter().map(|d| d.fvar).collect();
                let ng = self.injection(g, &e, &with)?;
                self.replace_main(ng.into_iter().collect());
                // Close the goal if it is one of the new equations (so
                // `have h : _ := by injection h'` works). Only those, and at
                // reducible transparency: the goal may contain terms that
                // are expensive to unfold.
                if let Some(g2) = ng {
                    let target = self.goal_type(g2)?;
                    let new: Vec<_> = self.hyps(g2)?.into_iter().filter(|d| !old.contains(&d.fvar)).collect();
                    let lctx = self.goal_lctx(g2)?;
                    let s = self.save();
                    let found = self.in_lctx(lctx, |tm| {
                        for d in new.iter().rev() {
                            if tm.is_def_eq_r(&d.ty, &target)? {
                                return Ok(Some(d.fvar));
                            }
                        }
                        Ok(None)
                    });
                    match found {
                        Ok(Some(x)) => {
                            self.assign(g2, Expr::fvar(x));
                            self.replace_main(vec![]);
                        }
                        _ => self.restore(&s),
                    }
                }
                Ok(())
            }
            "symm" => {
                let g = self.main_goal()?;
                let ng = self.symm(g)?;
                self.replace_main(vec![ng]);
                Ok(())
            }
            "suffices" => self.suffices_tac(args),
            "rename_i" => {
                let g = self.main_goal()?;
                let names = raw::names(args)?;
                let ng = self.rename_inaccessibles(g, &names)?;
                self.replace_main(vec![ng]);
                Ok(())
            }
            "by_cases" => self.by_cases(args),
            "by_contra" => {
                let g = self.main_goal()?;
                let name = match raw::names(args)?.first() {
                    Some(Some(n)) => kname(n),
                    _ => Name::from("this"),
                };
                let mark = self.mvar_mark();
                let f = self.in_goal(g, |tm| tm.mk_const(&Name::from("Decidable.by_contra")))?;
                let gs = match self.apply_expr(g, &f, mark) {
                    Ok(gs) => gs,
                    // Without a `Decidable` instance: classically, when
                    // the `Classical` module is imported.
                    Err(e) => {
                        let has = self.in_goal(g, |tm| Ok(tm.has_const("Classical.byContradiction")))?;
                        if !has {
                            return Err(e);
                        }
                        let mark = self.mvar_mark();
                        let f = self.in_goal(g, |tm| tm.mk_const(&Name::from_dotted("Classical.byContradiction")))?;
                        self.apply_expr(g, &f, mark)?
                    }
                };
                self.replace_main(gs);
                let g = self.main_goal()?;
                let (_, ng) = self.intro1(g, Some(name))?;
                self.replace_main(vec![ng]);
                Ok(())
            }
            "exfalso" => self.atomic("exfalso"),
            "rotate_left" | "rotate_right" => {
                // Lean's `rotate_left n` moves the first `n` goals to the end
                // (default 1); `rotate_right n` the last `n` to the front.
                let n: usize = match args {
                    [] => 1,
                    [t] => match raw::leaf(t).and_then(|s| s.parse().ok()) {
                        Some(n) => n,
                        None => return err(span, format!("`{name}` expects a number")),
                    },
                    _ => return err(span, format!("`{name}` expects a number")),
                };
                self.prune();
                let len = self.goals.len();
                if len > 0 {
                    if name == "rotate_left" {
                        self.goals.rotate_left(n % len);
                    } else {
                        self.goals.rotate_right(n % len);
                    }
                }
                Ok(())
            }
            "ring_nf" => {
                let g = self.main_goal()?;
                self.ring(g, true)
            }
            "generalize" => self.generalize_tac(args),
            "fail" => err(span, format!("fail {}", raw::trees_text(args).trim())),
            "nofun" | "nomatch" => {
                let g = self.main_goal()?;
                self.contradiction(g)?;
                self.replace_main(vec![]);
                Ok(())
            }
            "and_intros" | "split_ands" => {
                loop {
                    let g = self.main_goal()?;
                    let t = self.goal_type(g)?;
                    let t = self.in_goal(g, |tm| Ok(tm.whnf(&t)))?;
                    if !t.get_app_fn().is_const_named(&Name::from("And")) {
                        break;
                    }
                    let gs = self.apply_const(g, "And.intro")?;
                    self.replace_main(gs);
                }
                Ok(())
            }
            "exact_mod_cast" | "assumption_mod_cast" => err(span, format!("tactic `{name}` is not supported")),
            "simp_rw" => err(span, "`simp_rw` is not supported (use `simp only [...]`)"),
            other => err(span, format!("unknown tactic `{other}`")),
        }
    }

    fn by_cases(&mut self, args: &[TokenTree]) -> EResult<()> {
        let g = self.main_goal()?;
        let (name, prop) = if args.len() >= 2 && raw::is_ident(&args[0]) && raw::is_leaf(&args[1], ":") {
            (kname(raw::leaf(&args[0]).expect("leaf")), &args[2..])
        } else {
            (Name::from("h"), args)
        };
        let p = raw::parse_term(prop)?;
        let pe = self.elab_type_in(g, &p)?;
        let target = self.goal_type(g)?;
        let lctx = self.goal_lctx(g)?;
        let (pos, neg) = self.in_lctx(lctx.clone(), |tm| {
            let not_p = Expr::app(c0("Not"), pe.clone());
            let pos_ty = Expr::pi(name.clone(), BinderInfo::Default, pe.clone(), target.clone());
            let neg_ty = Expr::pi(name.clone(), BinderInfo::Default, not_p, target.clone());
            let pos = tm.mk_goal(lctx.clone(), pos_ty, Some(Name::from("pos")));
            let neg = tm.mk_goal(lctx.clone(), neg_ty, Some(Name::from("neg")));
            let v = match tm.mk_app("Decidable.byCases", &[Expr::mvar(pos), Expr::mvar(neg)]) {
                Ok(v) => v,
                // As Lean's `by_cases` (`open Classical in …`): without a
                // `Decidable` instance, the proposition is decided by
                // `Classical.propDecidable` when the `Classical` module is
                // imported.
                Err(e) if tm.has_const("Classical.propDecidable") => {
                    let sort = tm.infer(&target)?;
                    let Some(l) = tm.whnf(&sort).as_sort().cloned() else { return Err(e) };
                    let inst = Expr::app(c0("Classical.propDecidable"), pe.clone());
                    let f = Expr::cnst(Name::from_dotted("Decidable.byCases"), vec![l]);
                    Expr::apps(f, [pe.clone(), target.clone(), inst, Expr::mvar(pos), Expr::mvar(neg)])
                }
                Err(e) => return Err(e),
            };
            tm.assign(g, v);
            Ok((pos, neg))
        })?;
        let (_, pos) = self.intro1(pos, Some(name.clone()))?;
        let (_, neg) = self.intro1(neg, Some(name))?;
        self.replace_main(vec![pos, neg]);
        Ok(())
    }

    /// `split`: case on the condition of the first `if … then … else` of
    /// the goal (`ite` / `dite`), rewriting it with `if_pos` / `if_neg`
    /// (`dif_pos` / `dif_neg`) in the two new goals, which get the
    /// hypothesis `h✝ : c` / `h✝ : ¬c`.
    fn split_tac(&mut self) -> EResult<()> {
        let g = self.main_goal()?;
        let target = self.goal_type(g)?;
        let target = self.instantiate(&target);
        // `match e with …` on a non-variable `e` is `(fun x => rec … x) e`.
        let beta = crate::cases::beta_all(&target);
        let (g, target) = if beta != target {
            let ng = self.change_target(g, beta.clone())?;
            self.replace_main(vec![ng]);
            (ng, beta)
        } else {
            (g, target)
        };
        let mut found: Option<Expr> = None;
        target.for_each(&mut |s, _| {
            if found.is_some() {
                return false;
            }
            let (f, args) = s.get_app_fn_args();
            if args.len() == 5
                && (f.is_const_named(&Name::from("ite")) || f.is_const_named(&Name::from("dite")))
                && !s.has_loose_bvars()
            {
                found = Some(s.clone());
                return false;
            }
            true
        });
        // A `match` (compiled to a recursor application) before any `if`.
        let first_match = self.find_match(&target, None);
        let ite_first = match (&found, &first_match) {
            (Some(i), Some(m)) => position_of(&target, i) <= position_of(&target, m),
            (Some(_), None) => true,
            _ => false,
        };
        if !ite_first {
            if first_match.is_some() {
                let gs = self.split_match(g, None, 0)?;
                self.replace_main(gs);
                return Ok(());
            }
            return err(self.span, "split failed: no `if … then … else` or `match` in the goal");
        }
        let Some(ite) = found else {
            return err(self.span, "split failed: no `if … then … else` or `match` in the goal");
        };
        let (f, args) = ite.get_app_fn_args();
        let is_dite = f.is_const_named(&Name::from("dite"));
        let ls = f.as_const().map(|(_, l)| l.to_vec()).unwrap_or_default();
        let (alpha, c, inst, t, e) = (args[0].clone(), args[1].clone(), args[2].clone(), args[3].clone(), args[4].clone());
        let lctx = self.goal_lctx(g)?;
        let hname = Name::from("h✝");
        let (pos, neg) = self.in_lctx(lctx.clone(), |tm| {
            let abst = tm.kabstract(&target, &ite)?;
            let motive = Expr::lam(Name::from("x"), BinderInfo::Default, alpha.clone(), abst.clone());
            let not_c = Expr::app(c0("Not"), c.clone());
            let mk_branch = |tm: &mut TacM, hty: Expr, branch: &Expr, lemma: &str, tag: &str| -> EResult<(MVarId, Expr)> {
                let len = tm.el.meta.num_locals();
                let h = tm.el.meta.push_local(hname.clone(), BinderInfo::Default, hty);
                let val = if is_dite { elab::util::head_beta(&Expr::app(branch.clone(), h.clone())) } else { branch.clone() };
                let new_target = abst.instantiate1(&val);
                let gty = tm.el.meta.mk_pi_fvars(std::slice::from_ref(&h), &new_target).map_err(|er| tm.el.merr(tm.span, er))?;
                let ng = tm.mk_goal(lctx.clone(), gty, Some(Name::from(tag)));
                let eq = Expr::apps(
                    Expr::cnst(Name::from(lemma), ls.clone()),
                    [c.clone(), inst.clone(), h.clone(), alpha.clone(), t.clone(), e.clone()],
                );
                let u = ls.first().cloned().unwrap_or_else(Level::one);
                let cg = Expr::apps(
                    Expr::cnst(Name::from("congrArg"), vec![u, Level::one()]),
                    [alpha.clone(), Expr::prop(), ite.clone(), val.clone(), motive.clone(), eq],
                );
                let pf = Expr::apps(
                    Expr::cnst(Name::from("Eq.mpr"), vec![Level::zero()]),
                    [target.clone(), new_target, cg, Expr::app(Expr::mvar(ng), h.clone())],
                );
                let lam = tm.el.meta.mk_lambda_fvars(std::slice::from_ref(&h), &pf).map_err(|er| tm.el.merr(tm.span, er))?;
                tm.el.meta.pop_locals_to(len);
                Ok((ng, lam))
            };
            let (pos_l, neg_l) = if is_dite { ("dif_pos", "dif_neg") } else { ("if_pos", "if_neg") };
            let (pos, ppf) = mk_branch(tm, c.clone(), &t, pos_l, "isTrue")?;
            let (neg, npf) = mk_branch(tm, not_c, &e, neg_l, "isFalse")?;
            let u0 = Level::zero();
            let v = Expr::apps(Expr::cnst(Name::from("Decidable.byCases"), vec![u0]), [c.clone(), target.clone(), inst.clone(), ppf, npf]);
            tm.assign(g, v);
            Ok((pos, neg))
        })?;
        let (_, pos) = self.intro1(pos, Some(hname.clone()))?;
        let (_, neg) = self.intro1(neg, Some(hname))?;
        self.replace_main(vec![pos, neg]);
        Ok(())
    }

    /// The first (outermost, leftmost) `match` of `e`: a recursor
    /// application (one motive, applied up to its major premise) whose major
    /// premise is not a constructor. With `among`, only those whose major
    /// premise is one of the given locals.
    fn find_match(&mut self, e: &Expr, among: Option<&[FVarId]>) -> Option<Expr> {
        let env = self.env();
        let mut found: Option<Expr> = None;
        e.for_each(&mut |s, _| {
            if found.is_some() {
                return false;
            }
            if s.has_loose_bvars() || !s.is_app() {
                return true;
            }
            let (f, args) = s.get_app_fn_args();
            if let Some((n, _)) = f.as_const()
                && let Some(ConstantInfo::Recursor(rv)) = env.get(n)
                && rv.nmotives == 1
                && args.len() > rv.major_idx() as usize
            {
                let major = &args[rv.major_idx() as usize];
                let ok = match among {
                    Some(xs) => major.as_fvar().is_some_and(|x| xs.contains(&x)),
                    None => true,
                };
                let is_ctor = major.get_app_fn().as_const().is_some_and(|(c, _)| {
                    matches!(env.get(c), Some(ConstantInfo::Constructor(_)))
                }) || matches!(major.kind(), ExprKind::Lit(_));
                if ok && !is_ctor {
                    found = Some(s.clone());
                    return false;
                }
            }
            true
        });
        found
    }

    /// `split` on a `match`: case on its discriminant (generalized with an
    /// equation `h✝ : discr = pattern` if it is not a local), reduce the
    /// `match` in each case, and split again on the `match`es on the new
    /// fields, so that there is one goal per alternative.
    fn split_match(&mut self, g: MVarId, among: Option<&[FVarId]>, depth: usize) -> EResult<Vec<MVarId>> {
        let target = self.goal_type(g)?;
        let target = self.instantiate(&target);
        let lctx = self.goal_lctx(g)?;
        let found = self.in_lctx(lctx.clone(), |tm| Ok(tm.find_match(&target, among)))?;
        let Some(m) = found else { return Ok(vec![g]) };
        if depth > 32 {
            return Ok(vec![g]);
        }
        let (f, args) = m.get_app_fn_args();
        let Some((rn, _)) = f.as_const() else { return Ok(vec![g]) };
        let Some(ConstantInfo::Recursor(rv)) = self.env().get(rn) else { return Ok(vec![g]) };
        let major = args[rv.major_idx() as usize].clone();
        let local = major.as_fvar().filter(|x| lctx.get(*x).is_some_and(|d| !d.is_let()));
        let (x, g1) = match local {
            Some(x) => (x, g),
            None => {
                // `∀ x, discr = x → target[discr := x]`, applied to `discr` and `rfl`.
                let ng = self.in_lctx(lctx.clone(), |tm| {
                    let ety = tm.infer(&major)?;
                    let lvl = tm.get_level(&ety)?;
                    let abst = tm.kabstract(&target, &major)?;
                    let eq = Expr::apps(
                        Expr::cnst(Name::from("Eq"), vec![lvl.clone()]),
                        [ety.clone(), major.lift_loose_bvars(0, 1), Expr::bvar(0)],
                    );
                    let new_ty = Expr::pi(
                        Name::from("x✝"),
                        BinderInfo::Default,
                        ety.clone(),
                        Expr::pi(Name::from("h✝"), BinderInfo::Default, eq, abst.lift_loose_bvars(0, 1)),
                    );
                    let ng = tm.mk_goal(lctx.clone(), new_ty, tm.goal_tag(g));
                    let refl = Expr::apps(Expr::cnst(Name::from_dotted("Eq.refl"), vec![lvl]), [ety, major.clone()]);
                    tm.assign(g, Expr::apps(Expr::mvar(ng), [major.clone(), refl]));
                    Ok(ng)
                })?;
                let (x, ng) = self.intro1(ng, Some(Name::from("x✝")))?;
                let (_, ng) = self.intro1(ng, Some(Name::from("h✝")))?;
                (x, ng)
            }
        };
        let cases = self.eliminate(g1, x, false, &[], &|_| Vec::new())?;
        let mut out = Vec::new();
        for c in cases {
            let Some(cg) = c.goal else { continue };
            let t = self.goal_type(cg)?;
            let t = self.instantiate(&t);
            let clctx = self.goal_lctx(cg)?;
            let reduced = self.in_lctx(clctx, |tm| Ok(tm.reduce_matches(&t)))?;
            let cg = if reduced != t { self.change_target(cg, reduced)? } else { cg };
            out.extend(self.split_match(cg, Some(&c.fields), depth + 1)?);
        }
        Ok(out)
    }

    /// Reduce the recursor applications on constructors in `e`.
    fn reduce_matches(&mut self, e: &Expr) -> Expr {
        let env = self.env();
        let mut cur = e.clone();
        for _ in 0..64 {
            let next = cur.replace(&mut |s, _| {
                if s.has_loose_bvars() || !s.is_app() {
                    return None;
                }
                let (f, args) = s.get_app_fn_args();
                let (n, _) = f.as_const()?;
                let Some(ConstantInfo::Recursor(rv)) = env.get(n) else { return None };
                if args.len() <= rv.major_idx() as usize {
                    return None;
                }
                let r = self.el.meta.whnf_core(s);
                (r != *s).then_some(r)
            });
            if next == cur {
                break;
            }
            cur = next;
        }
        cur
    }

    fn generalize_tac(&mut self, args: &[TokenTree]) -> EResult<()> {
        // `generalize (h :)? e = x`
        let (hname, rest) = if args.len() >= 2 && raw::is_ident(&args[0]) && raw::is_leaf(&args[1], ":") {
            (Some(kname(raw::leaf(&args[0]).expect("leaf"))), &args[2..])
        } else {
            (None, args)
        };
        let Some(i) = raw::find(rest, "=") else {
            return err(self.span, "`generalize e = x` expected");
        };
        let e_t = raw::parse_term(&rest[..i])?;
        let xs = raw::names(&rest[i + 1..])?;
        let x = match xs.first() {
            Some(Some(n)) => kname(n),
            _ => Name::from("x✝"),
        };
        let g = self.main_goal()?;
        let e = self.elab_in(g, &e_t, None)?;
        let target = self.goal_type(g)?;
        let lctx = self.goal_lctx(g)?;
        let ng = self.in_lctx(lctx.clone(), |tm| {
            let ety = tm.infer(&e)?;
            let abst = tm.kabstract(&target, &e)?;
            // Π x, (h : e = x) → target[x]
            let body = match &hname {
                Some(h) => {
                    let u = tm.get_level(&ety)?;
                    let eq = Expr::apps(Expr::cnst(Name::from("Eq"), vec![u]), [ety.clone(), e.lift_loose_bvars(0, 1), Expr::bvar(0)]);
                    Expr::pi(h.clone(), BinderInfo::Default, eq, abst.lift_loose_bvars(0, 1))
                }
                None => abst,
            };
            let new_ty = Expr::pi(x.clone(), BinderInfo::Default, ety.clone(), body);
            let ng = tm.mk_goal(lctx.clone(), new_ty, tm.goal_tag(g));
            let mut v = Expr::app(Expr::mvar(ng), e.clone());
            if hname.is_some() {
                let u = tm.get_level(&ety)?;
                v = Expr::app(v, Expr::apps(Expr::cnst(Name::from("Eq.refl"), vec![u]), [ety, e.clone()]));
            }
            tm.assign(g, v);
            Ok(ng)
        })?;
        let mut names = vec![Some(x)];
        if let Some(h) = hname {
            names.push(Some(h));
        }
        let (_, ng) = self.intro_n(ng, &names)?;
        self.replace_main(vec![ng]);
        Ok(())
    }

    /// `symm`: `a = b` ↦ `b = a` (also `↔`, `≠`).
    pub fn symm(&mut self, g: MVarId) -> EResult<MVarId> {
        let target = self.goal_type(g)?;
        let lctx = self.goal_lctx(g)?;
        self.in_lctx(lctx.clone(), |tm| {
            let t = tm.whnf_r(&target);
            let (f, args) = t.get_app_fn_args();
            let name = f.as_const().map(|(n, _)| n.to_string()).unwrap_or_default();
            let (lem, a, b) = match (name.as_str(), args.len()) {
                ("Eq", 3) => ("Eq.symm", args[1].clone(), args[2].clone()),
                ("Iff", 2) => ("Iff.symm", args[0].clone(), args[1].clone()),
                ("Ne", 3) => ("Ne.symm", args[1].clone(), args[2].clone()),
                _ => {
                    let p = tm.el.pp(&target);
                    return err(tm.span, format!("symm: the goal is not a symmetric relation\n  ⊢ {p}"));
                }
            };
            let flipped = match name.as_str() {
                "Eq" | "Ne" => Expr::apps(f.clone(), [args[0].clone(), b, a]),
                _ => Expr::apps(f.clone(), [b, a]),
            };
            let ng = tm.mk_goal(lctx.clone(), flipped, tm.goal_tag(g));
            let v = tm.mk_app(lem, &[Expr::mvar(ng)])?;
            tm.assign(g, v);
            Ok(ng)
        })
    }

    pub fn level_of(&mut self, ty: &Expr) -> EResult<Level> {
        self.get_level(ty)
    }
}

/// `R … a b` with its last two arguments replaced by `a`, `c`.
fn replace_rel_sides(e: &Expr, a: &Expr, c: &Expr) -> Option<Expr> {
    let (f, args) = e.get_app_fn_args();
    if args.len() < 2 {
        return None;
    }
    let mut v = args.to_vec();
    let n = v.len();
    v[n - 2] = a.clone();
    v[n - 1] = c.clone();
    Some(Expr::apps(f.clone(), v))
}

/// The position of the first occurrence of `sub` in a pre-order traversal
/// of `e` (`usize::MAX` if absent).
fn position_of(e: &Expr, sub: &Expr) -> usize {
    let mut k = 0;
    let mut found = usize::MAX;
    e.for_each(&mut |s, _| {
        if found != usize::MAX {
            return false;
        }
        if s == sub {
            found = k;
            return false;
        }
        k += 1;
        true
    });
    found
}
