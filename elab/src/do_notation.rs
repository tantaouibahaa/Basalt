//! `do` notation (Lean's `Lean.Elab.Do`), for any monad with `Pure` and
//! `Bind` instances (`Id`, `Option`, ...).
//!
//! A `do` block is elaborated against its expected type, which must be an
//! application `m β`; `m` is the monad. The elements become, from left to
//! right:
//! * `e` (not last): `bind e (fun (_ : PUnit) => rest)`; the last `e` is
//!   the block's value;
//! * `let x := v` / `have`: a `let` / `have` around the rest; with a
//!   pattern, `match v with | p => rest`;
//! * `let x ← v` (also `let p ← v`, matched): `bind v (fun x => rest)`;
//! * `return e` / `return`: `pure e` / `pure ()` (what follows is dropped);
//! * `let mut x := v`, then `x := w` / `x ← w`: a new `x` shadowing the
//!   old one (only variables declared with `let mut` may be reassigned);
//! * `if c then … else …`, `if h : c …`, `if let p := v …`, `unless c do …`
//!   and `match … with` with `do` sequences as branches.
//!
//! A branching element that is not the last one gets a join point: the
//! rest of the block becomes a local function `jp` of the mutable
//! variables in scope, `let jp := fun x … => rest`, and each branch that
//! does not end in `return` calls `jp x …` at its end. So `return` inside a
//! branch leaves the whole block, and reassignments in a branch are seen
//! after it. (Lean compiles the same way; its terms differ in naming.)
//!
//! `(← e)` inside an element is lifted to a fresh `let x ← e` just before
//! it (innermost first, left to right), except under binders.
//!
//! Not supported yet: `for`, `break`, `continue`, `let rec`, and
//! `try`/`catch`.

use crate::diag::{EResult, ElabError};
use crate::state::{kname, root_ident};
use crate::term::{AppArg, Elab, NamedArg};
use kernel::{BinderInfo, Expr, ExprKind, FVarId, Name};
use syntax::ast::{DoElem, DoElemKind, DoSeq, LetLhs};
use syntax::{Arg, Discr, MatchAlt, MixPart, Span, Term, TermKind};

/// The monad of a `do` block and its expected type `m β`.
struct DoCtx {
    m: Expr,
    /// The domain of `m`, `Type u`.
    dom: Expr,
    expected: Expr,
}

fn ident(name: &str, span: Span) -> Term {
    Term::new(TermKind::Ident { name: syntax::Name { parts: vec![name.to_string()], span }, univs: None }, span)
}

fn seq_span(elems: &[DoElem], dflt: Span) -> Span {
    match (elems.first(), elems.last()) {
        (Some(a), Some(b)) => a.span.to(b.span),
        _ => dflt,
    }
}

fn do_term(elems: Vec<DoElem>, dflt: Span) -> Term {
    let span = seq_span(&elems, dflt);
    Term::new(TermKind::Do(DoSeq { elems, span }), span)
}

/// `pure ()`.
fn pure_unit(span: Span) -> Term {
    Term::new(
        TermKind::App { func: Box::new(root_ident("Pure.pure", span)), args: vec![Arg::Pos(Term::new(TermKind::Unit, span))] },
        span,
    )
}

impl<'a> Elab<'a> {
    /// `do elems` against `expected`.
    pub(crate) fn elab_do(&mut self, t: &Term, seq: &DoSeq, expected: Option<&Expr>) -> EResult<Expr> {
        let msg = "`do` block: the expected type must be known and of the form `m α` for a monad `m`";
        let Some(exp) = expected else {
            return Err(ElabError::new(t.span, msg));
        };
        let exp = self.instantiate(exp);
        let mut split = exp.is_app() && !self.is_flex(&exp);
        let mut target = exp.clone();
        if !split {
            let w = self.whnf(&exp);
            if w.is_app() && !self.is_flex(&w) {
                target = w;
                split = true;
            }
        }
        if !split {
            if self.may_postpone && self.is_stuck_type(&exp) {
                return Ok(self.postpone(t, &exp));
            }
            if exp.as_mvar().is_some() {
                return Err(ElabError::new(t.span, msg));
            }
            return Err(ElabError::new(t.span, format!("{msg}; it is\n  {}", self.pp(&exp))));
        }
        let ExprKind::App(m, _) = target.kind() else { unreachable!() };
        let m = m.clone();
        let mty = self.infer(&m, t.span)?;
        let mty = self.whnf(&mty);
        let ExprKind::Pi(_, _, dom, _) = mty.kind() else {
            return Err(ElabError::new(t.span, format!("{msg}; it is\n  {}", self.pp(&exp))));
        };
        let dom = self.whnf(dom);
        if dom.as_sort().is_none() {
            return Err(ElabError::new(t.span, format!("{msg}; it is\n  {}", self.pp(&exp))));
        }
        let cx = DoCtx { m, dom, expected: target };
        let elems = self.lift_actions(&seq.elems)?;
        self.do_seq(&cx, &elems, seq.span)
    }

    /// The head of `e` is an unassigned metavariable.
    fn is_flex(&mut self, e: &Expr) -> bool {
        e.get_app_fn().as_mvar().is_some_and(|m| !self.meta.mctx.is_assigned(m))
    }

    fn fresh_do_name(&mut self, what: &str) -> String {
        self.do_fresh += 1;
        format!("__do_{what}✝{}", self.do_fresh)
    }

    /// The latest local named `n`, if it is a mutable variable.
    fn current_mut(&self, n: &Name) -> Option<FVarId> {
        let d = self.meta.lctx().decls().iter().rev().find(|d| d.name == *n)?;
        self.do_mut.contains(&d.fvar).then_some(d.fvar)
    }

    /// `bind val k` at the block's type.
    fn do_bind(&mut self, cx: &DoCtx, val: Expr, k: Expr, span: Span) -> EResult<Expr> {
        let head = self.mk_const(&Name::from_dotted("Bind.bind"), None, span)?;
        let named = vec![NamedArg { name: "m".into(), val: AppArg::Val(cx.m.clone(), span), span }];
        let exp = cx.expected.clone();
        self.elab_app_args(head, vec![AppArg::Val(val, span), AppArg::Val(k, span)], named, Some(&exp), false, None, span)
    }

    /// The elements `elems` (non-empty) at type `cx.expected`.
    fn do_seq(&mut self, cx: &DoCtx, elems: &[DoElem], span: Span) -> EResult<Expr> {
        if !self.env().contains(&Name::from_dotted("Bind.bind")) || !self.env().contains(&Name::from_dotted("Pure.pure")) {
            return Err(ElabError::new(span, "`do` notation needs the classes `Pure` and `Bind` (declared in the Prelude)"));
        }
        let Some((first, rest)) = elems.split_first() else {
            return Err(ElabError::new(span, "empty `do` block"));
        };
        let fs = first.span;
        let exp = cx.expected.clone();
        match &first.kind {
            DoElemKind::Expr(e) if rest.is_empty() => self.elab_term_ensuring(e, Some(&exp)),
            DoElemKind::Expr(e) => {
                let ExprKind::Sort(l) = cx.dom.kind() else { unreachable!() };
                let unit = Expr::cnst(Name::from("PUnit"), vec![l.clone()]);
                let v = self.elab_term_ensuring(e, Some(&Expr::app(cx.m.clone(), unit.clone())))?;
                let len = self.meta.num_locals();
                let x = self.meta.push_local(Name::from("_"), BinderInfo::Default, unit);
                let k = self.do_rest(cx, &[x], rest, span);
                self.meta.pop_locals_to(len);
                self.do_bind(cx, v, k?, fs)
            }
            DoElemKind::Return(v) => {
                let arg = match v {
                    Some(e) => e.clone(),
                    None => Term::new(TermKind::Unit, fs),
                };
                let head = self.mk_const(&Name::from_dotted("Pure.pure"), None, fs)?;
                let named = vec![NamedArg { name: "f".into(), val: AppArg::Val(cx.m.clone(), fs), span: fs }];
                self.elab_app_args(head, vec![AppArg::Stx(&arg)], named, Some(&exp), false, None, fs)
            }
            DoElemKind::Let { mutable, decl } => {
                let Some(val) = &decl.val else {
                    return Err(ElabError::new(fs, "missing value in `let`"));
                };
                match &decl.lhs {
                    LetLhs::Name(n) if decl.binders.is_empty() => {
                        let ty = decl.ty.as_deref();
                        self.do_let(cx, kname(n), ty, val, *mutable, rest, fs, span)
                    }
                    LetLhs::Name(_) | LetLhs::Anonymous if !*mutable => {
                        let body = do_term(rest.to_vec(), span);
                        self.no_rest_check(rest, fs)?;
                        self.elab_let(decl, &body, Some(&exp), false)
                    }
                    LetLhs::Pattern(p) if !*mutable => {
                        self.no_rest_check(rest, fs)?;
                        let m = Term::new(
                            TermKind::Match {
                                motive: None,
                                discrs: vec![Discr { hyp: None, term: (**val).clone() }],
                                alts: vec![MatchAlt { pats: vec![vec![(**p).clone()]], rhs: do_term(rest.to_vec(), span), span: fs }],
                            },
                            fs,
                        );
                        self.elab_term(&m, Some(&exp))
                    }
                    _ => Err(ElabError::new(fs, "`let mut` needs a variable name")),
                }
            }
            DoElemKind::Have(decl) => {
                self.no_rest_check(rest, fs)?;
                let body = do_term(rest.to_vec(), span);
                self.elab_let(decl, &body, Some(&exp), true)
            }
            DoElemKind::LetArrow { mutable, pat, ty, val } => {
                let alpha = match ty {
                    Some(t) => self.elab_type(t)?,
                    None => self.new_mvar(cx.dom.clone(), crate::mctx::MVarKind::Natural, crate::term::Origin::Hole, fs),
                };
                let var = match &pat.kind {
                    TermKind::Ident { name, univs: None } if name.parts.len() == 1 => Some(kname(name)),
                    TermKind::Hole => Some(Name::from("_")),
                    _ => None,
                };
                if *mutable && var.is_none() {
                    return Err(ElabError::new(fs, "`let mut` needs a variable name"));
                }
                self.do_arrow(cx, var, Some(pat), alpha, val, *mutable, rest, fs, span)
            }
            DoElemKind::Reassign { name, arrow, val } => {
                let n = kname(name);
                let Some(x) = self.current_mut(&n) else {
                    return Err(ElabError::new(
                        name.span,
                        format!("`{n}` cannot be mutated: only variables declared with `let mut` can be reassigned"),
                    ));
                };
                let ty = self.meta.lctx().get(x).map(|d| d.ty.clone()).expect("local");
                if *arrow {
                    self.do_arrow(cx, Some(n), None, ty, val, true, rest, fs, span)
                } else {
                    let v = self.elab_term_ensuring(val, Some(&ty))?;
                    self.do_let_value(cx, n, ty, v, true, rest, span)
                }
            }
            DoElemKind::If { hyp, let_pat, cond, then_branch, else_branch } => {
                let (hyp, let_pat, cond) = (hyp.clone(), let_pat.clone(), cond.clone());
                let else_elems = else_branch.as_ref().map(|s| s.elems.clone());
                self.do_branch(cx, rest, fs, span, vec![then_branch.elems.clone(), else_elems.unwrap_or_default()], move |mut bs| {
                    let else_b = bs.pop().expect("else");
                    let then_b = bs.pop().expect("then");
                    match let_pat {
                        Some(p) => TermKind::Match {
                            motive: None,
                            discrs: vec![Discr { hyp: None, term: cond }],
                            alts: vec![
                                MatchAlt { pats: vec![vec![p]], rhs: then_b, span: fs },
                                MatchAlt { pats: vec![vec![Term::new(TermKind::Hole, fs)]], rhs: else_b, span: fs },
                            ],
                        },
                        None => TermKind::If {
                            hyp,
                            cond: Box::new(cond),
                            then_branch: Box::new(then_b),
                            else_branch: Box::new(else_b),
                        },
                    }
                })
            }
            DoElemKind::Unless { cond, body } => {
                let cond = cond.clone();
                self.do_branch(cx, rest, fs, span, vec![Vec::new(), body.elems.clone()], move |mut bs| {
                    let else_b = bs.pop().expect("else");
                    let then_b = bs.pop().expect("then");
                    TermKind::If { hyp: None, cond: Box::new(cond), then_branch: Box::new(then_b), else_branch: Box::new(else_b) }
                })
            }
            DoElemKind::Match { discrs, alts } => {
                let discrs = discrs.clone();
                let pats: Vec<(Vec<Vec<Term>>, Span)> = alts.iter().map(|a| (a.pats.clone(), a.span)).collect();
                let bodies = alts.iter().map(|a| a.body.elems.clone()).collect();
                self.do_branch(cx, rest, fs, span, bodies, move |bs| TermKind::Match {
                    motive: None,
                    discrs,
                    alts: pats.into_iter().zip(bs).map(|((pats, span), rhs)| MatchAlt { pats, rhs, span }).collect(),
                })
            }
            DoElemKind::LetRec(_) => Err(ElabError::new(fs, "`let rec` in `do` blocks is not supported yet")),
            DoElemKind::For { .. } => Err(ElabError::new(fs, "`for` loops in `do` blocks are not supported yet")),
            DoElemKind::Break | DoElemKind::Continue => {
                Err(ElabError::new(fs, "`break` and `continue` are only allowed in `for` loops, which are not supported yet"))
            }
        }
    }

    /// An element that binds something needs a rest of the block.
    fn no_rest_check(&self, rest: &[DoElem], span: Span) -> EResult<()> {
        if rest.is_empty() {
            return Err(ElabError::new(span, "the last element of a `do` block must be an action, not a binding"));
        }
        Ok(())
    }

    /// `fun xs => do rest` (the locals `xs` are in the context).
    fn do_rest(&mut self, cx: &DoCtx, xs: &[Expr], rest: &[DoElem], span: Span) -> EResult<Expr> {
        if rest.is_empty() {
            return Err(ElabError::new(span, "the last element of a `do` block must be an action, not a binding"));
        }
        let body = self.do_seq(cx, rest, span)?;
        self.meta.mk_lambda_fvars(xs, &body).map_err(|e| self.merr(span, e))
    }

    #[allow(clippy::too_many_arguments)]
    fn do_let(
        &mut self,
        cx: &DoCtx,
        n: Name,
        ty: Option<&Term>,
        val: &Term,
        mutable: bool,
        rest: &[DoElem],
        fs: Span,
        span: Span,
    ) -> EResult<Expr> {
        if !mutable && let Some(_) = self.current_mut(&n) {
            return Err(ElabError::new(fs, format!("`{n}` is a mutable variable: reassign it with `{n} := …`")));
        }
        let ty = match ty {
            Some(t) => self.elab_type(t)?,
            None => self.fresh_type(),
        };
        let v = self.elab_term_ensuring(val, Some(&ty))?;
        self.do_let_value(cx, n, ty, v, mutable, rest, span)
    }

    #[allow(clippy::too_many_arguments)]
    fn do_let_value(
        &mut self,
        cx: &DoCtx,
        n: Name,
        ty: Expr,
        v: Expr,
        mutable: bool,
        rest: &[DoElem],
        span: Span,
    ) -> EResult<Expr> {
        let len = self.meta.num_locals();
        let x = self.meta.push_let(n, ty, v);
        if mutable {
            self.do_mut.insert(x.as_fvar().expect("fvar"));
        }
        let r = self.do_rest(cx, &[x], rest, span);
        self.meta.pop_locals_to(len);
        r
    }

    /// `let x ← val` (`var`), or `let pat ← val` matched.
    #[allow(clippy::too_many_arguments)]
    fn do_arrow(
        &mut self,
        cx: &DoCtx,
        var: Option<Name>,
        pat: Option<&Term>,
        alpha: Expr,
        val: &Term,
        mutable: bool,
        rest: &[DoElem],
        fs: Span,
        span: Span,
    ) -> EResult<Expr> {
        if let Some(n) = &var
            && !mutable
            && self.current_mut(n).is_some()
        {
            return Err(ElabError::new(fs, format!("`{n}` is a mutable variable: reassign it with `{n} ← …`")));
        }
        let v = self.elab_term_ensuring(val, Some(&Expr::app(cx.m.clone(), alpha.clone())))?;
        self.no_rest_check(rest, fs)?;
        let len = self.meta.num_locals();
        let k = match (var, pat) {
            (Some(n), _) => {
                let x = self.meta.push_local(n, BinderInfo::Default, alpha);
                if mutable {
                    self.do_mut.insert(x.as_fvar().expect("fvar"));
                }
                self.do_rest(cx, &[x], rest, span)
            }
            (None, Some(p)) => {
                let y = self.meta.push_local(Name::from("x✝"), BinderInfo::Default, alpha);
                let alt = MatchAlt { pats: vec![vec![p.clone()]], rhs: do_term(rest.to_vec(), span), span: fs };
                let goal = cx.expected.clone();
                self.match_core(vec![y.clone()], std::slice::from_ref(&alt), goal, fs)
                    .and_then(|b| self.meta.mk_lambda_fvars(&[y], &b).map_err(|e| self.merr(fs, e)))
            }
            (None, None) => unreachable!(),
        };
        self.meta.pop_locals_to(len);
        self.do_bind(cx, v, k?, fs)
    }

    /// A branching element with `branches` (each a `do` sequence, possibly
    /// empty), built into a term by `build`. If it is not the last
    /// element, the rest becomes a join point called at the end of each
    /// branch.
    fn do_branch(
        &mut self,
        cx: &DoCtx,
        rest: &[DoElem],
        fs: Span,
        span: Span,
        branches: Vec<Vec<DoElem>>,
        build: impl FnOnce(Vec<Term>) -> TermKind,
    ) -> EResult<Expr> {
        let exp = cx.expected.clone();
        if rest.is_empty() {
            let bs = branches
                .into_iter()
                .map(|b| if b.is_empty() { pure_unit(fs) } else { do_term(b, fs) })
                .collect();
            let t = Term::new(build(bs), fs);
            return self.elab_term(&t, Some(&exp));
        }
        // The mutable variables in scope (the latest binding of each name).
        let mut muts: Vec<(Name, Expr)> = Vec::new();
        for d in self.meta.lctx().decls().iter().rev() {
            if self.do_mut.contains(&d.fvar) && !muts.iter().any(|(n, _)| *n == d.name) {
                muts.push((d.name.clone(), d.ty.clone()));
            }
        }
        muts.reverse();
        let len = self.meta.num_locals();
        let mut xs = Vec::new();
        for (n, ty) in &muts {
            let x = self.meta.push_local(n.clone(), BinderInfo::Default, ty.clone());
            self.do_mut.insert(x.as_fvar().expect("fvar"));
            xs.push(x);
        }
        let jp = (|| {
            let body = self.do_seq(cx, rest, span)?;
            let v = self.meta.mk_lambda_fvars(&xs, &body).map_err(|e| self.merr(span, e))?;
            let t = self.meta.mk_pi_fvars(&xs, &exp).map_err(|e| self.merr(span, e))?;
            Ok((t, v))
        })();
        self.meta.pop_locals_to(len);
        let (jp_ty, jp_val) = jp?;
        let jp_name = self.fresh_do_name("jp");
        let jump = {
            let f = ident(&jp_name, fs);
            if muts.is_empty() {
                f
            } else {
                let args = muts.iter().map(|(n, _)| Arg::Pos(ident(&n.to_string(), fs))).collect();
                Term::new(TermKind::App { func: Box::new(f), args }, fs)
            }
        };
        let bs = branches
            .into_iter()
            .map(|mut b| {
                b.push(DoElem { kind: DoElemKind::Expr(jump.clone()), span: fs });
                do_term(b, fs)
            })
            .collect();
        let t = Term::new(build(bs), fs);
        let j = self.meta.push_let(Name::from(jp_name.as_str()), jp_ty, jp_val);
        let r = self
            .elab_term(&t, Some(&exp))
            .and_then(|b| self.meta.mk_lambda_fvars(std::slice::from_ref(&j), &b).map_err(|e| self.merr(fs, e)));
        self.meta.pop_locals_to(len);
        r
    }

    // ------------------------------------------------------------------
    // `(← e)`

    /// Lift the nested actions `(← e)` of each element to `let x ← e`
    /// elements before it.
    fn lift_actions(&mut self, elems: &[DoElem]) -> EResult<Vec<DoElem>> {
        let mut out = Vec::new();
        for el in elems {
            let mut el = el.clone();
            let mut lifts: Vec<(String, Term)> = Vec::new();
            match &mut el.kind {
                DoElemKind::Expr(e) => self.lift_in(e, &mut lifts),
                DoElemKind::Return(Some(e)) => self.lift_in(e, &mut lifts),
                DoElemKind::Let { decl, .. } | DoElemKind::Have(decl) => {
                    if decl.binders.is_empty()
                        && let Some(v) = &mut decl.val
                    {
                        self.lift_in(v, &mut lifts);
                    }
                }
                DoElemKind::LetArrow { val, .. } | DoElemKind::Reassign { val, .. } => self.lift_in(val, &mut lifts),
                DoElemKind::If { cond, .. } | DoElemKind::Unless { cond, .. } => self.lift_in(cond, &mut lifts),
                DoElemKind::Match { discrs, .. } => {
                    for d in discrs {
                        self.lift_in(&mut d.term, &mut lifts);
                    }
                }
                _ => {}
            }
            for (n, e) in lifts {
                let span = e.span;
                out.push(DoElem {
                    kind: DoElemKind::LetArrow { mutable: false, pat: ident(&n, span), ty: None, val: e },
                    span,
                });
            }
            out.push(el);
        }
        Ok(out)
    }

    fn lift_in(&mut self, t: &mut Term, lifts: &mut Vec<(String, Term)>) {
        match &mut t.kind {
            TermKind::NestedAction(inner) => {
                self.lift_in(inner, lifts);
                let n = self.fresh_do_name("x");
                let e = std::mem::replace(&mut **inner, Term::new(TermKind::Hole, t.span));
                lifts.push((n.clone(), e));
                *t = ident(&n, t.span);
            }
            TermKind::App { func, args } => {
                self.lift_in(func, lifts);
                for a in args {
                    match a {
                        Arg::Pos(x) => self.lift_in(x, lifts),
                        Arg::Named { val, .. } => self.lift_in(val, lifts),
                    }
                }
            }
            TermKind::Binop { lhs, rhs, .. } => {
                self.lift_in(lhs, lifts);
                self.lift_in(rhs, lifts);
            }
            TermKind::Prefix { arg, .. } | TermKind::Postfix { arg, .. } => self.lift_in(arg, lifts),
            TermKind::Mixfix { parts } => {
                for p in parts {
                    if let MixPart::Arg(a) = p {
                        self.lift_in(a, lifts);
                    }
                }
            }
            TermKind::Explicit(e) | TermKind::Paren(e) => self.lift_in(e, lifts),
            TermKind::Proj { term, .. } => self.lift_in(term, lifts),
            TermKind::PipeProj { term, args, .. } => {
                self.lift_in(term, lifts);
                for a in args {
                    if let Arg::Pos(x) = a {
                        self.lift_in(x, lifts);
                    }
                }
            }
            TermKind::AnonCtor(xs) | TermKind::Tuple(xs) | TermKind::ListLit(xs) => {
                for x in xs {
                    self.lift_in(x, lifts);
                }
            }
            TermKind::Ascription { term, .. } => self.lift_in(term, lifts),
            TermKind::If { cond, .. } => self.lift_in(cond, lifts),
            _ => {}
        }
    }
}
