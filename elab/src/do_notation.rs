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
//! * `for x in xs do …` with `break` and `continue`, through `ForIn.forIn`
//!   and `ForInStep` (see [`Elab::do_for`]).
//!
//! Not supported yet: `let rec` and `try`/`catch`.

use crate::diag::{EResult, ElabError};
use crate::state::{kname, root_ident};
use crate::term::{AppArg, Elab, NamedArg};
use kernel::{BinderInfo, Expr, ExprKind, FVarId, Name};
use syntax::ast::{DoAlt, DoElem, DoElemKind, DoSeq, LetLhs};
use syntax::{Arg, Discr, FunBinder, MatchAlt, MixPart, ProjField, Span, Term, TermKind};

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
            DoElemKind::For { pat, coll, body } => self.do_for(cx, pat, coll, body, rest, fs, span),
            DoElemKind::Break => Err(ElabError::new(fs, "invalid `break`, it must be used inside a `for` loop")),
            DoElemKind::Continue => Err(ElabError::new(fs, "invalid `continue`, it must be used inside a `for` loop")),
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
    // `for`

    /// `for pat in coll do body; rest`, compiled as Lean does, through
    /// `ForIn.forIn` and `ForInStep`: the loop state is the tuple of the
    /// mutable variables in scope (`PUnit.unit` if there are none, the
    /// variable itself if there is one), preceded by an `Option` of the
    /// early-return value when the body contains a `return`:
    ///
    /// ```text
    /// let r ← forIn coll (none, s) (fun pat st => do
    ///   let mut s := st.2
    ///   body')                 -- ending with `pure (ForInStep.yield (none, s))`
    /// match r.1 with
    /// | some v => return v
    /// | none => s := r.2; rest
    /// ```
    ///
    /// In `body'`, `continue` is `return ForInStep.yield (none, s)`,
    /// `break` is `return ForInStep.done (none, s)`, and `return e` is
    /// `return ForInStep.done (some e, s)` (the body is a `do` block of
    /// type `m (ForInStep σ)`, so its `return` is `pure`).
    #[allow(clippy::too_many_arguments)]
    fn do_for(
        &mut self,
        cx: &DoCtx,
        pat: &Term,
        coll: &Term,
        body: &DoSeq,
        rest: &[DoElem],
        fs: Span,
        span: Span,
    ) -> EResult<Expr> {
        // The mutable variables in scope (the latest binding of each name).
        let mut muts: Vec<Name> = Vec::new();
        for d in self.meta.lctx().decls().iter().rev() {
            if self.do_mut.contains(&d.fvar) && !muts.contains(&d.name) {
                muts.push(d.name.clone());
            }
        }
        muts.reverse();
        let muts: Vec<String> = muts.iter().map(|n| n.to_string()).collect();
        let has_ret = seq_has_return(&body.elems);
        let st = LoopState { muts: muts.clone(), has_ret, span: fs };
        let s_name = self.fresh_do_name("s");
        let r_name = self.fresh_do_name("r");
        // The body: rebind the mutable variables from the state, then the
        // rewritten elements, then `continue`.
        let mut elems: Vec<DoElem> = Vec::new();
        let x_binder = match &pat.kind {
            TermKind::Ident { name, univs: None } if name.parts.len() == 1 => name.clone(),
            TermKind::Hole => syntax::Name { parts: vec!["_".into()], span: pat.span },
            _ => {
                // `for (a, b) in xs`: `let (a, b) := x` first.
                let x = self.fresh_do_name("x");
                let decl = syntax::LetDecl {
                    lhs: LetLhs::Pattern(Box::new(pat.clone())),
                    binders: Vec::new(),
                    ty: None,
                    val: Some(Box::new(ident(&x, pat.span))),
                    span: pat.span,
                };
                elems.push(DoElem { kind: DoElemKind::Let { mutable: false, decl }, span: pat.span });
                syntax::Name { parts: vec![x], span: pat.span }
            }
        };
        for (i, m) in muts.iter().enumerate() {
            let val = st.proj_mut(ident(&s_name, fs), i);
            let decl = syntax::LetDecl {
                lhs: LetLhs::Name(syntax::Name { parts: vec![m.clone()], span: fs }),
                binders: Vec::new(),
                ty: None,
                val: Some(Box::new(val)),
                span: fs,
            };
            elems.push(DoElem { kind: DoElemKind::Let { mutable: true, decl }, span: fs });
        }
        elems.extend(rewrite_loop_body(&body.elems, &st, true));
        elems.push(DoElem { kind: DoElemKind::Return(Some(st.step("yield", None))), span: fs });
        let body_t = do_term(elems, body.span);
        let simple = |n: syntax::Name| {
            FunBinder::Binder(syntax::Binder {
                kind: syntax::BinderKind::Explicit,
                names: vec![n],
                ty: None,
                default: None,
                bracketed: false,
                span: fs,
            })
        };
        let x = simple(x_binder);
        let lam = Term::new(
            TermKind::Fun { binders: vec![x, simple(syntax::Name { parts: vec![s_name.clone()], span: fs })], body: Box::new(body_t) },
            fs,
        );
        // After the loop: the mutable variables get their final values.
        let mut after: Vec<DoElem> = Vec::new();
        for (i, m) in muts.iter().enumerate() {
            after.push(DoElem {
                kind: DoElemKind::Reassign {
                    name: syntax::Name { parts: vec![m.clone()], span: fs },
                    arrow: false,
                    val: st.proj_mut(ident(&r_name, fs), i),
                },
                span: fs,
            });
        }
        if rest.is_empty() {
            after.push(DoElem { kind: DoElemKind::Expr(pure_unit(fs)), span: fs });
        } else {
            after.extend(rest.iter().cloned());
        }
        let mut out = Vec::new();
        if has_ret {
            let v_name = self.fresh_do_name("v");
            let r1 = Term::new(
                TermKind::Proj { term: Box::new(ident(&r_name, fs)), field: ProjField::Index(1) },
                fs,
            );
            let some_pat = Term::new(
                TermKind::App { func: Box::new(root_ident("Option.some", fs)), args: vec![Arg::Pos(ident(&v_name, fs))] },
                fs,
            );
            let ret = DoElem { kind: DoElemKind::Return(Some(ident(&v_name, fs))), span: fs };
            out.push(DoElem {
                kind: DoElemKind::Match {
                    discrs: vec![Discr { hyp: None, term: r1 }],
                    alts: vec![
                        DoAlt { pats: vec![vec![some_pat]], body: DoSeq { elems: vec![ret], span: fs }, span: fs },
                        DoAlt {
                            pats: vec![vec![root_ident("Option.none", fs)]],
                            body: DoSeq { elems: after, span },
                            span: fs,
                        },
                    ],
                },
                span: fs,
            });
        } else {
            out.extend(after);
        }
        // `bind (forIn (m := m) coll init lam) (fun r => out)`, with the
        // monad given, so that the loop body is elaborated knowing it.
        if !self.env().contains(&Name::from_dotted("ForIn.forIn")) {
            return Err(ElabError::new(fs, "`for` loops need the class `ForIn` (declared in the Prelude)"));
        }
        let head = self.mk_const(&Name::from_dotted("ForIn.forIn"), None, fs)?;
        let init = st.state(None);
        let alpha = self.new_mvar(cx.dom.clone(), crate::mctx::MVarKind::Natural, crate::term::Origin::Hole, fs);
        // The collection first, and the element type from its `ForIn`
        // instance (an `outParam`), so that the body knows the type of `x`.
        let ce = self.elab_term(coll, None)?;
        let ce = self.instantiate(&ce);
        let rho = self.infer(&ce, coll.span)?;
        let rho = self.instantiate(&rho);
        let elem = self.fresh_type();
        let cls = self.mk_app_m("ForIn", vec![cx.m.clone(), rho, elem.clone()], fs)?;
        let mut steps = 0;
        let mut named = vec![NamedArg { name: "m".into(), val: AppArg::Val(cx.m.clone(), fs), span: fs }];
        if let Some(inst) = self.synth_instance(&cls, 0, &mut steps) {
            named.push(NamedArg { name: "self".into(), val: AppArg::Val(inst, fs), span: fs });
        }
        let exp = Expr::app(cx.m.clone(), alpha.clone());
        let args = vec![AppArg::Val(ce, coll.span), AppArg::Stx(&init), AppArg::Stx(&lam)];
        let v = self.elab_app_args(head, args, named, Some(&exp), false, None, fs)?;
        let len = self.meta.num_locals();
        let r = self.meta.push_local(Name::from(r_name.as_str()), BinderInfo::Default, alpha);
        let k = self.do_rest(cx, &[r], &out, span);
        self.meta.pop_locals_to(len);
        self.do_bind(cx, v, k?, fs)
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

/// The state of a `for` loop being compiled (see [`Elab::do_for`]).
struct LoopState {
    muts: Vec<String>,
    has_ret: bool,
    span: Span,
}

fn proj(t: Term, i: u32) -> Term {
    let span = t.span;
    Term::new(TermKind::Proj { term: Box::new(t), field: ProjField::Index(i) }, span)
}

impl LoopState {
    /// The tuple of the mutable variables.
    fn muts_term(&self) -> Term {
        let sp = self.span;
        match self.muts.len() {
            0 => root_ident("PUnit.unit", sp),
            1 => ident(&self.muts[0], sp),
            _ => Term::new(TermKind::Tuple(self.muts.iter().map(|m| ident(m, sp)).collect()), sp),
        }
    }

    /// The loop state, with `ret` (`some e`) or `none` as the early-return
    /// slot when the body has a `return`.
    fn state(&self, ret: Option<Term>) -> Term {
        if !self.has_ret {
            return self.muts_term();
        }
        let sp = self.span;
        let slot = match ret {
            Some(e) => Term::new(
                TermKind::App { func: Box::new(root_ident("Option.some", sp)), args: vec![Arg::Pos(e)] },
                sp,
            ),
            None => root_ident("Option.none", sp),
        };
        Term::new(TermKind::Tuple(vec![slot, self.muts_term()]), sp)
    }

    /// `ForInStep.<ctor> state`.
    fn step(&self, ctor: &str, ret: Option<Term>) -> Term {
        let sp = self.span;
        Term::new(
            TermKind::App {
                func: Box::new(root_ident(&format!("ForInStep.{ctor}"), sp)),
                args: vec![Arg::Pos(self.state(ret))],
            },
            sp,
        )
    }

    /// The `i`-th mutable variable of the state `s`.
    fn proj_mut(&self, s: Term, i: usize) -> Term {
        let mut t = if self.has_ret { proj(s, 2) } else { s };
        let n = self.muts.len();
        if n == 1 {
            return t;
        }
        for _ in 0..i {
            t = proj(t, 2);
        }
        if i + 1 < n { proj(t, 1) } else { t }
    }
}

/// Does a `return` occur in these elements (in branches and nested loops)?
fn seq_has_return(elems: &[DoElem]) -> bool {
    elems.iter().any(|e| match &e.kind {
        DoElemKind::Return(_) => true,
        DoElemKind::If { then_branch, else_branch, .. } => {
            seq_has_return(&then_branch.elems) || else_branch.as_ref().is_some_and(|b| seq_has_return(&b.elems))
        }
        DoElemKind::Unless { body, .. } | DoElemKind::For { body, .. } => seq_has_return(&body.elems),
        DoElemKind::Match { alts, .. } => alts.iter().any(|a| seq_has_return(&a.body.elems)),
        _ => false,
    })
}

/// Replace `break`, `continue` (when `ctl`: not in nested loops, which
/// handle their own) and `return` (everywhere) by the `return`s of the
/// loop body that implement them.
fn rewrite_loop_body(elems: &[DoElem], st: &LoopState, ctl: bool) -> Vec<DoElem> {
    let seq = |s: &DoSeq, ctl: bool| DoSeq { elems: rewrite_loop_body(&s.elems, st, ctl), span: s.span };
    elems
        .iter()
        .map(|e| {
            let kind = match &e.kind {
                DoElemKind::Break if ctl => DoElemKind::Return(Some(st.step("done", None))),
                DoElemKind::Continue if ctl => DoElemKind::Return(Some(st.step("yield", None))),
                DoElemKind::Return(v) => {
                    let v = v.clone().unwrap_or_else(|| Term::new(TermKind::Unit, e.span));
                    DoElemKind::Return(Some(st.step("done", Some(v))))
                }
                DoElemKind::If { hyp, let_pat, cond, then_branch, else_branch } => DoElemKind::If {
                    hyp: hyp.clone(),
                    let_pat: let_pat.clone(),
                    cond: cond.clone(),
                    then_branch: seq(then_branch, ctl),
                    else_branch: else_branch.as_ref().map(|b| seq(b, ctl)),
                },
                DoElemKind::Unless { cond, body } => DoElemKind::Unless { cond: cond.clone(), body: seq(body, ctl) },
                DoElemKind::Match { discrs, alts } => DoElemKind::Match {
                    discrs: discrs.clone(),
                    alts: alts.iter().map(|a| DoAlt { pats: a.pats.clone(), body: seq(&a.body, ctl), span: a.span }).collect(),
                },
                DoElemKind::For { pat, coll, body } => {
                    DoElemKind::For { pat: pat.clone(), coll: coll.clone(), body: seq(body, false) }
                }
                k => k.clone(),
            };
            DoElem { kind, span: e.span }
        })
        .collect()
}
