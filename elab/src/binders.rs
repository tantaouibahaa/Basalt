//! Binders (Lean's `Lean.Elab.Binders`): signatures, `fun`, `∀`/`Π`,
//! `∃`, `let` and `have`.
//!
//! **Postponement.** A `fun` with a binder whose type is not written, at
//! an expected type that is still an unassigned metavariable (after whnf),
//! is postponed: its binder types are probably determined by later
//! arguments (`List.map (fun x => x + 1) xs`).

use crate::diag::{EResult, ElabError};
use crate::state::kname;
use crate::term::Elab;
use kernel::{BinderInfo, Expr, ExprKind, Name};
use syntax::{Binder, BinderKind, Discr, FunBinder, LetDecl, LetLhs, MatchAlt, Span, Term, TermKind};

pub(crate) fn binfo(k: BinderKind) -> BinderInfo {
    match k {
        BinderKind::Explicit => BinderInfo::Default,
        BinderKind::Implicit => BinderInfo::Implicit,
        BinderKind::StrictImplicit => BinderInfo::StrictImplicit,
        BinderKind::Inst => BinderInfo::InstImplicit,
    }
}

/// The local name for a binder name (`_` becomes an inaccessible name).
pub(crate) fn binder_name(n: &syntax::Name) -> Name {
    if n.is_hole() { Name::from("x✝") } else { kname(n) }
}

impl<'a> Elab<'a> {
    /// Elaborate signature binders, pushing a local for each name. The
    /// caller pops them.
    pub fn elab_binders(&mut self, bs: &[Binder]) -> EResult<Vec<Expr>> {
        let mut xs = Vec::new();
        for b in bs {
            let bi = binfo(b.kind);
            // A written type is shared by the group's names; an omitted one
            // is a fresh metavariable for each name (`∀ n z, …` does not
            // force `n` and `z` to have the same type), as in Lean.
            let ty = match &b.ty {
                Some(t) => Some(self.elab_type(t)?),
                None => None,
            };
            if b.names.is_empty() {
                let ty = ty.unwrap_or_else(|| self.fresh_type());
                xs.push(self.meta.push_local(Name::from("inst✝"), bi, ty));
                continue;
            }
            for n in &b.names {
                let ty = match &ty {
                    Some(t) => t.clone(),
                    None => self.fresh_type(),
                };
                let x = self.meta.push_local(binder_name(n), bi, ty);
                crate::info::record(self, n.span, &x);
                xs.push(x);
            }
        }
        Ok(xs)
    }

    pub(crate) fn elab_pi(&mut self, binders: &[Binder], body: &Term) -> EResult<Expr> {
        let len = self.meta.num_locals();
        let r = (|| {
            let xs = self.elab_binders(binders)?;
            let b = self.elab_type(body)?;
            self.meta.mk_pi_fvars(&xs, &b).map_err(|e| self.merr(body.span, e))
        })();
        self.meta.pop_locals_to(len);
        r
    }

    pub(crate) fn elab_exists(&mut self, binders: &[Binder], body: &Term, span: Span) -> EResult<Expr> {
        let mut items: Vec<(Name, Option<&Term>)> = Vec::new();
        for b in binders {
            for n in &b.names {
                items.push((binder_name(n), b.ty.as_ref()));
            }
        }
        self.exists_rec(&items, body, span)
    }

    fn exists_rec(&mut self, items: &[(Name, Option<&Term>)], body: &Term, span: Span) -> EResult<Expr> {
        let Some(((n, ty), rest)) = items.split_first() else {
            return self.elab_term_ensuring(body, Some(&Expr::prop()));
        };
        let dom = match ty {
            Some(t) => self.elab_type(t)?,
            None => self.fresh_type(),
        };
        let len = self.meta.num_locals();
        let x = self.meta.push_local(n.clone(), BinderInfo::Default, dom);
        let r = self.exists_rec(rest, body, span).and_then(|inner| {
            self.meta.mk_lambda_fvars(std::slice::from_ref(&x), &inner).map_err(|e| self.merr(span, e))
        });
        self.meta.pop_locals_to(len);
        let lam = r?;
        self.mk_app_m("Exists", vec![lam], span)
    }

    /// `(domain, body)` of the expected type if it reduces to a `Π`.
    fn split_pi(&mut self, exp: &Option<Expr>) -> (Option<Expr>, Option<Expr>) {
        let Some(e) = exp else { return (None, None) };
        let w = self.whnf(e);
        match w.kind() {
            ExprKind::Pi(_, _, d, b) => (Some(d.clone()), Some(b.clone())),
            _ => (None, None),
        }
    }

    /// Does a pattern binder without a type ascription have, in `exp`, a
    /// domain that is an unassigned metavariable? Only non-dependent
    /// arrows are followed.
    fn pattern_domain_stuck(&mut self, binders: &[FunBinder], exp: &Expr) -> bool {
        let mut exp = exp.clone();
        for fb in binders {
            let n = match fb {
                FunBinder::Binder(b) => b.names.len().max(1),
                FunBinder::Pattern(_) => 1,
            };
            for _ in 0..n {
                let w = self.whnf(&exp);
                let ExprKind::Pi(_, _, d, b) = w.kind() else { return false };
                if let FunBinder::Pattern(p) = fb
                    && pattern_ascription(p).is_none()
                    && !d.has_loose_bvars()
                    && self.is_stuck_type(d)
                {
                    return true;
                }
                if b.has_loose_bvars() {
                    return false;
                }
                exp = b.clone();
            }
        }
        false
    }

    pub(crate) fn elab_fun(
        &mut self,
        t: &Term,
        binders: &[FunBinder],
        body: &Term,
        expected: Option<&Expr>,
    ) -> EResult<Expr> {
        let untyped = binders.iter().any(|b| match b {
            FunBinder::Binder(b) => b.ty.is_none(),
            FunBinder::Pattern(p) => pattern_ascription(p).is_none(),
        });
        if self.may_postpone
            && untyped
            && let Some(exp) = expected
            && self.is_stuck_type(exp)
        {
            return Ok(self.postpone(t, exp));
        }
        // `fun ⟨a, b⟩ => …` against `?α → β` (as in `l.map fun ⟨a, b⟩ => …`,
        // where `List.map`'s function comes before the list that fixes
        // `?α`): the pattern needs its type, so wait for it, as Lean does.
        if self.may_postpone
            && let Some(exp) = expected
            && self.pattern_domain_stuck(binders, exp)
        {
            return Ok(self.postpone(t, exp));
        }
        let len = self.meta.num_locals();
        let r = self.elab_fun_core(t, binders, body, expected);
        self.meta.pop_locals_to(len);
        r
    }

    fn elab_fun_core(
        &mut self,
        t: &Term,
        binders: &[FunBinder],
        body: &Term,
        expected: Option<&Expr>,
    ) -> EResult<Expr> {
        let mut xs: Vec<Expr> = Vec::new();
        let mut exp = expected.map(|e| self.instantiate(e));
        for (i, fb) in binders.iter().enumerate() {
            match fb {
                FunBinder::Binder(b) => {
                    let given = match &b.ty {
                        Some(ty) => Some(self.elab_type(ty)?),
                        None => None,
                    };
                    let names: Vec<Name> = if b.names.is_empty() {
                        vec![Name::from("inst✝")]
                    } else {
                        b.names.iter().map(binder_name).collect()
                    };
                    for (j, n) in names.into_iter().enumerate() {
                        let (de, rest) = self.split_pi(&exp);
                        let dom = match (given.clone(), de) {
                            (Some(g), Some(de)) => {
                                if !self.is_def_eq(&g, &de, b.span)? {
                                    return Err(ElabError::new(
                                        b.span,
                                        format!(
                                            "type mismatch in binder `{n}`: given type\n  {}\nexpected\n  {}",
                                            self.pp(&g),
                                            self.pp(&de)
                                        ),
                                    ));
                                }
                                g
                            }
                            (Some(g), None) => g,
                            (None, Some(de)) => de,
                            (None, None) => self.fresh_type(),
                        };
                        let x = self.meta.push_local(n, binfo(b.kind), dom);
                        if let Some(sn) = b.names.get(j) {
                            crate::info::record(self, sn.span, &x);
                        }
                        exp = rest.map(|r| r.instantiate1(&x));
                        xs.push(x);
                    }
                }
                FunBinder::Pattern(p) => {
                    let (de, rest) = self.split_pi(&exp);
                    // `fun (p : T) => …`: the ascription gives the domain.
                    let given = match &pattern_ascription(p) {
                        Some(ty) => Some(self.elab_type(ty)?),
                        None => None,
                    };
                    let dom = match (given, de) {
                        (Some(g), Some(de)) => {
                            if !self.is_def_eq(&g, &de, p.span)? {
                                return Err(ElabError::new(
                                    p.span,
                                    format!(
                                        "type mismatch in pattern: given type\n  {}\nexpected\n  {}",
                                        self.pp(&g),
                                        self.pp(&de)
                                    ),
                                ));
                            }
                            g
                        }
                        (Some(g), None) => g,
                        (None, Some(de)) => de,
                        (None, None) => self.fresh_type(),
                    };
                    let y = self.meta.push_local(Name::from("x✝"), BinderInfo::Default, dom);
                    let goal = match rest {
                        Some(r) => r.instantiate1(&y),
                        None => self.fresh_type(),
                    };
                    let rest_binders = &binders[i + 1..];
                    let rhs = if rest_binders.is_empty() {
                        body.clone()
                    } else {
                        Term::new(
                            TermKind::Fun { binders: rest_binders.to_vec(), body: Box::new(body.clone()) },
                            t.span,
                        )
                    };
                    let alt = MatchAlt { pats: vec![vec![p.clone()]], rhs, span: p.span };
                    let b = self.match_core(vec![y.clone()], std::slice::from_ref(&alt), goal, t.span)?;
                    xs.push(y);
                    return self.meta.mk_lambda_fvars(&xs, &b).map_err(|e| self.merr(t.span, e));
                }
            }
        }
        let b = self.elab_term_ensuring(body, exp.as_ref())?;
        self.meta.mk_lambda_fvars(&xs, &b).map_err(|e| self.merr(t.span, e))
    }

    pub(crate) fn elab_let(
        &mut self,
        decl: &LetDecl,
        body: &Term,
        expected: Option<&Expr>,
        is_have: bool,
    ) -> EResult<Expr> {
        let Some(val) = &decl.val else {
            return Err(ElabError::new(decl.span, "missing value in `let`/`have`"));
        };
        let name = match &decl.lhs {
            LetLhs::Name(n) => binder_name(n),
            LetLhs::Anonymous => Name::from("this"),
            LetLhs::Pattern(p) => {
                // `let ⟨a, b⟩ := v; body` is `match v with | ⟨a, b⟩ => body`.
                let m = Term::new(
                    TermKind::Match {
                        motive: None,
                        discrs: vec![Discr { hyp: None, term: (**val).clone() }],
                        alts: vec![MatchAlt { pats: vec![vec![(**p).clone()]], rhs: body.clone(), span: decl.span }],
                    },
                    decl.span,
                );
                return self.elab_term(&m, expected);
            }
        };
        let len = self.meta.num_locals();
        let header = (|| {
            let xs = self.elab_binders(&decl.binders)?;
            let ty = match &decl.ty {
                Some(t) => self.elab_type(t)?,
                None => self.fresh_type(),
            };
            let v = self.elab_term_ensuring(val, Some(&ty))?;
            let ty = self.meta.mk_pi_fvars(&xs, &ty).map_err(|e| self.merr(decl.span, e))?;
            let v = self.meta.mk_lambda_fvars(&xs, &v).map_err(|e| self.merr(decl.span, e))?;
            Ok((ty, v))
        })();
        self.meta.pop_locals_to(len);
        let (ty, v) = header?;
        let x = if is_have {
            self.meta.push_local(name, BinderInfo::Default, ty)
        } else {
            self.meta.push_let(name, ty, v.clone())
        };
        let r = self
            .elab_term_ensuring(body, expected)
            .and_then(|b| self.meta.mk_lambda_fvars(std::slice::from_ref(&x), &b).map_err(|e| self.merr(body.span, e)));
        self.meta.pop_locals_to(len);
        let r = r?;
        Ok(if is_have { Expr::app(r, v) } else { r })
    }
}

/// The type `T` of a parenthesized pattern `(p : T)`.
fn pattern_ascription(p: &Term) -> Option<&Term> {
    match &p.kind {
        TermKind::Paren(q) => pattern_ascription(q),
        TermKind::Ascription { ty, .. } => Some(ty),
        _ => None,
    }
}
