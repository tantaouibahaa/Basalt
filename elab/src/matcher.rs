//! Pattern matching (`match`, `fun | …`, equations `| p => e`) compiled
//! directly to recursors.
//!
//! **Compilation.** A matching problem is a list of discriminant
//! variables (locals), rows of patterns (one per variable) with a
//! right-hand side, and a goal type. If the first column is all variables
//! or `_`, the variables become aliases of the discriminant and the column
//! is dropped. Otherwise we case-split on the first discriminant `x : I ps
//! is` with `I.rec`, used as `casesOn` (induction hypotheses are ignored):
//!
//! ```text
//! I.rec ps (motive := fun is x => Π deps, goal) (minor_c …) is x deps
//! ```
//!
//! (for a mutual or nested `I`, the motives of the other types are the
//! constant `PUnit`, and so are their minor premises), where `deps` are
//! the locals that depend on `x` or its indices (they are
//! reverted and re-introduced in each branch, as Lean's `cases` does). In
//! the minor premise of constructor `c` the fields become new discriminants
//! and each row whose first pattern is `c ps` contributes `ps`; a variable
//! row is kept with `_` for the fields and the variable bound to
//! `c ps fields`. Indices must be distinct local variables (they are
//! replaced by the constructor's indices in each branch); other dependent
//! patterns are rejected.
//!
//! Nat literal patterns `0`, `k`, `n + k` are `Nat.zero` / `Nat.succ`
//! chains. Structure-instance patterns `{ x := p, … }` are the structure's
//! constructor applied to the given fields, `_` for the missing ones. Rows are tried in order; an alternative that is never used is
//! an error ("redundant alternative"), and a constructor without rows is
//! "missing cases". Structural recursion is handled afterwards
//! (`structural.rs`).

use crate::app::Resolved;
use crate::diag::{EResult, ElabError};
use crate::state::{Expansion, NotationKey, kname, name_parts};
use crate::term::{Elab, parse_num};
use crate::util::{has_any_fvar, head_beta};
use kernel::env::ConstantInfo;
use kernel::{BinderInfo, Expr, ExprKind, FVarId, Level, Name};
use num_bigint::BigUint;
use num_traits::{One, Zero};
use syntax::{Arg, Discr, FieldVal, MatchAlt, Span, Term, TermKind};

const MAX_NAT_PATTERN: u32 = 1024;

#[derive(Clone, Debug)]
enum Pat {
    Wild,
    Var(String),
    /// Not yet interpreted: needs the type of its column.
    Stx(Term),
    Ctor {
        ctor: Name,
        args: Vec<Pat>,
    },
    Nat(BigUint, Span),
    NatAdd(Box<Pat>, BigUint, Span),
}

#[derive(Clone)]
struct Row<'t> {
    pats: Vec<Pat>,
    rhs: &'t Term,
    alt: usize,
    aliases: Vec<(String, Expr)>,
}

impl<'a> Elab<'a> {
    /// `match d₁, …, dₙ with alts`.
    pub(crate) fn elab_match(
        &mut self,
        t: &Term,
        discrs: &[Discr],
        alts: &[MatchAlt],
        expected: Option<&Expr>,
    ) -> EResult<Expr> {
        let goal = match expected {
            Some(e) => {
                if self.may_postpone && self.is_stuck_type(e) {
                    return Ok(self.postpone(t, e));
                }
                self.instantiate(e)
            }
            None => self.fresh_type(),
        };
        // A discriminant that is a local of a type not known yet (`l.map
        // fun p => match p with | ⟨a, b⟩ => …`): wait for the type, as Lean
        // does, so that the patterns can be read against it.
        if self.may_postpone
            && let Some(e) = expected
            && discrs.iter().any(|d| self.discr_type_stuck(d))
        {
            return Ok(self.postpone(t, e));
        }
        let len = self.meta.num_locals();
        let r = self.elab_match_core(discrs, alts, goal, t.span);
        self.meta.pop_locals_to(len);
        r
    }

    /// Is `d` a local whose type is an unassigned metavariable?
    fn discr_type_stuck(&mut self, d: &Discr) -> bool {
        let syntax::TermKind::Ident { name, univs: None } = &d.term.kind else { return false };
        if name.parts.len() != 1 {
            return false;
        }
        let k = kname(name);
        let Some(ty) = self.meta.lctx().decls().iter().rev().find(|x| x.name == k).map(|x| x.ty.clone()) else {
            return false;
        };
        self.is_stuck_type(&ty)
    }

    fn elab_match_core(&mut self, discrs: &[Discr], alts: &[MatchAlt], goal: Expr, span: Span) -> EResult<Expr> {
        let mut goal = goal;
        let mut vars = Vec::new();
        // Locals standing for discriminants, with their values: `(fun y => …) e`
        // or, for `match h : e with`, `(fun y (h : e = y) => …) e rfl`.
        let mut wrap: Vec<(Vec<Expr>, Vec<Expr>)> = Vec::new();
        for d in discrs {
            let e = self.elab_term(&d.term, None)?;
            let e = self.instantiate(&e);
            let is_var = e.as_fvar().is_some_and(|x| self.meta.lctx().get(x).is_some_and(|d| !d.is_let()));
            if is_var && d.hyp.is_none() {
                vars.push(e);
                continue;
            }
            let ty = self.infer(&e, d.term.span)?;
            let y = self.meta.push_local(Name::from("x✝"), BinderInfo::Default, ty.clone());
            let g = self.instantiate(&goal);
            goal = g.replace(&mut |s, _| if *s == e { Some(y.clone()) } else { None });
            vars.push(y.clone());
            match &d.hyp {
                // `h : e = y`: the matcher reverts it with `y` and refines
                // it to `e = c …` in each alternative.
                Some(h) => {
                    let u = self.sort_level_of(&ty, d.term.span)?;
                    let eq = Expr::apps(Expr::cnst(Name::from("Eq"), vec![u.clone()]), [ty.clone(), e.clone(), y.clone()]);
                    let hx = self.meta.push_local(kname(h), BinderInfo::Default, eq);
                    let refl = Expr::apps(Expr::cnst(Name::from("Eq.refl"), vec![u]), [ty, e.clone()]);
                    wrap.push((vec![y, hx], vec![e, refl]));
                }
                None => wrap.push((vec![y], vec![e])),
            }
        }
        let mut body = self.match_core(vars, alts, goal, span)?;
        for (ys, es) in wrap.into_iter().rev() {
            let lam = self.meta.mk_lambda_fvars(&ys, &body).map_err(|err| self.merr(span, err))?;
            body = Expr::apps(lam, es);
        }
        Ok(body)
    }

    /// The universe level `u` of a type `ty : Sort u`.
    fn sort_level_of(&mut self, ty: &Expr, span: Span) -> EResult<Level> {
        let s = self.infer(ty, span)?;
        let s = self.whnf(&s);
        match s.kind() {
            ExprKind::Sort(u) => Ok(u.clone()),
            _ => Err(ElabError::new(span, format!("type expected\n  {}", self.pp(ty)))),
        }
    }

    /// `fun | p => e | …` and equation-style definitions: match on the
    /// leading binders of `expected`.
    pub(crate) fn elab_fun_match(&mut self, t: &Term, alts: &[MatchAlt], expected: Option<&Expr>) -> EResult<Expr> {
        let Some(exp) = expected else {
            return Err(ElabError::new(t.span, "pattern-matching function needs a known type"));
        };
        if self.may_postpone && self.is_stuck_type(exp) {
            return Ok(self.postpone(t, exp));
        }
        self.elab_equations(alts, exp, t.span)
    }

    pub(crate) fn elab_equations(&mut self, alts: &[MatchAlt], expected: &Expr, span: Span) -> EResult<Expr> {
        let Some(first) = alts.first().and_then(|a| a.pats.first()) else {
            return Err(ElabError::new(span, "no alternatives"));
        };
        let n = first.len();
        let len = self.meta.num_locals();
        let r = (|| {
            let mut xs = Vec::new();
            let mut t = self.instantiate(expected);
            for _ in 0..n {
                let w = self.whnf(&t);
                let ExprKind::Pi(nm, bi, d, b) = w.kind() else {
                    return Err(ElabError::new(
                        span,
                        format!("too many patterns: the type\n  {}\nhas fewer than {n} arguments", self.pp(expected)),
                    ));
                };
                let name = if nm.is_anon() { Name::from("x✝") } else { Name::from(format!("{nm}✝").as_str()) };
                let x = self.meta.push_local(name, *bi, d.clone());
                t = b.instantiate1(&x);
                xs.push(x);
            }
            let body = self.match_core(xs.clone(), alts, t, span)?;
            self.meta.mk_lambda_fvars(&xs, &body).map_err(|e| self.merr(span, e))
        })();
        self.meta.pop_locals_to(len);
        r
    }

    /// Compile a matching problem on discriminant locals `vars`.
    pub(crate) fn match_core(&mut self, vars: Vec<Expr>, alts: &[MatchAlt], goal: Expr, span: Span) -> EResult<Expr> {
        let mut rows = Vec::new();
        for (i, alt) in alts.iter().enumerate() {
            for pats in &alt.pats {
                if pats.len() != vars.len() {
                    return Err(ElabError::new(
                        alt.span,
                        format!("wrong number of patterns: expected {}, got {}", vars.len(), pats.len()),
                    ));
                }
                let ps: Vec<Pat> = pats.iter().map(|p| self.classify(p)).collect();
                rows.push(Row { pats: ps, rhs: &alt.rhs, alt: i, aliases: Vec::new() });
            }
        }
        let mut used = vec![false; alts.len()];
        let mut path = Vec::new();
        let r = self.compile(vars, rows, goal, &mut used, span, &mut path)?;
        for (i, u) in used.iter().enumerate() {
            if !u {
                return Err(ElabError::new(alts[i].span, "redundant alternative"));
            }
        }
        Ok(r)
    }

    /// Variables, `_`, or syntax to interpret against the column type.
    fn classify(&self, p: &Term) -> Pat {
        match &p.kind {
            TermKind::Hole => Pat::Wild,
            TermKind::Paren(q) => self.classify(q),
            TermKind::Ascription { term, .. } => self.classify(term),
            TermKind::Ident { name, .. } if name.parts.len() == 1 && !name.is_hole() => {
                let is_ctor = match self.resolve_global(&kname(name)) {
                    Some(Resolved::Const(c)) => {
                        matches!(self.env().get(&c), Some(ConstantInfo::Constructor(_)))
                    }
                    _ => false,
                };
                if is_ctor { Pat::Stx(p.clone()) } else { Pat::Var(name.parts[0].clone()) }
            }
            _ => Pat::Stx(p.clone()),
        }
    }

    /// The constructor a pattern head refers to.
    fn pattern_ctor(&mut self, f: &Term, ind: &Name) -> EResult<Name> {
        let span = f.span;
        let c = match &f.kind {
            TermKind::Ident { name, .. } => match self.resolve_global(&kname(name)) {
                Some(Resolved::Const(c)) => c,
                _ => {
                    return Err(ElabError::new(span, format!("unknown constructor `{}` in pattern", name.dotted())));
                }
            },
            TermKind::DotIdent(n) => ind.append(&kname(n)),
            TermKind::Explicit(inner) => return self.pattern_ctor(inner, ind),
            TermKind::Paren(inner) => return self.pattern_ctor(inner, ind),
            _ => {
                return Err(ElabError::new(span, "invalid pattern: expected a constructor application"));
            }
        };
        match self.env().get(&c) {
            Some(ConstantInfo::Constructor(cv)) if &cv.induct == ind => Ok(c),
            Some(ConstantInfo::Constructor(cv)) => Err(ElabError::new(
                span,
                format!(
                    "type mismatch in pattern: `{c}` is a constructor of `{}`, expected a constructor of `{ind}`",
                    cv.induct
                ),
            )),
            _ => Err(ElabError::new(span, format!("invalid pattern: `{c}` is not a constructor"))),
        }
    }

    /// Field patterns of `c args` (explicit fields from `args`, implicit
    /// ones `_`; with `@c`, parameters may be given too and are ignored).
    fn ctor_fields(&mut self, c: &Name, args: Vec<Pat>, explicit: bool, span: Span) -> EResult<Vec<Pat>> {
        let Some(ConstantInfo::Constructor(cv)) = self.env().get(c) else {
            return Err(ElabError::new(span, format!("`{c}` is not a constructor")));
        };
        let (np, nf) = (cv.nparams as usize, cv.nfields as usize);
        let mut infos = Vec::new();
        let mut t = cv.cval.ty.clone();
        while let ExprKind::Pi(_, bi, _, b) = t.kind() {
            infos.push(*bi);
            t = b.clone();
        }
        let field_infos = &infos[np.min(infos.len())..];
        if explicit {
            if args.len() == np + nf {
                return Ok(args.into_iter().skip(np).collect());
            }
            if args.len() == nf {
                return Ok(args);
            }
            return Err(ElabError::new(span, format!("wrong number of arguments in pattern `@{c}`")));
        }
        let nexp = field_infos.iter().filter(|b| **b == BinderInfo::Default).count();
        if args.len() != nexp {
            return Err(ElabError::new(
                span,
                format!("constructor pattern `{c}` expects {nexp} explicit argument(s), {} given", args.len()),
            ));
        }
        let mut it = args.into_iter();
        Ok(field_infos
            .iter()
            .map(|b| if *b == BinderInfo::Default { it.next().unwrap_or(Pat::Wild) } else { Pat::Wild })
            .collect())
    }

    /// Interpret the first-column pattern against the column's type
    /// (`ty` in whnf, headed by inductive `ind`, or anything for variables).
    fn normalize_pat(&mut self, p: Pat, ty: &Expr) -> EResult<Pat> {
        let ind = ty.get_app_fn().as_const().map(|(n, _)| n.clone());
        let is_nat = ty.is_const_named(&Name::from("Nat"));
        match p {
            Pat::Wild | Pat::Var(_) | Pat::Ctor { .. } => Ok(p),
            Pat::Nat(n, span) => {
                if !is_nat {
                    return Err(ElabError::new(span, format!("numeral pattern at non-Nat type {}", self.pp(ty))));
                }
                Ok(if n.is_zero() {
                    Pat::Ctor { ctor: Name::from("Nat.zero"), args: vec![] }
                } else {
                    Pat::Ctor { ctor: Name::from("Nat.succ"), args: vec![Pat::Nat(n - 1u32, span)] }
                })
            }
            Pat::NatAdd(q, k, span) => {
                if !is_nat {
                    return Err(ElabError::new(span, format!("`n + k` pattern at non-Nat type {}", self.pp(ty))));
                }
                if k.is_zero() {
                    return self.normalize_pat(*q, ty);
                }
                Ok(Pat::Ctor { ctor: Name::from("Nat.succ"), args: vec![Pat::NatAdd(q, k - 1u32, span)] })
            }
            Pat::Stx(t) => {
                let Some(ind) = ind else {
                    return Err(ElabError::new(
                        t.span,
                        format!("cannot match a constructor pattern against type\n  {}", self.pp(ty)),
                    ));
                };
                let q = self.interpret(&t, &ind)?;
                self.normalize_pat(q, ty)
            }
        }
    }

    fn interpret(&mut self, t: &Term, ind: &Name) -> EResult<Pat> {
        let span = t.span;
        match &t.kind {
            TermKind::Paren(q) | TermKind::Ascription { term: q, .. } => self.interpret(q, ind),
            TermKind::Hole => Ok(Pat::Wild),
            TermKind::Num(s) => {
                let n = parse_num(s).ok_or_else(|| ElabError::new(span, "invalid numeral"))?;
                if n > BigUint::from(MAX_NAT_PATTERN) {
                    return Err(ElabError::new(
                        span,
                        format!("numeral patterns above {MAX_NAT_PATTERN} are not supported"),
                    ));
                }
                Ok(Pat::Nat(n, span))
            }
            TermKind::Binop { op, lhs, rhs } if op == "+" => {
                let TermKind::Num(s) = &rhs.kind else {
                    return Err(ElabError::new(span, "invalid pattern: `+` needs a numeral on the right (`n + 1`)"));
                };
                let k = parse_num(s).ok_or_else(|| ElabError::new(span, "invalid numeral"))?;
                if k > BigUint::from(MAX_NAT_PATTERN) {
                    return Err(ElabError::new(span, "numeral too large in pattern"));
                }
                Ok(Pat::NatAdd(Box::new(self.classify(lhs)), k, span))
            }
            TermKind::Binop { op, lhs, rhs } => {
                let c = match self.st.notations.get(&NotationKey::Binop(op.clone())) {
                    Some(Expansion::Const(c)) => Name::from_dotted(c),
                    _ => {
                        return Err(ElabError::new(span, format!("invalid pattern: operator `{op}`")));
                    }
                };
                self.check_ctor_of(&c, ind, span)?;
                let args = vec![self.classify(lhs), self.classify(rhs)];
                let fields = self.ctor_fields(&c, args, false, span)?;
                Ok(Pat::Ctor { ctor: c, args: fields })
            }
            TermKind::Ident { .. } | TermKind::DotIdent(_) => {
                let c = self.pattern_ctor(t, ind)?;
                let fields = self.ctor_fields(&c, Vec::new(), false, span)?;
                Ok(Pat::Ctor { ctor: c, args: fields })
            }
            TermKind::Explicit(inner) => {
                let c = self.pattern_ctor(inner, ind)?;
                let fields = self.ctor_fields(&c, Vec::new(), true, span)?;
                Ok(Pat::Ctor { ctor: c, args: fields })
            }
            TermKind::App { func, args } => {
                let explicit = matches!(func.kind, TermKind::Explicit(_));
                let c = self.pattern_ctor(func, ind)?;
                let mut ps = Vec::new();
                for a in args {
                    match a {
                        Arg::Pos(x) => ps.push(self.classify(x)),
                        Arg::Named { span, .. } => {
                            return Err(ElabError::new(*span, "named arguments in patterns are not supported"));
                        }
                    }
                }
                let fields = self.ctor_fields(&c, ps, explicit, span)?;
                Ok(Pat::Ctor { ctor: c, args: fields })
            }
            TermKind::AnonCtor(xs) => {
                let env = self.env();
                let Some(ConstantInfo::Inductive(iv)) = env.get(ind) else {
                    return Err(ElabError::new(span, "invalid anonymous constructor pattern"));
                };
                if iv.ctors.len() != 1 {
                    return Err(ElabError::new(
                        span,
                        format!("invalid ⟨...⟩ pattern: `{ind}` does not have exactly one constructor"),
                    ));
                }
                let c = iv.ctors[0].clone();
                let nexp = crate::term::explicit_fields(env, &c, iv.nparams as usize);
                let mut ps: Vec<Pat> = Vec::new();
                if xs.len() > nexp && nexp >= 1 {
                    for x in &xs[..nexp - 1] {
                        ps.push(self.classify(x));
                    }
                    let rest = &xs[nexp - 1..];
                    let rspan = rest[0].span.to(rest[rest.len() - 1].span);
                    ps.push(Pat::Stx(Term::new(TermKind::AnonCtor(rest.to_vec()), rspan)));
                } else {
                    ps = xs.iter().map(|x| self.classify(x)).collect();
                }
                let fields = self.ctor_fields(&c, ps, false, span)?;
                Ok(Pat::Ctor { ctor: c, args: fields })
            }
            TermKind::StructInst { base, fields } => self.interpret_struct_inst(base.as_deref(), fields, ind, span),
            TermKind::Tuple(xs) if xs.len() >= 2 => {
                let c = Name::from("Prod.mk");
                self.check_ctor_of(&c, ind, span)?;
                let rest = if xs.len() == 2 {
                    self.classify(&xs[1])
                } else {
                    Pat::Stx(Term::new(TermKind::Tuple(xs[1..].to_vec()), xs[1].span.to(xs[xs.len() - 1].span)))
                };
                let fields = self.ctor_fields(&c, vec![self.classify(&xs[0]), rest], false, span)?;
                Ok(Pat::Ctor { ctor: c, args: fields })
            }
            TermKind::Unit => {
                let c = Name::from("Unit.unit");
                self.check_ctor_of(&c, ind, span)?;
                Ok(Pat::Ctor { ctor: c, args: vec![] })
            }
            TermKind::ListLit(xs) => {
                let nil = Name::from("List.nil");
                self.check_ctor_of(&nil, ind, span)?;
                let Some((x, rest)) = xs.split_first() else {
                    return Ok(Pat::Ctor { ctor: nil, args: vec![] });
                };
                let tail = Pat::Stx(Term::new(TermKind::ListLit(rest.to_vec()), span));
                let fields = self.ctor_fields(&Name::from("List.cons"), vec![self.classify(x), tail], false, span)?;
                Ok(Pat::Ctor { ctor: Name::from("List.cons"), args: fields })
            }
            _ => Err(ElabError::new(span, "invalid pattern")),
        }
    }

    /// `{ x := p, y := q }` against structure `ind`: the constructor applied
    /// to the field patterns in constructor order, `_` for missing fields
    /// (as in Lean). A field of an `extends` parent becomes a nested
    /// structure-instance pattern on the `toB` subobject field.
    fn interpret_struct_inst(
        &mut self,
        base: Option<&Term>,
        fields: &[FieldVal],
        ind: &Name,
        span: Span,
    ) -> EResult<Pat> {
        if let Some(b) = base {
            return Err(ElabError::new(b.span, "invalid pattern: `{ s with … }` is not allowed in patterns"));
        }
        let (ctor, nparams) = match self.env().get(ind) {
            Some(ConstantInfo::Inductive(iv)) if iv.ctors.len() == 1 && iv.nindices == 0 => {
                (iv.ctors[0].clone(), iv.nparams as usize)
            }
            _ => {
                return Err(ElabError::new(
                    span,
                    format!("invalid structure instance pattern: `{ind}` is not a structure"),
                ));
            }
        };
        let (field_names, parents) = self.struct_fields_and_parents(ind, &ctor, nparams);
        for (i, fv) in fields.iter().enumerate() {
            let fname = fv.name.dotted();
            if !fv.binders.is_empty() {
                return Err(ElabError::new(fv.span, "invalid pattern: field binders are not allowed in patterns"));
            }
            if fields[..i].iter().any(|g| g.name.dotted() == fname) {
                return Err(ElabError::new(fv.name.span, format!("field `{fname}` has already been specified")));
            }
            let known = field_names.contains(&fname) || parents.iter().any(|(_, p)| self.struct_has_field(p, &fname));
            if !known {
                return Err(ElabError::new(fv.name.span, format!("`{fname}` is not a field of structure `{ind}`")));
            }
        }
        let mut ps = Vec::with_capacity(field_names.len());
        for fname in &field_names {
            if let Some(fv) = fields.iter().find(|fv| &fv.name.dotted() == fname) {
                ps.push(self.classify(&fv.val));
                continue;
            }
            if let Some((_, parent)) = parents.iter().find(|(f, _)| f == fname) {
                let sub: Vec<FieldVal> =
                    fields.iter().filter(|fv| self.struct_has_field(parent, &fv.name.dotted())).cloned().collect();
                if !sub.is_empty() {
                    let sspan = sub[0].span.to(sub[sub.len() - 1].span);
                    ps.push(Pat::Stx(Term::new(TermKind::StructInst { base: None, fields: sub }, sspan)));
                    continue;
                }
            }
            ps.push(Pat::Wild);
        }
        let fields = self.ctor_fields(&ctor, ps, true, span)?;
        Ok(Pat::Ctor { ctor, args: fields })
    }

    fn check_ctor_of(&self, c: &Name, ind: &Name, span: Span) -> EResult<()> {
        match self.env().get(c) {
            Some(ConstantInfo::Constructor(cv)) if &cv.induct == ind => Ok(()),
            _ => Err(ElabError::new(span, format!("type mismatch in pattern: `{c}` is not a constructor of `{ind}`"))),
        }
    }

    fn compile(
        &mut self,
        vars: Vec<Expr>,
        mut rows: Vec<Row>,
        goal: Expr,
        used: &mut [bool],
        span: Span,
        path: &mut Vec<String>,
    ) -> EResult<Expr> {
        if rows.is_empty() {
            let p = if path.is_empty() { String::new() } else { format!(": {}", path.join(", ")) };
            return Err(ElabError::new(span, format!("missing cases{p}")));
        }
        let Some(x) = vars.first().cloned() else {
            let row = rows.swap_remove(0);
            used[row.alt] = true;
            let n = self.ctx.aliases.len();
            let base = self.meta.num_locals();
            self.ctx.aliases.extend(row.aliases.iter().map(|(a, e)| (a.clone(), e.clone(), base)));
            let r = self.elab_term_recover(row.rhs, Some(&goal));
            self.ctx.aliases.truncate(n);
            return Ok(r);
        };
        let xty = self.infer(&x, span)?;
        let xty = self.whnf(&xty);
        for row in rows.iter_mut() {
            let p = std::mem::replace(&mut row.pats[0], Pat::Wild);
            row.pats[0] = self.normalize_pat(p, &xty)?;
        }
        if rows.iter().all(|r| matches!(r.pats[0], Pat::Wild | Pat::Var(_))) {
            for row in rows.iter_mut() {
                if let Pat::Var(n) = row.pats.remove(0) {
                    row.aliases.push((n, x.clone()));
                }
            }
            return self.compile(vars[1..].to_vec(), rows, goal, used, span, path);
        }
        self.split(x, xty, vars, rows, goal, used, span, path)
    }

    #[allow(clippy::too_many_arguments)]
    fn split(
        &mut self,
        x: Expr,
        xty: Expr,
        vars: Vec<Expr>,
        rows: Vec<Row>,
        goal: Expr,
        used: &mut [bool],
        span: Span,
        path: &mut Vec<String>,
    ) -> EResult<Expr> {
        let Some(xid) = x.as_fvar() else {
            return Err(ElabError::new(
                span,
                "cannot pattern-match on an inaccessible term (dependent pattern matching)",
            ));
        };
        let env = self.env();
        let (head, targs) = xty.get_app_fn_args();
        let Some((ind, lvls)) = head.as_const() else {
            return Err(ElabError::new(span, format!("cannot pattern-match on a value of type\n  {}", self.pp(&xty))));
        };
        let (ind, lvls) = (ind.clone(), lvls.to_vec());
        let Some(ConstantInfo::Inductive(iv)) = env.get(&ind) else {
            return Err(ElabError::new(
                span,
                format!("cannot pattern-match on a value of type\n  {}\n(not an inductive type)", self.pp(&xty)),
            ));
        };
        let np = iv.nparams as usize;
        let params = targs[..np].to_vec();
        let indices = targs[np..].to_vec();
        // Indices must be distinct local variables not occurring in the parameters.
        let mut gen_: Vec<Expr> = Vec::new();
        for i in &indices {
            let ok = i.as_fvar().is_some_and(|id| {
                self.meta.lctx().get(id).is_some_and(|d| !d.is_let())
                    && !gen_.contains(i)
                    && !params.iter().any(|p| has_any_fvar(p, &[id]))
            });
            if !ok {
                return Err(ElabError::new(
                    span,
                    format!(
                        "dependent elimination failed: the indices of\n  {}\nmust be distinct variables (not supported yet otherwise)",
                        self.pp(&xty)
                    ),
                ));
            }
            gen_.push(i.clone());
        }
        gen_.push(x.clone());
        let gen_ids: Vec<FVarId> = gen_.iter().filter_map(|e| e.as_fvar()).collect();
        let deps = self.collect_deps(&gen_ids);
        let motive_body = self.meta.mk_pi_fvars(&deps, &goal).map_err(|e| self.merr(span, e))?;
        let motive = self.meta.mk_lambda_fvars(&gen_, &motive_body).map_err(|e| self.merr(span, e))?;
        let rec_name = ind.str("rec");
        let Some(ConstantInfo::Recursor(rv)) = env.get(&rec_name) else {
            return Err(ElabError::new(span, format!("`{rec_name}` not found")));
        };
        let large = rv.cval.lparams.len() > iv.cval.lparams.len();
        let mut rec_lvls: Vec<Level> = Vec::new();
        if large {
            let u = self.get_level(&motive_body, span)?;
            rec_lvls.push(self.meta.instantiate_level_mvars(&u));
        } else {
            let body_inst = self.instantiate(&motive_body);
            let is_prop = self.meta.is_prop(&body_inst).map_err(|e| self.merr(span, e))?;
            if !is_prop {
                let lvl = self.get_level(&body_inst, span)?;
                if !self.meta.is_level_def_eq(&lvl, &Level::zero()).map_err(|e| self.merr(span, e))? {
                    return Err(ElabError::new(
                        span,
                        format!(
                            "cannot pattern-match on a proof of `{ind}` to produce data: `{ind}` only eliminates into Prop\n  goal: {}",
                            self.pp(&goal)
                        ),
                    ));
                }
            }
        }
        rec_lvls.extend(lvls.iter().cloned());
        let rec_const = Expr::cnst(rec_name.clone(), rec_lvls.clone());
        // A mutual or nested type's recursor has a motive per type of the
        // block (and per nested occurrence): the others are constant
        // (`PUnit`), as are their minor premises (Lean's `casesOn`).
        let Some(layout) = crate::util::rec_layout(rv) else {
            return Err(ElabError::new(span, "internal: unexpected recursor type"));
        };
        let mut rty = rv.cval.ty.instantiate_lparams(&rv.cval.lparams, &rec_lvls);
        for a in &params {
            let ExprKind::Pi(_, _, _, b) = rty.kind() else {
                return Err(ElabError::new(span, "internal: unexpected recursor type"));
            };
            rty = b.instantiate1(a);
        }
        let mut motives = Vec::new();
        for j in 0..rv.nmotives as usize {
            let ExprKind::Pi(_, _, d, b) = rty.kind() else {
                return Err(ElabError::new(span, "internal: unexpected recursor type"));
            };
            let m = if j == layout.own {
                motive.clone()
            } else {
                crate::util::const_motive(d)
                    .ok_or_else(|| ElabError::new(span, "internal: unexpected recursor type"))?
            };
            rty = b.instantiate1(&m);
            motives.push(m);
        }
        let mut minor_tys = Vec::new();
        for _ in 0..rv.nminors {
            let ExprKind::Pi(_, _, d, b) = rty.kind() else {
                return Err(ElabError::new(span, "internal: unexpected recursor type"));
            };
            if d.has_loose_bvars() {
                return Err(ElabError::new(span, "internal: dependent minor premise"));
            }
            minor_tys.push(d.clone());
            rty = b.clone();
        }
        let ctors = iv.ctors.clone();
        let own_minors: Vec<usize> = (0..layout.minors.len()).filter(|k| layout.minors[*k].0 == layout.own).collect();
        let mut minors: Vec<Option<Expr>> = vec![None; minor_tys.len()];
        for (k, (owner, _)) in layout.minors.iter().enumerate() {
            if *owner != layout.own {
                let mut n = 0;
                let mut t = &minor_tys[k];
                while let ExprKind::Pi(_, _, _, b) = t.kind() {
                    n += 1;
                    t = b;
                }
                let v = crate::util::const_minor(&minor_tys[k], n)
                    .ok_or_else(|| ElabError::new(span, "internal: unexpected recursor type"))?;
                minors[k] = Some(v);
            }
        }
        for (j, c) in ctors.iter().enumerate() {
            let Some(ConstantInfo::Constructor(cv)) = env.get(c) else {
                continue;
            };
            let j = own_minors[j];
            let sub_rows: Vec<Row> = rows
                .iter()
                .filter(|r| match &r.pats[0] {
                    Pat::Ctor { ctor, .. } => ctor == c,
                    _ => true,
                })
                .cloned()
                .collect();
            path.push(c.to_string());
            let m = self.mk_minor(
                &minor_tys[j],
                c,
                cv.nfields as usize,
                sub_rows,
                &vars[1..],
                &gen_,
                &deps,
                &goal,
                used,
                span,
                path,
            );
            path.pop();
            minors[j] = Some(m?);
        }
        let Some(minors) = minors.into_iter().collect::<Option<Vec<Expr>>>() else {
            return Err(ElabError::new(span, "internal: missing minor premise"));
        };
        let deps_args: Vec<Expr> = deps
            .iter()
            .filter(|d| d.as_fvar().and_then(|id| self.meta.lctx().get(id)).is_some_and(|d| !d.is_let()))
            .cloned()
            .collect();
        let _ = xid;
        let mut args = params;
        args.extend(motives);
        args.extend(minors);
        args.extend(gen_);
        args.extend(deps_args);
        Ok(Expr::apps(rec_const, args))
    }

    /// Locals after the first of `ids` that depend (transitively) on them.
    pub(crate) fn collect_deps(&mut self, ids: &[FVarId]) -> Vec<Expr> {
        let decls = self.meta.lctx().decls().to_vec();
        let Some(start) = ids.iter().filter_map(|x| self.meta.lctx().position(*x)).min() else {
            return Vec::new();
        };
        let mut set: Vec<FVarId> = ids.to_vec();
        let mut deps = Vec::new();
        for d in &decls[start..] {
            if ids.contains(&d.fvar) {
                continue;
            }
            let ty = self.instantiate(&d.ty);
            let dep = has_any_fvar(&ty, &set)
                || d.value.as_ref().is_some_and(|v| {
                    let v = self.instantiate(v);
                    has_any_fvar(&v, &set)
                });
            if dep {
                set.push(d.fvar);
                deps.push(d.to_expr());
            }
        }
        deps
    }

    #[allow(clippy::too_many_arguments)]
    fn mk_minor(
        &mut self,
        minor_ty: &Expr,
        c: &Name,
        nf: usize,
        rows: Vec<Row>,
        rest_vars: &[Expr],
        gen_: &[Expr],
        deps: &[Expr],
        _goal: &Expr,
        used: &mut [bool],
        span: Span,
        path: &mut Vec<String>,
    ) -> EResult<Expr> {
        let len = self.meta.num_locals();
        let r = (|| {
            // Field names from the patterns, for readability.
            let mut names: Vec<Option<String>> = vec![None; nf];
            for r in &rows {
                if let Pat::Ctor { ctor, args } = &r.pats[0]
                    && ctor == c
                {
                    for (k, a) in args.iter().enumerate() {
                        if let (Pat::Var(n), Some(slot)) = (a, names.get_mut(k))
                            && slot.is_none()
                        {
                            *slot = Some(n.clone());
                        }
                    }
                }
            }
            let mut total = 0;
            let mut t = minor_ty;
            while let ExprKind::Pi(_, _, _, b) = t.kind() {
                total += 1;
                t = b;
            }
            let mut ys = Vec::new();
            let mut t = minor_ty.clone();
            for k in 0..total {
                let ExprKind::Pi(n, bi, d, b) = t.kind() else { unreachable!() };
                let d = beta_motive(d);
                let name = match names.get(k).cloned().flatten() {
                    Some(s) => Name::from(s.to_string().as_str()),
                    None => Name::from(format!("{n}✝").as_str()),
                };
                let y = self.meta.push_local(name, *bi, d);
                t = b.instantiate1(&y);
                ys.push(y);
            }
            // `motive is (c ps fields)`.
            let concl_args = t.get_app_args();
            let vals: Vec<Expr> = concl_args[concl_args.len().saturating_sub(gen_.len())..].to_vec();
            let mut concl = head_beta(&t);
            let mut deps_new = Vec::new();
            for _ in deps {
                match concl.kind() {
                    ExprKind::Pi(n, bi, d, b) => {
                        let y = self.meta.push_local(n.clone(), *bi, d.clone());
                        concl = b.instantiate1(&y);
                        deps_new.push(y);
                    }
                    ExprKind::Let(n, ty, v, b) => {
                        let y = self.meta.push_let(n.clone(), ty.clone(), v.clone());
                        concl = b.instantiate1(&y);
                        deps_new.push(y);
                    }
                    _ => return Err(ElabError::new(span, "internal: motive telescope mismatch")),
                }
            }
            let goal_new = concl;
            let ctor_app = vals.last().cloned().unwrap_or_else(Expr::prop);
            let mut from: Vec<FVarId> = gen_.iter().filter_map(|e| e.as_fvar()).collect();
            from.extend(deps.iter().filter_map(|e| e.as_fvar()));
            let mut to: Vec<Expr> = vals.clone();
            to.extend(deps_new.iter().cloned());
            let subst = |me: &mut Self, e: &Expr| -> Expr {
                let e = me.instantiate(e);
                e.abstract_fvars(&from).instantiate_rev(&to)
            };
            let mut new_rows = Vec::new();
            for mut r in rows {
                let p0 = r.pats.remove(0);
                let mut pats = match p0 {
                    Pat::Ctor { args, .. } => args,
                    Pat::Var(n) => {
                        r.aliases.push((n, ctor_app.clone()));
                        vec![Pat::Wild; nf]
                    }
                    _ => vec![Pat::Wild; nf],
                };
                pats.extend(r.pats);
                let aliases = r.aliases.iter().map(|(n, e)| (n.clone(), subst(self, e))).collect();
                new_rows.push(Row { pats, rhs: r.rhs, alt: r.alt, aliases });
            }
            let mut new_vars: Vec<Expr> = ys[..nf.min(ys.len())].to_vec();
            for v in rest_vars {
                new_vars.push(subst(self, v));
            }
            let body = self.compile(new_vars, new_rows, goal_new, used, span, path)?;
            let mut all = ys;
            all.extend(deps_new);
            self.meta.mk_lambda_fvars(&all, &body).map_err(|e| self.merr(span, e))
        })();
        self.meta.pop_locals_to(len);
        r
    }
}

/// Beta-reduce motive applications in a minor premise's binder type
/// (`motive field` with `motive` a lambda), also under `Π`s (reflexive
/// induction hypotheses).
fn beta_motive(d: &Expr) -> Expr {
    match d.kind() {
        ExprKind::Pi(n, bi, a, b) => Expr::pi(n.clone(), *bi, a.clone(), beta_motive(b)),
        _ => head_beta(d),
    }
}

#[allow(dead_code)]
fn _unused(_: &[String]) -> Vec<String> {
    name_parts(&Name::anon())
}

#[allow(dead_code)]
fn _one() -> BigUint {
    BigUint::one()
}
