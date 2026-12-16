//! Identifiers, applications and field notation (Lean's `Lean.Elab.App`).
//!
//! * Name resolution: pattern-variable aliases, then locals (by user
//!   name), then global constants through the enclosing namespaces and
//!   `open`s (protected names need a qualifier). For a dotted name the
//!   longest prefix that resolves wins and the rest are fields:
//!   `h.symm` is `Eq.symm h` when `h` is a local of type `a = b`.
//! * Applications: arguments are elaborated in order against the binder
//!   types; implicit binders get natural metavariables, strict-implicit
//!   ones only when explicit arguments follow, instance-implicit ones get
//!   synthetic metavariables solved by instance resolution. Named arguments
//!   `(x := e)` fill the binder named `x`. Before the first explicit
//!   argument the expected type is unified with the result type when the
//!   latter does not depend on the remaining explicit arguments (Lean's
//!   `propagateExpectedType`). `@f` makes every binder explicit.
//! * Generalized field notation: `e.f args` with `e : C …` is `C.f` applied
//!   with `e` as its first explicit argument of type `C …`; `e.i` is the
//!   `i`-th field of a structure. Types are unfolded to find `C`.

use crate::diag::{EResult, ElabError};
use crate::mctx::MVarKind;
use crate::state::{kname, kname_parts, last_part, name_parts};
use crate::term::{AppArg, Elab, InstProblem, NamedArg, Origin};
use kernel::env::ConstantInfo;
use kernel::{BinderInfo, Expr, ExprKind, Level, Name};
use std::collections::VecDeque;
use syntax::{FieldVal, FunBinder, ProjField, Span, Term, TermKind};

#[derive(Clone, Debug)]
pub(crate) enum FieldLV {
    Name(String, Span),
    Index(u32, Span),
}

impl FieldLV {
    fn span(&self) -> Span {
        match self {
            FieldLV::Name(_, s) | FieldLV::Index(_, s) => *s,
        }
    }
}

pub enum Resolved {
    Const(Name),
    Local(Expr),
}

enum FieldRes {
    Value(Expr),
    /// A function, the position of its `self` argument and that argument.
    Fn(Expr, usize, Expr),
}

fn fields_of(parts: &[String], span: Span) -> Vec<FieldLV> {
    parts
        .iter()
        .map(|p| match p.parse::<u32>() {
            Ok(i) => FieldLV::Index(i, span),
            Err(_) => FieldLV::Name(p.clone(), span),
        })
        .collect()
}

impl<'a> Elab<'a> {
    // ------------------------------------------------------------------
    // Name resolution

    pub fn lookup_const(&self, n: &Name) -> Option<Resolved> {
        if let Some((_, e)) = self.pending_consts.iter().rev().find(|(m, _)| m == n) {
            return Some(Resolved::Local(e.clone()));
        }
        if self.env().contains(n) {
            return Some(Resolved::Const(n.clone()));
        }
        None
    }

    /// Resolve a global name through namespaces and `open`s.
    pub fn resolve_global(&self, n: &Name) -> Option<Resolved> {
        let parts = name_parts(n);
        if parts.is_empty() {
            return None;
        }
        if parts[0] == "_root_" {
            return self.lookup_const(&kname_parts(&parts[1..]));
        }
        let single = parts.len() == 1;
        for ns in &self.namespaces {
            let cand = if ns.is_anon() { n.clone() } else { ns.append(n) };
            if let Some(r) = self.lookup_const(&cand) {
                if single && !ns.is_anon() && self.st.protected.contains(&cand) {
                    continue;
                }
                return Some(r);
            }
        }
        for o in self.st.scope().opens.iter().rev() {
            let cand = o.append(n);
            if let Some(r) = self.lookup_const(&cand) {
                if (single && self.st.protected.contains(&cand)) || self.st.scope().hidden.contains(&cand) {
                    continue;
                }
                return Some(r);
            }
        }
        // `open X (a)`, `open X renaming a → b`.
        if let Some((_, target)) = self.st.scope().open_aliases.iter().rev().find(|(a, _)| a == n) {
            return self.lookup_const(target);
        }
        for ns in &self.namespaces {
            let cand = if ns.is_anon() { n.clone() } else { ns.append(n) };
            if let Some(target) = self.st.aliases.get(&cand) {
                return self.lookup_const(target);
            }
        }
        None
    }

    /// The declaration that `n` would resolve to (as in
    /// [`Elab::resolve_global`]) if it had not failed to elaborate.
    pub fn failed_decl(&self, n: &Name) -> Option<Name> {
        let parts = name_parts(n);
        if parts.is_empty() || self.st.failed.is_empty() {
            return None;
        }
        if parts[0] == "_root_" {
            let c = kname_parts(&parts[1..]);
            return self.st.failed.contains(&c).then_some(c);
        }
        let opens = self.st.scope().opens.iter().rev().map(|o| o.append(n));
        let in_ns = self.namespaces.iter().map(|ns| if ns.is_anon() { n.clone() } else { ns.append(n) });
        in_ns.chain(opens).find(|c| self.st.failed.contains(c))
    }

    /// The error for a use of `n`, a declaration that failed to elaborate.
    pub fn failed_decl_error(&self, n: &Name, span: Span) -> ElabError {
        ElabError::new(span, format!("unknown constant `{n}` (its declaration failed to elaborate)"))
    }

    /// `c.{ls}` with the given universe levels, or fresh level
    /// metavariables.
    pub fn mk_const(&mut self, n: &Name, univs: Option<&Vec<syntax::Level>>, span: Span) -> EResult<Expr> {
        let Some(info) = self.env().get(n) else {
            return Err(ElabError::new(span, format!("unknown constant `{n}`")));
        };
        let np = info.lparams().len();
        let ls: Vec<Level> = match univs {
            Some(us) => {
                if us.len() != np {
                    return Err(ElabError::new(
                        span,
                        format!("`{n}` expects {np} universe level(s), {} given", us.len()),
                    ));
                }
                let mut v = Vec::new();
                for u in us {
                    v.push(self.elab_level(u)?);
                }
                v
            }
            None => (0..np).map(|_| self.meta.mk_fresh_level_mvar()).collect(),
        };
        Ok(Expr::cnst(n.clone(), ls))
    }

    /// [`Elab::resolve_ident_core`], reporting the resolved head to
    /// [`crate::info`].
    fn resolve_ident(
        &mut self,
        name: &syntax::Name,
        univs: Option<&Vec<syntax::Level>>,
        span: Span,
    ) -> EResult<(Expr, Vec<FieldLV>)> {
        let r = self.resolve_ident_core(name, univs, span);
        if let Ok((head, fields)) = &r {
            // Narrow the span to the head when trailing parts are fields.
            let k = name.parts.len().saturating_sub(fields.len());
            let len = name.parts[..k].join(".").len() as u32;
            let head_span =
                if fields.is_empty() || len >= span.len() { span } else { Span::new(span.start, span.start + len) };
            crate::info::record(self, head_span, head);
        }
        r
    }

    /// The value of the alias `name` (`nm` as a kernel name), unless a local
    /// of that name introduced after it shadows it.
    pub(crate) fn visible_alias(&self, name: &str, nm: &Name) -> Option<Expr> {
        let (_, e, base) = self.ctx.aliases.iter().rev().find(|(n, _, _)| n == name)?;
        let lctx = self.meta.lctx();
        let shadowed = lctx.decls().iter().skip(*base).any(|d| d.name == *nm);
        (!shadowed).then(|| e.clone())
    }

    fn resolve_ident_core(
        &mut self,
        name: &syntax::Name,
        univs: Option<&Vec<syntax::Level>>,
        span: Span,
    ) -> EResult<(Expr, Vec<FieldLV>)> {
        let parts = &name.parts;
        let Some(first) = parts.first() else {
            return Err(ElabError::new(span, "empty identifier"));
        };
        if first != "_root_" {
            let nm = Name::anon().str(first);
            if let Some(e) = self.visible_alias(first, &nm) {
                return Ok((e, fields_of(&parts[1..], span)));
            }
            if let Some(d) = self.meta.lctx().decls().iter().rev().find(|d| d.name == nm) {
                return Ok((d.to_expr(), fields_of(&parts[1..], span)));
            }
        }
        for k in (1..=parts.len()).rev() {
            let n = kname_parts(&parts[..k]);
            let r = self.resolve_global(&n);
            // A failed declaration would have been found here: report it
            // rather than trying a shorter prefix with field notation.
            if r.is_none()
                && let Some(c) = self.failed_decl(&n)
            {
                return Err(self.failed_decl_error(&c, span));
            }
            if let Some(r) = r {
                let head = match r {
                    Resolved::Const(c) => self.mk_const(&c, univs, span)?,
                    Resolved::Local(e) => e,
                };
                if k < parts.len() {
                    // `T.f` with `T` a type: field notation cannot apply, so
                    // this is an unknown constant.
                    let ty = self.infer(&head, span)?;
                    let ty = self.whnf(&ty);
                    if ty.as_sort().is_some() {
                        return Err(ElabError::new(span, format!("unknown identifier `{}`", name.dotted())));
                    }
                }
                return Ok((head, fields_of(&parts[k..], span)));
            }
        }
        if self.auto_bound_implicits && parts.len() == 1 && univs.is_none() && is_auto_bound_name(first) {
            self.auto_bound_request.get_or_insert_with(|| first.clone());
        }
        Err(ElabError::new(span, format!("unknown identifier `{}`", name.dotted())))
    }

    // ------------------------------------------------------------------
    // Applications

    /// Elaborate `f args` (`whole` is the complete term, for postponing).
    pub(crate) fn elab_app(
        &mut self,
        whole: &Term,
        f: &Term,
        args: Vec<AppArg>,
        named: Vec<NamedArg>,
        expected: Option<&Expr>,
    ) -> EResult<Expr> {
        let span = whole.span;
        match &f.kind {
            TermKind::Ident { name, univs } => {
                if name.parts.len() == 1 && self.ctx.syn_aliases.iter().any(|a| a.name == name.parts[0]) {
                    let fe = self.elab_term(f, None)?;
                    return self.elab_app_args(fe, args, named, expected, false, None, span);
                }
                let (head, fields) = self.resolve_ident(name, univs.as_ref(), f.span)?;
                if fields.is_empty() {
                    self.elab_app_args(head, args, named, expected, false, None, span)
                } else {
                    self.elab_field_chain(head, &fields, args, named, expected, span)
                }
            }
            TermKind::Explicit(inner) => {
                let head = match &inner.kind {
                    TermKind::Ident { name, univs } => {
                        let (head, fields) = self.resolve_ident(name, univs.as_ref(), inner.span)?;
                        if !fields.is_empty() {
                            return Err(ElabError::new(inner.span, "`@` with field notation is not supported"));
                        }
                        head
                    }
                    _ => self.elab_term(inner, None)?,
                };
                self.elab_app_args(head, args, named, expected, true, None, span)
            }
            TermKind::DotIdent(n) => {
                let Some(exp) = expected else {
                    return Err(ElabError::new(
                        f.span,
                        format!("invalid dotted identifier notation `.{}`, expected type must be known", n.dotted()),
                    ));
                };
                if self.is_stuck_result_type(exp) {
                    if self.may_postpone {
                        return Ok(self.postpone(whole, exp));
                    }
                    return Err(ElabError::new(
                        f.span,
                        format!("invalid dotted identifier notation `.{}`, expected type must be known", n.dotted()),
                    ));
                }
                let head = self.resolve_dot_ident(n, exp, f.span)?;
                self.elab_app_args(head, args, named, expected, false, None, span)
            }
            TermKind::Proj { term, field } => {
                let base = self.elab_term(term, None)?;
                let flds = match field {
                    ProjField::Index(i) => vec![FieldLV::Index(*i, f.span)],
                    ProjField::Name(n) => n.parts.iter().map(|p| FieldLV::Name(p.clone(), n.span)).collect(),
                };
                self.elab_field_chain(base, &flds, args, named, expected, span)
            }
            _ => {
                let fe = self.elab_term(f, None)?;
                self.elab_app_args(fe, args, named, expected, false, None, span)
            }
        }
    }

    /// The expected type's result (after `Π`s) is headed by an unassigned
    /// metavariable.
    fn is_stuck_result_type(&mut self, exp: &Expr) -> bool {
        let mut t = self.whnf(exp);
        let len = self.meta.num_locals();
        while let ExprKind::Pi(n, bi, d, b) = t.kind() {
            let x = self.meta.push_local(n.clone(), *bi, d.clone());
            let b = b.instantiate1(&x);
            t = self.whnf(&b);
        }
        let r = matches!(t.get_app_fn().as_mvar(), Some(m) if !self.meta.mctx.is_assigned(m));
        self.meta.pop_locals_to(len);
        r
    }

    fn resolve_dot_ident(&mut self, n: &syntax::Name, exp: &Expr, span: Span) -> EResult<Expr> {
        let len = self.meta.num_locals();
        let r = (|| {
            let mut t = self.whnf(exp);
            while let ExprKind::Pi(nm, bi, d, b) = t.kind() {
                let x = self.meta.push_local(nm.clone(), *bi, d.clone());
                let b = b.instantiate1(&x);
                t = self.whnf(&b);
            }
            let mut cur = self.instantiate(exp);
            let mut cur_res = t;
            for _ in 0..64 {
                let w = self.meta.whnf_core(&cur_res);
                if let Some((c, _)) = w.get_app_fn().as_const() {
                    let cand = c.append(&kname(n));
                    if let Some(r) = self.lookup_const(&cand) {
                        return match r {
                            Resolved::Const(c) => self.mk_const(&c, None, span),
                            Resolved::Local(e) => Ok(e),
                        };
                    }
                    if let Some(u) = self.meta.unfold_definition(&w) {
                        cur_res = u;
                        continue;
                    }
                    return Err(ElabError::new(span, format!("unknown constant `{cand}`")));
                }
                break;
            }
            cur = self.instantiate(&cur);
            Err(ElabError::new(
                span,
                format!("invalid dotted identifier notation `.{}` for expected type\n  {}", n.dotted(), self.pp(&cur)),
            ))
        })();
        self.meta.pop_locals_to(len);
        r
    }

    /// `e.f₁.f₂ … args`.
    pub(crate) fn elab_field_chain(
        &mut self,
        base: Expr,
        fields: &[FieldLV],
        args: Vec<AppArg>,
        named: Vec<NamedArg>,
        expected: Option<&Expr>,
        span: Span,
    ) -> EResult<Expr> {
        if fields.is_empty() {
            return self.elab_app_args(base, args, named, expected, false, None, span);
        }
        let mut e = base;
        let n = fields.len();
        let mut args = Some(args);
        let mut named = Some(named);
        for (i, f) in fields.iter().enumerate() {
            let last = i + 1 == n;
            e = self.consume_implicits(e, f.span())?;
            let r = self.resolve_field(&e, f)?;
            let (a, na, exp) = if last {
                (args.take().unwrap_or_default(), named.take().unwrap_or_default(), expected)
            } else {
                (Vec::new(), Vec::new(), None)
            };
            e = match r {
                FieldRes::Value(v) => {
                    if last {
                        self.elab_app_args(v, a, na, exp, false, None, span)?
                    } else {
                        v
                    }
                }
                FieldRes::Fn(fe, pos, this) => self.elab_app_args(fe, a, na, exp, false, Some((pos, this)), span)?,
            };
        }
        Ok(e)
    }

    /// `e` applied to fresh metavariables for the leading implicit and
    /// instance-implicit arguments of its type, as Lean does before field
    /// notation: `mem_filter.mp h` with `mem_filter : ∀ {x l}, … ↔ …`.
    fn consume_implicits(&mut self, e: Expr, span: Span) -> EResult<Expr> {
        let mut e = e;
        let ty = self.infer(&e, span)?;
        let mut ty = self.instantiate(&ty);
        for _ in 0..256 {
            let w = self.meta.whnf_core(&ty);
            let ExprKind::Pi(_, bi, d, b) = w.kind() else { break };
            let v = match bi {
                BinderInfo::Implicit | BinderInfo::StrictImplicit => {
                    self.new_mvar(d.clone(), MVarKind::Natural, Origin::ImplicitArg, span)
                }
                BinderInfo::InstImplicit => {
                    let m = self.new_mvar(d.clone(), MVarKind::Synthetic, Origin::Instance, span);
                    self.inst_problems.push(InstProblem { mvar: m.as_mvar().expect("mvar"), span });
                    m
                }
                BinderInfo::Default => break,
            };
            e = Expr::app(e, v.clone());
            ty = b.instantiate1(&v);
        }
        Ok(e)
    }

    fn resolve_field(&mut self, e: &Expr, f: &FieldLV) -> EResult<FieldRes> {
        let span = f.span();
        let ty = self.infer(e, span)?;
        let mut cur = self.instantiate(&ty);
        if cur.get_app_fn().as_mvar().is_some() {
            // The type may be an instance's out-param (`(xs ++ ys).length`).
            self.synthesize(false, span)?;
            cur = self.instantiate(&ty);
        }
        for _ in 0..64 {
            let w = self.meta.whnf_core(&cur);
            let head = w.get_app_fn().clone();
            let Some((c, _)) = head.as_const() else {
                return Err(ElabError::new(
                    span,
                    format!("invalid field notation, type is not of the form (C ...)\n  {}", self.pp(&w)),
                ));
            };
            let c = c.clone();
            match f {
                FieldLV::Index(i, _) => {
                    let env = self.env();
                    let ind = match env.get(&c) {
                        Some(ConstantInfo::Inductive(iv)) if iv.ctors.len() == 1 && iv.nindices == 0 => {
                            Some(iv.clone())
                        }
                        _ => None,
                    };
                    if let Some(iv) = ind {
                        let nfields = match env.get(&iv.ctors[0]) {
                            Some(ConstantInfo::Constructor(cv)) => cv.nfields,
                            _ => 0,
                        };
                        if *i == 0 || *i > nfields {
                            return Err(ElabError::new(
                                span,
                                format!("invalid projection `.{i}`, structure `{c}` has {nfields} field(s)"),
                            ));
                        }
                        if let Some(si) = self.st.structures.get(&c) {
                            let pf = c.append(&si.fields[*i as usize - 1]);
                            if self.env().contains(&pf) {
                                let fe = self.mk_const(&pf, None, span)?;
                                return Ok(FieldRes::Fn(fe, si.nparams, e.clone()));
                            }
                        }
                        return Ok(FieldRes::Value(Expr::proj(c, i - 1, e.clone())));
                    }
                }
                FieldLV::Name(s, _) => {
                    let cand = c.append(&Name::from_dotted(s));
                    if let Some(r) = self.lookup_const(&cand) {
                        let fe = match r {
                            Resolved::Const(k) => self.mk_const(&k, None, span)?,
                            Resolved::Local(x) => x,
                        };
                        let fty = self.infer(&fe, span)?;
                        // A structure's own projection takes `self` right
                        // after the parameters (instance-implicit for classes).
                        let proj_pos = self
                            .st
                            .structures
                            .get(&c)
                            .filter(|si| si.fields.iter().any(|x| x.to_string() == *s))
                            .map(|si| si.nparams);
                        let Some(pos) = proj_pos.or_else(|| self_position(&fty, &c)) else {
                            return Err(ElabError::new(
                                span,
                                format!(
                                    "invalid field notation, `{cand}` does not have an explicit argument of type ({c} ...)"
                                ),
                            ));
                        };
                        return Ok(FieldRes::Fn(fe, pos, e.clone()));
                    }
                    if self.st.failed.contains(&cand) {
                        return Err(self.failed_decl_error(&cand, span));
                    }
                    // A field of a parent structure: go through `toB`.
                    if let Some(si) = self.st.structures.get(&c).cloned() {
                        for (pf, parent) in &si.parents {
                            if self.struct_has_field(parent, s) {
                                let pe = self.elab_field_chain(
                                    e.clone(),
                                    &[FieldLV::Name(last_part(pf), span)],
                                    Vec::new(),
                                    Vec::new(),
                                    None,
                                    span,
                                )?;
                                return self.resolve_field(&pe, f);
                            }
                        }
                    }
                }
            }
            match self.meta.unfold_definition(&w) {
                Some(u) => cur = u,
                None => {
                    let what = match f {
                        FieldLV::Name(s, _) => {
                            format!("invalid field `{s}`, the environment does not contain `{c}.{s}`")
                        }
                        FieldLV::Index(i, _) => {
                            format!("invalid projection `.{i}` on a value of type `{c} ...`")
                        }
                    };
                    return Err(ElabError::new(span, format!("{what}\n  {}\nhas type\n  {}", self.pp(e), self.pp(&w))));
                }
            }
        }
        Err(ElabError::new(span, "invalid field notation"))
    }

    /// The field names of structure `sname` (constructor `ctor` with
    /// `nparams` parameters) in constructor order, from the structure info
    /// or else the constructor's binder names, and its `(toB, B)` parents.
    pub(crate) fn struct_fields_and_parents(
        &self,
        sname: &Name,
        ctor: &Name,
        nparams: usize,
    ) -> (Vec<String>, Vec<(String, Name)>) {
        let field_names: Vec<String> = match self.st.structures.get(sname) {
            Some(si) => si.fields.iter().map(|f| f.to_string()).collect(),
            None => {
                let mut v = Vec::new();
                let mut ty = self.env().get(ctor).map(|c| c.ty().clone()).unwrap_or_else(Expr::prop);
                let mut i = 0;
                while let ExprKind::Pi(n, _, _, b) = ty.kind() {
                    if i >= nparams {
                        v.push(n.to_string());
                    }
                    i += 1;
                    ty = b.clone();
                }
                v
            }
        };
        let parents: Vec<(String, Name)> = self
            .st
            .structures
            .get(sname)
            .map(|si| si.parents.iter().map(|(f, p)| (f.to_string(), p.clone())).collect())
            .unwrap_or_default();
        (field_names, parents)
    }

    pub(crate) fn struct_has_field(&self, s: &Name, f: &str) -> bool {
        let Some(si) = self.st.structures.get(s) else {
            return self.env().contains(&s.append(&Name::from_dotted(f)));
        };
        si.fields.iter().any(|x| x.to_string() == f) || si.parents.iter().any(|(_, p)| self.struct_has_field(p, f))
    }

    /// The main application loop.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn elab_app_args(
        &mut self,
        f: Expr,
        args: Vec<AppArg>,
        named: Vec<NamedArg>,
        expected: Option<&Expr>,
        explicit: bool,
        self_arg: Option<(usize, Expr)>,
        span: Span,
    ) -> EResult<Expr> {
        let len = self.meta.num_locals();
        let ninst = self.inst_problems.len();
        let r = self.app_loop(f, args, named, expected, explicit, self_arg, span);
        self.meta.pop_locals_to(len);
        let mut r = r?;
        if let Some(exp) = expected {
            r = self.ensure_has_type_coe(exp, &r, span)?;
        }
        // Try the new instance problems right away.
        if self.inst_problems.len() > ninst {
            self.synth_instances_from(ninst, false)?;
        }
        Ok(r)
    }

    #[allow(clippy::too_many_arguments)]
    fn app_loop(
        &mut self,
        f: Expr,
        args: Vec<AppArg>,
        mut named: Vec<NamedArg>,
        expected: Option<&Expr>,
        explicit: bool,
        mut self_arg: Option<(usize, Expr)>,
        span: Span,
    ) -> EResult<Expr> {
        let mut f = f;
        let mut fty = self.infer(&f, span)?;
        if let Some((n, _)) = f.as_const()
            && let Some(kernel::env::ConstantInfo::Recursor(rv)) = self.env().get(n)
        {
            fty = recursor_binder_infos(&fty, rv);
        }
        let mut pos: VecDeque<AppArg> = args.into();
        let mut idx = 0usize;
        let mut eta: Vec<Expr> = Vec::new();
        let mut propagated = false;
        loop {
            let fty_pi = if fty.is_pi() { fty.clone() } else { self.whnf(&fty) };
            let ExprKind::Pi(bn, bi, d, b) = fty_pi.kind() else {
                if pos.is_empty() && named.is_empty() && self_arg.is_none() {
                    break;
                }
                if !named.is_empty() && pos.is_empty() && self_arg.is_none() {
                    let na = &named[0];
                    return Err(ElabError::new(
                        na.span,
                        format!("invalid argument name `{}` for function\n  {}", na.name, self.pp(&f)),
                    ));
                }
                if let Some(m) = fty_pi.get_app_fn().as_mvar()
                    && !self.meta.mctx.is_assigned(m)
                {
                    let a = self.fresh_type();
                    let bt = self.fresh_type();
                    let arrow = Expr::pi(Name::from("a"), BinderInfo::Default, a, bt);
                    if self.is_def_eq(&fty_pi, &arrow, span)? {
                        fty = arrow;
                        continue;
                    }
                }
                let at = pos.front().map(|a| a.span()).unwrap_or(span);
                return Err(ElabError::new(
                    at,
                    format!("function expected\n  {}\nterm has type\n  {}", self.pp(&f), self.pp(&fty_pi)),
                ));
            };
            let (bn, bi, d, b) = (bn.clone(), *bi, d.clone(), b.clone());
            let v = if self_arg.as_ref().is_some_and(|(p, _)| *p == idx) {
                let (_, v) = self_arg.take().expect("self");
                self.ensure_has_type(&d, &v, span)?;
                v
            } else if let Some(k) = named.iter().position(|a| bn.to_string() == a.name) {
                let na = named.remove(k);
                self.elab_arg(na.val, &d)?
            } else {
                let eff = if explicit && bi != BinderInfo::InstImplicit { BinderInfo::Default } else { bi };
                let eff = if explicit { BinderInfo::Default } else { eff };
                match eff {
                    BinderInfo::Default => {
                        if let Some(a) = pos.pop_front() {
                            if !propagated {
                                propagated = true;
                                if let Some(exp) = expected {
                                    self.propagate_expected(&fty_pi, pos.len() + 1, &named, exp);
                                }
                            }
                            self.elab_arg(a, &d)?
                        } else if !named.is_empty() || self_arg.is_some() {
                            let x = self.meta.push_local(bn.clone(), BinderInfo::Default, d.clone());
                            eta.push(x.clone());
                            x
                        } else {
                            break;
                        }
                    }
                    BinderInfo::StrictImplicit if pos.is_empty() && named.is_empty() && self_arg.is_none() => {
                        break;
                    }
                    BinderInfo::Implicit | BinderInfo::StrictImplicit => {
                        self.new_mvar(d.clone(), MVarKind::Natural, Origin::ImplicitArg, span)
                    }
                    BinderInfo::InstImplicit => {
                        let m = self.new_mvar(d.clone(), MVarKind::Synthetic, Origin::Instance, span);
                        self.inst_problems.push(InstProblem { mvar: m.as_mvar().expect("mvar"), span });
                        m
                    }
                }
            };
            f = Expr::app(f, v.clone());
            fty = b.instantiate1(&v);
            idx += 1;
        }
        if !eta.is_empty() {
            f = self.meta.mk_lambda_fvars(&eta, &f).map_err(|e| self.merr(span, e))?;
        }
        Ok(f)
    }

    fn elab_arg(&mut self, a: AppArg, d: &Expr) -> EResult<Expr> {
        match a {
            AppArg::Stx(t) => Ok(self.elab_term_recover(t, Some(d))),
            AppArg::Val(v, sp) => self.ensure_has_type_coe(d, &v, sp),
        }
    }

    /// Unify the expected type with the result type of `fty` after `npos`
    /// explicit (and the named) arguments, if it does not depend on them.
    fn propagate_expected(&mut self, fty: &Expr, npos: usize, named: &[NamedArg], expected: &Expr) {
        let mut t = fty.clone();
        let mut k = npos;
        let mut nn = named.len();
        while k > 0 || nn > 0 {
            let ExprKind::Pi(n, bi, _, b) = t.kind() else {
                return;
            };
            let s = n.to_string();
            if named.iter().any(|a| a.name == s) {
                nn -= 1;
            } else if *bi == BinderInfo::Default {
                if k == 0 {
                    return;
                }
                k -= 1;
            }
            t = b.clone();
        }
        if t.has_loose_bvars() {
            return;
        }
        if let ExprKind::Pi(_, bi, _, _) = t.kind()
            && *bi != BinderInfo::Default
        {
            return;
        }
        let exp = self.instantiate(expected);
        if exp.as_mvar().is_some() {
            return;
        }
        let _ = self.meta.is_def_eq(&t, &exp);
    }

    /// Lean's `mkAppM`: apply constant `c` to explicit `args`, with
    /// implicit arguments found by unification.
    pub fn mk_app_m(&mut self, c: &str, args: Vec<Expr>, span: Span) -> EResult<Expr> {
        let n = Name::from_dotted(c);
        if !self.env().contains(&n) {
            return Err(ElabError::new(span, format!("`{c}` is needed here but is not declared")));
        }
        let head = self.mk_const(&n, None, span)?;
        let vals: Vec<AppArg> = args.into_iter().map(|a| AppArg::Val(a, span)).collect();
        self.elab_app_args(head, vals, Vec::new(), None, false, None, span)
    }

    // ------------------------------------------------------------------
    // Structure instances

    pub(crate) fn elab_struct_inst(
        &mut self,
        t: &Term,
        base: Option<&Term>,
        fields: &[FieldVal],
        expected: Option<&Expr>,
    ) -> EResult<Expr> {
        let span = t.span;
        // A non-atomic source is elaborated once and bound to a local, as
        // Lean's `have __src := s; { __src with … }`. Copying its syntax
        // into every field's projection would elaborate it once per field,
        // so `n` nested updates would cost `fields ^ n`. A small source is
        // then substituted back (shared), so that `{ f s with x := v }` is
        // the plain constructor application that `rw`/`simp` lemmas about
        // it match; a large one (nested updates) stays a `let`, as the
        // substituted term would be a tree of size `fields ^ n` that
        // unification and instantiation traverse.
        if let Some(b) = base
            && !is_atomic_source(b)
        {
            let be = self.elab_term(b, None)?;
            let be = self.instantiate(&be);
            let bt = self.infer(&be, span)?;
            let bt = self.instantiate(&bt);
            let small = tree_size_at_most(&be, SMALL_SOURCE);
            let len = self.meta.num_locals();
            let x = self.meta.push_let(Name::from(SRC_NAME), bt, be);
            let src = Term::new(TermKind::Ident { name: syntax::Name::new(SRC_NAME, b.span), univs: None }, b.span);
            let r = self
                .elab_struct_inst(t, Some(&src), fields, expected)
                .and_then(|r| self.meta.mk_lambda_fvars(std::slice::from_ref(&x), &r).map_err(|e| self.merr(span, e)));
            self.meta.pop_locals_to(len);
            let r = r?;
            return Ok(match r.kind() {
                ExprKind::Let(_, _, v, body) if small => body.instantiate1(v),
                _ => r,
            });
        }
        // Without an expected type, `{ s with … }` has the type of `s`.
        let from_base;
        let expected = match (expected, base) {
            (Some(e), _) if !self.is_stuck_type(e) => Some(e),
            (_, Some(b)) => {
                let be = self.elab_term(b, None)?;
                let bt = self.infer(&be, span)?;
                from_base = self.instantiate(&bt);
                if let Some(e) = expected {
                    self.is_def_eq(e, &from_base, span)?;
                }
                Some(&from_base)
            }
            (e, None) => e,
        };
        let Some(exp) = expected else {
            return Err(ElabError::new(span, "invalid structure instance, expected type must be known"));
        };
        if self.is_stuck_type(exp) {
            if self.may_postpone {
                return Ok(self.postpone(t, exp));
            }
            return Err(ElabError::new(span, "invalid structure instance, expected type must be known"));
        }
        let w = self.whnf(exp);
        let env = self.env();
        let Some((sname, _)) = w.get_app_fn().as_const() else {
            return Err(ElabError::new(
                span,
                format!("invalid structure instance, {} is not a structure", self.pp(exp)),
            ));
        };
        let sname = sname.clone();
        let (ctor, nparams) = match env.get(&sname) {
            Some(ConstantInfo::Inductive(iv)) if iv.ctors.len() == 1 && iv.nindices == 0 => {
                (iv.ctors[0].clone(), iv.nparams as usize)
            }
            _ => {
                return Err(ElabError::new(
                    span,
                    format!("invalid structure instance, {} is not a structure", self.pp(exp)),
                ));
            }
        };
        let (field_names, parents) = self.struct_fields_and_parents(&sname, &ctor, nparams);
        // Unknown fields.
        for fv in fields {
            let fname = fv.name.dotted();
            let known = field_names.contains(&fname) || parents.iter().any(|(_, p)| self.struct_has_field(p, &fname));
            if !known {
                return Err(ElabError::new(fv.name.span, format!("`{fname}` is not a field of structure `{sname}`")));
            }
        }
        let mut built: Vec<(String, Term)> = Vec::new();
        for fname in &field_names {
            if let Some(fv) = fields.iter().find(|fv| &fv.name.dotted() == fname) {
                let val = if fv.binders.is_empty() {
                    fv.val.clone()
                } else {
                    Term::new(
                        TermKind::Fun {
                            binders: fv.binders.iter().cloned().map(FunBinder::Binder).collect(),
                            body: Box::new(fv.val.clone()),
                        },
                        fv.span,
                    )
                };
                built.push((fname.clone(), val));
                continue;
            }
            if let Some((_, parent)) = parents.iter().find(|(f, _)| f == fname) {
                let sub: Vec<FieldVal> =
                    fields.iter().filter(|fv| self.struct_has_field(parent, &fv.name.dotted())).cloned().collect();
                if !sub.is_empty() {
                    let sub_base = base.map(|b| {
                        Box::new(Term::new(
                            TermKind::Proj {
                                term: Box::new(b.clone()),
                                field: ProjField::Name(syntax::Name::new(fname, b.span)),
                            },
                            b.span,
                        ))
                    });
                    built.push((fname.clone(), Term::new(TermKind::StructInst { base: sub_base, fields: sub }, span)));
                    continue;
                }
            }
            match base {
                Some(b) => built.push((
                    fname.clone(),
                    Term::new(
                        TermKind::Proj {
                            term: Box::new(b.clone()),
                            field: ProjField::Name(syntax::Name::new(fname, b.span)),
                        },
                        b.span,
                    ),
                )),
                None => {
                    // A default value; it may mention the given fields.
                    let dflt = self
                        .st
                        .structures
                        .get(&sname)
                        .and_then(|si| si.defaults.iter().find(|(n, _)| n.to_string() == *fname).map(|(_, t)| t.clone()));
                    let Some(mut dv) = dflt else {
                        return Err(ElabError::new(span, format!("fields missing: `{fname}`")));
                    };
                    for (n, v) in built.iter().rev() {
                        let decl = syntax::LetDecl {
                            lhs: syntax::LetLhs::Name(syntax::Name::new(n, v.span)),
                            binders: Vec::new(),
                            ty: None,
                            val: Some(Box::new(v.clone())),
                            span: v.span,
                        };
                        let sp = dv.span;
                        dv = Term::new(TermKind::Let { decl, body: Box::new(dv) }, sp);
                    }
                    built.push((fname.clone(), dv));
                }
            }
        }
        let named: Vec<NamedArg> =
            built.iter().map(|(n, t)| NamedArg { name: n.clone(), val: AppArg::Stx(t), span: t.span }).collect();
        let head = self.mk_const(&ctor, None, span)?;
        self.elab_app_args(head, Vec::new(), named, expected, false, None, span)
    }
}

/// The local a non-atomic structure-update source is bound to (Lean's
/// `__src`; the `✝` keeps it out of reach of user identifiers).
const SRC_NAME: &str = "__src✝";

/// The largest structure-update source (in nodes, counted as a tree) that
/// is substituted into the fields rather than `let`-bound.
const SMALL_SOURCE: usize = 256;

/// `e` has at most `max` nodes, counted without sharing.
fn tree_size_at_most(e: &Expr, max: usize) -> bool {
    let mut n = 0;
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        n += 1;
        if n > max {
            return false;
        }
        match e.kind() {
            ExprKind::App(a, b) | ExprKind::Lam(_, _, a, b) | ExprKind::Pi(_, _, a, b) => {
                stack.push(a);
                stack.push(b);
            }
            ExprKind::Let(_, a, b, c) => {
                stack.push(a);
                stack.push(b);
                stack.push(c);
            }
            ExprKind::Proj(_, _, a) => stack.push(a),
            _ => {}
        }
    }
    true
}

/// A source `{ s with … }` that is cheap to copy into each field: an
/// identifier, possibly parenthesized or with explicit universes.
fn is_atomic_source(t: &Term) -> bool {
    match &t.kind {
        TermKind::Ident { .. } => true,
        TermKind::Paren(t) => is_atomic_source(t),
        _ => false,
    }
}

/// Position of the first explicit binder of `fty` whose type is headed by
/// constant `c`.
/// Valid auto-bound implicit names: one letter followed by digits,
/// subscripts, primes or `?`/`!` (Lean's rule without
/// `relaxedAutoImplicit`).
fn is_auto_bound_name(s: &str) -> bool {
    let mut cs = s.chars();
    let Some(c) = cs.next() else { return false };
    c.is_alphabetic() && cs.all(|d| d.is_ascii_digit() || ('₀'..='₉').contains(&d) || d == '\'' || d == '?' || d == '!')
}

fn self_position(fty: &Expr, c: &Name) -> Option<usize> {
    let mut t = fty;
    let mut i = 0;
    while let ExprKind::Pi(_, bi, d, b) = t.kind() {
        if *bi == BinderInfo::Default && d.get_app_fn().is_const_named(c) {
            return Some(i);
        }
        i += 1;
        t = b;
    }
    None
}

/// Lean's binder infos for a recursor: parameters, motives and indices
/// implicit; minor premises and the major premise explicit. (The kernel
/// makes the indices explicit.)
fn recursor_binder_infos(ty: &Expr, rv: &kernel::env::RecursorVal) -> Expr {
    let pre = (rv.nparams + rv.nmotives + rv.nminors) as usize;
    let idx_end = pre + rv.nindices as usize;
    fn go(e: &Expr, k: usize, pre: usize, idx_end: usize) -> Expr {
        match e.kind() {
            ExprKind::Pi(n, bi, d, b) => {
                let bi = if k >= pre && k < idx_end { BinderInfo::Implicit } else { *bi };
                Expr::pi(n.clone(), bi, d.clone(), go(b, k + 1, pre, idx_end))
            }
            _ => e.clone(),
        }
    }
    go(ty, 0, pre, idx_end)
}
