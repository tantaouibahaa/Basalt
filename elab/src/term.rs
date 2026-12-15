//! Term elaboration (Lean's `Lean.Elab.Term` / `BuiltinNotation`):
//! bidirectional, with expected types, implicit lambdas, postponement of
//! terms that need their expected type, and recovery to keep reporting
//! errors.
//!
//! The elaborator works on top of the Meta layer ([`Meta`]): every
//! syntax node becomes a kernel term possibly containing metavariables,
//! solved by unification ([`Meta::is_def_eq`]), by instance resolution
//! (`instance.rs`), by resuming postponed terms or by tactic blocks
//! (`synth.rs`).
//!
//! **Numerals.** A numeral at expected type `Nat` (or at a type that is
//! still unknown when elaboration finishes: Lean's default instance
//! `instOfNatNat`) is a kernel Nat literal, so Nat arithmetic stays on
//! literals (and is GMP-accelerated). At any other type `T` it is
//! `@OfNat.ofNat T n ?inst` with an instance problem `OfNat T n`. A
//! numeral whose expected type is an unassigned metavariable is postponed
//! until the type is known.

use crate::diag::{EResult, ElabError};
use crate::error::MetaError;
use crate::lctx::LocalContext;
use crate::mctx::MVarKind;
use crate::meta::Meta;
use crate::pp::Printer;
use crate::state::{Expansion, NotationKey, State, kname, root_ident};
use crate::tactic_hook::TacticRunner;
use kernel::env::ConstantInfo;
use kernel::expr::MVarId;
use kernel::{BinderInfo, Environment, Expr, ExprKind, Level, Name};
use num_bigint::BigUint;
use std::sync::Arc;
use syntax::{Arg, BinderKind, MixPart, ShowFrom, SortKind, Span, TacticSeq, Term, TermKind};

/// A tree of binary operators (see `elab_op_tree`).
enum OpTree {
    Leaf(Expr),
    Node(String, Box<OpTree>, Box<OpTree>, Span),
}

fn has_cdot(t: &Term) -> bool {
    let mut spans = Vec::new();
    collect_cdots(t, &mut spans);
    !spans.is_empty()
}

/// Why a metavariable was created (for "unsolved" diagnostics).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Origin {
    Hole,
    SyntheticHole,
    ImplicitArg,
    Instance,
    Tactic,
    Postponed,
    /// Stands for a subterm that failed to elaborate (already reported).
    Error,
}

/// A term whose elaboration waits for its expected type.
#[derive(Clone)]
pub(crate) struct Postponed {
    pub mvar: MVarId,
    pub term: Term,
    pub expected: Expr,
    pub lctx: Arc<LocalContext>,
    pub ctx: SynCtx,
}

/// The syntactic context a postponed term must be resumed in.
#[derive(Clone, Default)]
pub(crate) struct SynCtx {
    /// Pattern variables and other names standing for terms: `(name,
    /// value, base)`. A local of the same name introduced after the alias
    /// (at a position `≥ base` of the local context, e.g. by a binder in a
    /// `match` arm) shadows it.
    pub aliases: Vec<(String, Expr, usize)>,
    pub syn_aliases: Vec<SynAlias>,
    pub cdots: Vec<(Span, Expr)>,
}

/// A notation variable bound to its operand syntax.
#[derive(Clone)]
pub(crate) struct SynAlias {
    pub name: String,
    pub term: Term,
    /// The syntactic context the operand must be elaborated in.
    pub outer: Box<SynCtx>,
}

#[derive(Clone)]
pub(crate) struct InstProblem {
    pub mvar: MVarId,
    pub span: Span,
}

#[derive(Clone)]
pub(crate) struct TacticProblem {
    pub mvar: MVarId,
    pub tactics: TacticSeq,
    pub span: Span,
}

/// An application argument: syntax still to elaborate, or a value.
#[derive(Clone)]
pub(crate) enum AppArg<'t> {
    Stx(&'t Term),
    Val(Expr, Span),
}

impl AppArg<'_> {
    pub fn span(&self) -> Span {
        match self {
            AppArg::Stx(t) => t.span,
            AppArg::Val(_, s) => *s,
        }
    }
}

pub(crate) struct NamedArg<'t> {
    pub name: String,
    pub val: AppArg<'t>,
    pub span: Span,
}

const MAX_DEPTH: usize = 1500;

/// A saved elaboration state; see [`Elab::snapshot`].
#[derive(Clone)]
pub struct ElabSnapshot {
    mctx: crate::mctx::Checkpoint,
    postponed: Vec<Postponed>,
    inst_problems: Vec<InstProblem>,
    tactic_problems: Vec<TacticProblem>,
    origins: Vec<(MVarId, Span, Origin)>,
    errors: usize,
    lctx: Arc<LocalContext>,
}

pub struct Elab<'a> {
    pub meta: Meta<'a>,
    pub st: &'a State,
    pub tactics: Option<&'a dyn TacticRunner>,
    /// Universe parameters in scope for the current declaration.
    pub level_names: Vec<Name>,
    /// Unknown universe names may be auto-bound (in signatures).
    pub auto_bound_levels: bool,
    /// Unknown single-letter identifiers may be auto-bound implicits (in
    /// signatures, see [`Elab::with_auto_bound`]).
    pub auto_bound_implicits: bool,
    /// The identifier an auto-bound attempt asked for.
    pub(crate) auto_bound_request: Option<String>,
    /// Namespaces used for name resolution, innermost first.
    pub namespaces: Vec<Name>,
    /// Constants being defined (recursive functions, the types of an
    /// inductive block), represented by locals.
    pub pending_consts: Vec<(Name, Expr)>,
    pub(crate) ctx: SynCtx,
    pub(crate) postponed: Vec<Postponed>,
    pub(crate) inst_problems: Vec<InstProblem>,
    pub(crate) tactic_problems: Vec<TacticProblem>,
    pub(crate) origins: Vec<(MVarId, Span, Origin)>,
    /// May elaboration postpone terms that need their expected type?
    pub(crate) may_postpone: bool,
    pub errors: Vec<ElabError>,
    /// Set when structural recursion was compiled through `brecOn` (the
    /// definition then gets an unfolding equation `f.eq_def`).
    pub(crate) brecon_used: bool,
    /// The mutable variables of `do` blocks (`let mut x`).
    pub(crate) do_mut: rustc_hash::FxHashSet<kernel::FVarId>,
    /// Counter for the hygienic names of `do` blocks.
    pub(crate) do_fresh: u32,
    depth: usize,
}

impl<'a> Elab<'a> {
    pub fn new(env: &'a Environment, st: &'a State) -> Elab<'a> {
        let mut meta = Meta::new(env);
        meta.reducibility = st.reducibility.clone();
        Elab {
            meta,
            st,
            tactics: None,
            level_names: Vec::new(),
            auto_bound_levels: false,
            auto_bound_implicits: false,
            auto_bound_request: None,
            namespaces: st.namespaces(),
            pending_consts: Vec::new(),
            ctx: SynCtx::default(),
            postponed: Vec::new(),
            inst_problems: Vec::new(),
            tactic_problems: Vec::new(),
            origins: Vec::new(),
            may_postpone: true,
            errors: Vec::new(),
            brecon_used: false,
            do_mut: rustc_hash::FxHashSet::default(),
            do_fresh: 0,
            depth: 0,
        }
    }

    pub fn env(&self) -> &'a Environment {
        self.meta.env()
    }

    /// Lean's auto-bound implicits: run `f` (which elaborates a signature);
    /// whenever it meets an unknown identifier that is a valid auto-bound
    /// name (a single letter, possibly followed by digits, subscripts or
    /// primes, as with `relaxedAutoImplicit false`), undo everything, add
    /// `{x : ?τ}` as a local and start again. Returns the added locals (in
    /// order) and the result.
    pub fn with_auto_bound<T>(&mut self, mut f: impl FnMut(&mut Self) -> EResult<T>) -> EResult<(Vec<Expr>, T)> {
        // (name, whether its type is itself an auto-bound `Sort` variable)
        let mut names: Vec<(String, bool)> = Vec::new();
        loop {
            let cp = self.meta.mctx.save();
            let nl = self.meta.num_locals();
            let lens = (
                self.postponed.len(),
                self.inst_problems.len(),
                self.tactic_problems.len(),
                self.origins.len(),
                self.errors.len(),
            );
            let mut autos = Vec::new();
            for (n, sort_var) in &names {
                let u = self.meta.mk_fresh_level_mvar();
                let ty = if *sort_var {
                    let tv = self.meta.push_local(Name::anon().str("α✝"), BinderInfo::Implicit, Expr::sort(u));
                    autos.push(tv.clone());
                    tv
                } else {
                    self.meta.mk_fresh_expr_mvar(Expr::sort(u), MVarKind::Natural)
                };
                autos.push(self.meta.push_local(Name::anon().str(n), BinderInfo::Implicit, ty));
            }
            let prev = self.auto_bound_implicits;
            self.auto_bound_implicits = true;
            self.auto_bound_request = None;
            let r = f(self);
            self.auto_bound_implicits = prev;
            let mut retry = match self.auto_bound_request.take() {
                Some(n) if !names.iter().any(|(m, _)| *m == n) && names.len() < 64 => {
                    names.push((n, false));
                    true
                }
                _ => false,
            };
            if !retry && r.is_ok() {
                // An auto-bound variable whose type is still unknown gets a
                // universe-polymorphic type variable, as in Lean.
                let mut seen = Vec::new();
                for (n, sort_var) in names.iter_mut() {
                    if *sort_var {
                        continue;
                    }
                    let Some(x) = autos.iter().find(|a| {
                        a.as_fvar().and_then(|id| self.meta.lctx().get(id)).is_some_and(|d| d.name.to_string() == *n)
                    }) else {
                        continue;
                    };
                    let ty = self.infer(x, Span::default())?;
                    let ty = self.instantiate(&ty);
                    if let Some(m) = ty.as_mvar()
                        && !seen.contains(&m)
                    {
                        seen.push(m);
                        *sort_var = true;
                        retry = true;
                    }
                }
            }
            if !retry {
                return r.map(|t| (autos, t));
            }
            self.meta.mctx.restore(cp);
            self.meta.pop_locals_to(nl);
            self.postponed.truncate(lens.0);
            self.inst_problems.truncate(lens.1);
            self.tactic_problems.truncate(lens.2);
            self.origins.truncate(lens.3);
            self.errors.truncate(lens.4);
        }
    }

    /// Save the elaboration state (metavariable context, pending problems,
    /// errors) so that a failed attempt (e.g. a tactic alternative) can be
    /// rolled back with [`Elab::restore_snapshot`].
    pub fn snapshot(&self) -> ElabSnapshot {
        ElabSnapshot {
            mctx: self.meta.mctx.save(),
            postponed: self.postponed.clone(),
            inst_problems: self.inst_problems.clone(),
            tactic_problems: self.tactic_problems.clone(),
            origins: self.origins.clone(),
            errors: self.errors.len(),
            lctx: self.meta.lctx_arc(),
        }
    }

    pub fn restore_snapshot(&mut self, s: &ElabSnapshot) {
        self.meta.mctx.restore(s.mctx);
        self.postponed = s.postponed.clone();
        self.inst_problems = s.inst_problems.clone();
        self.tactic_problems = s.tactic_problems.clone();
        self.origins = s.origins.clone();
        self.errors.truncate(s.errors);
        self.meta.lctx = s.lctx.clone();
    }

    /// Replace the current local context (tactics switch to a goal's).
    pub fn set_lctx(&mut self, lctx: Arc<LocalContext>) {
        self.meta.lctx = lctx;
    }

    /// Number of pending (postponed, instance, tactic) problems.
    pub fn num_pending(&self) -> usize {
        self.postponed.len() + self.inst_problems.len() + self.tactic_problems.len()
    }

    // ------------------------------------------------------------------
    // Diagnostics helpers

    pub fn pp(&mut self, e: &Expr) -> String {
        let e = self.meta.instantiate_mvars(e);
        let lctx = self.meta.lctx_arc();
        Printer::new(self.env(), &lctx, self.st).print(&e)
    }

    pub fn merr(&mut self, span: Span, e: MetaError) -> ElabError {
        let msg = match &e {
            MetaError::UnificationFailed { lhs, rhs } => {
                format!("type mismatch: failed to unify {} =?= {}", self.pp(lhs), self.pp(rhs))
            }
            MetaError::Stuck(cs) => {
                let cs: Vec<String> = cs.iter().map(|(a, b)| format!("{} =?= {}", self.pp(a), self.pp(b))).collect();
                format!("could not solve unification constraints: {}", cs.join(", "))
            }
            MetaError::StuckLevels(cs) => {
                let cs: Vec<String> = cs.iter().map(|(a, b)| format!("{a} =?= {b}")).collect();
                format!("universe level mismatch: could not solve {}", cs.join(", "))
            }
            MetaError::FunctionExpected { expr, ty } => {
                format!("function expected: {} : {}", self.pp(expr), self.pp(ty))
            }
            MetaError::TypeExpected { expr, ty } => {
                format!("type expected: {} : {}", self.pp(expr), self.pp(ty))
            }
            _ => e.to_string(),
        };
        ElabError::new(span, msg)
    }

    /// Record a recoverable error.
    pub fn report(&mut self, e: ElabError) {
        if !e.msg.is_empty() && !self.errors.contains(&e) {
            self.errors.push(e);
        }
    }

    // ------------------------------------------------------------------
    // Small Meta wrappers with span-carrying errors

    pub fn infer(&mut self, e: &Expr, span: Span) -> EResult<Expr> {
        self.meta.infer_type(e).map_err(|err| self.merr(span, err))
    }

    pub fn is_def_eq(&mut self, a: &Expr, b: &Expr, span: Span) -> EResult<bool> {
        self.meta.is_def_eq(a, b).map_err(|err| self.merr(span, err))
    }

    pub fn whnf(&mut self, e: &Expr) -> Expr {
        let e = self.meta.instantiate_mvars(e);
        self.meta.whnf(&e)
    }

    pub fn instantiate(&mut self, e: &Expr) -> Expr {
        self.meta.instantiate_mvars(e)
    }

    pub fn get_level(&mut self, ty: &Expr, span: Span) -> EResult<Level> {
        self.meta.get_level(ty).map_err(|err| self.merr(span, err))
    }

    pub fn new_mvar(&mut self, ty: Expr, kind: MVarKind, origin: Origin, span: Span) -> Expr {
        let m = self.meta.mk_fresh_expr_mvar(ty, kind);
        self.origins.push((m.as_mvar().expect("mvar"), span, origin));
        m
    }

    pub fn fresh_type(&mut self) -> Expr {
        self.meta.mk_fresh_type_mvar()
    }

    /// `e : expected`, by unification.
    pub fn ensure_has_type(&mut self, expected: &Expr, e: &Expr, span: Span) -> EResult<()> {
        let ty = self.infer(e, span)?;
        if self.is_def_eq(&ty, expected, span)? {
            return Ok(());
        }
        Err(self.mismatch(expected, e, &ty, span))
    }

    /// `e : expected`, by unification or else by one of the built-in
    /// coercions: a `Bool` `b` where a `Prop` is expected is `b = true`,
    /// a decidable `p : Prop` where a `Bool` is expected is `decide p`.
    pub fn ensure_has_type_coe(&mut self, expected: &Expr, e: &Expr, span: Span) -> EResult<Expr> {
        let ty = self.infer(e, span)?;
        if self.is_def_eq(&ty, expected, span)? {
            return Ok(e.clone());
        }
        if let Some(c) = self.coerce(e, &ty, expected, span)? {
            return Ok(c);
        }
        Err(self.mismatch(expected, e, &ty, span))
    }

    fn coerce(&mut self, e: &Expr, ty: &Expr, expected: &Expr, span: Span) -> EResult<Option<Expr>> {
        let bool_n = Name::from("Bool");
        let ty_w = self.whnf(ty);
        let exp_w = self.whnf(expected);
        let is_prop = |x: &Expr| x.as_sort().is_some_and(|l| l.is_explicit_zero());
        if ty_w.is_const_named(&bool_n) && is_prop(&exp_w) && self.env().contains(&Name::from("Bool.true")) {
            let eq = Expr::apps(
                Expr::cnst(Name::from("Eq"), vec![Level::one()]),
                [Expr::cnst(bool_n, Vec::new()), e.clone(), Expr::cnst(Name::from("Bool.true"), Vec::new())],
            );
            return Ok(Some(eq));
        }
        // `Nat → Int` (Lean's `NatCast Int` coercion, elaborated directly
        // to the constructor `Int.ofNat`).
        let int_of_nat = Name::from_dotted("Int.ofNat");
        if ty_w.is_const_named(&Name::from("Nat"))
            && exp_w.is_const_named(&Name::from("Int"))
            && self.env().contains(&int_of_nat)
        {
            return Ok(Some(Expr::app(Expr::cnst(int_of_nat, Vec::new()), e.clone())));
        }
        let decide = Name::from_dotted("Decidable.decide");
        if is_prop(&ty_w) && exp_w.is_const_named(&bool_n) && self.env().contains(&decide) {
            let cls = Expr::app(Expr::cnst(Name::from("Decidable"), Vec::new()), e.clone());
            let inst = self.new_mvar(cls, MVarKind::Synthetic, Origin::Instance, span);
            self.inst_problems.push(InstProblem { mvar: inst.as_mvar().expect("mvar"), span });
            return Ok(Some(Expr::apps(Expr::cnst(decide, Vec::new()), [e.clone(), inst])));
        }
        Ok(None)
    }

    fn mismatch(&mut self, expected: &Expr, e: &Expr, ty: &Expr, span: Span) -> ElabError {
        ElabError::new(
            span,
            format!(
                "type mismatch\n  {}\nhas type\n  {}\nbut is expected to have type\n  {}",
                self.pp(e),
                self.pp(ty),
                self.pp(expected)
            ),
        )
    }

    /// `e` is a type; returns its universe level.
    pub fn ensure_type(&mut self, e: &Expr, span: Span) -> EResult<Level> {
        let ty = self.infer(e, span)?;
        let w = self.whnf(&ty);
        if let Some(l) = w.as_sort() {
            return Ok(l.clone());
        }
        if w.get_app_fn().as_mvar().is_some() {
            let u = self.meta.mk_fresh_level_mvar();
            if self.is_def_eq(&w, &Expr::sort(u.clone()), span)? {
                return Ok(u);
            }
        }
        Err(ElabError::new(span, format!("type expected, got\n  {} : {}", self.pp(e), self.pp(&ty))))
    }

    // ------------------------------------------------------------------
    // Entry points

    /// Elaborate a type.
    pub fn elab_type(&mut self, t: &Term) -> EResult<Expr> {
        let u = self.meta.mk_fresh_level_mvar();
        let e = self.elab_term(t, Some(&Expr::sort(u)))?;
        self.ensure_type(&e, t.span)?;
        Ok(e)
    }

    /// Elaborate `t` and make sure it has the expected type, inserting
    /// implicit lambdas first, as Lean does (`useImplicitLambda`): when the
    /// expected type, put in whnf, starts with an implicit or instance-implicit
    /// binder (not a strict-implicit one), the leading non-explicit binders
    /// are introduced as locals and `t` is elaborated against the rest. `@f`,
    /// `@f a`, a `fun` with an implicit binder, `_`, `?m`, `by`, a type
    /// ascription and `no_implicit_lambda% t` block it.
    pub fn elab_term_ensuring(&mut self, t: &Term, expected: Option<&Expr>) -> EResult<Expr> {
        let Some(exp) = expected else {
            return self.elab_term(t, None);
        };
        if !blocks_implicit_lambda(t) && !self.is_untyped_local(t) {
            let w = self.whnf_forall(exp);
            if let ExprKind::Pi(_, bi, _, _) = w.kind()
                && matches!(bi, BinderInfo::Implicit | BinderInfo::InstImplicit)
            {
                return self.elab_implicit_lambda(t, &w);
            }
        }
        let e = self.elab_term(t, Some(exp))?;
        self.ensure_has_type_coe(exp, &e, t.span)
    }

    /// Lean's `whnfForall`: the whnf of `e` if that is a `Pi`, else `e`
    /// (with its metavariables instantiated).
    fn whnf_forall(&mut self, e: &Expr) -> Expr {
        let e = self.instantiate(e);
        if matches!(e.kind(), ExprKind::Pi(..)) {
            return e;
        }
        let w = self.meta.whnf(&e);
        if matches!(w.kind(), ExprKind::Pi(..)) { w } else { e }
    }

    /// `t` is a local whose type is still a metavariable application: adding
    /// implicit lambdas around it would make its type unassignable (the new
    /// locals are not in the metavariable's scope), so Lean does not.
    fn is_untyped_local(&mut self, t: &Term) -> bool {
        let TermKind::Ident { name, univs: None } = &t.kind else {
            return false;
        };
        let [first] = name.parts.as_slice() else {
            return false;
        };
        let nm = Name::anon().str(first);
        let Some(ty) = self.meta.lctx().decls().iter().rev().find(|d| d.name == nm).map(|d| d.ty.clone()) else {
            return false;
        };
        let ty = self.instantiate(&ty);
        matches!(ty.get_app_fn().kind(), ExprKind::MVar(_))
    }

    fn elab_implicit_lambda(&mut self, t: &Term, ty: &Expr) -> EResult<Expr> {
        let len = self.meta.num_locals();
        let mut xs = Vec::new();
        let mut cur = ty.clone();
        loop {
            let w = self.whnf_forall(&cur);
            match w.kind() {
                ExprKind::Pi(n, bi, d, b) if *bi != BinderInfo::Default => {
                    let x = self.meta.push_local(n.clone(), *bi, d.clone());
                    cur = b.instantiate1(&x);
                    xs.push(x);
                }
                _ => {
                    cur = w;
                    break;
                }
            }
        }
        // As in Lean, only a type mismatch of the whole body mentions the
        // introduced locals.
        let r = self
            .elab_term(t, Some(&cur))
            .and_then(|body| self.ensure_has_type_coe(&cur, &body, t.span))
            .map_err(|e| {
                if e.span == t.span && e.msg.starts_with("type mismatch") {
                    self.decorate_implicit_lambda_error(e, &xs)
                } else {
                    e
                }
            })
            .and_then(|body| self.meta.mk_lambda_fvars(&xs, &body).map_err(|e| self.merr(t.span, e)));
        self.meta.pop_locals_to(len);
        r
    }

    /// Lean's `decorateErrorMessageWithLambdaImplicitVars`.
    fn decorate_implicit_lambda_error(&mut self, mut e: ElabError, xs: &[Expr]) -> ElabError {
        if xs.is_empty() {
            return e;
        }
        let mut msg = std::mem::take(&mut e.msg);
        msg.push_str("\nthe following variables have been introduced by the implicit lambda feature");
        for x in xs {
            let ty = self.meta.infer_type(x).map(|ty| self.pp(&ty)).unwrap_or_default();
            msg.push_str(&format!("\n  {} : {}", self.pp(x), ty));
        }
        msg.push_str("\nyou can disable implicit lambdas using `@` or writing a lambda expression with `{}` or `[]` binder annotations.");
        e.msg = msg;
        e
    }

    /// Elaborate `t` (the result may not have the expected type yet; use
    /// [`Elab::elab_term_ensuring`] for that).
    pub fn elab_term(&mut self, t: &Term, expected: Option<&Expr>) -> EResult<Expr> {
        if self.depth > MAX_DEPTH {
            return Err(ElabError::new(t.span, "term is nested too deeply"));
        }
        self.depth += 1;
        let r = self.elab_term_core(t, expected);
        self.depth -= 1;
        r
    }

    /// Elaborate, recording the error and returning a placeholder
    /// metavariable on failure (so elaboration can go on and report more).
    pub fn elab_term_recover(&mut self, t: &Term, expected: Option<&Expr>) -> Expr {
        match self.elab_term_ensuring(t, expected) {
            Ok(e) => e,
            Err(err) => {
                self.report(err);
                let ty = match expected {
                    Some(e) => e.clone(),
                    None => self.fresh_type(),
                };
                self.new_mvar(ty, MVarKind::SyntheticOpaque, Origin::Error, t.span)
            }
        }
    }

    fn elab_term_core(&mut self, t: &Term, expected: Option<&Expr>) -> EResult<Expr> {
        let span = t.span;
        match &t.kind {
            TermKind::Ident { name, .. } => {
                if name.parts.len() == 1
                    && let Some(i) = self.ctx.syn_aliases.iter().rposition(|a| a.name == name.parts[0])
                {
                    return self.elab_syn_alias(i, expected);
                }
                self.elab_app(t, t, Vec::new(), Vec::new(), expected)
            }
            TermKind::Explicit(inner) if matches!(inner.kind, TermKind::Fun { .. }) => self.elab_term(inner, expected),
            TermKind::NoImplicitLambda(inner) => self.elab_term(inner, expected),
            TermKind::DotIdent(_) | TermKind::Explicit(_) | TermKind::Proj { .. } => {
                self.elab_app(t, t, Vec::new(), Vec::new(), expected)
            }
            TermKind::App { func, args } => {
                let (pos, named) = split_args(args);
                self.elab_app(t, func, pos, named, expected)
            }
            TermKind::PipeProj { term, field, args } => {
                let base = self.elab_term(term, None)?;
                let (pos, named) = split_args(args);
                let fname = field.parts.join(".");
                let fields = match fname.parse::<u32>() {
                    Ok(i) => vec![crate::app::FieldLV::Index(i, field.span)],
                    Err(_) => vec![crate::app::FieldLV::Name(fname, field.span)],
                };
                self.elab_field_chain(base, &fields, pos, named, expected, span)
            }
            TermKind::Num(s) => self.elab_num(t, s, expected),
            TermKind::Str(s) => self.elab_str_lit(s, span),
            TermKind::Char(c) => self.elab_char_lit(*c, span),
            TermKind::Hole => {
                let ty = match expected {
                    Some(e) => e.clone(),
                    None => self.fresh_type(),
                };
                Ok(self.new_mvar(ty, MVarKind::Natural, Origin::Hole, span))
            }
            TermKind::SyntheticHole(n) => {
                let ty = match expected {
                    Some(e) => e.clone(),
                    None => self.fresh_type(),
                };
                let m = match n {
                    Some(n) => self.meta.mk_fresh_expr_mvar_named(ty, MVarKind::SyntheticOpaque, kname(n)),
                    None => self.meta.mk_fresh_expr_mvar(ty, MVarKind::SyntheticOpaque),
                };
                self.origins.push((m.as_mvar().expect("mvar"), span, Origin::SyntheticHole));
                Ok(m)
            }
            TermKind::Sorry => Err(ElabError::new(span, "`sorry` is not supported (there is no `sorryAx` axiom)")),
            TermKind::Cdot => match self.ctx.cdots.iter().find(|(s, _)| *s == span) {
                Some((_, x)) => Ok(x.clone()),
                None => Err(ElabError::new(span, "invalid occurrence of `·` notation")),
            },
            TermKind::Sort { kind, level, star } => self.elab_sort(*kind, level.as_ref(), *star),
            TermKind::Binop { op, lhs, rhs } => {
                self.elab_notation(t, NotationKey::Binop(op.clone()), vec![lhs, rhs], expected)
            }
            TermKind::Prefix { op, arg } if op == "↑" => {
                // `↑e`: elaborate `e` on its own, then coerce to the expected type.
                let e = self.elab_term(arg, None)?;
                match expected {
                    Some(exp) => self.ensure_has_type_coe(exp, &e, t.span),
                    None => Ok(e),
                }
            }
            TermKind::Prefix { op, arg } => self.elab_notation(t, NotationKey::Prefix(op.clone()), vec![arg], expected),
            TermKind::Postfix { op, arg } => {
                self.elab_notation(t, NotationKey::Postfix(op.clone()), vec![arg], expected)
            }
            TermKind::Mixfix { parts } => {
                let atoms: Vec<String> = parts
                    .iter()
                    .filter_map(|p| match p {
                        MixPart::Atom(a) => Some(a.clone()),
                        MixPart::Arg(_) => None,
                    })
                    .collect();
                let args: Vec<&Term> = parts
                    .iter()
                    .filter_map(|p| match p {
                        MixPart::Arg(a) => Some(a),
                        MixPart::Atom(_) => None,
                    })
                    .collect();
                self.elab_notation(t, NotationKey::Mixfix(atoms), args, expected)
            }
            TermKind::Arrow { dom, cod } => {
                let d = self.elab_type(dom)?;
                let c = self.elab_type(cod)?;
                Ok(Expr::pi(Name::from("a"), BinderInfo::Default, d, c))
            }
            TermKind::Pi { binders, body, .. } => self.elab_pi(binders, body),
            TermKind::Exists { binders, body } => self.elab_exists(binders, body, span),
            TermKind::Fun { binders, body } => self.elab_fun(t, binders, body, expected),
            TermKind::FunMatch { alts } => self.elab_fun_match(t, alts, expected),
            TermKind::Let { decl, body } => self.elab_let(decl, body, expected, false),
            TermKind::Have { decl, body } => self.elab_let(decl, body, expected, true),
            TermKind::Show { ty, from } => {
                let ty_e = self.elab_type(ty)?;
                if let Some(exp) = expected {
                    // Unify early so the body sees a fully known type.
                    let _ = self.is_def_eq(&ty_e, exp, span)?;
                }
                match from {
                    ShowFrom::From(e) => self.elab_term_ensuring(e, Some(&ty_e)),
                    ShowFrom::By(tacs) => Ok(self.elab_by(tacs, Some(&ty_e), span)),
                    ShowFrom::None => Err(ElabError::new(span, "`show T` needs `from e` or `by tac` in a term")),
                }
            }
            TermKind::If { hyp, cond, then_branch, else_branch } => {
                self.elab_if(t, hyp.as_ref(), cond, then_branch, else_branch, expected)
            }
            TermKind::Match { motive: Some(_), .. } => {
                Err(ElabError::new(span, "`match (motive := …)` is not supported yet"))
            }
            TermKind::Match { motive: None, discrs, alts } => self.elab_match(t, discrs, alts, expected),
            TermKind::IfLet { pat, val, then_branch, else_branch } => {
                // `if let p := v then a else b` is `match v with | p => a | _ => b`.
                let m = Term::new(
                    TermKind::Match {
                        motive: None,
                        discrs: vec![syntax::Discr { hyp: None, term: (**val).clone() }],
                        alts: vec![
                            syntax::MatchAlt { pats: vec![vec![(**pat).clone()]], rhs: (**then_branch).clone(), span: pat.span },
                            syntax::MatchAlt {
                                pats: vec![vec![Term::new(TermKind::Hole, else_branch.span)]],
                                rhs: (**else_branch).clone(),
                                span: else_branch.span,
                            },
                        ],
                    },
                    span,
                );
                self.elab_term_core(&m, expected)
            }
            TermKind::LetRec { .. } => Err(ElabError::new(span, "`let rec` is not supported yet")),
            TermKind::Do(seq) => self.elab_do(t, seq, expected),
            TermKind::NestedAction(_) => Err(ElabError::new(
                span,
                "`(← …)` must be inside a `do` block, and not under a binder (`fun`, `match` alternative, ...) within it",
            )),
            TermKind::BoundedQuant { quant, names, pred, body } => {
                // Lean's `binderPred`: `∀ x op b, p` is `∀ x, x op b → p`,
                // `∃ x op b, p` is `∃ x, x op b ∧ p`.
                let mut acc = (**body).clone();
                for n in names.iter().rev() {
                    let var = Term::new(TermKind::Ident { name: n.clone(), univs: None }, span);
                    let cond = Term::new(
                        TermKind::Binop { op: pred.op.clone(), lhs: Box::new(var), rhs: pred.bound.clone() },
                        span,
                    );
                    let binder = syntax::ast::Binder {
                        kind: syntax::ast::BinderKind::Explicit,
                        names: vec![n.clone()],
                        ty: None,
                        default: None,
                        bracketed: false,
                        span,
                    };
                    acc = match quant {
                        syntax::ast::Quantifier::Forall => Term::new(
                            TermKind::Pi {
                                binders: vec![binder],
                                body: Box::new(Term::new(TermKind::Arrow { dom: Box::new(cond), cod: Box::new(acc) }, span)),
                                style: syntax::ast::PiStyle::Forall,
                            },
                            span,
                        ),
                        syntax::ast::Quantifier::Exists => Term::new(
                            TermKind::Exists {
                                binders: vec![binder],
                                body: Box::new(Term::new(
                                    TermKind::Binop { op: "∧".into(), lhs: Box::new(cond), rhs: Box::new(acc) },
                                    span,
                                )),
                            },
                            span,
                        ),
                    };
                }
                self.elab_term_core(&acc, expected)
            }
            TermKind::SetBuilder { .. } => Err(ElabError::new(span, "set-builder notation is not supported yet")),
            TermKind::Sigma { binders, body, psigma, .. } => self.elab_sigma(binders, body, *psigma, span, expected),
            TermKind::AnonCtor(args) => self.elab_anon_ctor(t, args, expected),
            TermKind::Tuple(args) => self.elab_tuple(args, span, expected),
            TermKind::Unit => {
                let u = root_ident("Unit.unit", span);
                self.elab_app(&u, &u, Vec::new(), Vec::new(), expected)
            }
            TermKind::Paren(inner) => self.elab_paren(inner, expected),
            TermKind::Ascription { term, ty } => {
                let ty_e = self.elab_type(ty)?;
                self.elab_term_ensuring(term, Some(&ty_e))
            }
            TermKind::StructInst { base, fields } => self.elab_struct_inst(t, base.as_deref(), fields, expected),
            TermKind::Subtype { var, ty, pred } => self.elab_subtype(var, ty.as_deref(), pred, span),
            TermKind::ListLit(xs) => self.elab_list_lit(xs, span, expected),
            TermKind::Assumption(ty) => {
                let ty_e = self.elab_type(ty)?;
                let decls: Vec<_> = self.meta.lctx().decls().to_vec();
                for d in decls.iter().rev() {
                    if self.is_def_eq(&d.ty, &ty_e, span)? {
                        return Ok(d.to_expr());
                    }
                }
                Err(ElabError::new(span, format!("no hypothesis of type {} found", self.pp(&ty_e))))
            }
            TermKind::By(tacs) => Ok(self.elab_by(tacs, expected, span)),
            TermKind::Calc(c) => self.elab_calc(c, expected),
            TermKind::Error | TermKind::Missing => Err(ElabError::new(span, "")),
        }
    }

    /// `by tacs`: a synthetic-opaque goal, solved after everything else.
    pub(crate) fn elab_by(&mut self, tacs: &TacticSeq, expected: Option<&Expr>, span: Span) -> Expr {
        let ty = match expected {
            Some(e) => e.clone(),
            None => self.fresh_type(),
        };
        if self.ctx.aliases.is_empty() {
            let m = self.new_mvar(ty, MVarKind::SyntheticOpaque, Origin::Tactic, span);
            self.tactic_problems.push(TacticProblem { mvar: m.as_mvar().expect("mvar"), tactics: tacs.clone(), span });
            return m;
        }
        // Pattern variables are aliases (`matcher.rs`), resolved by the
        // term elaborator but not by the tactics, which only see the goal's
        // local context. Give the goal a context in which they are locals,
        // as in Lean: the local an alias stands for is renamed to it, or,
        // when the alias is not a local or the local's own name is still
        // in use, a `let` binds it.
        let saved = self.meta.lctx_arc();
        let lets = self.alias_locals();
        let m = self.new_mvar(ty, MVarKind::SyntheticOpaque, Origin::Tactic, span);
        self.tactic_problems.push(TacticProblem { mvar: m.as_mvar().expect("mvar"), tactics: tacs.clone(), span });
        let r = if lets.is_empty() { Ok(m.clone()) } else { self.meta.mk_lambda_fvars(&lets, &m) };
        self.meta.lctx = saved;
        r.unwrap_or(m)
    }

    /// Put the visible pattern-variable aliases into the local context (see
    /// `elab_by`). Returns the `let`-bound locals pushed.
    fn alias_locals(&mut self) -> Vec<Expr> {
        // The visible aliases: the last one of each name.
        let mut vis: Vec<(Name, Expr)> = Vec::new();
        for (s, _, _) in self.ctx.aliases.clone().iter().rev() {
            let n = Name::from(s.as_str());
            if vis.iter().any(|(m, _)| *m == n) {
                continue;
            }
            // Shadowed by a later local: nothing to do for this name.
            let Some(e) = self.visible_alias(s, &n) else { continue };
            vis.push((n, self.instantiate(&e)));
        }
        vis.reverse();
        let lctx = self.meta.lctx_arc();
        let in_scope = |e: &Expr| {
            let mut ok = true;
            e.for_each(&mut |s, _| {
                if let Some(x) = s.as_fvar()
                    && !lctx.contains(x)
                {
                    ok = false;
                }
                ok
            });
            ok
        };
        vis.retain(|(_, e)| in_scope(e));
        let names: Vec<Name> = vis.iter().map(|(n, _)| n.clone()).collect();
        // Can `name` (of the local `x`) be written to mean `x` here?
        let accessible = |x: kernel::FVarId, name: &Name| {
            !name.to_string().contains('✝')
                && !names.contains(name)
                && lctx.decls().iter().rev().find(|d| d.name == *name).is_some_and(|d| d.fvar == x)
        };
        let mut new = (*lctx).clone();
        // An alias hides the locals of the same name (aliases are resolved
        // first), unless it stands for them.
        for d in lctx.decls() {
            if vis.iter().any(|(n, e)| *n == d.name && e.as_fvar() != Some(d.fvar)) {
                new.set_name(d.fvar, Name::from(format!("{}✝", d.name).as_str()));
            }
        }
        let mut renamed = Vec::new();
        let mut pending = Vec::new();
        for (n, e) in vis {
            match e.as_fvar().and_then(|x| lctx.get(x)) {
                Some(d) if d.name == n => {}
                Some(d) if !renamed.contains(&d.fvar) && !accessible(d.fvar, &d.name) => {
                    new.set_name(d.fvar, n);
                    renamed.push(d.fvar);
                }
                _ => pending.push((n, e)),
            }
        }
        self.meta.lctx = Arc::new(new);
        let mut lets = Vec::new();
        for (n, e) in pending {
            let Ok(ty) = self.meta.infer_type(&e) else { continue };
            lets.push(self.meta.push_let(n, ty, e));
        }
        lets
    }

    /// Wait for the expected type: a synthetic-opaque metavariable stands
    /// for `t` until it is elaborated in `synth.rs`.
    pub(crate) fn postpone(&mut self, t: &Term, expected: &Expr) -> Expr {
        let m = self.new_mvar(expected.clone(), MVarKind::SyntheticOpaque, Origin::Postponed, t.span);
        self.postponed.push(Postponed {
            mvar: m.as_mvar().expect("mvar"),
            term: t.clone(),
            expected: expected.clone(),
            lctx: self.meta.lctx_arc(),
            ctx: self.ctx.clone(),
        });
        m
    }

    /// Is `e` (instantiated, after whnf) headed by an unassigned
    /// metavariable?
    pub(crate) fn is_stuck_type(&mut self, e: &Expr) -> bool {
        let w = self.whnf(e);
        match w.get_app_fn().as_mvar() {
            Some(m) => !self.meta.mctx.is_assigned(m),
            None => false,
        }
    }

    fn elab_syn_alias(&mut self, i: usize, expected: Option<&Expr>) -> EResult<Expr> {
        let a = self.ctx.syn_aliases[i].clone();
        let saved = std::mem::replace(&mut self.ctx, (*a.outer).clone());
        // Keep the pattern aliases and cdots introduced since (they are
        // locals of the current context), but not notation variables.
        self.ctx.aliases = saved.aliases.clone();
        self.ctx.cdots = saved.cdots.clone();
        let r = self.elab_term(&a.term, expected);
        self.ctx = saved;
        r
    }

    // ------------------------------------------------------------------
    // Universes and sorts

    pub fn elab_level(&mut self, l: &syntax::Level) -> EResult<Level> {
        use syntax::LevelKind as L;
        Ok(match &l.kind {
            L::Num(n) => {
                if *n > 10_000 {
                    return Err(ElabError::new(l.span, "universe level too large"));
                }
                Level::of_nat(*n as u32)
            }
            L::Param(s) => {
                let n = Name::anon().str(s);
                if self.level_names.contains(&n) {
                    Level::param(n)
                } else if self.st.scope().universes.contains(&n) || self.auto_bound_levels {
                    self.level_names.push(n.clone());
                    Level::param(n)
                } else {
                    return Err(ElabError::new(l.span, format!("unknown universe level `{s}`")));
                }
            }
            L::Add(b, k) => {
                if *k > 10_000 {
                    return Err(ElabError::new(l.span, "universe level too large"));
                }
                let mut r = self.elab_level(b)?;
                for _ in 0..*k {
                    r = r.succ();
                }
                r
            }
            L::Max(ls) | L::IMax(ls) => {
                let is_max = matches!(l.kind, L::Max(_));
                let mut v = Vec::new();
                for x in ls {
                    v.push(self.elab_level(x)?);
                }
                let Some(last) = v.pop() else {
                    return Err(ElabError::new(l.span, "empty max"));
                };
                v.into_iter().rev().fold(
                    last,
                    |acc, x| {
                        if is_max { Level::max(&x, &acc) } else { Level::imax(&x, &acc) }
                    },
                )
            }
            L::Hole => self.meta.mk_fresh_level_mvar(),
            L::Paren(x) => self.elab_level(x)?,
            L::Missing => return Err(ElabError::new(l.span, "")),
        })
    }

    fn elab_sort(&mut self, kind: SortKind, level: Option<&syntax::Level>, star: bool) -> EResult<Expr> {
        Ok(match kind {
            SortKind::Prop => Expr::prop(),
            SortKind::Sort => match level {
                Some(l) => Expr::sort(self.elab_level(l)?),
                None if star => Expr::sort(self.meta.mk_fresh_level_mvar()),
                None => Expr::prop(),
            },
            SortKind::Type => match level {
                Some(l) => Expr::sort(self.elab_level(l)?.succ()),
                None if star => Expr::sort(self.meta.mk_fresh_level_mvar().succ()),
                None => Expr::sort(Level::one()),
            },
        })
    }

    // ------------------------------------------------------------------
    // Numerals

    fn elab_num(&mut self, t: &Term, s: &str, expected: Option<&Expr>) -> EResult<Expr> {
        let n = parse_num(s).ok_or_else(|| ElabError::new(t.span, format!("invalid numeral `{s}`")))?;
        if !self.env().extensions().nat {
            return Err(ElabError::new(t.span, "numerals need `Nat` (with constructors `Nat.zero`, `Nat.succ`)"));
        }
        let lit = Expr::nat_lit(n);
        let nat = Expr::cnst(Name::from("Nat"), Vec::<Level>::new());
        let Some(exp) = expected else { return Ok(lit) };
        let w = self.whnf(exp);
        if w == nat {
            return Ok(lit);
        }
        if let Some(m) = w.get_app_fn().as_mvar()
            && !self.meta.mctx.is_assigned(m)
        {
            if self.may_postpone {
                return Ok(self.postpone(t, exp));
            }
            if self.is_def_eq(exp, &nat, t.span)? {
                return Ok(lit);
            }
        }
        // `@OfNat.ofNat T n ?inst`.
        let ofnat = Name::from_dotted("OfNat.ofNat");
        if self.env().get(&ofnat).is_none() {
            return Err(ElabError::new(
                t.span,
                format!("numerals are only supported at type Nat (`OfNat` is not declared); expected type is\n  {}", self.pp(exp)),
            ));
        }
        let exp = self.instantiate(exp);
        // `OfNat.{u} (α : Type u)`.
        let u = self.meta.mk_fresh_level_mvar();
        let ty = self.infer(&exp, t.span)?;
        if !self.is_def_eq(&ty, &Expr::sort(u.succ()), t.span)? {
            return Err(ElabError::new(t.span, format!("numeral at a type that is not in `Type _`\n  {}", self.pp(&exp))));
        }
        let cls = Expr::apps(Expr::cnst(Name::from("OfNat"), vec![u.clone()]), [exp.clone(), lit.clone()]);
        let inst = self.new_mvar(cls, MVarKind::Synthetic, Origin::Instance, t.span);
        self.inst_problems.push(InstProblem { mvar: inst.as_mvar().expect("mvar"), span: t.span });
        Ok(Expr::apps(Expr::cnst(ofnat, vec![u]), [exp, lit, inst]))
    }

    // ------------------------------------------------------------------
    // Notation

    fn elab_notation(
        &mut self,
        t: &Term,
        key: NotationKey,
        operands: Vec<&Term>,
        expected: Option<&Expr>,
    ) -> EResult<Expr> {
        let span = t.span;
        if key == NotationKey::Binop("▸".into()) && operands.len() == 2 {
            if self.may_postpone
                && let Some(e) = expected
                && self.is_stuck_type(e)
            {
                return Ok(self.postpone(t, e));
            }
            return self.elab_subst(t, operands[0], operands[1], expected);
        }
        let Some(exp) = self.st.notations.get(&key).cloned() else {
            let op = match &key {
                NotationKey::Binop(o) | NotationKey::Prefix(o) | NotationKey::Postfix(o) => o.clone(),
                NotationKey::Mixfix(a) => a.join(" "),
            };
            return Err(ElabError::new(span, format!("unknown notation `{op}`")));
        };
        match exp {
            Expansion::Const(ref c) | Expansion::ConstFlip(ref c) => {
                let flip = matches!(exp, Expansion::ConstFlip(_));
                let c = c.clone();
                let head = root_ident(&c, span);
                if self.resolve_global(&Name::from_dotted(&c)).is_none() {
                    return Err(ElabError::new(span, format!("notation needs `{c}`, which is not declared")));
                }
                let mut args: Vec<AppArg> = operands.iter().map(|o| AppArg::Stx(o)).collect();
                if flip {
                    args.reverse();
                }
                self.elab_app(t, &head, args, Vec::new(), expected)
            }
            Expansion::BinOp(_) | Expansion::RightAct(_) => self.elab_op_tree(t, expected),
            Expansion::BinRel(ref c) | Expansion::BinRelFlip(ref c) => {
                let flip = matches!(exp, Expansion::BinRelFlip(_));
                let (a, b) = if flip { (operands[1], operands[0]) } else { (operands[0], operands[1]) };
                self.elab_binrel(t, c, a, b, expected)
            }
            Expansion::Fun(f) => {
                let args: Vec<AppArg> = operands.iter().map(|o| AppArg::Stx(o)).collect();
                self.elab_app(t, &f, args, Vec::new(), expected)
            }
            Expansion::Macro { vars, rhs } => {
                if vars.len() != operands.len() {
                    return Err(ElabError::new(span, "notation arity mismatch"));
                }
                let outer = Box::new(self.ctx.clone());
                let n = self.ctx.syn_aliases.len();
                for (v, o) in vars.iter().zip(&operands) {
                    self.ctx.syn_aliases.push(SynAlias { name: v.clone(), term: (*o).clone(), outer: outer.clone() });
                }
                let r = self.elab_term(&rhs, expected);
                self.ctx.syn_aliases.truncate(n);
                r
            }
            Expansion::ApplyLeft | Expansion::ApplyRight => {
                let (f, a) = if matches!(exp, Expansion::ApplyLeft) {
                    (operands[0], operands[1])
                } else {
                    (operands[1], operands[0])
                };
                self.elab_app(t, f, vec![AppArg::Stx(a)], Vec::new(), expected)
            }
        }
    }

    // ------------------------------------------------------------------
    // `if`

    /// `if c then a else b` is `@ite α c _ a b`; `if h : c then a else b`
    /// is `@dite α c _ (fun h => a) (fun h => b)` (Lean's `Init.Core`). A
    /// `Bool` condition is coerced to `c = true`.
    fn elab_if(
        &mut self,
        t: &Term,
        hyp: Option<&syntax::Name>,
        cond: &Term,
        then_b: &Term,
        else_b: &Term,
        expected: Option<&Expr>,
    ) -> EResult<Expr> {
        let span = t.span;
        let head = if hyp.is_some() { "dite" } else { "ite" };
        if self.env().get(&Name::from(head)).is_none() {
            return Err(ElabError::new(span, format!("`if` needs `{head}`, which is not declared")));
        }
        let c = self.elab_term_ensuring(cond, Some(&Expr::prop()))?;
        let cls = Expr::app(Expr::cnst(Name::from("Decidable"), Vec::new()), c.clone());
        let inst = self.new_mvar(cls, MVarKind::Synthetic, Origin::Instance, cond.span);
        self.inst_problems.push(InstProblem { mvar: inst.as_mvar().expect("mvar"), span: cond.span });
        let ty = match expected {
            Some(e) => self.instantiate(e),
            None => self.fresh_type(),
        };
        let u = self.get_level(&ty, span)?;
        let (a, b) = match hyp {
            None => {
                let a = self.elab_term_ensuring(then_b, Some(&ty))?;
                let b = self.elab_term_ensuring(else_b, Some(&ty))?;
                (a, b)
            }
            Some(h) => {
                let not_c = Expr::app(Expr::cnst(Name::from("Not"), Vec::new()), c.clone());
                let branch = |el: &mut Self, hty: Expr, body: &Term| -> EResult<Expr> {
                    let len = el.meta.num_locals();
                    let x = el.meta.push_local(kname(h), BinderInfo::Default, hty);
                    let r = el.elab_term_ensuring(body, Some(&ty));
                    let r = r.and_then(|v| el.meta.mk_lambda_fvars(&[x], &v).map_err(|e| el.merr(body.span, e)));
                    el.meta.pop_locals_to(len);
                    r
                };
                let a = branch(self, c.clone(), then_b)?;
                let b = branch(self, not_c, else_b)?;
                (a, b)
            }
        };
        Ok(Expr::apps(Expr::cnst(Name::from(head), vec![u]), [ty, c, inst, a, b]))
    }

    // ------------------------------------------------------------------
    // Operator trees (Lean's `binop%` / `binrel%` / `rightact%`)
    //
    // The leaves of a tree of binary operators (`a + b * 2`) are elaborated
    // first, without propagating the expected type; then the "maximal" known
    // leaf type (or the expected type) is unified with the leaves whose type
    // is still unknown (numerals), and the operator applications are built
    // bottom-up. So `x + 1` with `x : BitVec 64` elaborates `1` at
    // `BitVec 64`, and `2 + 3 = 5` defaults all numerals to `Nat` together.
    // The only coercion is `Nat → Int` (Lean's `NatCast`): when the leaf
    // types are `Nat` and `Int`, the maximal type is `Int` and the `Nat`
    // leaves are wrapped in `Int.ofNat`, so `↑n + x` and `n + x` (with
    // `x : Int`) elaborate as in Lean. Other leaves with different known
    // types are left to instance resolution (`HAdd Nat Bool ?γ`).

    fn op_tree(&mut self, t: &Term, leaves: &mut Vec<Expr>) -> EResult<OpTree> {
        match &t.kind {
            TermKind::Binop { op, lhs, rhs } => {
                match self.st.notations.get(&NotationKey::Binop(op.clone())).cloned() {
                    Some(Expansion::BinOp(c)) => {
                        let l = self.op_tree(lhs, leaves)?;
                        let r = self.op_tree(rhs, leaves)?;
                        return Ok(OpTree::Node(c, Box::new(l), Box::new(r), t.span));
                    }
                    Some(Expansion::RightAct(c)) => {
                        let l = self.op_tree(lhs, leaves)?;
                        let r = self.op_leaf(rhs)?;
                        return Ok(OpTree::Node(c, Box::new(l), Box::new(OpTree::Leaf(r)), t.span));
                    }
                    _ => {}
                }
            }
            TermKind::Paren(inner) if !has_cdot(inner) => return self.op_tree(inner, leaves),
            _ => {}
        }
        let e = self.op_leaf(t)?;
        leaves.push(e.clone());
        Ok(OpTree::Leaf(e))
    }

    /// A leaf: elaborated against a fresh type, so numerals wait for the
    /// type of the tree.
    fn op_leaf(&mut self, t: &Term) -> EResult<Expr> {
        let ty = self.fresh_type();
        self.elab_term_ensuring(t, Some(&ty))
    }

    /// Unify the unknown leaf types with the maximal known one; returns
    /// the leaves to coerce (`Nat` leaves of an `Int` tree).
    fn op_unify_leaves(&mut self, leaves: &[Expr], expected: Option<&Expr>, span: Span) -> EResult<Vec<(Expr, Expr)>> {
        let nat = Expr::cnst(Name::from("Nat"), Vec::new());
        let int = Expr::cnst(Name::from("Int"), Vec::new());
        let int_of_nat = Name::from_dotted("Int.ofNat");
        let coercible = self.env().contains(&int_of_nat);
        let mut nat_leaves = Vec::new();
        let mut max: Option<Expr> = None;
        if let Some(e) = expected {
            let e = self.instantiate(e);
            if !e.get_app_fn().as_mvar().is_some() {
                max = Some(e);
            }
        }
        let mut unknown = Vec::new();
        for l in leaves {
            let ty = self.infer(l, span)?;
            let ty = self.instantiate(&ty);
            if ty.get_app_fn().as_mvar().is_some() {
                unknown.push(ty);
                continue;
            }
            if coercible && ty == nat {
                nat_leaves.push(l.clone());
            }
            match &max {
                None => max = Some(ty),
                Some(m) => {
                    if coercible && ((*m == int && ty == nat) || (*m == nat && ty == int)) {
                        max = Some(int.clone());
                        continue;
                    }
                    let cp = self.meta.mctx.save();
                    let m = m.clone();
                    if !self.meta.is_def_eq(&m, &ty).unwrap_or(false) {
                        // Uncomparable types: no unification at all.
                        self.meta.mctx.restore(cp);
                        return Ok(Vec::new());
                    }
                }
            }
        }
        let coerce: Vec<(Expr, Expr)> = if max.as_ref() == Some(&int) {
            nat_leaves.into_iter().map(|l| (l.clone(), Expr::app(Expr::cnst(int_of_nat.clone(), Vec::new()), l))).collect()
        } else {
            Vec::new()
        };
        if let Some(m) = max
            && !unknown.is_empty()
        {
            for u in unknown {
                let cp = self.meta.mctx.save();
                if !self.meta.is_def_eq(&u, &m).unwrap_or(false) {
                    self.meta.mctx.restore(cp);
                }
            }
            // The numerals waiting for their type can now be elaborated.
            if self.may_postpone {
                self.resume_postponed(false)?;
            }
        }
        Ok(coerce)
    }

    fn op_build(&mut self, t: &OpTree, coerce: &[(Expr, Expr)]) -> EResult<Expr> {
        match t {
            OpTree::Leaf(e) => Ok(coerce.iter().find(|(l, _)| l == e).map_or_else(|| e.clone(), |(_, c)| c.clone())),
            OpTree::Node(c, l, r, span) => {
                let l = self.op_build(l, coerce)?;
                let r = self.op_build(r, coerce)?;
                self.op_apply(c, l, r, *span, None)
            }
        }
    }

    fn op_apply(&mut self, c: &str, l: Expr, r: Expr, span: Span, expected: Option<&Expr>) -> EResult<Expr> {
        if self.resolve_global(&Name::from_dotted(c)).is_none() {
            return Err(ElabError::new(span, format!("notation needs `{c}`, which is not declared")));
        }
        let head = root_ident(c, span);
        let fake = Term::new(TermKind::Hole, span);
        self.elab_app(&fake, &head, vec![AppArg::Val(l, span), AppArg::Val(r, span)], Vec::new(), expected)
    }

    fn elab_op_tree(&mut self, t: &Term, expected: Option<&Expr>) -> EResult<Expr> {
        let mut leaves = Vec::new();
        let tree = self.op_tree(t, &mut leaves)?;
        let coerce = self.op_unify_leaves(&leaves, expected, t.span)?;
        let OpTree::Node(c, l, r, span) = &tree else {
            return self.op_build(&tree, &coerce);
        };
        let l = self.op_build(l, &coerce)?;
        let r = self.op_build(r, &coerce)?;
        self.op_apply(c, l, r, *span, expected)
    }

    fn elab_binrel(&mut self, t: &Term, c: &str, a: &Term, b: &Term, expected: Option<&Expr>) -> EResult<Expr> {
        let mut leaves = Vec::new();
        let ta = self.op_tree(a, &mut leaves)?;
        let tb = self.op_tree(b, &mut leaves)?;
        let coerce = self.op_unify_leaves(&leaves, None, t.span)?;
        let ea = self.op_build(&ta, &coerce)?;
        let eb = self.op_build(&tb, &coerce)?;
        self.op_apply(c, ea, eb, t.span, expected)
    }

    // ------------------------------------------------------------------
    // Parentheses and `·`

    fn elab_paren(&mut self, inner: &Term, expected: Option<&Expr>) -> EResult<Expr> {
        let mut spans = Vec::new();
        collect_cdots(inner, &mut spans);
        if spans.is_empty() {
            return self.elab_term(inner, expected);
        }
        // `(f · x)` is `fun a => f a x`.
        let len = self.meta.num_locals();
        let saved = self.ctx.cdots.len();
        let mut xs = Vec::new();
        let mut exp = expected.map(|e| self.instantiate(e));
        for (i, s) in spans.iter().enumerate() {
            let dom = match exp.as_ref().map(|e| self.whnf(e)) {
                Some(w) if w.is_pi() => {
                    let ExprKind::Pi(_, _, d, _) = w.kind() else { unreachable!() };
                    let d = d.clone();
                    exp = Some(w);
                    d
                }
                _ => {
                    exp = None;
                    self.fresh_type()
                }
            };
            let x = self.meta.push_local(Name::from(format!("x{}", i + 1).as_str()), BinderInfo::Default, dom);
            if let Some(w) = &exp {
                let ExprKind::Pi(_, _, _, b) = w.kind() else { unreachable!() };
                exp = Some(b.instantiate1(&x));
            }
            self.ctx.cdots.push((*s, x.clone()));
            xs.push(x);
        }
        let r = self
            .elab_term_ensuring(inner, exp.as_ref())
            .and_then(|b| self.meta.mk_lambda_fvars(&xs, &b).map_err(|e| self.merr(inner.span, e)));
        self.ctx.cdots.truncate(saved);
        self.meta.pop_locals_to(len);
        r
    }

    // ------------------------------------------------------------------
    // Constructors

    fn elab_anon_ctor(&mut self, t: &Term, args: &[Term], expected: Option<&Expr>) -> EResult<Expr> {
        let span = t.span;
        let Some(exp) = expected else {
            return Err(ElabError::new(span, "invalid constructor ⟨...⟩, expected type must be known"));
        };
        let w = self.whnf(exp);
        if let Some(m) = w.get_app_fn().as_mvar()
            && !self.meta.mctx.is_assigned(m)
        {
            if self.may_postpone {
                return Ok(self.postpone(t, exp));
            }
            return Err(ElabError::new(span, "invalid constructor ⟨...⟩, expected type must be known"));
        }
        let env = self.env();
        let ind = w.get_app_fn().as_const().and_then(|(n, _)| match env.get(n) {
            Some(ConstantInfo::Inductive(iv)) if iv.ctors.len() == 1 => Some(iv),
            _ => None,
        });
        let Some(iv) = ind else {
            return Err(ElabError::new(
                span,
                format!(
                    "invalid constructor ⟨...⟩, expected type must be an inductive type with only one constructor\n  {}",
                    self.pp(exp)
                ),
            ));
        };
        let ctor = iv.ctors[0].clone();
        let nexplicit = explicit_fields(env, &ctor, iv.nparams as usize);
        let ctor_term = root_ident(&ctor.to_string(), span);
        if args.len() > nexplicit && nexplicit >= 1 {
            let rest = &args[nexplicit - 1..];
            let rspan = rest[0].span.to(rest[rest.len() - 1].span);
            let nested = Term::new(TermKind::AnonCtor(rest.to_vec()), rspan);
            let mut pos: Vec<AppArg> = args[..nexplicit - 1].iter().map(AppArg::Stx).collect();
            pos.push(AppArg::Stx(&nested));
            return self.elab_app(t, &ctor_term, pos, Vec::new(), expected);
        }
        if args.len() < nexplicit {
            return Err(ElabError::new(
                span,
                format!(
                    "invalid constructor ⟨...⟩, insufficient number of arguments: `{ctor}` has {nexplicit} explicit fields"
                ),
            ));
        }
        let pos: Vec<AppArg> = args.iter().map(AppArg::Stx).collect();
        self.elab_app(t, &ctor_term, pos, Vec::new(), expected)
    }

    // ------------------------------------------------------------------
    // String and character literals (DESIGN.md §9b)

    /// `Char.mk c (@Eq.refl.{1} Bool Bool.true)`: the proof of
    /// `Nat.isValidChar c` for a Unicode scalar value `c`.
    fn char_expr(c: char) -> Expr {
        let boolean = Expr::cnst(Name::from("Bool"), Vec::<Level>::new());
        let tt = Expr::cnst(Name::from_dotted("Bool.true"), Vec::<Level>::new());
        let refl = Expr::apps(Expr::cnst(Name::from_dotted("Eq.refl"), vec![Level::one()]), [boolean, tt]);
        Expr::apps(
            Expr::cnst(Name::from_dotted("Char.mk"), Vec::<Level>::new()),
            [Expr::nat_lit(BigUint::from(c as u32)), refl],
        )
    }

    fn check_char_decls(&self, what: &str, span: Span, extra: &[&str]) -> EResult<()> {
        for c in ["Nat", "Bool.true", "Eq.refl", "Char.mk"].iter().chain(extra) {
            if !self.env().contains(&Name::from_dotted(c)) {
                return Err(ElabError::new(span, format!("{what} need `{c}`, which is not declared (it is in the Prelude)")));
            }
        }
        Ok(())
    }

    /// `'c'` is `Char.mk c (Eq.refl true)`.
    fn elab_char_lit(&mut self, c: char, span: Span) -> EResult<Expr> {
        self.check_char_decls("character literals", span, &[])?;
        Ok(Self::char_expr(c))
    }

    /// `"s"` is `String.mk [Char.mk c₁ (Eq.refl true), …]`, the expansion
    /// the kernel gives its string literals (DESIGN.md §9b), written out so
    /// that both checkers replay it without string-literal support.
    fn elab_str_lit(&mut self, s: &str, span: Span) -> EResult<Expr> {
        self.check_char_decls("string literals", span, &["String.mk", "List.cons", "List.nil"])?;
        let char_ty = Expr::cnst(Name::from("Char"), Vec::<Level>::new());
        let mut acc = Expr::app(Expr::cnst(Name::from_dotted("List.nil"), vec![Level::zero()]), char_ty.clone());
        for c in s.chars().rev() {
            acc = Expr::apps(
                Expr::cnst(Name::from_dotted("List.cons"), vec![Level::zero()]),
                [char_ty.clone(), Self::char_expr(c), acc],
            );
        }
        Ok(Expr::app(Expr::cnst(Name::from_dotted("String.mk"), Vec::<Level>::new()), acc))
    }

    // ------------------------------------------------------------------
    // `Σ x, B` / `(x : A) × B`

    /// `Σ x y, B` is `Sigma fun x => Sigma fun y => B` (`PSigma` for `Σ'` /
    /// `×'`).
    fn elab_sigma(
        &mut self,
        binders: &[syntax::ast::Binder],
        body: &Term,
        psigma: bool,
        span: Span,
        expected: Option<&Expr>,
    ) -> EResult<Expr> {
        let head = if psigma { "PSigma" } else { "Sigma" };
        let mut acc = body.clone();
        for b in binders.iter().rev() {
            for n in b.names.iter().rev() {
                let binder = syntax::ast::Binder {
                    kind: BinderKind::Explicit,
                    names: vec![n.clone()],
                    ty: b.ty.clone(),
                    default: None,
                    bracketed: true,
                    span: b.span,
                };
                let lam = Term::new(
                    TermKind::Fun { binders: vec![syntax::FunBinder::Binder(binder)], body: Box::new(acc) },
                    span,
                );
                acc = Term::new(
                    TermKind::App { func: Box::new(root_ident(head, span)), args: vec![Arg::Pos(lam)] },
                    span,
                );
            }
        }
        if binders.iter().all(|b| b.names.is_empty()) {
            return Err(ElabError::new(span, "`Σ` needs at least one bound variable"));
        }
        self.elab_term(&acc, expected)
    }

    fn elab_tuple(&mut self, args: &[Term], span: Span, expected: Option<&Expr>) -> EResult<Expr> {
        if args.len() < 2 {
            return match args.first() {
                Some(a) => self.elab_term(a, expected),
                None => Err(ElabError::new(span, "empty tuple")),
            };
        }
        let head = root_ident("Prod.mk", span);
        let rest = if args.len() == 2 {
            args[1].clone()
        } else {
            Term::new(TermKind::Tuple(args[1..].to_vec()), args[1].span.to(args[args.len() - 1].span))
        };
        let whole = Term::new(TermKind::Tuple(args.to_vec()), span);
        self.elab_app(&whole, &head, vec![AppArg::Stx(&args[0]), AppArg::Stx(&rest)], Vec::new(), expected)
    }

    fn elab_list_lit(&mut self, xs: &[Term], span: Span, expected: Option<&Expr>) -> EResult<Expr> {
        // [a, b] = List.cons a (List.cons b List.nil)
        let mut acc = root_ident("List.nil", span);
        for x in xs.iter().rev() {
            acc = Term::new(
                TermKind::App {
                    func: Box::new(root_ident("List.cons", x.span)),
                    args: vec![Arg::Pos(x.clone()), Arg::Pos(acc)],
                },
                span,
            );
        }
        self.elab_term(&acc, expected)
    }

    fn elab_subtype(&mut self, var: &syntax::Name, ty: Option<&Term>, pred: &Term, span: Span) -> EResult<Expr> {
        let dom = match ty {
            Some(t) => self.elab_type(t)?,
            None => self.fresh_type(),
        };
        let x = self.meta.push_local(kname(var), BinderInfo::Default, dom.clone());
        let len = self.meta.num_locals() - 1;
        let p = self.elab_term_ensuring(pred, Some(&Expr::prop()));
        let lam =
            p.and_then(|p| self.meta.mk_lambda_fvars(std::slice::from_ref(&x), &p).map_err(|e| self.merr(span, e)));
        self.meta.pop_locals_to(len);
        let lam = lam?;
        self.mk_app_m("Subtype", vec![lam], span)
    }

    fn elab_calc(&mut self, c: &syntax::Calc, expected: Option<&Expr>) -> EResult<Expr> {
        let mut acc: Option<(Expr, Expr)> = None; // (proof, its type)
        for step in &c.steps {
            let Some(proof) = &step.proof else {
                return Err(ElabError::new(step.span, "calc: a bare first term is not supported"));
            };
            let ty = self.elab_type(&step.term)?;
            if let Some((_, prev_ty)) = &acc {
                let (prev_rhs, lhs) = match (eq_sides(&self.instantiate(prev_ty)), eq_sides(&self.instantiate(&ty))) {
                    (Some((_, _, r)), Some((_, l, _))) => (r, l),
                    _ => {
                        return Err(ElabError::new(step.span, "calc: only chains of `=` are supported"));
                    }
                };
                if !self.is_def_eq(&prev_rhs, &lhs, step.span)? {
                    return Err(ElabError::new(
                        step.span,
                        format!(
                            "calc: step starts with {} but the previous step ends with {}",
                            self.pp(&lhs),
                            self.pp(&prev_rhs)
                        ),
                    ));
                }
            }
            let p = self.elab_term_ensuring(proof, Some(&ty))?;
            acc = Some(match acc {
                None => (p, ty),
                Some((p0, _)) => {
                    let r = self.mk_app_m("Eq.trans", vec![p0, p], step.span)?;
                    let rt = self.infer(&r, step.span)?;
                    (r, rt)
                }
            });
        }
        let Some((p, ty)) = acc else {
            return Err(ElabError::new(c.span, "empty calc"));
        };
        if let Some(exp) = expected {
            let _ = self.is_def_eq(&ty, exp, c.span)?;
        }
        Ok(p)
    }
}

/// `(α, a, b)` for `@Eq α a b`.
pub(crate) fn eq_sides(e: &Expr) -> Option<(Expr, Expr, Expr)> {
    let (f, args) = e.get_app_fn_args();
    if f.is_const_named(&Name::from("Eq")) && args.len() == 3 {
        Some((args[0].clone(), args[1].clone(), args[2].clone()))
    } else {
        None
    }
}

/// Number of explicit fields of constructor `c` (after `nparams` params).
pub(crate) fn explicit_fields(env: &Environment, c: &Name, nparams: usize) -> usize {
    let Some(info) = env.get(c) else { return 0 };
    let mut t = info.ty().clone();
    let mut i = 0;
    let mut k = 0;
    while let ExprKind::Pi(_, bi, _, b) = t.kind() {
        if i >= nparams && *bi == BinderInfo::Default {
            k += 1;
        }
        i += 1;
        t = b.clone();
    }
    k
}

pub(crate) fn split_args(args: &[Arg]) -> (Vec<AppArg<'_>>, Vec<NamedArg<'_>>) {
    let mut pos = Vec::new();
    let mut named = Vec::new();
    for a in args {
        match a {
            Arg::Pos(t) => pos.push(AppArg::Stx(t)),
            Arg::Named { name, val, span } => {
                named.push(NamedArg { name: name.parts.join("."), val: AppArg::Stx(val), span: *span })
            }
        }
    }
    (pos, named)
}

/// Terms that must not get implicit lambdas inserted around them (Lean's
/// `blockImplicitLambda`): `@f`, `@f a`, a `fun` with an implicit or
/// instance binder, holes, `by`, type ascriptions and `no_implicit_lambda%`.
fn blocks_implicit_lambda(t: &Term) -> bool {
    match &t.kind {
        TermKind::Fun { binders, .. } => binders.iter().any(|b| match b {
            syntax::FunBinder::Binder(b) => matches!(b.kind, BinderKind::Implicit | BinderKind::Inst),
            syntax::FunBinder::Pattern(_) => false,
        }),
        TermKind::Explicit(_)
        | TermKind::Hole
        | TermKind::SyntheticHole(_)
        | TermKind::Sorry
        | TermKind::By(_)
        | TermKind::Ascription { .. }
        | TermKind::NoImplicitLambda(_) => true,
        TermKind::App { func, .. } => matches!(func.kind, TermKind::Explicit(_)),
        TermKind::Paren(inner) => blocks_implicit_lambda(inner),
        _ => false,
    }
}

/// Spans of `·` occurrences in `t`, not inside nested parentheses.
fn collect_cdots(t: &Term, out: &mut Vec<Span>) {
    match &t.kind {
        TermKind::Cdot => out.push(t.span),
        TermKind::App { func, args } => {
            collect_cdots(func, out);
            for a in args {
                match a {
                    Arg::Pos(x) => collect_cdots(x, out),
                    Arg::Named { val, .. } => collect_cdots(val, out),
                }
            }
        }
        TermKind::Binop { lhs, rhs, .. } => {
            collect_cdots(lhs, out);
            collect_cdots(rhs, out);
        }
        TermKind::Prefix { arg, .. } | TermKind::Postfix { arg, .. } => collect_cdots(arg, out),
        TermKind::Mixfix { parts } => {
            for p in parts {
                if let MixPart::Arg(a) = p {
                    collect_cdots(a, out);
                }
            }
        }
        TermKind::Proj { term, .. } => collect_cdots(term, out),
        TermKind::PipeProj { term, args, .. } => {
            collect_cdots(term, out);
            for a in args {
                if let Arg::Pos(x) = a {
                    collect_cdots(x, out);
                }
            }
        }
        TermKind::AnonCtor(xs) | TermKind::Tuple(xs) | TermKind::ListLit(xs) => {
            for x in xs {
                collect_cdots(x, out);
            }
        }
        TermKind::Ascription { term, .. } => collect_cdots(term, out),
        TermKind::Arrow { dom, cod } => {
            collect_cdots(dom, out);
            collect_cdots(cod, out);
        }
        _ => {}
    }
}

/// Parse a numeral in its source spelling.
pub(crate) fn parse_num(s: &str) -> Option<BigUint> {
    let s: String = s.chars().filter(|c| *c != '_').collect();
    let (digits, radix) = if let Some(r) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        (r.to_string(), 16)
    } else if let Some(r) = s.strip_prefix("0b").or_else(|| s.strip_prefix("0B")) {
        (r.to_string(), 2)
    } else if let Some(r) = s.strip_prefix("0o").or_else(|| s.strip_prefix("0O")) {
        (r.to_string(), 8)
    } else {
        (s, 10)
    };
    if digits.is_empty() {
        return None;
    }
    BigUint::parse_bytes(digits.as_bytes(), radix)
}
