//! Inductive declarations: well-formedness, strict positivity, universe
//! constraints, elimination level, and recursor generation.
//!
//! The checks follow Lean 4's `src/kernel/inductive.cpp`. Nested inductives
//! (occurrences of a type of the block inside the parameters of another,
//! existing inductive type, e.g. `List I`) are handled as in Lean: they are
//! eliminated into an auxiliary mutual block, which is checked, and the
//! results are translated back (see [`nested`]).
//!
//! Outline of [`check_inductive`]:
//! 1. names fresh and distinct, level parameters distinct, types closed;
//! 2. every type is checked in the *original* environment (so a type cannot
//!    mention the block); every occurrence of a type of the block in a
//!    constructor type is applied to exactly the block's parameters and
//!    universe levels;
//! 3. nested occurrences are eliminated (if any, the original constructor
//!    types are type-checked first, since parts of them may not survive
//!    into the auxiliary block);
//! 4. the parameters agree across the (auxiliary) block, and all types end
//!    in the same sort;
//! 5. constructors are checked in a temporary environment where the types
//!    of the block are *axioms* (as in current Lean: nothing may use the
//!    fact that they are inductive while their constructors are checked);
//! 6. the elimination level is computed;
//! 7. recursors and their iota rules are generated, and for a nested block
//!    translated back to the original types;
//! 8. defense in depth: the generated recursors and rules (after
//!    translation) are re-checked by the type checker in an environment
//!    containing all the new constants.

mod nested;

use crate::env::{
    ConstantInfo, ConstantVal, ConstructorVal, Environment, InductiveDecl, InductiveVal, RecursorRule, RecursorVal,
    check_closed, check_lparams,
};
use crate::error::{KResult, KernelError};
use crate::expr::{BinderInfo, Expr, ExprKind};
use crate::level::Level;
use crate::name::{Name, NamePart};
use crate::tc::TypeChecker;
use rustc_hash::FxHashSet;
use std::sync::Arc;

/// Name of the recursor of the inductive type `n`.
pub fn rec_name(n: &Name) -> Name {
    n.str("rec")
}

/// Check a (mutual) inductive declaration and produce the constants to add:
/// the inductive types, their constructors and their recursors (in that
/// order).
///
/// `env` is shared: the temporary environments (the block's types as
/// axioms, the generated constants for the self-check) are layers on top of
/// it, not copies, so the cost doesn't grow with the environment.
pub fn check_inductive(env: &Arc<Environment>, d: &InductiveDecl) -> KResult<Vec<ConstantInfo>> {
    let (block, g) = generate(env, d)?;
    defense_check(env, &block, &g)?;
    Ok(g.consts)
}

/// Steps 1-7: check the block and generate its constants (not yet
/// self-checked).
fn generate(env: &Arc<Environment>, d: &InductiveDecl) -> KResult<(Name, Generated)> {
    let Some(first) = d.types.first() else {
        return Err(KernelError::InvalidInductive { name: Name::anon(), msg: "empty inductive block".into() });
    };
    let block = first.name.clone();

    // 1. Names, level parameters, closedness.
    check_lparams(&d.lparams)?;
    check_names(env, d, &block)?;
    for t in &d.types {
        check_closed(&t.name, &t.ty)?;
        for c in &t.ctors {
            check_closed(&c.name, &c.ty)?;
        }
    }

    // 2a. Each type must be a type in the environment *before* the block:
    // types may not refer to each other or to themselves.
    for t in &d.types {
        TypeChecker::new(env, &d.lparams).ensure_type(&t.ty)?;
    }
    // 2b. Occurrences of the block are uniform.
    check_uniform_occs(d)?;

    // 3. Nested occurrences.
    let el = nested::eliminate(env, d, &block)?;
    let is_nested = !el.aux.is_empty();
    if is_nested {
        // The parameters `Ds` of a nested occurrence `J Ds` only survive in
        // the auxiliary block where `J`'s constructors use them, so check
        // the constructor types as written (Lean checks `J Ds` and the
        // restored constructor types at the end; we do both, see
        // `defense_check`, and also check here for early, precise errors).
        let tmp = env_with_axioms(env, d)?;
        for t in &d.types {
            for c in &t.ctors {
                TypeChecker::new(&tmp, &d.lparams).ensure_type(&c.ty)?;
            }
        }
        // The auxiliary types must be types before the block, too.
        for t in &el.decl.types[d.types.len()..] {
            check_closed(&t.name, &t.ty)?;
            for c in &t.ctors {
                check_closed(&c.name, &c.ty)?;
            }
            TypeChecker::new(env, &d.lparams).ensure_type(&t.ty)?;
        }
    }
    let ad = &el.decl;

    // Temporary environment: the (auxiliary) block's types as axioms.
    let tmp = env_with_axioms(env, ad)?;
    let mut b = Builder::new(&tmp, ad, block.clone());
    b.check_types()?;
    b.check_ctors().map_err(|e| explain_aux_error(e, &el))?;
    let large = b.large_elim()?;
    let g = b.generate(large)?;
    if !is_nested {
        return Ok((block, g));
    }
    let g = restore_nested(env, d, &el, &block, g)?;
    Ok((block, g))
}

/// Errors about a constructor of an auxiliary type name the auxiliary
/// constructor; say which nested occurrence it comes from.
fn explain_aux_error(e: KernelError, el: &nested::Elim) -> KernelError {
    let explain = |ctor: &Name, msg: String| {
        for a in &el.aux {
            if let Some((_, jc)) = a.ctors.iter().find(|(ac, _)| ac == ctor) {
                return format!("{msg} (in the copy of `{jc}` for the nested occurrence {})", a.nested_closed);
            }
        }
        msg
    };
    match e {
        KernelError::NonPositive { ctor, msg } => {
            let msg = explain(&ctor, msg);
            KernelError::NonPositive { ctor, msg }
        }
        KernelError::UniverseTooBig { ctor, msg } => {
            let msg = explain(&ctor, msg);
            KernelError::UniverseTooBig { ctor, msg }
        }
        KernelError::BadConstructor { ctor, msg } => {
            let msg = explain(&ctor, msg);
            KernelError::BadConstructor { ctor, msg }
        }
        e => e,
    }
}

/// `env` with the types of `d` added as axioms.
fn env_with_axioms(env: &Arc<Environment>, d: &InductiveDecl) -> KResult<Environment> {
    let mut tmp = Environment::extend(env.clone());
    for t in &d.types {
        tmp.insert(ConstantInfo::Axiom(ConstantVal { name: t.name.clone(), lparams: d.lparams.clone(), ty: t.ty.clone() }))?;
    }
    Ok(tmp)
}

/// Lean's `check_uniform_ind_occs`: every occurrence of a type of the block
/// in a constructor type is applied to exactly the block's universe levels
/// and parameters (the constructor's own leading binders); indices may
/// follow. **[soundness]** Later phases inspect constructor types only
/// modulo `whnf`, which can erase an occurrence (`(fun _ => Unit) (I Nat)`),
/// and the parameters `Ds` of a nested occurrence `J Ds` can disappear from
/// the auxiliary block (when `J`'s constructors don't use them), so a
/// non-uniform occurrence could otherwise escape every check.
fn check_uniform_occs(d: &InductiveDecl) -> KResult<()> {
    let np = d.nparams as usize;
    let levels: Vec<Level> = d.lparams.iter().map(|p| Level::param(p.clone())).collect();
    let names: Vec<&Name> = d.types.iter().map(|t| &t.name).collect();
    for t in &d.types {
        for c in &t.ctors {
            let mut bad: Option<Expr> = None;
            c.ty.for_each(&mut |e, off| {
                if bad.is_some() {
                    return false;
                }
                let Some((n, ls)) = e.get_app_fn().as_const() else { return true };
                if !names.contains(&n) {
                    return true;
                }
                let nargs = e.get_app_num_args();
                if nargs > np {
                    // Over-applied: the parameter application is a subterm.
                    return true;
                }
                let off = off as usize;
                let args = e.get_app_args();
                let ok = nargs == np
                    && off >= np
                    && ls == levels.as_slice()
                    && args.iter().enumerate().all(|(i, a)| matches!(a.kind(), ExprKind::BVar(j) if *j as usize == off - 1 - i));
                if !ok {
                    bad = Some(e.clone());
                }
                false
            });
            if let Some(e) = bad {
                return Err(KernelError::BadConstructor {
                    ctor: c.name.clone(),
                    msg: format!(
                        "invalid occurrence {e} of a type being declared: it must be applied to the \
                         parameters and universe levels of the block"
                    ),
                });
            }
        }
    }
    Ok(())
}

/// Translate the constants generated for the auxiliary block of a nested
/// declaration back to the original types (Lean's `restore_nested`). Only
/// the original types, their constructors and all recursors are kept: the
/// auxiliary recursors become `I.rec_1`, `I.rec_2`, ... (`I` the first type
/// of the block), their rules are keyed by `J`'s constructors, and their
/// `induct` is `J`.
fn restore_nested(env: &Environment, d: &InductiveDecl, el: &nested::Elim, block: &Name, g: Generated) -> KResult<Generated> {
    let r = nested::Restorer::new(el, block, block);
    let orig: Vec<Name> = d.types.iter().map(|t| t.name.clone()).collect();
    let nnested = u32::try_from(el.aux.len())
        .map_err(|_| KernelError::InvalidInductive { name: block.clone(), msg: "too many nested occurrences".into() })?;
    let internal = |what: String| KernelError::InvalidInductive {
        name: block.clone(),
        msg: format!("internal error: failed to restore nested occurrences: {what}"),
    };
    let restore = |e: &Expr| -> KResult<Expr> {
        let e2 = r.restore(e)?;
        if r.mentions_aux(&e2) {
            return Err(internal(format!("auxiliary constant left in {e2}")));
        }
        Ok(e2)
    };
    let orig_ctor_ty = |n: &Name| d.types.iter().flat_map(|t| t.ctors.iter()).find(|c| &c.name == n).map(|c| c.ty.clone());

    let mut consts = Vec::new();
    let mut recs = Vec::new();
    let mut gen_recs = g.recs.into_iter();
    for c in g.consts {
        match c {
            ConstantInfo::Inductive(mut iv) => {
                if orig.contains(&iv.cval.name) {
                    iv.all = orig.clone();
                    iv.nnested = nnested;
                    consts.push(ConstantInfo::Inductive(iv));
                }
            }
            ConstantInfo::Constructor(mut cv) => {
                if orig.contains(&cv.induct) {
                    let Some(ty) = orig_ctor_ty(&cv.cval.name) else {
                        return Err(internal(format!("unknown constructor `{}`", cv.cval.name)));
                    };
                    // The stored type is the one the user wrote; it must be
                    // what the checked auxiliary-block type translates to.
                    let restored = restore(&cv.cval.ty)?;
                    if restored != ty {
                        return Err(internal(format!("constructor `{}`: {restored} vs {ty}", cv.cval.name)));
                    }
                    cv.cval.ty = ty;
                    consts.push(ConstantInfo::Constructor(cv));
                }
            }
            ConstantInfo::Recursor(mut rv) => {
                let Some(mut gr) = gen_recs.next() else { return Err(internal("recursor count".into())) };
                let aux = el.aux.iter().find(|a| a.name == rv.induct);
                if let Some(a) = aux {
                    let Some(new) = r.recs.get(&rv.cval.name) else {
                        return Err(internal(format!("no name for `{}`", rv.cval.name)));
                    };
                    rv.cval.name = new.clone();
                    rv.induct = a.j_name.clone();
                    for rule in rv.rules.iter_mut() {
                        let Some(jc) = r.ctor_name(&rule.ctor) else {
                            return Err(internal(format!("`{}` is not an auxiliary constructor", rule.ctor)));
                        };
                        rule.ctor = jc.clone();
                    }
                }
                rv.all = orig.clone();
                rv.cval.ty = restore(&rv.cval.ty)?;
                for rule in rv.rules.iter_mut() {
                    rule.rhs = restore(&rule.rhs)?;
                }
                gr.ty = restore(&gr.ty)?;
                for rule in gr.rules.iter_mut() {
                    rule.rhs = restore(&rule.rhs)?;
                    rule.lhs = restore(&rule.lhs)?;
                }
                recs.push(gr);
                consts.push(ConstantInfo::Recursor(rv));
            }
            other => return Err(internal(format!("unexpected constant `{}`", other.name()))),
        }
    }

    // The new recursor names (`I.rec_k`) must be fresh, too.
    let mut seen: FxHashSet<Name> = FxHashSet::default();
    for c in &consts {
        if env.contains(c.name()) || !seen.insert(c.name().clone()) {
            return Err(KernelError::AlreadyDeclared(c.name().clone()));
        }
    }

    // Extra final checks (Lean's checks of `J Ds` and of the restored
    // constructor types): every constructor type, and every nested
    // occurrence `fun params => J Ds`.
    let mut recheck_types = Vec::new();
    for c in &consts {
        if let ConstantInfo::Constructor(cv) = c {
            recheck_types.push(cv.cval.ty.clone());
        }
    }
    let recheck_terms = el.aux.iter().map(|a| a.nested_closed.clone()).collect();
    Ok(Generated { consts, recs, lparams: d.lparams.clone(), recheck_types, recheck_terms })
}

/// All names introduced by the block (types, constructors, recursors) must
/// be non-anonymous, fresh in `env`, and pairwise distinct.
fn check_names(env: &Environment, d: &InductiveDecl, block: &Name) -> KResult<()> {
    let mut seen: FxHashSet<Name> = FxHashSet::default();
    let mut fresh = |n: &Name| -> KResult<()> {
        if n.is_anon() {
            return Err(KernelError::InvalidInductive { name: block.clone(), msg: "anonymous name in block".into() });
        }
        if env.contains(n) || !seen.insert(n.clone()) {
            return Err(KernelError::AlreadyDeclared(n.clone()));
        }
        Ok(())
    };
    for t in &d.types {
        fresh(&t.name)?;
        fresh(&rec_name(&t.name))?;
        for c in &t.ctors {
            fresh(&c.name)?;
        }
    }
    Ok(())
}

/// A recursive field `b : Π (xs), I_target params ts`.
struct RecField {
    /// Position among the constructor's fields.
    field: usize,
    xs: Vec<Expr>,
    target: usize,
    ts: Vec<Expr>,
}

struct CtorInfo {
    name: Name,
    ty: Expr,
    /// Field locals (in the builder's type checker).
    fields: Vec<Expr>,
    /// Index arguments of the constructor's result type, in terms of the
    /// parameter and field locals.
    result_indices: Vec<Expr>,
    rec_fields: Vec<RecField>,
}

struct TypeInfo {
    name: Name,
    ty: Expr,
    /// Index locals (in the builder's type checker).
    indices: Vec<Expr>,
    ctors: Vec<CtorInfo>,
}

/// A generated iota rule together with the closed left-hand side
/// `λ params motives minors fields, I.rec params motives minors idx (c params fields)`
/// used by the defense-in-depth check.
struct GenRule {
    rhs: Expr,
    lhs: Expr,
    /// `nparams + nmotives + nminors + nfields`.
    nbinders: usize,
}

struct GenRec {
    lparams: Vec<Name>,
    ty: Expr,
    rules: Vec<GenRule>,
}

struct Generated {
    consts: Vec<ConstantInfo>,
    /// One per recursor in `consts`, in the same order.
    recs: Vec<GenRec>,
    /// The block's universe parameters.
    lparams: Vec<Name>,
    /// Closed terms that must be types in the final environment (the
    /// constructor types of a nested block).
    recheck_types: Vec<Expr>,
    /// Closed terms that must be well-typed in the final environment (the
    /// nested occurrences `fun params => J Ds` of a nested block).
    recheck_terms: Vec<Expr>,
}

struct Builder<'a> {
    tc: TypeChecker<'a>,
    d: &'a InductiveDecl,
    block: Name,
    names: Vec<Name>,
    /// The block's level parameters as levels.
    levels: Vec<Level>,
    nparams: usize,
    params: Vec<Expr>,
    param_tys: Vec<Expr>,
    result_level: Level,
    types: Vec<TypeInfo>,
}

/// `(xs, k, ts)` of a recursive field `Π xs, I_k params ts`.
type RecArgument = (Vec<Expr>, usize, Vec<Expr>);

impl<'a> Builder<'a> {
    fn new(env: &'a Environment, d: &'a InductiveDecl, block: Name) -> Builder<'a> {
        Builder {
            tc: TypeChecker::new(env, &d.lparams),
            d,
            block,
            names: d.types.iter().map(|t| t.name.clone()).collect(),
            levels: d.lparams.iter().map(|p| Level::param(p.clone())).collect(),
            nparams: d.nparams as usize,
            params: Vec::new(),
            param_tys: Vec::new(),
            result_level: Level::zero(),
            types: Vec::new(),
        }
    }

    fn invalid(&self, msg: impl Into<String>) -> KernelError {
        KernelError::InvalidInductive { name: self.block.clone(), msg: msg.into() }
    }

    fn ind_const(&self, k: usize) -> Expr {
        Expr::cnst(self.names[k].clone(), self.levels.clone())
    }

    /// Does any type of the block occur in `e`?
    fn has_ind_occ(&self, e: &Expr) -> bool {
        e.find_const(&mut |n| self.names.contains(n))
    }

    /// `t` is `I_k params is` with exactly the block's universe parameters,
    /// exactly the parameter locals, the right number of indices, and no
    /// occurrence of the block in the indices.
    fn is_valid_ind_app(&self, t: &Expr, k: usize) -> bool {
        let (h, args) = t.get_app_fn_args();
        let Some((n, ls)) = h.as_const() else { return false };
        let Some(ti) = self.types.get(k) else { return false };
        n == &self.names[k]
            && ls == self.levels.as_slice()
            && args.len() == self.nparams + ti.indices.len()
            && args[..self.nparams] == self.params[..]
            && args[self.nparams..].iter().all(|a| !self.has_ind_occ(a))
    }

    fn which_ind_app(&self, t: &Expr) -> Option<usize> {
        (0..self.types.len()).find(|&k| self.is_valid_ind_app(t, k))
    }

    /// Check the types' telescopes; set up parameters, indices and the
    /// result level.
    fn check_types(&mut self) -> KResult<()> {
        let d = self.d;
        let np = self.nparams;
        for (j, it) in d.types.iter().enumerate() {
            let mut t = self.tc.whnf(&it.ty)?;
            let mut i = 0usize;
            let mut indices = Vec::new();
            while let ExprKind::Pi(n, bi, dom, body) = t.kind() {
                let x = if i < np {
                    if j == 0 {
                        let p = self.tc.mk_local(n.clone(), BinderInfo::Implicit, dom.clone());
                        self.params.push(p.clone());
                        self.param_tys.push(dom.clone());
                        p
                    } else {
                        let pty = self.param_tys[i].clone();
                        if !self.tc.is_def_eq(dom, &pty)? {
                            return Err(self.invalid(format!(
                                "parameter #{} of `{}` does not match the parameters of the block",
                                i + 1,
                                it.name
                            )));
                        }
                        self.params[i].clone()
                    }
                } else {
                    let x = self.tc.mk_local(n.clone(), *bi, dom.clone());
                    indices.push(x.clone());
                    x
                };
                let next = body.instantiate1(&x);
                t = self.tc.whnf(&next)?;
                i += 1;
            }
            if i < np {
                return Err(self.invalid(format!("`{}` has fewer than {} parameters", it.name, np)));
            }
            let Some(lvl) = t.as_sort().cloned() else {
                return Err(self.invalid(format!("the type of `{}` does not end in a sort", it.name)));
            };
            if j == 0 {
                self.result_level = lvl;
            } else if !self.tc.level_equiv(&lvl, &self.result_level)? {
                return Err(self.invalid(format!(
                    "mutually inductive types must live in the same universe (`{}` lives in {}, `{}` in {})",
                    it.name, lvl, d.types[0].name, self.result_level
                )));
            }
            self.types.push(TypeInfo { name: it.name.clone(), ty: it.ty.clone(), indices, ctors: Vec::new() });
        }
        Ok(())
    }

    /// Strict positivity of a field type.
    fn check_positivity(&mut self, ty: &Expr, ctor: &Name, arg: usize) -> KResult<()> {
        let mut t = self.tc.whnf(ty)?;
        loop {
            if !self.has_ind_occ(&t) {
                return Ok(());
            }
            match t.kind() {
                ExprKind::Pi(n, bi, dom, body) => {
                    if self.has_ind_occ(dom) {
                        return Err(KernelError::NonPositive {
                            ctor: ctor.clone(),
                            msg: format!("argument #{} has a non-positive occurrence of the block", arg + 1),
                        });
                    }
                    let x = self.tc.mk_local(n.clone(), *bi, dom.clone());
                    let next = body.instantiate1(&x);
                    t = self.tc.whnf(&next)?;
                }
                _ => {
                    if self.which_ind_app(&t).is_some() {
                        return Ok(());
                    }
                    return Err(KernelError::NonPositive {
                        ctor: ctor.clone(),
                        msg: format!("argument #{} has an invalid occurrence of the block in {}", arg + 1, t),
                    });
                }
            }
        }
    }

    /// If `ty` (a positive field type) is `Π (xs), I_k params ts`, return
    /// `(xs, k, ts)`.
    fn rec_argument(&mut self, ty: &Expr) -> KResult<Option<RecArgument>> {
        let mut t = self.tc.whnf(ty)?;
        if !self.has_ind_occ(&t) {
            return Ok(None);
        }
        let mut xs = Vec::new();
        while let ExprKind::Pi(n, bi, dom, body) = t.kind() {
            let x = self.tc.mk_local(n.clone(), *bi, dom.clone());
            xs.push(x.clone());
            let next = body.instantiate1(&x);
            t = self.tc.whnf(&next)?;
        }
        let Some(k) = self.which_ind_app(&t) else { return Ok(None) };
        let Some(ts) = t.get_app_args().get(self.nparams..).map(|a| a.to_vec()) else { return Ok(None) };
        Ok(Some((xs, k, ts)))
    }

    fn check_ctors(&mut self) -> KResult<()> {
        let d = self.d;
        let np = self.nparams;
        for (j, it) in d.types.iter().enumerate() {
            let mut ctors = Vec::new();
            for c in &it.ctors {
                let bad = |msg: String| KernelError::BadConstructor { ctor: c.name.clone(), msg };
                self.tc.ensure_type(&c.ty)?;
                let mut t = c.ty.clone();
                let mut i = 0usize;
                let mut fields = Vec::new();
                while let ExprKind::Pi(n, bi, dom, body) = t.kind() {
                    let x = if i < np {
                        let pty = self.param_tys[i].clone();
                        if !self.tc.is_def_eq(dom, &pty)? {
                            return Err(bad(format!("argument #{} does not match the block's parameters", i + 1)));
                        }
                        self.params[i].clone()
                    } else {
                        let s = self.tc.ensure_type(dom)?;
                        if !(self.tc.level_is_zero(&self.result_level)? || self.tc.level_geq(&self.result_level, &s)?) {
                            return Err(KernelError::UniverseTooBig {
                                ctor: c.name.clone(),
                                msg: format!(
                                    "argument #{} lives in universe {} but the inductive type lives in {}",
                                    i + 1,
                                    s,
                                    self.result_level
                                ),
                            });
                        }
                        self.check_positivity(dom, &c.name, i)?;
                        let x = self.tc.mk_local(n.clone(), *bi, dom.clone());
                        fields.push(x.clone());
                        x
                    };
                    let next = body.instantiate1(&x);
                    t = next;
                    i += 1;
                }
                if i < np {
                    return Err(bad(format!("expected at least {np} parameters")));
                }
                if !self.is_valid_ind_app(&t, j) {
                    return Err(bad(format!(
                        "invalid result type {t} (expected `{}` applied to the parameters)",
                        it.name
                    )));
                }
                let result_indices = t.get_app_args().get(np..).map(<[Expr]>::to_vec).unwrap_or_default();
                let mut rec_fields = Vec::new();
                for (fi, f) in fields.iter().enumerate() {
                    let Some(fty) = self.tc.local_decl(f).map(|l| l.ty.clone()) else {
                        return Err(self.invalid("internal error: unknown field local"));
                    };
                    if let Some((xs, target, ts)) = self.rec_argument(&fty)? {
                        rec_fields.push(RecField { field: fi, xs, target, ts });
                    }
                }
                ctors.push(CtorInfo { name: c.name.clone(), ty: c.ty.clone(), fields, result_indices, rec_fields });
            }
            self.types[j].ctors = ctors;
        }
        Ok(())
    }

    /// Lean's `elim_only_at_universe_zero`, negated.
    fn large_elim(&mut self) -> KResult<bool> {
        if self.tc.level_is_nonzero(&self.result_level)? {
            return Ok(true);
        }
        if self.types.len() > 1 {
            return Ok(false);
        }
        let ctors = &self.types[0].ctors;
        match ctors.len() {
            0 => Ok(true),
            1 => {
                let c = &ctors[0];
                let fields = c.fields.clone();
                let result_indices = c.result_indices.clone();
                for f in &fields {
                    let Some(fty) = self.tc.local_decl(f).map(|l| l.ty.clone()) else {
                        return Err(self.invalid("internal error: unknown field local"));
                    };
                    if self.tc.is_prop(&fty)? {
                        continue;
                    }
                    if !result_indices.contains(f) {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    /// Generate all constants of the block.
    fn generate(&mut self, large: bool) -> KResult<Generated> {
        let d = self.d;
        let np = self.nparams;
        let ntypes = self.types.len();
        let u32_of = |n: usize, what: &str| {
            u32::try_from(n).map_err(|_| KernelError::InvalidInductive {
                name: self.block.clone(),
                msg: format!("too many {what}"),
            })
        };

        // Elimination universe and recursor level parameters.
        let (elim_level, rec_lparams) = if large {
            let mut u = Name::from("u");
            let mut i = 1u64;
            while d.lparams.contains(&u) {
                u = Name::anon().str(&format!("u_{i}"));
                i += 1;
            }
            let mut ps = vec![u.clone()];
            ps.extend(d.lparams.iter().cloned());
            (Level::param(u), ps)
        } else {
            (Level::zero(), d.lparams.clone())
        };
        let rec_levels: Vec<Level> = rec_lparams.iter().map(|p| Level::param(p.clone())).collect();

        // Majors and motives.
        let mut majors = Vec::with_capacity(ntypes);
        let mut motives = Vec::with_capacity(ntypes);
        for j in 0..ntypes {
            let ity = Expr::apps(
                Expr::apps(self.ind_const(j), self.params.iter().cloned()),
                self.types[j].indices.iter().cloned(),
            );
            let major = self.tc.mk_local(Name::from("t"), BinderInfo::Default, ity);
            let mut bs = self.types[j].indices.clone();
            bs.push(major.clone());
            let mty = self.tc.mk_pi(&bs, &Expr::sort(elim_level.clone()));
            let mname = if ntypes > 1 { Name::anon().str(&format!("motive_{}", j + 1)) } else { Name::from("motive") };
            motives.push(self.tc.mk_local(mname, BinderInfo::Implicit, mty));
            majors.push(major);
        }

        // Minor premises (and the IH locals of each constructor).
        let mut minors: Vec<Vec<Expr>> = Vec::with_capacity(ntypes);
        for j in 0..ntypes {
            let mut ms = Vec::new();
            for ci in 0..self.types[j].ctors.len() {
                let c = &self.types[j].ctors[ci];
                let ctor_app = self.ctor_app(c);
                let mut ih_locals = Vec::new();
                let mut ih_specs = Vec::new();
                for rf in &c.rec_fields {
                    let b = c.fields[rf.field].clone();
                    let body = Expr::app(
                        Expr::apps(motives[rf.target].clone(), rf.ts.iter().cloned()),
                        Expr::apps(b.clone(), rf.xs.iter().cloned()),
                    );
                    let ih_name = match self.tc.local_decl(&b).map(|l| l.name.clone()) {
                        Some(n) => match n.last() {
                            Some(NamePart::Str(s)) => n.prefix().str(&format!("{s}_ih")),
                            _ => Name::from("ih"),
                        },
                        None => Name::from("ih"),
                    };
                    ih_specs.push((ih_name, self.tc.mk_pi(&rf.xs, &body)));
                }
                let codomain = Expr::app(Expr::apps(motives[j].clone(), c.result_indices.iter().cloned()), ctor_app);
                let minor_name = match c.name.last() {
                    Some(NamePart::Str(s)) => Name::anon().str(s),
                    Some(NamePart::Num(k)) => Name::anon().num(*k),
                    None => Name::from("minor"),
                };
                let fields = c.fields.clone();
                for (n, ty) in ih_specs {
                    ih_locals.push(self.tc.mk_local(n, BinderInfo::Default, ty));
                }
                let mut bs = fields;
                bs.extend(ih_locals.iter().cloned());
                let mty = self.tc.mk_pi(&bs, &codomain);
                ms.push(self.tc.mk_local(minor_name, BinderInfo::Default, mty));
            }
            minors.push(ms);
        }
        let all_minors: Vec<Expr> = minors.iter().flatten().cloned().collect();
        let mut pmm: Vec<Expr> = self.params.clone();
        pmm.extend(motives.iter().cloned());
        pmm.extend(all_minors.iter().cloned());

        let nminors = u32_of(all_minors.len(), "constructors")?;
        let nmotives = u32_of(ntypes, "types")?;
        let nparams = d.nparams;
        let is_prop = self.tc.level_is_zero(&self.result_level)?;

        // Flags shared by the whole block (as in Lean).
        let mut is_rec = false;
        let mut is_reflexive = false;
        for ti in &self.types {
            for c in &ti.ctors {
                let mut t = &c.ty;
                let mut i = 0usize;
                while let ExprKind::Pi(_, _, dom, body) = t.kind() {
                    if i >= np && self.has_ind_occ(dom) {
                        is_rec = true;
                        if dom.is_pi() {
                            is_reflexive = true;
                        }
                    }
                    t = body;
                    i += 1;
                }
                if !c.rec_fields.is_empty() {
                    is_rec = true;
                }
                if c.rec_fields.iter().any(|rf| !rf.xs.is_empty()) {
                    is_reflexive = true;
                }
            }
        }

        let mut inds = Vec::new();
        let mut ctors = Vec::new();
        let mut recs = Vec::new();
        let mut gen_recs = Vec::new();
        for j in 0..ntypes {
            let ti = &self.types[j];
            let nindices = u32_of(ti.indices.len(), "indices")?;
            inds.push(ConstantInfo::Inductive(InductiveVal {
                cval: ConstantVal { name: ti.name.clone(), lparams: d.lparams.clone(), ty: ti.ty.clone() },
                nparams,
                nindices,
                all: self.names.clone(),
                ctors: ti.ctors.iter().map(|c| c.name.clone()).collect(),
                is_rec,
                is_reflexive,
                is_prop,
                nnested: 0,
            }));
            for (ci, c) in ti.ctors.iter().enumerate() {
                ctors.push(ConstantInfo::Constructor(ConstructorVal {
                    cval: ConstantVal { name: c.name.clone(), lparams: d.lparams.clone(), ty: c.ty.clone() },
                    induct: ti.name.clone(),
                    cidx: u32_of(ci, "constructors")?,
                    nparams,
                    nfields: u32_of(c.fields.len(), "fields")?,
                }));
            }

            // Recursor type.
            let mut bs = pmm.clone();
            bs.extend(ti.indices.iter().cloned());
            bs.push(majors[j].clone());
            let body = Expr::app(Expr::apps(motives[j].clone(), ti.indices.iter().cloned()), majors[j].clone());
            let rec_ty = self.tc.mk_pi(&bs, &body);

            // Rules.
            let this_rec = Expr::cnst(rec_name(&ti.name), rec_levels.clone());
            let mut rules = Vec::new();
            let mut gen_rules = Vec::new();
            for (ci, c) in ti.ctors.iter().enumerate() {
                let mut ih_vals = Vec::new();
                for rf in &c.rec_fields {
                    let b = &c.fields[rf.field];
                    let call = Expr::apps(
                        Expr::cnst(rec_name(&self.names[rf.target]), rec_levels.clone()),
                        pmm.iter().cloned().chain(rf.ts.iter().cloned()),
                    );
                    let call = Expr::app(call, Expr::apps(b.clone(), rf.xs.iter().cloned()));
                    ih_vals.push(self.tc.mk_lambda(&rf.xs, &call));
                }
                let minor = minors[j][ci].clone();
                let body = Expr::apps(Expr::apps(minor, c.fields.iter().cloned()), ih_vals);
                let mut bs = pmm.clone();
                bs.extend(c.fields.iter().cloned());
                let rhs = self.tc.mk_lambda(&bs, &body);
                let lhs_body = Expr::app(
                    Expr::apps(this_rec.clone(), pmm.iter().cloned().chain(c.result_indices.iter().cloned())),
                    self.ctor_app(c),
                );
                let lhs = self.tc.mk_lambda(&bs, &lhs_body);
                rules.push(RecursorRule {
                    ctor: c.name.clone(),
                    nfields: u32_of(c.fields.len(), "fields")?,
                    rhs: rhs.clone(),
                });
                gen_rules.push(GenRule { rhs, lhs, nbinders: bs.len() });
            }
            recs.push(ConstantInfo::Recursor(RecursorVal {
                cval: ConstantVal { name: rec_name(&ti.name), lparams: rec_lparams.clone(), ty: rec_ty.clone() },
                all: self.names.clone(),
                induct: ti.name.clone(),
                nparams,
                nindices,
                nmotives,
                nminors,
                rules,
                k: is_prop && ntypes == 1 && ti.ctors.len() == 1 && ti.ctors[0].fields.is_empty(),
            }));
            gen_recs.push(GenRec { lparams: rec_lparams.clone(), ty: rec_ty, rules: gen_rules });
        }

        let mut consts = inds;
        consts.extend(ctors);
        consts.extend(recs);
        Ok(Generated {
            consts,
            recs: gen_recs,
            lparams: d.lparams.clone(),
            recheck_types: Vec::new(),
            recheck_terms: Vec::new(),
        })
    }

    /// `c params fields`.
    fn ctor_app(&self, c: &CtorInfo) -> Expr {
        Expr::apps(
            Expr::cnst(c.name.clone(), self.levels.clone()),
            self.params.iter().cloned().chain(c.fields.iter().cloned()),
        )
    }
}

/// Defense in depth: in an environment containing every generated constant,
/// (1) each recursor type is a type, and for each rule (2) the rule's
/// right-hand side has the same type as the recursor applied to the
/// constructor (`motive_j indices (c params fields)` under the binders), and
/// (3) the type checker's iota reduction of that application yields exactly
/// the rule's right-hand side applied to the binders. For a nested block this
/// runs on the *translated* constants (so it also exercises iota of
/// `I.rec_k` on `J`'s constructors), and additionally every constructor type
/// and every nested occurrence `fun params => J Ds` is re-checked.
fn defense_check(env: &Arc<Environment>, block: &Name, g: &Generated) -> KResult<()> {
    let internal = |what: String| KernelError::InvalidInductive {
        name: block.clone(),
        msg: format!("internal error: generated recursor failed self-check: {what}"),
    };
    // A resource limit is not an internal error: report it as such.
    let internal_err = |what: &str, e: KernelError| if e.is_resource() { e } else { internal(format!("{what}: {e}")) };
    let mut fin = Environment::extend(env.clone());
    for c in &g.consts {
        fin.insert(c.clone()).map_err(|e| internal(format!("cannot insert: {e}")))?;
    }
    {
        let mut tc = TypeChecker::new(&fin, &g.lparams);
        for t in &g.recheck_types {
            check_closed(block, t)?;
            tc.ensure_type(t)?;
        }
        for t in &g.recheck_terms {
            check_closed(block, t)?;
            tc.infer(t)?;
        }
    }
    for r in &g.recs {
        if r.ty.has_loose_bvars() || r.ty.has_fvar() {
            return Err(internal("recursor type is not closed".into()));
        }
        let mut tc = TypeChecker::new(&fin, &r.lparams);
        tc.ensure_type(&r.ty).map_err(|e| internal_err("recursor type", e))?;
        for rule in &r.rules {
            for e in [&rule.rhs, &rule.lhs] {
                if e.has_loose_bvars() || e.has_fvar() {
                    return Err(internal("rule is not closed".into()));
                }
            }
            let t_rhs = tc.infer(&rule.rhs).map_err(|e| internal_err("rule rhs", e))?;
            let t_lhs = tc.infer(&rule.lhs).map_err(|e| internal_err("rule lhs", e))?;
            if !tc.is_def_eq(&t_rhs, &t_lhs).map_err(|e| internal_err("rule type", e))? {
                return Err(internal(format!("rule type mismatch: {t_rhs} vs {t_lhs}")));
            }
            // Open the binders of the left-hand side and check iota.
            let mut xs: Vec<Expr> = Vec::new();
            let mut e = rule.lhs.clone();
            while let ExprKind::Lam(n, bi, dom, body) = e.kind() {
                let x = tc.mk_local(n.clone(), *bi, dom.instantiate_rev(&xs));
                xs.push(x);
                e = body.clone();
            }
            if xs.len() != rule.nbinders {
                return Err(internal("unexpected rule arity".into()));
            }
            let lhs = e.instantiate_rev(&xs);
            let reduced = tc.whnf_core(&lhs).map_err(|e| internal_err("iota", e))?;
            let expected =
                tc.whnf_core(&Expr::apps(rule.rhs.clone(), xs.iter().cloned())).map_err(|e| internal_err("iota", e))?;
            if reduced != expected {
                return Err(internal(format!("iota mismatch: {reduced} vs {expected}")));
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Constructor, Declaration, InductiveType, ReducibilityHint};
    use crate::expr::FVarId;

    fn nm(s: &str) -> Name {
        Name::from(s)
    }
    fn c(s: &str) -> Expr {
        Expr::cnst(nm(s), Vec::<Level>::new())
    }
    fn cl(s: &str, ls: Vec<Level>) -> Expr {
        Expr::cnst(nm(s), ls)
    }
    fn lp(s: &str) -> Level {
        Level::param(nm(s))
    }
    fn sort(l: Level) -> Expr {
        Expr::sort(l)
    }
    fn ty() -> Expr {
        Expr::sort(Level::one())
    }
    fn prop() -> Expr {
        Expr::prop()
    }
    fn bv(i: u32) -> Expr {
        Expr::bvar(i)
    }
    fn pi(x: &str, t: Expr, b: Expr) -> Expr {
        Expr::pi(nm(x), BinderInfo::Default, t, b)
    }
    fn lam(x: &str, t: Expr, b: Expr) -> Expr {
        Expr::lam(nm(x), BinderInfo::Default, t, b)
    }
    fn arr(a: Expr, b: Expr) -> Expr {
        Expr::arrow(a, b)
    }
    fn app(f: Expr, args: &[Expr]) -> Expr {
        Expr::apps(f, args.iter().cloned())
    }
    fn nat() -> Expr {
        c("Nat")
    }
    fn zero() -> Expr {
        c("Nat.zero")
    }
    fn succ(e: Expr) -> Expr {
        Expr::app(c("Nat.succ"), e)
    }
    fn ity(name: &str, t: Expr, ctors: Vec<(&str, Expr)>) -> InductiveType {
        InductiveType {
            name: nm(name),
            ty: t,
            ctors: ctors.into_iter().map(|(n, t)| Constructor { name: nm(n), ty: t }).collect(),
        }
    }
    fn decl(lps: &[&str], nparams: u32, types: Vec<InductiveType>) -> Declaration {
        Declaration::Inductive(InductiveDecl { lparams: lps.iter().map(|s| nm(s)).collect(), nparams, types })
    }
    fn reject(env: &Environment, d: Declaration) -> &'static str {
        let mut e = env.clone();
        match e.add(d) {
            Ok(()) => panic!("declaration unexpectedly accepted"),
            Err(err) => err.code(),
        }
    }
    fn rec<'e>(env: &'e Environment, n: &str) -> &'e RecursorVal {
        match env.get(&nm(n)) {
            Some(ConstantInfo::Recursor(r)) => r,
            _ => panic!("no recursor {n}"),
        }
    }
    fn indv<'e>(env: &'e Environment, n: &str) -> &'e InductiveVal {
        match env.get(&nm(n)) {
            Some(ConstantInfo::Inductive(r)) => r,
            _ => panic!("no inductive {n}"),
        }
    }
    fn ctorv<'e>(env: &'e Environment, n: &str) -> &'e ConstructorVal {
        match env.get(&nm(n)) {
            Some(ConstantInfo::Constructor(r)) => r,
            _ => panic!("no constructor {n}"),
        }
    }
    fn whnf_defeq(env: &Environment, e: &Expr, expected: &Expr) {
        let mut tc = TypeChecker::new(env, &[]);
        let t = tc.infer(e).expect("term should type-check");
        let et = tc.infer(expected).expect("expected should type-check");
        assert!(tc.is_def_eq(&t, &et).unwrap(), "type mismatch: {t} vs {et}");
        let w = tc.whnf(e).unwrap();
        assert_ne!(&w, e, "no reduction happened");
        assert!(tc.is_def_eq(e, expected).unwrap(), "{e} should reduce to {expected}");
    }

    fn nat_decl() -> Declaration {
        decl(&[], 0, vec![ity("Nat", ty(), vec![("Nat.zero", nat()), ("Nat.succ", arr(nat(), nat()))])])
    }
    fn env_nat() -> Environment {
        let mut env = Environment::new();
        env.add(nat_decl()).unwrap();
        env
    }
    fn env_nat_false() -> Environment {
        let mut env = env_nat();
        env.add(decl(&[], 0, vec![ity("False", prop(), vec![])])).unwrap();
        env
    }

    // ------------------------------------------------------------------
    // Accepted declarations

    #[test]
    fn nat_recursor_shape() {
        let env = env_nat();
        let r = rec(&env, "Nat.rec");
        let u = lp("u");
        let expected = pi(
            "motive",
            arr(nat(), sort(u.clone())),
            pi(
                "zero",
                Expr::app(bv(0), zero()),
                pi(
                    "succ",
                    pi("n", nat(), pi("n_ih", Expr::app(bv(2), bv(0)), Expr::app(bv(3), succ(bv(1))))),
                    pi("t", nat(), Expr::app(bv(3), bv(0))),
                ),
            ),
        );
        assert_eq!(r.cval.ty, expected, "got {}", r.cval.ty);
        assert_eq!(r.cval.lparams, vec![nm("u")]);
        assert_eq!((r.nparams, r.nindices, r.nmotives, r.nminors), (0, 0, 1, 2));
        assert!(!r.k);
        assert_eq!(r.rules.len(), 2);
        assert_eq!(r.rules[0].ctor, nm("Nat.zero"));
        assert_eq!(r.rules[1].nfields, 1);
        // rhs of succ rule: λ motive zero succ n, succ n (Nat.rec motive zero succ n)
        let rec_app = app(cl("Nat.rec", vec![u.clone()]), &[bv(3), bv(2), bv(1), bv(0)]);
        let expected_rhs = lam(
            "motive",
            arr(nat(), sort(u.clone())),
            lam(
                "zero",
                Expr::app(bv(0), zero()),
                lam(
                    "succ",
                    pi("n", nat(), pi("n_ih", Expr::app(bv(2), bv(0)), Expr::app(bv(3), succ(bv(1))))),
                    lam("n", nat(), app(bv(1), &[bv(0), rec_app])),
                ),
            ),
        );
        assert_eq!(r.rules[1].rhs, expected_rhs, "got {}", r.rules[1].rhs);
        let iv = indv(&env, "Nat");
        assert!(iv.is_rec && !iv.is_reflexive && !iv.is_prop);
        assert_eq!(iv.ctors, vec![nm("Nat.zero"), nm("Nat.succ")]);
        let cv = ctorv(&env, "Nat.succ");
        assert_eq!((cv.cidx, cv.nparams, cv.nfields), (1, 0, 1));
        assert!(env.extensions().nat);
    }

    #[test]
    fn nat_iota() {
        let env = env_nat();
        // Nat.rec (fun _ => Nat) zero (fun n ih => succ (succ ih)) (succ zero) ≡ succ (succ zero)
        let motive = lam("x", nat(), nat());
        let s = lam("n", nat(), lam("ih", nat(), succ(succ(bv(0)))));
        let e = app(cl("Nat.rec", vec![Level::one()]), &[motive, zero(), s, succ(zero())]);
        whnf_defeq(&env, &e, &succ(succ(zero())));
        let mut tc = TypeChecker::new(&env, &[]);
        assert!(!tc.is_def_eq(&e, &zero()).unwrap());
        // whnf evaluates `succ (succ zero)` to the literal 2.
        let w = tc.whnf(&e).unwrap();
        assert!(tc.is_def_eq(&w, &succ(succ(zero()))).unwrap());
    }

    fn eq_decl() -> Declaration {
        let u = lp("u");
        let eq_ty = Expr::pi(nm("α"), BinderInfo::Implicit, sort(u.clone()), pi("a", bv(0), pi("b", bv(1), prop())));
        let refl = Expr::pi(
            nm("α"),
            BinderInfo::Implicit,
            sort(u.clone()),
            pi("a", bv(0), app(cl("Eq", vec![u.clone()]), &[bv(1), bv(0), bv(0)])),
        );
        decl(&["u"], 2, vec![ity("Eq", eq_ty, vec![("Eq.refl", refl)])])
    }

    #[test]
    fn eq_k_like_large_elim() {
        let mut env = env_nat();
        env.add(eq_decl()).unwrap();
        let r = rec(&env, "Eq.rec");
        assert!(r.k);
        assert_eq!(r.cval.lparams, vec![nm("u_1"), nm("u")]);
        assert_eq!((r.nparams, r.nindices, r.nmotives, r.nminors), (2, 1, 1, 1));
        let iv = indv(&env, "Eq");
        assert!(iv.is_prop && !iv.is_rec);
        assert_eq!(iv.nindices, 1);
        assert_eq!(ctorv(&env, "Eq.refl").nfields, 0);

        // K: Eq.rec (motive := fun b _ => Nat) zero h ≡ zero for a variable h : zero = zero.
        let mut tc = TypeChecker::new(&env, &[]);
        let one = Level::one();
        let eq_nat = |a: Expr, b: Expr| app(cl("Eq", vec![one.clone()]), &[nat(), a, b]);
        let h = tc.mk_local(nm("h"), BinderInfo::Default, eq_nat(zero(), zero()));
        let motive = lam("b", nat(), lam("h", eq_nat(zero(), bv(0)), nat()));
        let e = app(cl("Eq.rec", vec![one.clone(), one.clone()]), &[nat(), zero(), motive, succ(zero()), zero(), h]);
        let t = tc.infer(&e).unwrap();
        assert!(tc.is_def_eq(&t, &nat()).unwrap());
        let w = tc.whnf(&e).unwrap();
        assert!(tc.is_def_eq(&w, &succ(zero())).unwrap());
    }

    #[test]
    fn prop_large_elim_and_true_false() {
        let mut env = Environment::new();
        env.add(decl(&[], 0, vec![ity("True", prop(), vec![("True.intro", c("True"))])])).unwrap();
        env.add(decl(&[], 0, vec![ity("False", prop(), vec![])])).unwrap();
        let and_ty = pi("a", prop(), pi("b", prop(), prop()));
        let intro =
            pi("a", prop(), pi("b", prop(), pi("left", bv(1), pi("right", bv(1), app(c("And"), &[bv(3), bv(2)])))));
        env.add(decl(&[], 2, vec![ity("And", and_ty, vec![("And.intro", intro)])])).unwrap();
        for n in ["True.rec", "False.rec", "And.rec"] {
            assert_eq!(rec(&env, n).cval.lparams, vec![nm("u")], "{n}");
        }
        assert!(rec(&env, "True.rec").k);
        assert!(!rec(&env, "And.rec").k);
        assert!(!rec(&env, "False.rec").k);
        assert_eq!(rec(&env, "False.rec").rules.len(), 0);
        // False.rec : (motive : False → Sort u) → (t : False) → motive t
        let expected = pi("motive", arr(c("False"), sort(lp("u"))), pi("t", c("False"), Expr::app(bv(1), bv(0))));
        assert_eq!(rec(&env, "False.rec").cval.ty, expected);
    }

    #[test]
    fn prop_only_elim_or_exists() {
        let mut env = Environment::new();
        let or_ty = pi("a", prop(), pi("b", prop(), prop()));
        let inl = pi("a", prop(), pi("b", prop(), pi("h", bv(1), app(c("Or"), &[bv(2), bv(1)]))));
        let inr = pi("a", prop(), pi("b", prop(), pi("h", bv(0), app(c("Or"), &[bv(2), bv(1)]))));
        env.add(decl(&[], 2, vec![ity("Or", or_ty, vec![("Or.inl", inl), ("Or.inr", inr)])])).unwrap();
        let r = rec(&env, "Or.rec");
        assert!(r.cval.lparams.is_empty());
        // motive : Or a b → Prop
        let ExprKind::Pi(_, _, _, b) = r.cval.ty.kind() else { panic!() };
        let ExprKind::Pi(_, _, _, b) = b.kind() else { panic!() };
        let ExprKind::Pi(_, _, motive_ty, _) = b.kind() else { panic!() };
        assert_eq!(motive_ty, &pi("t", app(c("Or"), &[bv(1), bv(0)]), prop()));

        let u = lp("u");
        let ex_ty = Expr::pi(nm("α"), BinderInfo::Implicit, sort(u.clone()), pi("p", arr(bv(0), prop()), prop()));
        let intro = Expr::pi(
            nm("α"),
            BinderInfo::Implicit,
            sort(u.clone()),
            pi(
                "p",
                arr(bv(0), prop()),
                pi("w", bv(1), pi("h", Expr::app(bv(1), bv(0)), app(cl("Exists", vec![u.clone()]), &[bv(3), bv(2)]))),
            ),
        );
        env.add(decl(&["u"], 2, vec![ity("Exists", ex_ty, vec![("Exists.intro", intro)])])).unwrap();
        let r = rec(&env, "Exists.rec");
        assert_eq!(r.cval.lparams, vec![nm("u")]);
        assert!(!r.k);
    }

    #[test]
    fn sort_u_family_elim() {
        let mut env = Environment::new();
        let u = lp("u");
        let s = cl("S", vec![u.clone()]);
        env.add(decl(&["u"], 0, vec![ity("S", sort(u.clone()), vec![("S.a", s.clone()), ("S.b", s.clone())])]))
            .unwrap();
        // May live in Prop and has two constructors: Prop-only elimination.
        assert_eq!(rec(&env, "S.rec").cval.lparams, vec![nm("u")]);
        assert!(!indv(&env, "S").is_prop);
        let one = cl("One", vec![u.clone()]);
        env.add(decl(&["u"], 0, vec![ity("One", sort(u.clone()), vec![("One.a", one)])])).unwrap();
        assert_eq!(rec(&env, "One.rec").cval.lparams, vec![nm("u_1"), nm("u")]);
        assert!(!rec(&env, "One.rec").k);
    }

    #[test]
    fn prop_with_data_field_in_index_is_large() {
        let mut env = env_nat();
        // I : Nat → Prop | mk : (n : Nat) → I n
        env.add(decl(
            &[],
            0,
            vec![ity("I", arr(nat(), prop()), vec![("I.mk", pi("n", nat(), Expr::app(c("I"), bv(0))))])],
        ))
        .unwrap();
        assert_eq!(rec(&env, "I.rec").cval.lparams, vec![nm("u")]);
        // J : Nat → Prop | mk : (n : Nat) → J zero   (n not an index: Prop-only)
        env.add(decl(
            &[],
            0,
            vec![ity("J", arr(nat(), prop()), vec![("J.mk", pi("n", nat(), Expr::app(c("J"), zero())))])],
        ))
        .unwrap();
        assert!(rec(&env, "J.rec").cval.lparams.is_empty());
        // Universe-too-big fields are fine in Prop.
        env.add(decl(&[], 0, vec![ity("Ex", prop(), vec![("Ex.mk", arr(ty(), c("Ex")))])])).unwrap();
        assert!(rec(&env, "Ex.rec").cval.lparams.is_empty());
    }

    #[test]
    fn mutual_even_odd() {
        let mut env = env_nat();
        let even = |e: Expr| Expr::app(c("Even"), e);
        let odd = |e: Expr| Expr::app(c("Odd"), e);
        env.add(decl(
            &[],
            0,
            vec![
                ity(
                    "Even",
                    arr(nat(), prop()),
                    vec![
                        ("Even.zero", even(zero())),
                        ("Even.succ", pi("n", nat(), arr(odd(bv(0)), even(succ(bv(0)))))),
                    ],
                ),
                ity("Odd", arr(nat(), prop()), vec![("Odd.succ", pi("n", nat(), arr(even(bv(0)), odd(succ(bv(0))))))]),
            ],
        ))
        .unwrap();
        for (n, nrules) in [("Even.rec", 2), ("Odd.rec", 1)] {
            let r = rec(&env, n);
            assert_eq!((r.nmotives, r.nminors, r.nindices), (2, 3, 1));
            assert!(r.cval.lparams.is_empty());
            assert_eq!(r.rules.len(), nrules);
            assert_eq!(r.all, vec![nm("Even"), nm("Odd")]);
        }
        assert!(indv(&env, "Odd").is_rec);
        assert_eq!(ctorv(&env, "Odd.succ").cidx, 0);
    }

    #[test]
    fn mutual_types_iota() {
        let mut env = env_nat();
        env.add(decl(
            &[],
            0,
            vec![
                ity("A", ty(), vec![("A.a0", c("A")), ("A.a1", arr(c("B"), c("A")))]),
                ity("B", ty(), vec![("B.b1", arr(c("A"), c("B")))]),
            ],
        ))
        .unwrap();
        let r = rec(&env, "A.rec");
        assert_eq!(r.cval.lparams, vec![nm("u")]);
        let m = lam("x", c("A"), nat());
        let mb = lam("x", c("B"), nat());
        let a1 = lam("b", c("B"), lam("ih", nat(), succ(bv(0))));
        let b1 = lam("a", c("A"), lam("ih", nat(), succ(bv(0))));
        let major = Expr::app(c("A.a1"), Expr::app(c("B.b1"), c("A.a0")));
        let e = app(cl("A.rec", vec![Level::one()]), &[m, mb, zero(), a1, b1, major]);
        whnf_defeq(&env, &e, &succ(succ(zero())));
    }

    #[test]
    fn vec_indexed_family() {
        let mut env = env_nat();
        let u = lp("u");
        let tu = sort(u.succ());
        let vecu = cl("Vec", vec![u.clone()]);
        let vec_ty = pi("α", tu.clone(), arr(nat(), tu.clone()));
        let nil = pi("α", tu.clone(), app(vecu.clone(), &[bv(0), zero()]));
        let cons = pi(
            "α",
            tu.clone(),
            pi(
                "n",
                nat(),
                pi("a", bv(1), pi("v", app(vecu.clone(), &[bv(2), bv(1)]), app(vecu.clone(), &[bv(3), succ(bv(2))]))),
            ),
        );
        env.add(decl(&["u"], 1, vec![ity("Vec", vec_ty, vec![("Vec.nil", nil), ("Vec.cons", cons)])])).unwrap();
        let r = rec(&env, "Vec.rec");
        assert_eq!(r.cval.lparams, vec![nm("u_1"), nm("u")]);
        assert_eq!((r.nparams, r.nindices, r.nmotives, r.nminors), (1, 1, 1, 2));
        assert_eq!(ctorv(&env, "Vec.cons").nfields, 3);

        // length (cons zero nil) ≡ succ zero
        let l0 = Level::zero();
        let vec0 = cl("Vec", vec![l0.clone()]);
        let motive = lam("n", nat(), lam("v", app(vec0.clone(), &[nat(), bv(0)]), nat()));
        let cons_m = lam(
            "n",
            nat(),
            lam("a", nat(), lam("v", app(vec0.clone(), &[nat(), bv(1)]), lam("ih", nat(), succ(bv(0))))),
        );
        let major = app(
            cl("Vec.cons", vec![l0.clone()]),
            &[nat(), zero(), zero(), app(cl("Vec.nil", vec![l0.clone()]), &[nat()])],
        );
        let e = app(cl("Vec.rec", vec![Level::one(), l0]), &[nat(), motive, zero(), cons_m, succ(zero()), major]);
        whnf_defeq(&env, &e, &succ(zero()));
    }

    #[test]
    fn reflexive_type() {
        let mut env = env_nat();
        let t = c("T");
        env.add(decl(
            &[],
            0,
            vec![ity("T", ty(), vec![("T.leaf", t.clone()), ("T.node", arr(arr(nat(), t.clone()), t.clone()))])],
        ))
        .unwrap();
        let iv = indv(&env, "T");
        assert!(iv.is_rec && iv.is_reflexive);
        // minor for node: (f : Nat → T) → (f_ih : (a : Nat) → motive (f a)) → motive (T.node f)
        let r = rec(&env, "T.rec");
        let motive = lam("x", t.clone(), nat());
        let node_m = lam("f", arr(nat(), t.clone()), lam("ih", arr(nat(), nat()), succ(Expr::app(bv(0), zero()))));
        let major = Expr::app(c("T.node"), lam("x", nat(), c("T.leaf")));
        let e = app(cl("T.rec", vec![Level::one()]), &[motive, zero(), node_m, major]);
        whnf_defeq(&env, &e, &succ(zero()));
        assert_eq!(r.rules[1].nfields, 1);
    }

    #[test]
    fn structure_prod() {
        let mut env = env_nat();
        let (u, v) = (lp("u"), lp("v"));
        let prod = cl("Prod", vec![u.clone(), v.clone()]);
        let pty = pi("α", sort(u.succ()), pi("β", sort(v.succ()), sort(Level::max(&u, &v).succ())));
        let mk = pi(
            "α",
            sort(u.succ()),
            pi("β", sort(v.succ()), pi("fst", bv(1), pi("snd", bv(1), app(prod.clone(), &[bv(3), bv(2)])))),
        );
        env.add(decl(&["u", "v"], 2, vec![ity("Prod", pty, vec![("Prod.mk", mk)])])).unwrap();
        let r = rec(&env, "Prod.rec");
        assert_eq!(r.cval.lparams, vec![nm("u_1"), nm("u"), nm("v")]);
        assert_eq!(ctorv(&env, "Prod.mk").nfields, 2);
        assert!(!indv(&env, "Prod").is_rec);
        // Projections work on the declared structure.
        let z = Level::zero();
        let pair = app(cl("Prod.mk", vec![z.clone(), z.clone()]), &[nat(), nat(), zero(), succ(zero())]);
        let mut tc = TypeChecker::new(&env, &[]);
        let p1 = Expr::proj(nm("Prod"), 1, pair.clone());
        assert_eq!(tc.infer(&p1).unwrap(), nat());
        let w = tc.whnf(&p1).unwrap();
        assert!(tc.is_def_eq(&w, &succ(zero())).unwrap());
        // fst via the recursor
        let motive = lam("p", app(cl("Prod", vec![z.clone(), z.clone()]), &[nat(), nat()]), nat());
        let minor = lam("a", nat(), lam("b", nat(), bv(1)));
        let e = app(cl("Prod.rec", vec![Level::one(), z.clone(), z]), &[nat(), nat(), motive, minor, pair]);
        whnf_defeq(&env, &e, &zero());
    }

    #[test]
    fn non_recursive_through_definitions_ok() {
        let mut env = env_nat();
        // Const := fun (A B : Type) => A ; field `Const Nat C` is just Nat.
        env.add(Declaration::Definition {
            name: nm("Const"),
            lparams: vec![],
            ty: arr(ty(), arr(ty(), ty())),
            value: lam("A", ty(), lam("B", ty(), bv(1))),
            hint: None,
        })
        .unwrap();
        env.add(decl(&[], 0, vec![ity("C", ty(), vec![("C.mk", arr(app(c("Const"), &[nat(), c("C")]), c("C")))])]))
            .unwrap();
        assert!(rec(&env, "C.rec").rules[0].nfields == 1);
    }

    // ------------------------------------------------------------------
    // Rejected declarations

    #[test]
    fn reject_negative_occurrences() {
        let env = env_nat_false();
        let bad = c("Bad");
        let mk = |t: Expr| decl(&[], 0, vec![ity("Bad", ty(), vec![("Bad.mk", arr(t, bad.clone()))])]);
        assert_eq!(reject(&env, mk(arr(bad.clone(), c("False")))), "NonPositive");
        assert_eq!(reject(&env, mk(arr(bad.clone(), nat()))), "NonPositive");
        assert_eq!(reject(&env, mk(arr(arr(arr(bad.clone(), nat()), nat()), bad.clone()))), "NonPositive");
        assert_eq!(reject(&env, mk(arr(arr(bad.clone(), nat()), nat()))), "NonPositive");
        // Negative occurrence hidden behind a definition.
        let mut env2 = env.clone();
        env2.add(Declaration::Definition {
            name: nm("Neg"),
            lparams: vec![],
            ty: arr(ty(), prop()),
            value: lam("X", ty(), arr(bv(0), c("False"))),
            hint: Some(ReducibilityHint::Abbrev),
        })
        .unwrap();
        assert_eq!(reject(&env2, mk(Expr::app(c("Neg"), bad.clone()))), "NonPositive");
    }

    #[test]
    fn reject_mutual_non_positive() {
        let env = env_nat();
        let d = decl(
            &[],
            0,
            vec![
                ity("A", ty(), vec![("A.mk", arr(arr(c("B"), nat()), c("A")))]),
                ity("B", ty(), vec![("B.mk", arr(c("A"), c("B")))]),
            ],
        );
        assert_eq!(reject(&env, d), "NonPositive");
        // A constructor of A returning B.
        let d = decl(
            &[],
            0,
            vec![ity("A", ty(), vec![("A.mk", c("B"))]), ity("B", ty(), vec![("B.mk", arr(c("A"), c("B")))])],
        );
        assert_eq!(reject(&env, d), "BadConstructor");
    }

    #[test]
    fn reject_index_mentioning_type() {
        let mut env = env_nat();
        env.add(Declaration::Axiom { name: nm("f"), lparams: vec![], ty: arr(ty(), nat()) }).unwrap();
        let i = |e: Expr| Expr::app(c("I"), e);
        let weird = i(Expr::app(c("f"), i(zero())));
        let d = decl(&[], 0, vec![ity("I", arr(nat(), ty()), vec![("I.mk", weird.clone())])]);
        assert_eq!(reject(&env, d), "BadConstructor");
        let d = decl(&[], 0, vec![ity("I", arr(nat(), ty()), vec![("I.mk", arr(weird, i(zero())))])]);
        assert_eq!(reject(&env, d), "NonPositive");
    }

    #[test]
    fn reject_bad_constructor_results() {
        let env = env_nat();
        // returns another type
        assert_eq!(reject(&env, decl(&[], 0, vec![ity("Bad", ty(), vec![("Bad.mk", nat())])])), "BadConstructor");
        // wrong parameter in the result
        let p_ty = pi("α", ty(), ty());
        let d = decl(&[], 1, vec![ity("P", p_ty.clone(), vec![("P.mk", pi("α", ty(), Expr::app(c("P"), nat())))])]);
        assert_eq!(reject(&env, d), "BadConstructor");
        // missing parameter binder
        let d = decl(&[], 1, vec![ity("P", p_ty.clone(), vec![("P.mk", Expr::app(c("P"), nat()))])]);
        assert_eq!(reject(&env, d), "BadConstructor");
        // parameter of the wrong type
        let d = decl(&[], 1, vec![ity("P", p_ty.clone(), vec![("P.mk", pi("α", prop(), Expr::app(c("P"), nat())))])]);
        assert_eq!(reject(&env, d), "BadConstructor");
        // wrong universe arguments
        let d = decl(&["u"], 0, vec![ity("L", ty(), vec![("L.mk", cl("L", vec![Level::zero()]))])]);
        assert_eq!(reject(&env, d), "BadConstructor");
        // wrong number of indices
        let d = decl(&[], 0, vec![ity("Q", arr(nat(), ty()), vec![("Q.mk", c("Q"))])]);
        assert!(matches!(reject(&env, d), "BadConstructor" | "TypeExpected"));
    }

    #[test]
    fn reject_universe_too_big() {
        let env = env_nat();
        let d = decl(&[], 0, vec![ity("Big", ty(), vec![("Big.mk", arr(ty(), c("Big")))])]);
        assert_eq!(reject(&env, d), "UniverseTooBig");
        let u = lp("u");
        let d = decl(&["u"], 0, vec![ity("Big", sort(u.clone()), vec![("Big.mk", arr(ty(), cl("Big", vec![u])))])]);
        assert_eq!(reject(&env, d), "UniverseTooBig");
    }

    #[test]
    fn reject_bad_types() {
        let env = env_nat();
        // mismatched mutual levels
        let d = decl(&[], 0, vec![ity("A", ty(), vec![]), ity("B", prop(), vec![])]);
        assert_eq!(reject(&env, d), "InvalidInductive");
        // mismatched mutual parameters
        let d = decl(&[], 1, vec![ity("A", pi("a", ty(), ty()), vec![]), ity("B", pi("a", prop(), ty()), vec![])]);
        assert_eq!(reject(&env, d), "InvalidInductive");
        // too few parameters
        let d = decl(&[], 1, vec![ity("A", ty(), vec![])]);
        assert_eq!(reject(&env, d), "InvalidInductive");
        // not ending in a sort
        let d = decl(&[], 0, vec![ity("A", nat(), vec![])]);
        assert_eq!(reject(&env, d), "InvalidInductive");
        // types may not refer to the block
        let d = decl(&[], 0, vec![ity("A", ty(), vec![]), ity("B", arr(c("A"), ty()), vec![])]);
        assert_eq!(reject(&env, d), "UnknownConstant");
        // not closed
        let d = decl(&[], 0, vec![ity("A", Expr::fvar(FVarId::fresh()), vec![])]);
        assert_eq!(reject(&env, d), "NotClosed");
        // empty block
        assert_eq!(reject(&env, decl(&[], 0, vec![])), "InvalidInductive");
        // duplicate universe parameters
        assert_eq!(reject(&env, decl(&["u", "u"], 0, vec![ity("A", ty(), vec![])])), "DuplicateLevelParam");
        // undeclared universe parameter
        assert_eq!(reject(&env, decl(&[], 0, vec![ity("A", sort(lp("v")), vec![])])), "UndeclaredLevelParam");
    }

    #[test]
    fn reject_name_clashes() {
        let env = env_nat();
        let a = c("A");
        assert_eq!(
            reject(&env, decl(&[], 0, vec![ity("A", ty(), vec![("A.mk", a.clone()), ("A.mk", a.clone())])])),
            "AlreadyDeclared"
        );
        assert_eq!(reject(&env, decl(&[], 0, vec![ity("A", ty(), vec![("A.rec", a.clone())])])), "AlreadyDeclared");
        assert_eq!(reject(&env, decl(&[], 0, vec![ity("A", ty(), vec![("A", a.clone())])])), "AlreadyDeclared");
        assert_eq!(reject(&env, nat_decl()), "AlreadyDeclared");
        assert_eq!(reject(&env, decl(&[], 0, vec![ity("A", ty(), vec![("Nat.zero", a.clone())])])), "AlreadyDeclared");
        assert_eq!(reject(&env, decl(&[], 0, vec![ity("A", ty(), vec![]), ity("A", ty(), vec![])])), "AlreadyDeclared");
    }

    fn env_nat_list() -> Environment {
        let mut env = env_nat();
        let u = lp("u");
        let tu = sort(u.succ());
        let list = cl("List", vec![u.clone()]);
        env.add(decl(
            &["u"],
            1,
            vec![ity(
                "List",
                pi("α", tu.clone(), tu.clone()),
                vec![
                    ("List.nil", pi("α", tu.clone(), Expr::app(list.clone(), bv(0)))),
                    (
                        "List.cons",
                        pi(
                            "α",
                            tu.clone(),
                            arr(bv(0), arr(Expr::app(list.clone(), bv(0)), Expr::app(list.clone(), bv(0)))),
                        ),
                    ),
                ],
            )],
        ))
        .unwrap();
        env
    }

    #[test]
    fn nested_accepted() {
        let mut env = env_nat_list();
        let t = c("T");
        let list0 = cl("List", vec![Level::zero()]);
        env.add(decl(&[], 0, vec![ity("T", ty(), vec![("T.mk", arr(Expr::app(list0, t.clone()), t))])])).unwrap();
        assert_eq!(indv(&env, "T").nnested, 1);
        assert_eq!(rec(&env, "T.rec_1").induct, nm("List"));
        assert_eq!(indv(&env, "List").nnested, 0);
    }

    #[test]
    fn uniform_occurrences() {
        let env = env_nat();
        // An occurrence that whnf erases is still rejected (as in Lean).
        let mut env2 = env.clone();
        env2.add(Declaration::Definition {
            name: nm("Ignore"),
            lparams: vec![],
            ty: arr(ty(), ty()),
            value: lam("X", ty(), nat()),
            hint: None,
        })
        .unwrap();
        let p = |e: Expr| Expr::app(c("P"), e);
        let d = decl(
            &[],
            1,
            vec![ity("P", arr(ty(), ty()), vec![("P.mk", pi("α", ty(), arr(Expr::app(c("Ignore"), p(nat())), p(bv(0)))))])],
        );
        assert_eq!(reject(&env2, d), "BadConstructor");
        // Unapplied occurrence.
        let d = decl(
            &[],
            1,
            vec![ity("P", arr(ty(), ty()), vec![("P.mk", pi("α", ty(), arr(Expr::app(c("Ignore"), c("P")), p(bv(0)))))])],
        );
        assert!(matches!(reject(&env2, d), "BadConstructor"));
        // The uniform version is fine.
        let d = decl(
            &[],
            1,
            vec![ity("P", arr(ty(), ty()), vec![("P.mk", pi("α", ty(), arr(Expr::app(c("Ignore"), p(bv(0))), p(bv(0)))))])],
        );
        env2.add(d).unwrap();
    }

    #[test]
    fn nested_self_check_catches_bad_translation() {
        let env = Arc::new(env_nat_list());
        let t = c("T");
        let list0 = cl("List", vec![Level::zero()]);
        let Declaration::Inductive(d) =
            decl(&[], 0, vec![ity("T", ty(), vec![("T.mk", arr(Expr::app(list0, t.clone()), t))])])
        else {
            unreachable!()
        };
        let (block, g) = generate(&env, &d).unwrap();
        assert!(defense_check(&env, &block, &g).is_ok());
        let rec1 = |g: &mut Generated| -> (usize, usize) {
            let k = g
                .consts
                .iter()
                .position(|c| c.name() == &nm("T.rec_1"))
                .expect("T.rec_1 generated");
            let first_rec = g.consts.iter().position(|c| matches!(c, ConstantInfo::Recursor(_))).unwrap();
            (k, k - first_rec)
        };

        // Swap the constructor names of T.rec_1's rules: iota now picks the
        // wrong right-hand side.
        let (block, mut g) = generate(&env, &d).unwrap();
        let (k, _) = rec1(&mut g);
        if let ConstantInfo::Recursor(r) = &mut g.consts[k] {
            let a = r.rules[0].ctor.clone();
            r.rules[0].ctor = r.rules[1].ctor.clone();
            r.rules[1].ctor = a;
        }
        assert_eq!(defense_check(&env, &block, &g).unwrap_err().code(), "InvalidInductive");

        // A wrong rule RHS (the IH calls through T.rec and T.rec_1 swapped)
        // is caught.
        let (block, mut g) = generate(&env, &d).unwrap();
        let (k, gi) = rec1(&mut g);
        let swap = |e: &Expr| {
            e.replace(&mut |s, _| {
                if s.is_const_named(&nm("T.rec_1")) {
                    Some(cl("T.rec", vec![lp("u")]))
                } else if s.is_const_named(&nm("T.rec")) {
                    Some(cl("T.rec_1", vec![lp("u")]))
                } else {
                    None
                }
            })
        };
        if let ConstantInfo::Recursor(r) = &mut g.consts[k] {
            r.rules[1].rhs = swap(&r.rules[1].rhs);
            g.recs[gi].rules[1].rhs = r.rules[1].rhs.clone();
        }
        assert_eq!(defense_check(&env, &block, &g).unwrap_err().code(), "InvalidInductive");

        // A constructor type that is not the restored one is caught by the
        // final re-check if it is ill-typed.
        let (block, mut g) = generate(&env, &d).unwrap();
        for ci in g.consts.iter_mut() {
            if let ConstantInfo::Constructor(cv) = ci {
                cv.cval.ty = arr(Expr::app(cl("List", vec![Level::one()]), c("T")), c("T"));
            }
        }
        assert!(defense_check(&env, &block, &g).is_err());
    }

    // ------------------------------------------------------------------
    // Defense in depth

    #[test]
    fn self_check_catches_bad_rules() {
        let env = Arc::new(env_nat());
        let Declaration::Inductive(d) =
            decl(&[], 0, vec![ity("N2", ty(), vec![("N2.z", c("N2")), ("N2.s", arr(c("N2"), c("N2")))])])
        else {
            unreachable!()
        };
        let (block, g) = generate(&env, &d).unwrap();
        assert!(defense_check(&env, &block, &g).is_ok());

        // Swap the two rules' right-hand sides: types no longer agree.
        let tamper = |g: &mut Generated, f: &mut dyn FnMut(&mut Vec<RecursorRule>, &mut Vec<GenRule>)| {
            for ci in g.consts.iter_mut() {
                if let ConstantInfo::Recursor(r) = ci {
                    f(&mut r.rules, &mut g.recs[0].rules);
                }
            }
        };
        let (block, mut g) = generate(&env, &d).unwrap();
        tamper(&mut g, &mut |rules, gr| {
            let (a, b) = (rules[0].rhs.clone(), rules[1].rhs.clone());
            rules[0].rhs = b.clone();
            rules[1].rhs = a.clone();
            gr[0].rhs = b;
            gr[1].rhs = a;
        });
        assert_eq!(defense_check(&env, &block, &g).unwrap_err().code(), "InvalidInductive");

        // Drop the IH (replace it by the field): ill-typed rule.
        let (block, mut g) = generate(&env, &d).unwrap();
        tamper(&mut g, &mut |rules, gr| {
            // λ motive z s n, s n n
            let s_ty =
                pi("n", c("N2"), pi("ih", Expr::app(bv(2), bv(0)), Expr::app(bv(3), Expr::app(c("N2.s"), bv(1)))));
            let body = lam("n", c("N2"), app(bv(1), &[bv(0), bv(0)]));
            let bad =
                lam("motive", arr(c("N2"), sort(lp("u"))), lam("z", Expr::app(bv(0), c("N2.z")), lam("s", s_ty, body)));
            rules[1].rhs = bad.clone();
            gr[1].rhs = bad;
        });
        assert_eq!(defense_check(&env, &block, &g).unwrap_err().code(), "InvalidInductive");

        // Wrong field count in the stored rule: iota no longer fires.
        let (block, mut g) = generate(&env, &d).unwrap();
        tamper(&mut g, &mut |rules, _| rules[1].nfields = 0);
        assert_eq!(defense_check(&env, &block, &g).unwrap_err().code(), "InvalidInductive");
    }
}
