//! The type checker: type inference, weak-head normalization and
//! definitional equality.
//!
//! A `TypeChecker` is created per declaration. It owns the local context
//! (free variables introduced when going under binders) and caches. Caches
//! are sound to keep for the checker's whole lifetime because free variable
//! ids are globally unique and a local's type/value never changes once
//! created, and the universe parameters in scope are fixed.

use crate::env::{ConstantInfo, Environment, RecursorVal, ReducibilityHint, names};
use crate::error::{KResult, KernelError};
use crate::expr::{BinderInfo, Expr, ExprKind, FVarId, Literal};
use crate::level::Level;
use crate::name::Name;
use num_bigint::BigUint;
use num_traits::{One, Zero};
use rustc_hash::{FxHashMap, FxHashSet};

#[derive(Clone, Debug)]
pub struct LocalDecl {
    pub name: Name,
    pub info: BinderInfo,
    pub ty: Expr,
    /// `Some` for let-bound locals (unfolded by zeta-delta in `whnf_core`).
    pub value: Option<Expr>,
}

/// Union-find over terms that have been proven definitionally equal.
#[derive(Default)]
struct EquivManager {
    ids: FxHashMap<Expr, usize>,
    parent: Vec<usize>,
}

impl EquivManager {
    fn id(&mut self, e: &Expr) -> usize {
        if let Some(&i) = self.ids.get(e) {
            return i;
        }
        let i = self.parent.len();
        self.parent.push(i);
        self.ids.insert(e.clone(), i);
        i
    }
    fn find(&mut self, mut i: usize) -> usize {
        while self.parent[i] != i {
            self.parent[i] = self.parent[self.parent[i]];
            i = self.parent[i];
        }
        i
    }
    fn is_equiv(&mut self, a: &Expr, b: &Expr) -> bool {
        if a == b {
            return true;
        }
        let (Some(&i), Some(&j)) = (self.ids.get(a), self.ids.get(b)) else { return false };
        self.find(i) == self.find(j)
    }
    /// Record `a ≡ b`; returns the number of terms new to the store.
    fn add_equiv(&mut self, a: &Expr, b: &Expr) -> u64 {
        let n = self.parent.len();
        let i = self.id(a);
        let j = self.id(b);
        let ri = self.find(i);
        let rj = self.find(j);
        if ri != rj {
            self.parent[ri] = rj;
        }
        (self.parent.len() - n) as u64
    }
}

pub struct TypeChecker<'a> {
    env: &'a Environment,
    lparams: &'a [Name],
    lctx: FxHashMap<FVarId, LocalDecl>,
    infer_cache: FxHashMap<Expr, Expr>,
    infer_only_cache: FxHashMap<Expr, Expr>,
    whnf_core_cache: FxHashMap<Expr, Expr>,
    whnf_cache: FxHashMap<Expr, Expr>,
    eqv: EquivManager,
    failure_cache: FxHashSet<(Expr, Expr)>,
    /// Current nesting of the recursive hubs (`infer_core`, `whnf_core`,
    /// `whnf`, `is_def_eq_core`). Every recursion cycle of the checker passes
    /// through one of them, so bounding this bounds the native stack.
    depth: u32,
    max_depth: u32,
    /// Units of the memory budget used so far (never refunded).
    mem: u64,
    max_mem: u64,
}

/// Default recursion-depth budget of a checker (see
/// `Environment::set_max_rec_depth`). Measured stack use per unit of depth is
/// at most ~0.75 KiB in the test (`opt-level = 1`) and release profiles, so
/// the default needs about 3 MiB and is safe on an 8 MiB thread. Unoptimized
/// (`opt-level = 0`) builds use up to ~8 KiB per unit: run them on a stack of
/// at least 64 MiB (the CLIs use 256 MiB) or lower the budget.
pub const DEFAULT_MAX_REC_DEPTH: u32 = 4000;

/// Default memory budget of a checker (DESIGN.md §7a; configurable with
/// `Environment::set_max_memory`): one unit per entry added to its caches
/// (`whnf_core` pays for an intermediate term when it records it, before
/// the entry is written) and one unit per `LIMBS_PER_UNIT` 64-bit
/// limbs of every Nat literal it computes; past it, `MemoryLimit`. Without
/// it, a declaration that unfolds unary arithmetic on growing numerals
/// keeps every intermediate literal alive in the caches and exhausts the
/// machine's memory.
pub const DEFAULT_MAX_MEMORY: u64 = 1 << 22;
/// Limbs of a computed Nat literal per unit of the memory budget.
pub const LIMBS_PER_UNIT: u64 = 32;

impl<'a> TypeChecker<'a> {
    /// `lparams`: the universe parameters in scope (those of the declaration
    /// being checked). Any other universe parameter is rejected.
    pub fn new(env: &'a Environment, lparams: &'a [Name]) -> TypeChecker<'a> {
        TypeChecker {
            env,
            lparams,
            lctx: FxHashMap::default(),
            infer_cache: FxHashMap::default(),
            infer_only_cache: FxHashMap::default(),
            whnf_core_cache: FxHashMap::default(),
            whnf_cache: FxHashMap::default(),
            eqv: EquivManager::default(),
            failure_cache: FxHashSet::default(),
            depth: 0,
            max_depth: env.max_rec_depth(),
            mem: 0,
            max_mem: env.max_memory(),
        }
    }

    /// Charge `n` units against the memory budget. The count only grows, so
    /// once it is exceeded every later charge fails too.
    fn charge(&mut self, n: u64) -> KResult<()> {
        self.mem = self.mem.saturating_add(n);
        if self.mem > self.max_mem {
            return Err(KernelError::MemoryLimit(format!("checker memory budget of {} units exceeded", self.max_mem)));
        }
        Ok(())
    }

    /// A Nat literal computed by the checker, charged for its size.
    fn new_nat_lit(&mut self, n: BigUint) -> KResult<Expr> {
        self.charge(n.bits() / 64 / LIMBS_PER_UNIT)?;
        Ok(Expr::nat_lit(n))
    }

    /// Enter one of the recursive hubs; fails with `DeepRecursion` once the
    /// budget is exhausted. Every successful `enter` is paired with `leave`.
    #[inline]
    fn enter(&mut self) -> KResult<()> {
        if self.depth >= self.max_depth {
            return Err(KernelError::DeepRecursion(format!("checker recursion depth exceeds {}", self.max_depth)));
        }
        self.depth += 1;
        Ok(())
    }

    #[inline]
    fn leave(&mut self) {
        self.depth -= 1;
    }

    fn level_too_deep(l: &Level) -> KernelError {
        KernelError::DeepRecursion(format!(
            "universe level nested {} deep (limit {}): {l}",
            l.depth(),
            crate::level::MAX_DEPTH
        ))
    }

    /// `∀σ. ⟦a⟧σ = ⟦b⟧σ`, refusing levels too deep for the decision procedure.
    pub fn level_equiv(&self, a: &Level, b: &Level) -> KResult<bool> {
        a.try_is_equiv(b).ok_or_else(|| Self::level_too_deep(if a.is_too_deep() { a } else { b }))
    }

    /// `∀σ. ⟦a⟧σ ≥ ⟦b⟧σ`, refusing levels too deep for the decision procedure.
    pub fn level_geq(&self, a: &Level, b: &Level) -> KResult<bool> {
        a.try_is_geq(b).ok_or_else(|| Self::level_too_deep(if a.is_too_deep() { a } else { b }))
    }

    pub fn level_is_zero(&self, l: &Level) -> KResult<bool> {
        self.level_geq(&Level::zero(), l)
    }

    pub fn level_is_nonzero(&self, l: &Level) -> KResult<bool> {
        self.level_geq(l, &Level::one())
    }

    fn levels_equiv(&self, a: &[Level], b: &[Level]) -> KResult<bool> {
        if a.len() != b.len() {
            return Ok(false);
        }
        for (x, y) in a.iter().zip(b) {
            if !self.level_equiv(x, y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn same_head_const(&self, t: &Expr, s: &Expr) -> KResult<bool> {
        match (t.get_app_fn().as_const(), s.get_app_fn().as_const()) {
            (Some((n1, l1)), Some((n2, l2))) => Ok(n1 == n2 && self.levels_equiv(l1, l2)?),
            _ => Ok(false),
        }
    }

    pub fn env(&self) -> &'a Environment {
        self.env
    }

    // ------------------------------------------------------------------
    // Local context

    /// Introduce a fresh local `name : ty` and return it as an `FVar`.
    pub fn mk_local(&mut self, name: Name, info: BinderInfo, ty: Expr) -> Expr {
        let id = FVarId::fresh();
        self.lctx.insert(id, LocalDecl { name, info, ty, value: None });
        Expr::fvar(id)
    }

    pub fn mk_let_local(&mut self, name: Name, ty: Expr, value: Expr) -> Expr {
        let id = FVarId::fresh();
        self.lctx.insert(id, LocalDecl { name, info: BinderInfo::Default, ty, value: Some(value) });
        Expr::fvar(id)
    }

    pub fn local_decl(&self, x: &Expr) -> Option<&LocalDecl> {
        self.lctx.get(&x.as_fvar()?)
    }

    /// `Π (xs), body` where `xs` are locals of this checker.
    pub fn mk_pi(&self, xs: &[Expr], body: &Expr) -> Expr {
        self.mk_binding(true, xs, body)
    }

    /// `λ (xs), body` where `xs` are locals of this checker.
    pub fn mk_lambda(&self, xs: &[Expr], body: &Expr) -> Expr {
        self.mk_binding(false, xs, body)
    }

    fn mk_binding(&self, pi: bool, xs: &[Expr], body: &Expr) -> Expr {
        let ids: Vec<FVarId> = xs.iter().map(|x| x.as_fvar().expect("mk_binding: not a local")).collect();
        let mut r = body.abstract_fvars(&ids);
        for i in (0..xs.len()).rev() {
            let d = self.lctx.get(&ids[i]).expect("mk_binding: unknown local");
            let ty = d.ty.abstract_fvars(&ids[..i]);
            r = match &d.value {
                Some(v) => Expr::let_(d.name.clone(), ty, v.abstract_fvars(&ids[..i]), r),
                None if pi => Expr::pi(d.name.clone(), d.info, ty, r),
                None => Expr::lam(d.name.clone(), d.info, ty, r),
            };
        }
        r
    }

    // ------------------------------------------------------------------
    // Inference

    /// Infer the type of `e`, fully checking it.
    pub fn infer(&mut self, e: &Expr) -> KResult<Expr> {
        self.infer_core(e, false)
    }

    /// Infer the type of `e`, assuming it is well-typed (skips checks).
    pub fn infer_only(&mut self, e: &Expr) -> KResult<Expr> {
        self.infer_core(e, true)
    }

    /// Check `e` is a type; return its universe level.
    pub fn ensure_type(&mut self, e: &Expr) -> KResult<Level> {
        let t = self.infer(e)?;
        self.ensure_sort(&t, e)
    }

    /// `t` (the type of `e`) must reduce to a sort.
    pub fn ensure_sort(&mut self, t: &Expr, e: &Expr) -> KResult<Level> {
        if let Some(l) = t.as_sort() {
            return Ok(l.clone());
        }
        let w = self.whnf(t)?;
        match w.as_sort() {
            Some(l) => Ok(l.clone()),
            None => Err(KernelError::TypeExpected { expr: e.clone(), ty: t.clone() }),
        }
    }

    /// `t` (the type of `e`) must reduce to a Pi.
    pub fn ensure_pi(&mut self, t: &Expr, e: &Expr) -> KResult<Expr> {
        if t.is_pi() {
            return Ok(t.clone());
        }
        let w = self.whnf(t)?;
        if w.is_pi() { Ok(w) } else { Err(KernelError::FunctionExpected { expr: e.clone(), ty: t.clone() }) }
    }

    /// Is `ty` a proposition, i.e. `ty : Prop`?
    pub fn is_prop(&mut self, ty: &Expr) -> KResult<bool> {
        let s = self.infer_only(ty)?;
        let s = self.whnf(&s)?;
        match s.as_sort() {
            Some(l) => self.level_is_zero(l),
            None => Ok(false),
        }
    }

    /// Is `e` a proof, i.e. `e : p` with `p : Prop`?
    pub fn is_proof(&mut self, e: &Expr) -> KResult<Option<Expr>> {
        let t = self.infer_only(e)?;
        Ok(if self.is_prop(&t)? { Some(t) } else { None })
    }

    fn check_level(&self, l: &Level) -> KResult<()> {
        if l.has_mvar() {
            return Err(KernelError::HasMetavariable(Expr::sort(l.clone())));
        }
        if l.is_too_deep() {
            return Err(Self::level_too_deep(l));
        }
        match l.undeclared_param(self.lparams) {
            Some(p) => Err(KernelError::UndeclaredLevelParam(p)),
            None => Ok(()),
        }
    }

    fn infer_core(&mut self, e: &Expr, infer_only: bool) -> KResult<Expr> {
        if e.has_loose_bvars() {
            return Err(KernelError::LooseBVar(e.clone()));
        }
        let cache = if infer_only { &self.infer_only_cache } else { &self.infer_cache };
        if let Some(t) = cache.get(e) {
            return Ok(t.clone());
        }
        self.enter()?;
        let r = self.infer_core_uncached(e, infer_only);
        self.leave();
        let r = r?;
        let cache = if infer_only { &mut self.infer_only_cache } else { &mut self.infer_cache };
        if cache.insert(e.clone(), r.clone()).is_none() {
            self.charge(1)?;
        }
        Ok(r)
    }

    fn infer_core_uncached(&mut self, e: &Expr, infer_only: bool) -> KResult<Expr> {
        Ok(match e.kind() {
            ExprKind::BVar(_) => unreachable!("handled by loose bvar check"),
            ExprKind::FVar(id) => match self.lctx.get(id) {
                Some(d) => d.ty.clone(),
                None => return Err(KernelError::UnknownFVar(e.clone())),
            },
            ExprKind::Sort(l) => {
                if !infer_only {
                    self.check_level(l)?;
                }
                Expr::sort(l.succ())
            }
            ExprKind::Const(n, ls) => self.infer_const(n, ls, infer_only)?,
            ExprKind::App(..) => self.infer_app(e, infer_only)?,
            ExprKind::Lam(..) => self.infer_lambda(e, infer_only)?,
            ExprKind::Pi(..) => self.infer_pi(e, infer_only)?,
            ExprKind::Let(..) => self.infer_let(e, infer_only)?,
            ExprKind::Lit(Literal::Nat(_)) => {
                if !self.env.extensions().nat {
                    return Err(KernelError::InvalidLiteral("Nat literal used before `Nat` is declared".into()));
                }
                Expr::cnst(names::nat(), Vec::<Level>::new())
            }
            ExprKind::Lit(Literal::Str(_)) => {
                if !self.env.extensions().string {
                    return Err(KernelError::InvalidLiteral(
                        "String literal used before `String` is declared with the standard shape".into(),
                    ));
                }
                Expr::cnst(names::string(), Vec::<Level>::new())
            }
            ExprKind::Proj(s, i, x) => self.infer_proj(e, s, *i, x, infer_only)?,
            ExprKind::MVar(_) => return Err(KernelError::HasMetavariable(e.clone())),
        })
    }

    fn infer_const(&mut self, n: &Name, ls: &[Level], infer_only: bool) -> KResult<Expr> {
        let c = self.env.get(n).ok_or_else(|| KernelError::UnknownConstant(n.clone()))?;
        let ps = c.lparams();
        if ps.len() != ls.len() {
            return Err(KernelError::WrongNumLevels { name: n.clone(), expected: ps.len(), got: ls.len() });
        }
        if !infer_only {
            for l in ls {
                self.check_level(l)?;
            }
        }
        Ok(c.ty().instantiate_lparams(ps, ls))
    }

    fn infer_app(&mut self, e: &Expr, infer_only: bool) -> KResult<Expr> {
        let (f, args) = e.get_app_fn_args();
        if infer_only {
            // Walk the spine instantiating the function type lazily.
            let mut ft = self.infer_core(f, true)?;
            let mut j = 0;
            for i in 0..args.len() {
                match ft.kind() {
                    ExprKind::Pi(_, _, _, b) => ft = b.clone(),
                    _ => {
                        ft = ft.instantiate_rev(&args[j..i]);
                        ft = self.ensure_pi(&ft, e)?;
                        j = i;
                        let ExprKind::Pi(_, _, _, b) = ft.kind() else { unreachable!() };
                        ft = b.clone();
                    }
                }
            }
            Ok(ft.instantiate_rev(&args[j..]))
        } else {
            // Iterate over the spine (no recursion on the function part), so
            // an application to 10⁵ arguments is not a deep recursion.
            // `apps[i]` is the partial application `f a₀ … aᵢ`.
            let mut apps: Vec<&Expr> = Vec::with_capacity(args.len());
            let mut cur = e;
            while let ExprKind::App(g, _) = cur.kind() {
                apps.push(cur);
                cur = g;
            }
            apps.reverse();
            //
            // The function type is instantiated lazily, as in infer-only
            // mode: `ft` is under binders for `args[j..i]`, and only each
            // domain is instantiated for the comparison (instantiating the
            // whole remaining type once per argument is quadratic for big
            // types like recursors'). Instantiation commutes with `Pi`, so
            // this computes exactly the same domains and result type as
            // instantiating after every argument.
            let mut ft = self.infer_core(f, false)?;
            let mut j = 0;
            for (i, a) in args.iter().enumerate() {
                if !ft.is_pi() {
                    let fun = if i == 0 { f } else { apps[i - 1] };
                    ft = self.ensure_pi(&ft.instantiate_rev(&args[j..i]), fun)?;
                    j = i;
                }
                let at = self.infer_core(a, false)?;
                let ExprKind::Pi(_, _, dom, body) = ft.kind() else { unreachable!() };
                let dom = dom.instantiate_rev(&args[j..i]);
                if !self.is_def_eq(&at, &dom)? {
                    return Err(KernelError::AppTypeMismatch { app: apps[i].clone(), expected: dom, got: at });
                }
                ft = body.clone();
            }
            Ok(ft.instantiate_rev(&args[j..]))
        }
    }

    fn infer_lambda(&mut self, e: &Expr, infer_only: bool) -> KResult<Expr> {
        let mut xs: Vec<Expr> = Vec::new();
        let mut cur = e.clone();
        while let ExprKind::Lam(n, bi, d, b) = cur.kind() {
            let d = d.instantiate_rev(&xs);
            if !infer_only {
                self.ensure_type(&d)?;
            }
            xs.push(self.mk_local(n.clone(), *bi, d));
            cur = b.clone();
        }
        let body = cur.instantiate_rev(&xs);
        let r = self.infer_core(&body, infer_only)?;
        Ok(self.mk_pi(&xs, &r))
    }

    fn infer_pi(&mut self, e: &Expr, infer_only: bool) -> KResult<Expr> {
        let mut xs: Vec<Expr> = Vec::new();
        let mut us: Vec<Level> = Vec::new();
        let mut cur = e.clone();
        while let ExprKind::Pi(n, bi, d, b) = cur.kind() {
            let d = d.instantiate_rev(&xs);
            let s = self.infer_core(&d, infer_only)?;
            us.push(self.ensure_sort(&s, &d)?);
            xs.push(self.mk_local(n.clone(), *bi, d));
            cur = b.clone();
        }
        let body = cur.instantiate_rev(&xs);
        let s = self.infer_core(&body, infer_only)?;
        let mut r = self.ensure_sort(&s, &body)?;
        for u in us.iter().rev() {
            r = Level::imax(u, &r);
        }
        Ok(Expr::sort(r))
    }

    /// `let x₁ := v₁; …; let xₙ := vₙ; b`: the whole telescope is opened
    /// iteratively (as in Lean 4's `infer_let`), so deep `let` chains are not
    /// a deep recursion. Each `vᵢ` is substituted back into the result type.
    fn infer_let(&mut self, e: &Expr, infer_only: bool) -> KResult<Expr> {
        let mut xs: Vec<Expr> = Vec::new();
        let mut vals: Vec<Expr> = Vec::new();
        let mut cur = e.clone();
        while let ExprKind::Let(n, ty, val, body) = cur.kind() {
            let ty = ty.instantiate_rev(&xs);
            let val = val.instantiate_rev(&xs);
            if !infer_only {
                self.ensure_type(&ty)?;
                let vt = self.infer(&val)?;
                if !self.is_def_eq(&vt, &ty)? {
                    return Err(KernelError::LetTypeMismatch { expected: ty, got: vt });
                }
            }
            xs.push(self.mk_let_local(n.clone(), ty, val.clone()));
            vals.push(val);
            cur = body.clone();
        }
        let mut r = self.infer_core(&cur.instantiate_rev(&xs), infer_only)?;
        for (x, v) in xs.iter().zip(&vals).rev() {
            let id = x.as_fvar().expect("let local");
            if r.has_fvar() {
                r = r.abstract_fvars(&[id]).instantiate1(v);
            }
        }
        Ok(r)
    }

    fn infer_proj(&mut self, e: &Expr, s: &Name, idx: u32, x: &Expr, infer_only: bool) -> KResult<Expr> {
        let bad = || KernelError::InvalidProj(e.clone());
        let xt = self.infer_core(x, infer_only)?;
        let xt = self.whnf(&xt)?;
        let (head, args) = xt.get_app_fn_args();
        let (hn, ls) = head.as_const().ok_or_else(bad)?;
        if hn != s {
            return Err(bad());
        }
        let Some(ConstantInfo::Inductive(iv)) = self.env.get(s) else { return Err(bad()) };
        if iv.ctors.len() != 1 || iv.nindices != 0 || iv.all.len() != 1 || args.len() != iv.nparams as usize {
            return Err(bad());
        }
        let is_prop_struct = iv.is_prop;
        let Some(ConstantInfo::Constructor(cv)) = self.env.get(&iv.ctors[0]) else { return Err(bad()) };
        if idx >= cv.nfields || ls.len() != cv.cval.lparams.len() {
            return Err(bad());
        }
        let mut r = cv.cval.ty.instantiate_lparams(&cv.cval.lparams, ls);
        for a in &args {
            r = self.whnf(&r)?;
            let ExprKind::Pi(_, _, _, b) = r.kind() else { return Err(bad()) };
            r = b.instantiate1(a);
        }
        for i in 0..idx {
            r = self.whnf(&r)?;
            let ExprKind::Pi(_, _, d, b) = r.kind() else { return Err(bad()) };
            if b.has_loose_bvar(0) {
                // Later fields depend on this one: in a Prop structure, this
                // field must itself be a proof, or we would leak data.
                if is_prop_struct && !self.is_prop(d)? {
                    return Err(bad());
                }
                r = b.instantiate1(&Expr::proj(s.clone(), i, x.clone()));
            } else {
                r = b.clone();
            }
        }
        r = self.whnf(&r)?;
        let ExprKind::Pi(_, _, d, _) = r.kind() else { return Err(bad()) };
        let d = d.clone();
        if is_prop_struct && !self.is_prop(&d)? {
            return Err(bad());
        }
        Ok(d)
    }

    // ------------------------------------------------------------------
    // Reduction

    /// Weak-head normalize without unfolding definitions (beta, zeta,
    /// zeta-delta for let-locals, iota, projections).
    pub fn whnf_core(&mut self, e: &Expr) -> KResult<Expr> {
        match e.kind() {
            ExprKind::BVar(_)
            | ExprKind::Sort(_)
            | ExprKind::Pi(..)
            | ExprKind::Lam(..)
            | ExprKind::Lit(_)
            | ExprKind::Const(..)
            | ExprKind::MVar(_) => return Ok(e.clone()),
            ExprKind::FVar(id) if self.lctx.get(id).is_none_or(|d| d.value.is_none()) => return Ok(e.clone()),
            _ => {}
        }
        if let Some(r) = self.whnf_core_cache.get(e) {
            return Ok(r.clone());
        }
        self.enter()?;
        let mut visited: Vec<Expr> = Vec::new();
        let r = self.whnf_core_loop(e, &mut visited);
        self.leave();
        let r = r?;
        // Every intermediate term reduces to the same result (as with the
        // recursive formulation, which cached each step).
        // (`visited` entries were charged when recorded.)
        for v in visited {
            self.whnf_core_cache.insert(v, r.clone());
        }
        if self.whnf_core_cache.insert(e.clone(), r.clone()).is_none() {
            self.charge(1)?;
        }
        Ok(r)
    }

    /// The reduction steps of `whnf_core`, as a loop (each step's result is
    /// reduced further without recursion). Intermediate terms are looked up
    /// in the cache and recorded in `visited`.
    fn whnf_core_loop(&mut self, e: &Expr, visited: &mut Vec<Expr>) -> KResult<Expr> {
        let mut e = e.clone();
        let mut first = true;
        loop {
            if !first {
                if let Some(r) = self.whnf_core_cache.get(&e) {
                    return Ok(r.clone());
                }
                if matches!(e.kind(), ExprKind::App(..) | ExprKind::Let(..) | ExprKind::Proj(..)) {
                    self.charge(1)?;
                    visited.push(e.clone());
                }
            }
            first = false;
            let next = match e.kind() {
                ExprKind::BVar(_)
                | ExprKind::Sort(_)
                | ExprKind::Pi(..)
                | ExprKind::Lam(..)
                | ExprKind::Lit(_)
                | ExprKind::Const(..)
                | ExprKind::MVar(_) => return Ok(e),
                ExprKind::FVar(id) => match self.lctx.get(id).and_then(|d| d.value.clone()) {
                    Some(v) => v,
                    None => return Ok(e),
                },
                ExprKind::App(..) => {
                    let (f, args) = e.get_app_fn_args();
                    let f2 = self.whnf_core(f)?;
                    if f2.is_lambda() {
                        let mut body = f2.clone();
                        let mut m = 0;
                        while m < args.len() {
                            match body.kind() {
                                ExprKind::Lam(_, _, _, b) => {
                                    body = b.clone();
                                    m += 1;
                                }
                                _ => break,
                            }
                        }
                        Expr::apps(body.instantiate_rev(&args[..m]), args[m..].iter().cloned())
                    } else if f2.ptr_eq(f) || f2 == *f {
                        let r = match self.reduce_quot(&e)? {
                            Some(r) => Some(r),
                            None => self.reduce_recursor(&e)?,
                        };
                        match r {
                            Some(r) => r,
                            None => return Ok(e),
                        }
                    } else {
                        Expr::apps(f2, args)
                    }
                }
                ExprKind::Let(_, _, v, b) => b.instantiate1(v),
                ExprKind::Proj(_, i, x) => match self.reduce_proj(*i, x)? {
                    Some(r) => r,
                    None => return Ok(e),
                },
            };
            e = next;
        }
    }

    fn reduce_proj(&mut self, idx: u32, x: &Expr) -> KResult<Option<Expr>> {
        let x = self.whnf(x)?;
        let x = self.lit_to_ctor(&x)?.unwrap_or(x);
        let (h, args) = x.get_app_fn_args();
        let Some((cn, _)) = h.as_const() else { return Ok(None) };
        let Some(ConstantInfo::Constructor(cv)) = self.env.get(cn) else { return Ok(None) };
        let i = cv.nparams as usize + idx as usize;
        Ok(args.get(i).cloned())
    }

    /// Weak-head normal form, unfolding definitions.
    pub fn whnf(&mut self, e: &Expr) -> KResult<Expr> {
        match e.kind() {
            ExprKind::BVar(_) | ExprKind::Sort(_) | ExprKind::Pi(..) | ExprKind::Lam(..) | ExprKind::Lit(_) => {
                return Ok(e.clone());
            }
            _ => {}
        }
        if let Some(r) = self.whnf_cache.get(e) {
            return Ok(r.clone());
        }
        self.enter()?;
        let r = self.whnf_loop(e);
        self.leave();
        let r = r?;
        if self.whnf_cache.insert(e.clone(), r.clone()).is_none() {
            self.charge(1)?;
        }
        Ok(r)
    }

    fn whnf_loop(&mut self, e: &Expr) -> KResult<Expr> {
        let mut t = e.clone();
        loop {
            let t1 = self.whnf_core(&t)?;
            if let Some(v) = self.reduce_nat(&t1)? {
                return Ok(v);
            }
            match self.unfold_definition(&t1) {
                Some(t2) => t = t2,
                None => return Ok(t1),
            }
        }
    }

    /// Delta-unfold the head constant of `e`, if it is an unfoldable
    /// definition applied with the right number of universe arguments.
    pub fn unfold_definition(&self, e: &Expr) -> Option<Expr> {
        let (f, args) = e.get_app_fn_args();
        let (n, ls) = f.as_const()?;
        let c = self.env.get(n)?;
        let v = c.unfoldable_value()?;
        if c.lparams().len() != ls.len() {
            return None;
        }
        Some(Expr::apps(v.instantiate_lparams(c.lparams(), ls), args))
    }

    fn delta_hint(&self, e: &Expr) -> Option<ReducibilityHint> {
        let (n, _) = e.get_app_fn().as_const()?;
        let c = self.env.get(n)?;
        c.unfoldable_value()?;
        // Must agree with `unfold_definition`'s preconditions.
        if c.lparams().len() != e.get_app_fn().as_const()?.1.len() {
            return None;
        }
        Some(c.hint())
    }

    /// The value of `e` as a numeral, if its whnf is a literal or `Nat.zero`.
    fn whnf_nat_value(&mut self, e: &Expr) -> KResult<Option<BigUint>> {
        let w = self.whnf(e)?;
        Ok(match w.kind() {
            ExprKind::Lit(Literal::Nat(n)) => Some((**n).clone()),
            _ if w.is_const_named(&names::nat_zero()) => Some(BigUint::zero()),
            _ => None,
        })
    }

    /// Big-integer evaluation of accelerated Nat operations (see `nat.rs`)
    /// and of `Nat.succ` on numerals. A result that could be longer than
    /// `nat::MAX_BITS` is not computed: that is `MemoryLimit`.
    fn reduce_nat(&mut self, e: &Expr) -> KResult<Option<Expr>> {
        if !self.env.extensions().nat || e.has_fvar() || !e.is_app() {
            return Ok(None);
        }
        let (f, args) = e.get_app_fn_args();
        let Some((n, ls)) = f.as_const() else { return Ok(None) };
        if !ls.is_empty() {
            return Ok(None);
        }
        if *n == names::nat_succ() && args.len() == 1 {
            let Some(a) = self.whnf_nat_value(&args[0])? else { return Ok(None) };
            Self::check_result_bits(a.bits() + 1)?;
            return Ok(Some(self.new_nat_lit(a + BigUint::one())?));
        }
        let Some(op) = crate::nat::NatOp::from_name(n) else { return Ok(None) };
        if !self.env.extensions().nat_op(op) || args.len() != op.arity() {
            return Ok(None);
        }
        let Some(a) = self.whnf_nat_value(&args[0])? else { return Ok(None) };
        let b = if op.arity() == 2 {
            match self.whnf_nat_value(&args[1])? {
                Some(b) => b,
                None => return Ok(None),
            }
        } else {
            BigUint::zero()
        };
        Self::check_result_bits(op.result_bits(&a, &b))?;
        Ok(match op.eval(&a, &b) {
            Some(crate::nat::NatValue::Nat(v)) => Some(self.new_nat_lit(v)?),
            Some(v) => Some(v.to_expr()),
            None => None,
        })
    }

    fn check_result_bits(bits: u64) -> KResult<()> {
        if bits > crate::nat::MAX_BITS {
            return Err(KernelError::MemoryLimit(format!(
                "Nat literal of more than {} bits (up to {bits})",
                crate::nat::MAX_BITS
            )));
        }
        Ok(())
    }

    /// A literal in constructor form: `n : Nat` becomes `Nat.zero` /
    /// `Nat.succ (n-1)`, a string literal becomes `String.mk [chars]`.
    fn lit_to_ctor(&mut self, e: &Expr) -> KResult<Option<Expr>> {
        Ok(match e.kind() {
            ExprKind::Lit(Literal::Nat(_)) => self.nat_lit_to_ctor(e)?,
            ExprKind::Lit(Literal::Str(s)) if self.env.extensions().string => Some(crate::string::str_lit_to_ctor(s)),
            _ => None,
        })
    }

    /// `n : Nat` literal → `Nat.zero` / `Nat.succ (n-1)`.
    fn nat_lit_to_ctor(&mut self, e: &Expr) -> KResult<Option<Expr>> {
        let ExprKind::Lit(Literal::Nat(n)) = e.kind() else { return Ok(None) };
        if !self.env.extensions().nat {
            return Ok(None);
        }
        Ok(Some(if n.is_zero() {
            Expr::cnst(names::nat_zero(), Vec::<Level>::new())
        } else {
            let pred = self.new_nat_lit((**n).clone() - BigUint::one())?;
            Expr::app(Expr::cnst(names::nat_succ(), Vec::<Level>::new()), pred)
        }))
    }

    /// `Quot.lift f h (Quot.mk r a) ⇒ f a` and `Quot.ind h (Quot.mk r a) ⇒ h a`
    /// (with any extra arguments re-applied).
    fn reduce_quot(&mut self, e: &Expr) -> KResult<Option<Expr>> {
        if !self.env.extensions().quot {
            return Ok(None);
        }
        let (f, args) = e.get_app_fn_args();
        let Some((n, _)) = f.as_const() else { return Ok(None) };
        let (mk_pos, arg_pos) = if *n == names::quot_lift() {
            (5, 3)
        } else if *n == names::quot_ind() {
            (4, 3)
        } else {
            return Ok(None);
        };
        if args.len() <= mk_pos {
            return Ok(None);
        }
        let mk = self.whnf(&args[mk_pos])?;
        let (mk_f, mk_args) = mk.get_app_fn_args();
        if !mk_f.is_const_named(&names::quot_mk()) || mk_args.len() != 3 {
            return Ok(None);
        }
        let r = Expr::app(args[arg_pos].clone(), mk_args[2].clone());
        Ok(Some(Expr::apps(r, args[mk_pos + 1..].iter().cloned())))
    }

    /// Iota reduction: `rec ... (ctor ...) ...`.
    fn reduce_recursor(&mut self, e: &Expr) -> KResult<Option<Expr>> {
        let (f, args) = e.get_app_fn_args();
        let Some((n, ls)) = f.as_const() else { return Ok(None) };
        let Some(ConstantInfo::Recursor(rv)) = self.env.get(n) else { return Ok(None) };
        let rv: &RecursorVal = rv;
        let major_idx = rv.major_idx() as usize;
        if args.len() <= major_idx || ls.len() != rv.cval.lparams.len() {
            return Ok(None);
        }
        let mut major = args[major_idx].clone();
        if rv.k {
            major = self.k_major_to_ctor(rv, &major)?;
        }
        let mut major = self.whnf(&major)?;
        if let Some(c) = self.lit_to_ctor(&major)? {
            major = c;
        } else if !self.is_ctor_app(&major) {
            major = self.struct_major_to_ctor(&rv.induct, &major)?;
        }
        let (mh, margs) = major.get_app_fn_args();
        let Some((cn, _)) = mh.as_const() else { return Ok(None) };
        let Some(rule) = rv.rules.iter().find(|r| &r.ctor == cn) else { return Ok(None) };
        let nfields = rule.nfields as usize;
        // The constructor's own parameter count: for the auxiliary recursor
        // of a nested block (`I.rec_1` on `List.cons (I ..) a l`) it is `J`'s,
        // not the block's.
        let Some(ConstantInfo::Constructor(cv)) = self.env.get(cn) else { return Ok(None) };
        if cv.nfields != rule.nfields || margs.len() != cv.nparams as usize + nfields {
            return Ok(None);
        }
        let pre = (rv.nparams + rv.nmotives + rv.nminors) as usize;
        let rhs = rule.rhs.instantiate_lparams(&rv.cval.lparams, ls);
        let rhs = Expr::apps(rhs, args[..pre].iter().cloned());
        let rhs = Expr::apps(rhs, margs[margs.len() - nfields..].iter().cloned());
        Ok(Some(Expr::apps(rhs, args[major_idx + 1..].iter().cloned())))
    }

    fn is_ctor_app(&self, e: &Expr) -> bool {
        matches!(e.get_app_fn().as_const().and_then(|(n, _)| self.env.get(n)), Some(ConstantInfo::Constructor(_)))
    }

    /// Structure eta for iota: if `major : S params` with `S` structure-like
    /// and not a Prop, replace it by `S.mk params (major.1) … (major.n)`.
    /// Ordinary errors mean "don't expand"; resource errors propagate.
    fn struct_major_to_ctor(&mut self, induct: &Name, major: &Expr) -> KResult<Expr> {
        let Some(iv) = self.env.structure_like(induct) else { return Ok(major.clone()) };
        let ctor = iv.ctors[0].clone();
        let t = match self.infer_only(major) {
            Ok(t) => t,
            Err(e) if e.is_resource() => return Err(e),
            Err(_) => return Ok(major.clone()),
        };
        let t = self.whnf(&t)?;
        let (h, targs) = t.get_app_fn_args();
        if !h.is_const_named(induct) || targs.len() != iv.nparams as usize {
            return Ok(major.clone());
        }
        match self.is_prop(&t) {
            Ok(false) => {}
            Err(e) if e.is_resource() => return Err(e),
            Ok(true) | Err(_) => return Ok(major.clone()),
        }
        let Some((_, ls)) = h.as_const() else { return Ok(major.clone()) };
        let Some(ConstantInfo::Constructor(cv)) = self.env.get(&ctor) else { return Ok(major.clone()) };
        let fields = (0..cv.nfields).map(|i| Expr::proj(induct.clone(), i, major.clone()));
        Ok(Expr::apps(Expr::apps(Expr::cnst(ctor, ls.to_vec()), targs), fields))
    }

    /// For K-like recursors: replace a major premise `h : I params indices`
    /// by the unique constructor `I.ctor params` when its type matches.
    /// Ordinary errors mean "don't replace"; resource errors propagate.
    fn k_major_to_ctor(&mut self, rv: &RecursorVal, major: &Expr) -> KResult<Expr> {
        let t = match self.infer_only(major) {
            Ok(t) => t,
            Err(e) if e.is_resource() => return Err(e),
            Err(_) => return Ok(major.clone()),
        };
        let t = self.whnf(&t)?;
        let (h, targs) = t.get_app_fn_args();
        let Some((hn, ls)) = h.as_const() else { return Ok(major.clone()) };
        if hn != &rv.induct || targs.len() < rv.nparams as usize {
            return Ok(major.clone());
        }
        let Some(ConstantInfo::Inductive(iv)) = self.env.get(hn) else { return Ok(major.clone()) };
        let Some(ctor) = iv.ctors.first() else { return Ok(major.clone()) };
        let c = Expr::apps(Expr::cnst(ctor.clone(), ls.to_vec()), targs[..rv.nparams as usize].iter().cloned());
        let ct = match self.infer_only(&c) {
            Ok(ct) => ct,
            Err(e) if e.is_resource() => return Err(e),
            Err(_) => return Ok(major.clone()),
        };
        match self.is_def_eq(&t, &ct) {
            Ok(true) => Ok(c),
            Err(e) if e.is_resource() => Err(e),
            _ => Ok(major.clone()),
        }
    }

    // ------------------------------------------------------------------
    // Definitional equality

    pub fn is_def_eq(&mut self, t: &Expr, s: &Expr) -> KResult<bool> {
        let r = self.is_def_eq_core(t, s)?;
        if r {
            let new = self.eqv.add_equiv(t, s);
            self.charge(new)?;
        }
        Ok(r)
    }

    fn quick_is_def_eq(&mut self, t: &Expr, s: &Expr) -> KResult<Option<bool>> {
        if self.eqv.is_equiv(t, s) {
            return Ok(Some(true));
        }
        Ok(match (t.kind(), s.kind()) {
            (ExprKind::Lam(..), ExprKind::Lam(..)) | (ExprKind::Pi(..), ExprKind::Pi(..)) => {
                Some(self.is_def_eq_binding(t, s)?)
            }
            (ExprKind::Sort(l1), ExprKind::Sort(l2)) => Some(self.level_equiv(l1, l2)?),
            (ExprKind::Lit(a), ExprKind::Lit(b)) => Some(a == b),
            _ => None,
        })
    }

    /// Two `Pi`s (or two `fun`s): compare the domains and then the bodies,
    /// walking the whole telescope in a loop (as Lean's `is_def_eq_binding`),
    /// so long telescopes are not a deep recursion.
    fn is_def_eq_binding(&mut self, t: &Expr, s: &Expr) -> KResult<bool> {
        let is_pi = t.is_pi();
        let mut subst: Vec<Expr> = Vec::new();
        let (mut t, mut s) = (t.clone(), s.clone());
        loop {
            let (n, bi, d1, b1) = t.binding().expect("binder");
            let (_, _, d2, b2) = s.binding().expect("binder");
            let d1 = d1.instantiate_rev(&subst);
            if !d1.ptr_eq(d2) || !subst.is_empty() {
                let d2 = d2.instantiate_rev(&subst);
                if !self.is_def_eq(&d1, &d2)? {
                    return Ok(false);
                }
            }
            let x = if b1.has_loose_bvars() || b2.has_loose_bvars() {
                self.mk_local(n.clone(), bi, d1)
            } else {
                // Neither body mentions any bound variable: no deeper term
                // can refer to this one, so any closed placeholder works.
                Expr::prop()
            };
            subst.push(x);
            let (nt, ns) = (b1.clone(), b2.clone());
            t = nt;
            s = ns;
            if !(t.is_pi() == is_pi && t.binding().is_some() && s.is_pi() == is_pi && s.binding().is_some()) {
                break;
            }
        }
        self.is_def_eq(&t.instantiate_rev(&subst), &s.instantiate_rev(&subst))
    }

    fn is_def_eq_core(&mut self, t: &Expr, s: &Expr) -> KResult<bool> {
        self.enter()?;
        let r = self.is_def_eq_core_impl(t, s);
        self.leave();
        r
    }

    fn is_def_eq_core_impl(&mut self, t: &Expr, s: &Expr) -> KResult<bool> {
        if let Some(r) = self.quick_is_def_eq(t, s)? {
            return Ok(r);
        }
        // Proof irrelevance: any two proofs of the same proposition are equal.
        if let Some(tt) = self.is_proof(t)? {
            if let Some(st) = self.is_proof(s)? {
                return self.is_def_eq(&tt, &st);
            }
            return Ok(false);
        }
        let t_n = self.whnf_core(t)?;
        let s_n = self.whnf_core(s)?;
        if (!t_n.ptr_eq(t) || !s_n.ptr_eq(s))
            && let Some(r) = self.quick_is_def_eq(&t_n, &s_n)?
        {
            return Ok(r);
        }
        let (t_n, s_n) = match self.lazy_delta_reduction(t_n, s_n)? {
            LazyDelta::Done(r) => return Ok(r),
            LazyDelta::Stuck(a, b) => (a, b),
        };
        match (t_n.kind(), s_n.kind()) {
            (ExprKind::Const(n1, l1), ExprKind::Const(n2, l2)) if n1 == n2 && self.levels_equiv(l1, l2)? => {
                return Ok(true);
            }
            (ExprKind::FVar(a), ExprKind::FVar(b)) if a == b => return Ok(true),
            (ExprKind::Proj(s1, i1, x1), ExprKind::Proj(s2, i2, x2)) if s1 == s2 && i1 == i2 => {
                let (x1, x2) = (x1.clone(), x2.clone());
                if self.is_def_eq(&x1, &x2)? {
                    return Ok(true);
                }
            }
            _ => {}
        }
        if self.is_def_eq_app(&t_n, &s_n)? {
            return Ok(true);
        }
        if self.try_eta_expansion(&t_n, &s_n)? {
            return Ok(true);
        }
        if self.try_eta_struct(&t_n, &s_n)? || self.try_eta_struct(&s_n, &t_n)? {
            return Ok(true);
        }
        if self.try_string_lit_expansion(&t_n, &s_n)? {
            return Ok(true);
        }
        if self.is_def_eq_unit_like(&t_n, &s_n)? {
            return Ok(true);
        }
        Ok(false)
    }

    /// A string literal against a non-literal: compare its constructor form
    /// (Lean's `try_string_lit_expansion`).
    fn try_string_lit_expansion(&mut self, t: &Expr, s: &Expr) -> KResult<bool> {
        if !self.env.extensions().string {
            return Ok(false);
        }
        let is_str = |e: &Expr| matches!(e.kind(), ExprKind::Lit(Literal::Str(_)));
        match (is_str(t), is_str(s)) {
            (true, false) if s.get_app_fn().is_const_named(&names::string_mk()) => {
                let t2 = self.lit_to_ctor(t)?.expect("string literal");
                self.is_def_eq(&t2, s)
            }
            (false, true) if t.get_app_fn().is_const_named(&names::string_mk()) => {
                let s2 = self.lit_to_ctor(s)?.expect("string literal");
                self.is_def_eq(t, &s2)
            }
            _ => Ok(false),
        }
    }

    fn is_def_eq_args(&mut self, t: &Expr, s: &Expr) -> KResult<bool> {
        let ta = t.get_app_args();
        let sa = s.get_app_args();
        if ta.len() != sa.len() {
            return Ok(false);
        }
        for (a, b) in ta.iter().zip(sa.iter()) {
            if !self.is_def_eq(a, b)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Congruence: `f as =?= g bs` if `f =?= g` and `as =?= bs` pointwise.
    fn is_def_eq_app(&mut self, t: &Expr, s: &Expr) -> KResult<bool> {
        if !t.is_app() || !s.is_app() || t.get_app_num_args() != s.get_app_num_args() {
            return Ok(false);
        }
        let (tf, sf) = (t.get_app_fn().clone(), s.get_app_fn().clone());
        Ok(self.is_def_eq(&tf, &sf)? && self.is_def_eq_args(t, s)?)
    }

    /// Structure eta: `t =?= S.mk params a₁ … aₙ` if `t`'s type matches and
    /// `t.i =?= aᵢ` for every field.
    fn try_eta_struct(&mut self, t: &Expr, s: &Expr) -> KResult<bool> {
        let (sh, sargs) = s.get_app_fn_args();
        let Some((cn, _)) = sh.as_const() else { return Ok(false) };
        let Some(ConstantInfo::Constructor(cv)) = self.env.get(cn) else { return Ok(false) };
        let (induct, np, nf) = (cv.induct.clone(), cv.nparams as usize, cv.nfields as usize);
        if sargs.len() != np + nf || self.env.structure_like(&induct).is_none() {
            return Ok(false);
        }
        let tt = self.infer_only(t)?;
        let st = self.infer_only(s)?;
        if !self.is_def_eq(&tt, &st)? {
            return Ok(false);
        }
        for i in 0..nf {
            let p = Expr::proj(induct.clone(), i as u32, t.clone());
            if !self.is_def_eq(&p, &sargs[np + i])? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Any two values of a structure-like type with no fields are equal.
    fn is_def_eq_unit_like(&mut self, t: &Expr, s: &Expr) -> KResult<bool> {
        let tt = self.infer_only(t)?;
        let tt = self.whnf(&tt)?;
        let Some((n, _)) = tt.get_app_fn().as_const() else { return Ok(false) };
        let Some(iv) = self.env.structure_like(n) else { return Ok(false) };
        let Some(ConstantInfo::Constructor(cv)) = self.env.get(&iv.ctors[0]) else { return Ok(false) };
        if cv.nfields != 0 {
            return Ok(false);
        }
        let st = self.infer_only(s)?;
        self.is_def_eq(&tt, &st)
    }

    /// Function eta: `(fun x => f x) =?= f`.
    fn try_eta_expansion(&mut self, t: &Expr, s: &Expr) -> KResult<bool> {
        Ok(self.try_eta_expansion_core(t, s)? || self.try_eta_expansion_core(s, t)?)
    }

    fn try_eta_expansion_core(&mut self, t: &Expr, s: &Expr) -> KResult<bool> {
        if !t.is_lambda() || s.is_lambda() {
            return Ok(false);
        }
        let st = self.infer_only(s)?;
        let st = self.whnf(&st)?;
        let ExprKind::Pi(n, bi, d, _) = st.kind() else { return Ok(false) };
        let expanded = Expr::lam(n.clone(), *bi, d.clone(), Expr::app(s.lift_loose_bvars(0, 1), Expr::bvar(0)));
        self.is_def_eq(t, &expanded)
    }

    /// `Some(pred)` if `e` is `Nat.succ pred` or a positive Nat literal.
    fn nat_pred(&mut self, e: &Expr) -> KResult<Option<Expr>> {
        if !self.env.extensions().nat {
            return Ok(None);
        }
        Ok(match e.kind() {
            ExprKind::Lit(Literal::Nat(n)) if !n.is_zero() => Some(self.new_nat_lit((**n).clone() - BigUint::one())?),
            ExprKind::App(f, a) if f.is_const_named(&names::nat_succ()) => Some(a.clone()),
            _ => None,
        })
    }

    fn is_nat_zero(&self, e: &Expr) -> bool {
        self.env.extensions().nat
            && match e.kind() {
                ExprKind::Lit(Literal::Nat(n)) => n.is_zero(),
                _ => e.is_const_named(&names::nat_zero()),
            }
    }

    /// `succ a =?= succ b` ⇐ `a =?= b`, treating literals as numerals.
    /// Common `succ`s are stripped in a loop (a tower of `Nat.succ` is not a
    /// deep recursion).
    fn is_def_eq_offset(&mut self, t: &Expr, s: &Expr) -> KResult<Option<bool>> {
        if self.is_nat_zero(t) && self.is_nat_zero(s) {
            return Ok(Some(true));
        }
        let (Some(mut a), Some(mut b)) = (self.nat_pred(t)?, self.nat_pred(s)?) else { return Ok(None) };
        loop {
            if let (ExprKind::Lit(x), ExprKind::Lit(y)) = (a.kind(), b.kind()) {
                return Ok(Some(x == y));
            }
            match (self.nat_pred(&a)?, self.nat_pred(&b)?) {
                (Some(x), Some(y)) => {
                    a = x;
                    b = y;
                }
                _ => break,
            }
        }
        Ok(Some(self.is_def_eq_core(&a, &b)?))
    }

    fn lazy_delta_reduction(&mut self, mut t: Expr, mut s: Expr) -> KResult<LazyDelta> {
        loop {
            if let Some(r) = self.is_def_eq_offset(&t, &s)? {
                return Ok(LazyDelta::Done(r));
            }
            if let Some(v) = self.reduce_nat(&t)? {
                return Ok(LazyDelta::Done(self.is_def_eq_core(&v, &s)?));
            }
            if let Some(v) = self.reduce_nat(&s)? {
                return Ok(LazyDelta::Done(self.is_def_eq_core(&t, &v)?));
            }
            let dt = self.delta_hint(&t);
            let ds = self.delta_hint(&s);
            match (dt, ds) {
                (None, None) => return Ok(LazyDelta::Stuck(t, s)),
                (Some(_), None) => {
                    t = self.whnf_core(&self.unfold_definition(&t).unwrap())?;
                }
                (None, Some(_)) => {
                    s = self.whnf_core(&self.unfold_definition(&s).unwrap())?;
                }
                (Some(ht), Some(hs)) => match compare_hints(ht, hs) {
                    std::cmp::Ordering::Less => t = self.whnf_core(&self.unfold_definition(&t).unwrap())?,
                    std::cmp::Ordering::Greater => s = self.whnf_core(&self.unfold_definition(&s).unwrap())?,
                    std::cmp::Ordering::Equal => {
                        // Same head: try argument congruence before unfolding.
                        // This is only a shortcut (`f as ≡ f bs` if `as ≡ bs`);
                        // when it does not succeed, unfolding decides. That
                        // includes running out of depth: comparing the
                        // arguments can be much deeper than comparing the
                        // unfolded terms (`({ p with a := p.a + 4096 }).b`
                        // against `p.b` compares `p.a + 4096` with `p.a`
                        // through `UInt64`, `BitVec` and unary `Nat`), so a
                        // resource error here falls back to unfolding as a
                        // `false` does. DESIGN.md §8.
                        if t.is_app() && s.is_app() && self.same_head_const(&t, &s)? {
                            let key = (t.clone(), s.clone());
                            if !self.failure_cache.contains(&key) {
                                match self.is_def_eq_args(&t, &s) {
                                    Ok(true) => return Ok(LazyDelta::Done(true)),
                                    Ok(false) => {}
                                    Err(e) if e.is_resource() => {}
                                    Err(e) => return Err(e),
                                }
                                // After an exceeded memory budget this fails:
                                // the shortcut only falls back from depth.
                                self.charge(1)?;
                                self.failure_cache.insert(key);
                            }
                        }
                        t = self.whnf_core(&self.unfold_definition(&t).unwrap())?;
                        s = self.whnf_core(&self.unfold_definition(&s).unwrap())?;
                    }
                },
            }
            if let Some(r) = self.quick_is_def_eq(&t, &s)? {
                return Ok(LazyDelta::Done(r));
            }
        }
    }
}

enum LazyDelta {
    Done(bool),
    Stuck(Expr, Expr),
}

/// `Less` ⇒ unfold the left side first; `Greater` ⇒ the right side.
pub fn compare_hints(a: ReducibilityHint, b: ReducibilityHint) -> std::cmp::Ordering {
    use ReducibilityHint::*;
    use std::cmp::Ordering::*;
    match (a, b) {
        (Regular(x), Regular(y)) => y.cmp(&x), // higher height unfolds first
        (Opaque, Opaque) | (Abbrev, Abbrev) => Equal,
        (Opaque, _) => Greater,
        (_, Opaque) => Less,
        (Abbrev, _) => Less,
        (_, Abbrev) => Greater,
    }
}
