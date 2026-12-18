//! Type inference, reduction and definitional equality.
//!
//! Every function works relative to an explicit context `ctx` of binder
//! types (and let values): a term at depth `d` refers to `ctx[d-1-i]` by
//! `BVar(i)`. Going under a binder pushes its domain; nothing is ever
//! instantiated with a free variable.
//!
//! Types, weak head normal forms and proven definitional equalities are
//! cached per *scope* (`TC::scope`, DESIGN.md §7a). A closed term's results
//! do not depend on the context; they are filed under scope 0, the empty
//! context. A term with loose variables is filed under the id of the context
//! it was computed in. Every push draws a fresh id that names the whole
//! stack up to and including that entry (`Local`), so an open term's entry
//! is found again exactly while that same context is current: within one
//! binder scope, not after leaving it.

use crate::env::{Env, Hint, Kind as CK, QuotKind};
use crate::expr::*;
use crate::level::{self, Level};
use crate::name::Name;
use crate::nat::{MAX_BITS, Val};
use num_bigint::BigUint;
use std::collections::HashMap;
use std::rc::Rc;

#[derive(Debug, Clone)]
pub enum Error {
    Kernel(String),
    Unsupported(String),
    Resource(String),
}

pub type R<T> = Result<T, Error>;

pub fn fail<T>(msg: impl Into<String>) -> R<T> {
    Err(Error::Kernel(msg.into()))
}

/// A context entry. Entries are never changed once pushed and the context
/// only changes at its top (`push`, `pop`, `truncate_ctx`), so `id`, drawn
/// fresh at the push and never reused, names the entry together with every
/// entry below it: while an entry with id `n` is on top, the context is the
/// one it was pushed onto, plus that entry.
struct Local {
    ty: Expr,
    val: Option<Expr>,
    id: u64,
}

/// Work budget per checker (one declaration): beyond it, `RESOURCE`. It
/// counts checking and reduction steps; cache hits cost nothing.
pub const FUEL: u64 = 200_000_000;
/// Memory budget per checker (one declaration): beyond it, `RESOURCE`. It
/// counts one unit per entry added to the caches (an entry and the terms it
/// keeps alive take a few hundred bytes) and one unit per `LIMBS_PER_UNIT`
/// 64-bit limbs of every Nat literal the checker computes. Without it a
/// pathological declaration fills the caches for its whole work budget
/// (gigabytes); the largest use by an export in this repository's tests is
/// about 0.41M units (DESIGN.md §9a).
pub const MEMORY: u64 = 1 << 20;
/// Limbs of a computed Nat literal per unit of `MEMORY`.
pub const LIMBS_PER_UNIT: u64 = 32;
/// Recursion budget of the checker's own functions.
pub const MAX_DEPTH: u32 = 40_000;
/// An outermost same-head shortcut of lazy delta may spend at most
/// `1/SHORTCUT_SHARE` of the work budget left when it starts (see
/// `TC::shortcut`).
pub const SHORTCUT_SHARE: u64 = 64;
/// Cache entries for open terms (`scope` ≠ 0) and of `defeq_cache` may use
/// at most `1/OPEN_SHARE` of `MEMORY`; past that, such results are no longer
/// recorded (see `TC::record`).
pub const OPEN_SHARE: u64 = 4;

pub struct TC<'e> {
    pub env: &'e Env,
    ctx: Vec<Local>,
    /// The last id given to a context entry (0 is the empty context).
    last_id: u64,
    /// Declared universe parameters (checked in checking mode).
    pub lparams: Vec<Name>,
    fuel: u64,
    /// What is left of `MEMORY`.
    mem: u64,
    depth: u32,
    /// Inside a same-head shortcut: `fuel` is then that shortcut's allowance.
    in_shortcut: bool,
    /// What is left of the `MEMORY / OPEN_SHARE` entries for open terms
    /// and of `defeq_cache`.
    open_room: u64,
    /// Types of terms, keyed by node address and scope (`scope`); the term
    /// is kept alive in the entry. The flag records whether the term was
    /// checked (a checked entry serves both modes).
    infer_cache: FxHashMap<(*const Node, u64), (Expr, Expr, bool)>,
    /// Numeral values of closed arguments of accelerated operations (same
    /// keying as `infer_cache`), so that nested non-numeral arguments are
    /// not reduced again at every level.
    numeral_cache: HashMap<*const Node, (Expr, Option<Rc<BigUint>>)>,
    /// `whnf` of terms, keyed structurally and by scope (`scope`).
    whnf_cache: FxHashMap<(Key, u64), Expr>,
    /// Pairs found definitionally equal, keyed structurally and by the
    /// scope of the pair (`pair_scope`). Only `true` results are kept.
    defeq_cache: FxHashSet<(Key, Key, u64)>,
    n_nat: Name,
    n_zero: Name,
    n_succ: Name,
}

fn is_lam(e: &Expr) -> bool {
    matches!(e.kind, Kind::Lam(..))
}

/// Does `e` contain the loose variable `k`?
fn has_loose(e: &Expr, k: u32) -> bool {
    if e.lbr <= k {
        return false;
    }
    match &e.kind {
        Kind::BVar(i) => *i == k,
        Kind::App(f, a) => has_loose(f, k) || has_loose(a, k),
        Kind::Lam(d, b) | Kind::Pi(d, b) => has_loose(d, k) || has_loose(b, k + 1),
        Kind::Let(t, v, b) => has_loose(t, k) || has_loose(v, k) || has_loose(b, k + 1),
        Kind::Proj(_, _, x) => has_loose(x, k),
        _ => false,
    }
}

impl<'e> TC<'e> {
    pub fn new(env: &'e Env, lparams: Vec<Name>) -> Self {
        let memory = if env.memory == 0 { MEMORY } else { env.memory };
        TC {
            env,
            ctx: Vec::new(),
            last_id: 0,
            lparams,
            fuel: FUEL,
            mem: memory,
            depth: 0,
            in_shortcut: false,
            open_room: memory / OPEN_SHARE,
            infer_cache: FxHashMap::default(),
            numeral_cache: HashMap::new(),
            whnf_cache: FxHashMap::default(),
            defeq_cache: FxHashSet::default(),
            n_nat: Name::of("Nat"),
            n_zero: Name::of("Nat.zero"),
            n_succ: Name::of("Nat.succ"),
        }
    }

    fn tick(&mut self) -> R<()> {
        if self.fuel == 0 {
            return Err(Error::Resource("work budget exhausted".into()));
        }
        self.fuel -= 1;
        Ok(())
    }

    /// Charge `n` units of work at once.
    fn spend(&mut self, n: u64) -> R<()> {
        if n > self.fuel {
            self.fuel = 0;
            return Err(Error::Resource("work budget exhausted".into()));
        }
        self.fuel -= n;
        Ok(())
    }

    /// Charge `n` units of memory (a cache entry is one).
    fn alloc(&mut self, n: u64) -> R<()> {
        if n > self.mem {
            self.mem = 0;
            return Err(Error::Resource("memory budget exhausted".into()));
        }
        self.mem -= n;
        Ok(())
    }

    /// Should a result be recorded in a cache? Always for a closed term's
    /// type or whnf (`closed`); for the other entries, while they have room
    /// (`OPEN_SHARE`). Not recording a result is always sound: it is only
    /// computed again. The bound keeps declarations that cache many open
    /// terms only once each (unary arithmetic on symbolic values) within
    /// the memory budget, with room left for closed terms, which were the
    /// only ones cached before.
    fn record(&self, closed: bool) -> bool {
        closed || self.open_room > 0
    }

    /// Charge the memory of a new cache entry (`closed` as in `record`).
    fn charge(&mut self, closed: bool) -> R<()> {
        if !closed {
            self.open_room -= 1;
        }
        self.alloc(1)
    }

    /// A Nat literal computed by the checker. Its 64-bit limbs beyond the
    /// first are charged as work (computing it took time linear in them, or
    /// more) and as memory (a cache entry may keep it alive).
    fn new_nat(&mut self, v: BigUint) -> R<Expr> {
        let limbs = v.bits() / 64;
        self.spend(limbs)?;
        self.alloc(limbs / LIMBS_PER_UNIT)?;
        Ok(nat(v))
    }

    fn enter(&mut self) -> R<()> {
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            self.depth -= 1;
            return Err(Error::Resource("recursion too deep".into()));
        }
        self.tick()
    }

    pub fn push(&mut self, ty: Expr) {
        self.push_local(ty, None);
    }

    fn push_local(&mut self, ty: Expr, val: Option<Expr>) {
        self.last_id += 1;
        self.ctx.push(Local { ty, val, id: self.last_id });
    }

    pub fn pop(&mut self) {
        self.ctx.pop();
    }

    /// The depth of the context.
    pub fn ctx_len(&self) -> usize {
        self.ctx.len()
    }

    /// Pop entries down to depth `n`.
    pub fn truncate_ctx(&mut self, n: usize) {
        self.ctx.truncate(n);
    }

    /// The scope under which results for `e` are cached: 0 if `e` is
    /// closed, else the id of the current context (0 if it is empty).
    ///
    /// Sound because a type or a weak head normal form computed for `e` is
    /// valid given `e`, the context, the environment and the universe
    /// parameters, whatever else (such as the work left, see `shortcut`)
    /// decided which valid result was reached. The last two are fixed while
    /// a checker lives. A closed term's computation never reads the context
    /// entries present when it starts (only entries it pushes itself), so
    /// its results hold in every context. An open term's results are only
    /// looked up under the id of the context they were computed in, which
    /// names that whole context (`Local`).
    fn scope(&self, e: &Expr) -> u64 {
        if e.lbr == 0 { 0 } else { self.ctx.last().map_or(0, |l| l.id) }
    }

    /// `scope` of a pair of terms: 0 only if both are closed.
    fn pair_scope(&self, t: &Expr, s: &Expr) -> u64 {
        if t.lbr == 0 { self.scope(s) } else { self.scope(t) }
    }

    fn check_level(&self, l: &Level) -> R<()> {
        if l.params_ok(&|p| self.lparams.contains(p)) {
            Ok(())
        } else {
            fail(format!("undeclared universe parameter in {}", level::display(l)))
        }
    }

    // ---------------------------------------------------------------- infer

    /// Infer the type of `e`; with `chk`, also check that `e` is well typed.
    pub fn infer(&mut self, e: &Expr, chk: bool) -> R<Expr> {
        let key = (Rc::as_ptr(e), self.scope(e));
        if let Some((_, t, checked)) = self.infer_cache.get(&key)
            && (*checked || !chk)
        {
            return Ok(t.clone());
        }
        self.enter()?;
        let r = self.infer_core(e, chk);
        self.depth -= 1;
        let r = r?;
        let closed = key.1 == 0;
        if self.record(closed) && self.infer_cache.insert(key, (e.clone(), r.clone(), chk)).is_none() {
            self.charge(closed)?;
        }
        Ok(r)
    }

    fn infer_core(&mut self, e: &Expr, chk: bool) -> R<Expr> {
        match &e.kind {
            Kind::BVar(i) => {
                let n = self.ctx.len();
                if (*i as usize) >= n {
                    return fail("loose bound variable");
                }
                Ok(lift(&self.ctx[n - 1 - *i as usize].ty, 0, i + 1))
            }
            Kind::Sort(l) => {
                if chk {
                    self.check_level(l)?;
                }
                Ok(sort(level::succ(l)))
            }
            Kind::Const(n, ls) => {
                let Some(c) = self.env.get(n) else {
                    return fail(format!("unknown constant {n}"));
                };
                if c.lparams.len() != ls.len() {
                    return fail(format!("wrong number of universe levels for {n}"));
                }
                if chk {
                    for l in ls.iter() {
                        self.check_level(l)?;
                    }
                }
                Ok(inst_params(&c.ty, &c.lparams, ls))
            }
            Kind::App(f, a) => {
                let ft = self.infer(f, chk)?;
                let ft = self.whnf(&ft)?;
                let Kind::Pi(d, b) = &ft.kind else {
                    return fail("function expected");
                };
                if chk {
                    let at = self.infer(a, true)?;
                    if !self.defeq(&at, d)? {
                        return fail(format!(
                            "application type mismatch: argument {} has type {} but {} was expected",
                            show(a),
                            show(&at),
                            show(d)
                        ));
                    }
                }
                Ok(instantiate1(b, a))
            }
            Kind::Lam(d, b) => {
                if chk {
                    self.sort_of(d, true)?;
                }
                self.push(d.clone());
                let bt = self.infer(b, chk);
                self.pop();
                Ok(pi(d.clone(), bt?))
            }
            Kind::Pi(d, b) => {
                let l1 = self.sort_of(d, chk)?;
                self.push(d.clone());
                let l2 = self.sort_of(b, chk);
                self.pop();
                Ok(sort(level::imax(&l1, &l2?)))
            }
            Kind::Let(t, v, b) => {
                if chk {
                    self.sort_of(t, true)?;
                    let vt = self.infer(v, true)?;
                    if !self.defeq(&vt, t)? {
                        return fail("let value has the wrong type");
                    }
                }
                self.push_local(t.clone(), Some(v.clone()));
                let bt = self.infer(b, chk);
                self.pop();
                Ok(instantiate1(&bt?, v))
            }
            Kind::Nat(_) => {
                if !self.env.nat {
                    return fail("Nat literal used, but Nat with the standard shape is not declared");
                }
                Ok(cnst(self.n_nat.clone(), vec![]))
            }
            Kind::Str(_) => Err(Error::Unsupported("string literals are not implemented".into())),
            Kind::Proj(s, i, x) => self.infer_proj(s, *i, x, chk),
        }
    }

    /// `e`'s type must be a sort; return its level.
    pub fn sort_of(&mut self, e: &Expr, chk: bool) -> R<Level> {
        let t = self.infer(e, chk)?;
        self.ensure_sort(&t)
    }

    pub fn ensure_sort(&mut self, t: &Expr) -> R<Level> {
        let t = self.whnf(t)?;
        match &t.kind {
            Kind::Sort(l) => Ok(l.clone()),
            _ => fail(format!("type expected, got {}", show(&t))),
        }
    }

    /// Is the type `ty` a proposition?
    pub fn is_prop(&mut self, ty: &Expr) -> R<bool> {
        let l = self.sort_of(ty, false)?;
        Ok(level::is_zero(&l))
    }

    fn infer_proj(&mut self, s: &Name, i: u32, x: &Expr, chk: bool) -> R<Expr> {
        let xt = self.infer(x, chk)?;
        let xt = self.whnf(&xt)?;
        let (h, args) = head_args(&xt);
        let Kind::Const(n, ls) = &h.kind else {
            return fail("projection of a non-structure");
        };
        if n != s {
            return fail("projection: structure name does not match the type");
        }
        let Some((np, ctor)) = self.env.projectable(n) else {
            return fail(format!("projection: {n} is not a structure"));
        };
        if args.len() != np {
            return fail("projection: wrong number of parameters");
        }
        let c = self.env.get(&ctor).expect("constructor of a declared inductive");
        let mut r = inst_params(&c.ty, &c.lparams, ls);
        for a in &args {
            r = self.whnf(&r)?;
            let Kind::Pi(_, b) = &r.kind else {
                return fail("projection: bad constructor type");
            };
            r = instantiate1(b, a);
        }
        let prop = self.is_prop(&xt)?;
        for j in 0..i {
            r = self.whnf(&r)?;
            let Kind::Pi(d, b) = &r.kind else {
                return fail("projection: index out of range");
            };
            if has_loose(b, 0) && prop && !self.is_prop(d)? {
                return fail("projection: a later field depends on data of a proof");
            }
            r = instantiate1(b, &proj(s.clone(), j, x.clone()));
        }
        r = self.whnf(&r)?;
        let Kind::Pi(d, _) = &r.kind else {
            return fail("projection: index out of range");
        };
        if prop && !self.is_prop(d)? {
            return fail("projection: data field of a proof");
        }
        Ok(d.clone())
    }

    // ---------------------------------------------------------------- whnf

    /// Weak head normal form without delta: beta, zeta, let-variables,
    /// iota, quotient reduction and projections.
    pub fn whnf_core(&mut self, e: &Expr) -> R<Expr> {
        self.enter()?;
        let r = self.whnf_core_loop(e);
        self.depth -= 1;
        r
    }

    fn whnf_core_loop(&mut self, e: &Expr) -> R<Expr> {
        let mut e = e.clone();
        loop {
            self.tick()?;
            match &e.kind {
                Kind::BVar(i) => {
                    let Some(local) = self.ctx.len().checked_sub(1 + *i as usize).map(|k| &self.ctx[k]) else {
                        return fail("loose bound variable");
                    };
                    match &local.val {
                        Some(v) => e = lift(v, 0, i + 1),
                        None => return Ok(e),
                    }
                }
                Kind::Let(_, v, b) => e = instantiate1(b, v),
                Kind::App(..) => {
                    let (f, args) = head_args(&e);
                    let f2 = self.whnf_core(&f)?;
                    if !Rc::ptr_eq(&f, &f2) {
                        // The head changed: rebuild and look at the new spine.
                        e = apps(f2, args);
                        continue;
                    }
                    if is_lam(&f) {
                        let mut body = f;
                        let mut m = 0;
                        while m < args.len() {
                            let Kind::Lam(_, b) = &body.kind else { break };
                            let b = b.clone();
                            body = b;
                            m += 1;
                        }
                        e = apps(instantiate(&body, &args[..m]), args[m..].iter().cloned());
                        continue;
                    }
                    match self.reduce_rec(&f, &args)? {
                        Some(r) => e = r,
                        None => return Ok(e),
                    }
                }
                Kind::Proj(s, i, x) => match self.reduce_proj(s, *i, x)? {
                    Some(r) => e = r,
                    None => return Ok(e),
                },
                _ => return Ok(e),
            }
        }
    }

    fn reduce_proj(&mut self, s: &Name, i: u32, x: &Expr) -> R<Option<Expr>> {
        let c = self.whnf(x)?;
        let (h, args) = head_args(&c);
        let Some(n) = const_name(&h) else {
            return Ok(None);
        };
        let Some((induct, np, _)) = self.env.ctor_info(n) else {
            return Ok(None);
        };
        if &induct != s {
            return Ok(None);
        }
        Ok(args.get(np + i as usize).cloned())
    }

    fn reduce_rec(&mut self, f: &Expr, args: &[Expr]) -> R<Option<Expr>> {
        let env = self.env;
        let Kind::Const(n, ls) = &f.kind else {
            return Ok(None);
        };
        let Some(c) = env.get(n) else { return Ok(None) };
        match &c.kind {
            CK::Quot(QuotKind::Lift) => self.reduce_quot(args, 5),
            CK::Quot(QuotKind::Ind) => self.reduce_quot(args, 4),
            CK::Rec { induct, nparams, nindices, nmotives, nminors, k, rules, .. } => {
                let major_idx = nparams + nmotives + nminors + nindices;
                if args.len() <= major_idx || ls.len() != c.lparams.len() {
                    return Ok(None);
                }
                let mut major = args[major_idx].clone();
                if *k && let Some(m) = self.k_convert(&major, induct, *nparams)? {
                    major = m;
                }
                major = self.whnf(&major)?;
                if let Kind::Nat(v) = &major.kind
                    && env.nat
                {
                    major = self.nat_to_ctor(v)?;
                }
                let find = |m: &Expr| {
                    let h = head(m);
                    rules.iter().find(|r| Some(&r.ctor) == const_name(h))
                };
                let mut rule = find(&major);
                if rule.is_none()
                    && !*k
                    && let Some(m) = self.struct_eta_major(&major, induct)?
                {
                    major = m;
                    rule = find(&major);
                }
                let Some(rule) = rule else { return Ok(None) };
                let (_, margs) = head_args(&major);
                let Some((_, cnp, _)) = env.ctor_info(&rule.ctor) else {
                    return Ok(None);
                };
                if margs.len() != cnp + rule.nfields {
                    return Ok(None);
                }
                let rhs = inst_params(&rule.rhs, &c.lparams, ls);
                let pre = nparams + nmotives + nminors;
                let all = args[..pre].iter().chain(&margs[cnp..]).chain(&args[major_idx + 1..]).cloned();
                Ok(Some(apps(rhs, all)))
            }
            _ => Ok(None),
        }
    }

    fn nat_to_ctor(&mut self, v: &BigUint) -> R<Expr> {
        Ok(if v.bits() == 0 {
            cnst(self.n_zero.clone(), vec![])
        } else {
            app(cnst(self.n_succ.clone(), vec![]), self.new_nat(v - 1u32)?)
        })
    }

    /// Nat acceleration (DESIGN.md §9a) on a closed application: `Nat.succ`
    /// of a numeral, or an enabled operation on numerals (arguments whose
    /// whnf is a literal or `Nat.zero`). A result that could be longer than
    /// `nat::MAX_BITS` is not computed: that is `RESOURCE`.
    fn reduce_nat(&mut self, e: &Expr) -> R<Option<Expr>> {
        if e.lbr > 0 || !self.env.nat || !matches!(e.kind, Kind::App(..)) {
            return Ok(None);
        }
        let Kind::Const(n, ls) = &head(e).kind else { return Ok(None) };
        let op = match self.env.accel.get(n) {
            Some(op) => Some(*op),
            None if *n == self.n_succ => None,
            None => return Ok(None),
        };
        let args = head_args(e).1;
        if !ls.is_empty() || args.len() != op.map_or(1, |o| o.arity()) {
            return Ok(None);
        }
        let mut vals = Vec::new();
        for a in &args {
            match self.numeral(a)? {
                Some(v) => vals.push(v),
                None => return Ok(None),
            }
        }
        let vals: Vec<&BigUint> = vals.iter().map(|v| &**v).collect();
        let bits = op.map_or(vals[0].bits() + 1, |o| o.result_bits(&vals));
        if bits > MAX_BITS {
            return Err(Error::Resource(format!("Nat literal of more than {MAX_BITS} bits")));
        }
        // Reading the arguments costs as much as writing them.
        self.spend(vals.iter().map(|v| v.bits() / 64).sum())?;
        let Some(op) = op else { return Ok(Some(self.new_nat(vals[0] + 1u32)?)) };
        Ok(match op.eval(&vals) {
            Some(Val::Nat(v)) => Some(self.new_nat(v)?),
            Some(Val::Bool(b)) => Some(cnst(Name::of(if b { "Bool.true" } else { "Bool.false" }), vec![])),
            None => None,
        })
    }

    /// The value of `e` if its whnf is a numeral.
    fn numeral(&mut self, e: &Expr) -> R<Option<Rc<BigUint>>> {
        if let Some((_, v)) = self.numeral_cache.get(&Rc::as_ptr(e)) {
            return Ok(v.clone());
        }
        // `whnf` -> `reduce_nat` -> `numeral` -> `whnf` recurses on nested arguments.
        self.enter()?;
        let w = self.whnf(e);
        self.depth -= 1;
        let w = w?;
        let v = match &w.kind {
            Kind::Nat(v) => Some(v.clone()),
            _ if self.zero_like(&w) => Some(Rc::new(BigUint::default())),
            _ => None,
        };
        if self.numeral_cache.insert(Rc::as_ptr(e), (e.clone(), v.clone())).is_none() {
            self.alloc(1)?;
        }
        Ok(v)
    }

    /// K-like: replace a proof `h : I ps is` by `I.ctor ps` when the types agree.
    fn k_convert(&mut self, major: &Expr, induct: &Name, np: usize) -> R<Option<Expr>> {
        let t = self.infer(major, false)?;
        let t = self.whnf(&t)?;
        let (h, targs) = head_args(&t);
        let Kind::Const(n, ls) = &h.kind else {
            return Ok(None);
        };
        if n != induct || targs.len() < np {
            return Ok(None);
        }
        let Some(CK::Induct { ctors, .. }) = self.env.get(n).map(|c| &c.kind) else {
            return Ok(None);
        };
        let Some(ctor) = ctors.first() else {
            return Ok(None);
        };
        let capp = apps(cnst(ctor.clone(), ls.to_vec()), targs[..np].iter().cloned());
        let ct = self.infer(&capp, false)?;
        if self.defeq(&t, &ct)? { Ok(Some(capp)) } else { Ok(None) }
    }

    /// Structure eta for a major premise of a non-Prop structure-like type.
    fn struct_eta_major(&mut self, major: &Expr, induct: &Name) -> R<Option<Expr>> {
        if let Some(n) = const_name(head(major))
            && self.env.ctor_info(n).is_some()
        {
            return Ok(None);
        }
        let Some((np, ctor)) = self.env.struct_like(induct) else {
            return Ok(None);
        };
        let t = self.infer(major, false)?;
        let t = self.whnf(&t)?;
        let (h, targs) = head_args(&t);
        let Kind::Const(n, ls) = &h.kind else {
            return Ok(None);
        };
        if n != induct || targs.len() != np || self.is_prop(&t)? {
            return Ok(None);
        }
        let (_, _, nf) = self.env.ctor_info(&ctor).expect("constructor");
        let fields = (0..nf).map(|i| proj(induct.clone(), i as u32, major.clone()));
        Ok(Some(apps(apps(cnst(ctor, ls.to_vec()), targs), fields)))
    }

    fn reduce_quot(&mut self, args: &[Expr], mk_pos: usize) -> R<Option<Expr>> {
        if args.len() <= mk_pos {
            return Ok(None);
        }
        let mk = self.whnf(&args[mk_pos])?;
        let (h, margs) = head_args(&mk);
        let is_mk = match const_name(&h).and_then(|n| self.env.get(n)) {
            Some(c) => matches!(c.kind, CK::Quot(QuotKind::Mk)),
            None => false,
        };
        if !is_mk || margs.len() != 3 {
            return Ok(None);
        }
        let r = app(args[3].clone(), margs[2].clone());
        Ok(Some(apps(r, args[mk_pos + 1..].iter().cloned())))
    }

    /// Unfold the head constant if it is a definition or theorem.
    fn unfold(&self, e: &Expr) -> Option<Expr> {
        let (h, args) = head_args(e);
        let Kind::Const(n, ls) = &h.kind else {
            return None;
        };
        let c = self.env.get(n)?;
        let v = match &c.kind {
            CK::Def { value, .. } | CK::Thm { value } => value,
            _ => return None,
        };
        if c.lparams.len() != ls.len() {
            return None;
        }
        Some(apps(inst_params(v, &c.lparams, ls), args))
    }

    /// Unfolding priority of the head, if `unfold` would unfold it: the
    /// greater one is unfolded first. As in Lean, abbreviations come first,
    /// then regular definitions by height, then opaque-hinted definitions
    /// and theorems; within the first and last group all are equal.
    fn height(&self, e: &Expr) -> Option<(u8, u32)> {
        let Kind::Const(n, ls) = &head(e).kind else { return None };
        let c = self.env.get(n).filter(|c| c.lparams.len() == ls.len())?;
        match &c.kind {
            CK::Def { hint: Hint::Abbrev, .. } => Some((2, 0)),
            CK::Def { hint: Hint::Regular, height, .. } => Some((1, *height)),
            CK::Def { hint: Hint::Opaque, .. } | CK::Thm { .. } => Some((0, 0)),
            _ => None,
        }
    }

    /// Weak head normal form, cached per scope (`scope`).
    pub fn whnf(&mut self, e: &Expr) -> R<Expr> {
        let key = (Key(e.clone()), self.scope(e));
        if let Some(r) = self.whnf_cache.get(&key) {
            return Ok(r.clone());
        }
        let r = self.whnf_uncached(e)?;
        let closed = key.1 == 0;
        if self.record(closed) && self.whnf_cache.insert(key, r.clone()).is_none() {
            self.charge(closed)?;
        }
        Ok(r)
    }

    fn whnf_uncached(&mut self, e: &Expr) -> R<Expr> {
        let mut e = e.clone();
        loop {
            e = self.whnf_core(&e)?;
            if let Some(v) = self.reduce_nat(&e)? {
                return Ok(v);
            }
            match self.unfold(&e) {
                Some(u) => e = u,
                None => return Ok(e),
            }
        }
    }

    // ---------------------------------------------------------------- defeq

    /// Definitional equality. A `true` is cached per scope (`pair_scope`),
    /// on the same grounds as `whnf` (see `scope`): it is a completed
    /// derivation of `t ≡ s` in this context. A `false` is not cached, so
    /// nothing is ever concluded from a comparison that did not find a
    /// derivation in the context where it is asked.
    pub fn defeq(&mut self, t: &Expr, s: &Expr) -> R<bool> {
        if eq(t, s) {
            return Ok(true);
        }
        let key = (Key(t.clone()), Key(s.clone()), self.pair_scope(t, s));
        if self.defeq_cache.contains(&key) {
            return Ok(true);
        }
        self.enter()?;
        let r = self.defeq_core(t, s);
        self.depth -= 1;
        if r? {
            if self.record(false) && self.defeq_cache.insert(key) {
                self.charge(false)?;
            }
            return Ok(true);
        }
        Ok(false)
    }

    fn under_binder(&mut self, d: &Expr, b1: &Expr, b2: &Expr) -> R<bool> {
        self.push(d.clone());
        let r = self.defeq(b1, b2);
        self.pop();
        r
    }

    /// Sorts, binders and literals decide immediately.
    fn quick(&mut self, t: &Expr, s: &Expr) -> R<Option<bool>> {
        Ok(match (&t.kind, &s.kind) {
            (Kind::Sort(a), Kind::Sort(b)) => Some(level::equiv(a, b)),
            (Kind::Lam(d1, b1), Kind::Lam(d2, b2)) | (Kind::Pi(d1, b1), Kind::Pi(d2, b2)) => {
                Some(self.defeq(d1, d2)? && self.under_binder(d1, b1, b2)?)
            }
            (Kind::Nat(a), Kind::Nat(b)) => Some(a == b),
            _ => None,
        })
    }

    fn defeq_core(&mut self, t: &Expr, s: &Expr) -> R<bool> {
        if let Some(r) = self.quick(t, s)? {
            return Ok(r);
        }
        // Proof irrelevance.
        let tt = self.infer(t, false)?;
        if self.is_prop(&tt)? {
            let st = self.infer(s, false)?;
            return self.defeq(&tt, &st);
        }
        let mut t = self.whnf_core(t)?;
        let mut s = self.whnf_core(s)?;
        if eq(&t, &s) {
            return Ok(true);
        }
        if let Some(r) = self.quick(&t, &s)? {
            return Ok(r);
        }
        // Lazy delta. The Nat offset rule peels `succ` from both sides in
        // this loop rather than by recursion, so long numerals do not nest.
        loop {
            if self.env.nat {
                if self.zero_like(&t) && self.zero_like(&s) {
                    return Ok(true);
                }
                if self.has_pred(&t) && self.has_pred(&s) {
                    let (a, b) = (self.pred(&t)?, self.pred(&s)?);
                    t = self.whnf_core(&a)?;
                    s = self.whnf_core(&b)?;
                    if eq(&t, &s) {
                        return Ok(true);
                    }
                    if let Some(r) = self.quick(&t, &s)? {
                        return Ok(r);
                    }
                    continue;
                }
                if let Some(t) = self.reduce_nat(&t)? {
                    return self.defeq(&t, &s);
                }
                if let Some(s) = self.reduce_nat(&s)? {
                    return self.defeq(&t, &s);
                }
            }
            match (self.height(&t), self.height(&s)) {
                (None, None) => break,
                (Some(_), None) => t = self.unfold_core(&t)?,
                (None, Some(_)) => s = self.unfold_core(&s)?,
                (Some(a), Some(b)) => {
                    if a > b {
                        t = self.unfold_core(&t)?;
                    } else if b > a {
                        s = self.unfold_core(&s)?;
                    } else {
                        if self.shortcut(&t, &s)? {
                            return Ok(true);
                        }
                        t = self.unfold_core(&t)?;
                        s = self.unfold_core(&s)?;
                    }
                }
            }
            if eq(&t, &s) {
                return Ok(true);
            }
            if let Some(r) = self.quick(&t, &s)? {
                return Ok(r);
            }
        }
        match (&t.kind, &s.kind) {
            (Kind::Const(a, ls), Kind::Const(b, ms)) if a == b && self.levels_equiv(ls, ms) => {
                return Ok(true);
            }
            (Kind::BVar(i), Kind::BVar(j)) if i == j => return Ok(true),
            (Kind::Proj(a, i, x), Kind::Proj(b, j, y)) if a == b && i == j && self.defeq(x, y)? => {
                return Ok(true);
            }
            _ => {}
        }
        if self.app_congr(&t, &s)? {
            return Ok(true);
        }
        if self.try_eta(&t, &s)? || self.try_eta(&s, &t)? {
            return Ok(true);
        }
        if self.eta_struct(&t, &s)? || self.eta_struct(&s, &t)? {
            return Ok(true);
        }
        self.unit_like(&t, &s)
    }

    fn unfold_core(&mut self, e: &Expr) -> R<Expr> {
        let u = self.unfold(e).expect("unfoldable head");
        self.whnf_core(&u)
    }

    fn levels_equiv(&self, ls: &[Level], ms: &[Level]) -> bool {
        ls.len() == ms.len() && ls.iter().zip(ms).all(|(a, b)| level::equiv(a, b))
    }

    /// The same-head shortcut of lazy delta: `same_head_args`, where running
    /// out of depth or work counts as `false`, so that the caller unfolds both
    /// sides instead (DESIGN.md §8). Comparing the arguments can cost far
    /// more than unfolding: in `(s.setNZCV (adc x y c).2).PSTATE.EL ≡
    /// s.PSTATE.EL` it decides a false equation between symbolic 64-bit
    /// flags, which the projections discard.
    ///
    /// Sound because the shortcut only ever answers `true` from a completed
    /// comparison, and on `false` the caller unfolds, which is valid whatever
    /// the arguments are. Nothing of the abandoned attempt survives as a
    /// result: `enter`/`depth -= 1` and `push`/`pop` are paired on error paths
    /// too (asserted below), and the caches only store computations that
    /// returned, each valid on its own.
    ///
    /// Work: an outermost shortcut runs on an allowance of `1/SHORTCUT_SHARE`
    /// of the remaining budget, since running out of the whole budget would
    /// leave nothing to fall back with. Shortcuts nested in it share that
    /// allowance (one that runs out of it falls back with no work left and
    /// fails at once, up to the outermost). What a shortcut spends is
    /// charged, also when it gives up, so the budget still bounds the total
    /// work of a declaration; a refund would let every abandoned attempt
    /// cost its allowance again for free. The share trades the cost of an
    /// abandoned attempt against shortcuts that would have succeeded: at 64
    /// the allowance starts at about 3M steps, while the costliest completed
    /// shortcut in this repository's tests takes about 1.9M and the
    /// costliest declaration 3.4M.
    fn shortcut(&mut self, t: &Expr, s: &Expr) -> R<bool> {
        let (depth, ctx) = (self.depth, self.ctx.len());
        let outermost = !self.in_shortcut;
        let (left, allowance) = (self.fuel, self.fuel / SHORTCUT_SHARE);
        if outermost {
            self.in_shortcut = true;
            self.fuel = allowance;
        }
        let r = self.same_head_args(t, s);
        if outermost {
            self.in_shortcut = false;
            self.fuel = left - (allowance - self.fuel);
        }
        debug_assert!(self.depth == depth && self.ctx.len() == ctx, "unbalanced shortcut");
        match r {
            Err(Error::Resource(_)) => Ok(false),
            r => r,
        }
    }

    /// Same head constant (equivalent levels) and pairwise defeq arguments.
    fn same_head_args(&mut self, t: &Expr, s: &Expr) -> R<bool> {
        let (f, xs) = head_args(t);
        let (g, ys) = head_args(s);
        match (&f.kind, &g.kind) {
            (Kind::Const(a, ls), Kind::Const(b, ms)) if a == b && xs.len() == ys.len() => {
                if !self.levels_equiv(ls, ms) {
                    return Ok(false);
                }
                for (x, y) in xs.iter().zip(&ys) {
                    if !self.defeq(x, y)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    fn app_congr(&mut self, t: &Expr, s: &Expr) -> R<bool> {
        if !matches!(t.kind, Kind::App(..)) || !matches!(s.kind, Kind::App(..)) {
            return Ok(false);
        }
        let (f, xs) = head_args(t);
        let (g, ys) = head_args(s);
        if xs.len() != ys.len() || !self.defeq(&f, &g)? {
            return Ok(false);
        }
        for (x, y) in xs.iter().zip(&ys) {
            if !self.defeq(x, y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn zero_like(&self, e: &Expr) -> bool {
        match &e.kind {
            Kind::Nat(v) => v.bits() == 0,
            Kind::Const(n, ls) => *n == self.n_zero && ls.is_empty(),
            _ => false,
        }
    }

    /// Is `e` a nonzero literal or a `Nat.succ` application?
    fn has_pred(&self, e: &Expr) -> bool {
        match &e.kind {
            Kind::Nat(v) => v.bits() > 0,
            Kind::App(f, _) => matches!(&f.kind, Kind::Const(n, ls) if *n == self.n_succ && ls.is_empty()),
            _ => false,
        }
    }

    /// The predecessor of a term `has_pred` holds of.
    fn pred(&mut self, e: &Expr) -> R<Expr> {
        match &e.kind {
            Kind::Nat(v) => self.new_nat(&**v - 1u32),
            Kind::App(_, a) => Ok(a.clone()),
            _ => unreachable!("pred of a term without one"),
        }
    }

    /// Function eta: `t` a lambda, `s` not.
    fn try_eta(&mut self, t: &Expr, s: &Expr) -> R<bool> {
        if !is_lam(t) || is_lam(s) {
            return Ok(false);
        }
        let st = self.infer(s, false)?;
        let st = self.whnf(&st)?;
        let Kind::Pi(d, _) = &st.kind else {
            return Ok(false);
        };
        let expanded = lam(d.clone(), app(lift(s, 0, 1), bvar(0)));
        self.defeq(t, &expanded)
    }

    /// Structure eta: `s = S.mk ps a1 .. an` and `t.i ≡ ai`.
    fn eta_struct(&mut self, t: &Expr, s: &Expr) -> R<bool> {
        let (h, args) = head_args(s);
        let Some(c) = const_name(&h) else {
            return Ok(false);
        };
        let Some((induct, np, nf)) = self.env.ctor_info(c) else {
            return Ok(false);
        };
        if self.env.struct_like(&induct).is_none() || args.len() != np + nf {
            return Ok(false);
        }
        let tt = self.infer(t, false)?;
        let st = self.infer(s, false)?;
        if !self.defeq(&tt, &st)? {
            return Ok(false);
        }
        for i in 0..nf {
            if !self.defeq(&proj(induct.clone(), i as u32, t.clone()), &args[np + i])? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Values of a structure-like type with a field-less constructor.
    fn unit_like(&mut self, t: &Expr, s: &Expr) -> R<bool> {
        let tt = self.infer(t, false)?;
        let tt = self.whnf(&tt)?;
        let Some(n) = const_name(head(&tt)) else {
            return Ok(false);
        };
        let Some((_, ctor)) = self.env.struct_like(n) else {
            return Ok(false);
        };
        if !matches!(self.env.ctor_info(&ctor), Some((_, _, 0))) {
            return Ok(false);
        }
        let st = self.infer(s, false)?;
        self.defeq(&tt, &st)
    }
}
