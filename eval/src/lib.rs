//! A call-by-need evaluator for closed kernel terms.
//!
//! `decide` and `rfl` evaluate a closed proposition twice: once in the
//! elaborator and once in the kernel, both by substitution on terms. That
//! is too slow for millions of test vectors, so this crate evaluates
//! closed terms of a kernel-checked [`Environment`] directly, by the
//! kernel's own reduction rules, with environments and shared thunks
//! instead of substitution:
//!
//! * **beta**: a `fun` applied to an argument binds a thunk of the
//!   argument (call by need: evaluated at most once, and only if used);
//! * **zeta**: `let x := v; b` binds a thunk of `v`;
//! * **delta**: a definition (or theorem) is replaced by its value, as
//!   stored in the environment (the value is evaluated once and shared);
//! * **iota**: `I.rec params motives minors indices (c params fields) extra`
//!   applies the recursor rule's right-hand side, taken from the
//!   environment's `RecursorVal` (the same `rhs` the kernel instantiates),
//!   to `params motives minors fields extra`. A Nat literal major premise is
//!   `Nat.zero` or `Nat.succ (n - 1)`, a string literal is `String.mk` of
//!   its characters, as in the kernel (`lit_to_ctor`);
//! * **projections**: `x.i` of a constructor application is its field;
//! * **Nat literals**: the operations the kernel accelerates
//!   ([`Extensions::nat_ops`](kernel::env::Extensions), i.e. exactly those
//!   whose definitions the kernel matched against its reference bodies) are
//!   computed by the kernel's own [`NatOp::eval`], and `Nat.succ n` of a
//!   literal is a literal;
//! * **quotients**: `Quot.lift f h (Quot.mk r a) ⇒ f a`, `Quot.ind`.
//!
//! Every step is one of the kernel's reduction steps (on the term the
//! environment represents), so when a closed term evaluates to a
//! constructor, the term is definitionally equal to that constructor by
//! the kernel's rules. The evaluator never invents a value: a term that is
//! stuck (an axiom, an `opaque` constant, a free variable, a huge `Nat.pow`
//! the kernel would not compute) is an error, not a result.
//!
//! The one difference from the kernel is K-like reduction (`Eq.rec` and
//! the other recursors of `Prop`-valued inductives with one constructor
//! and no fields): the kernel replaces the major premise (a proof) by the
//! constructor after checking that its type matches; the evaluator does
//! not evaluate proofs at all and always uses the constructor. On closed,
//! well-typed terms the two coincide whenever the kernel's check succeeds.
//!
//! Types, sorts and proofs are never inspected: they are evaluated only if
//! a computation forces them, which well-typed computations on data do not.
//!
//! This is test tooling (it decides nothing the kernel relies on). It is
//! used to evaluate the ARM64 model's test-vector checker on millions of
//! vectors; a sample of every run is also reduced by the kernel's
//! `TypeChecker::whnf` and the two results compared
//! (`arm64/validate`, `arm64/VECTORS.md` §10).

#![forbid(unsafe_code)]

use kernel::env::{ConstantInfo, QuotKind};
use kernel::nat::{NatOp, NatValue, POW_LIMIT};
use kernel::{Environment, Expr, ExprKind, Literal, Name};
use num_bigint::BigUint;
use num_traits::ToPrimitive;
use rustc_hash::FxHashMap;
use std::cell::{Cell, RefCell};
use std::rc::Rc;
use std::sync::Arc;

/// Why an evaluation did not produce a value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EvalError {
    /// The term does not reduce to a value (an axiom, an opaque constant, a
    /// free variable, a recursor on something that is not a constructor).
    Stuck(String),
    /// A thunk demanded its own value.
    Loop,
    /// The recursion-depth budget was exhausted.
    Depth,
    /// The step budget was exhausted.
    Steps,
}

impl std::fmt::Display for EvalError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            EvalError::Stuck(s) => write!(f, "stuck: {s}"),
            EvalError::Loop => write!(f, "a thunk forced itself"),
            EvalError::Depth => write!(f, "recursion depth exhausted"),
            EvalError::Steps => write!(f, "step budget exhausted"),
        }
    }
}

pub type EResult<T> = Result<T, EvalError>;

fn stuck<T>(s: impl Into<String>) -> EResult<T> {
    Err(EvalError::Stuck(s.into()))
}

/// A value: the weak-head normal form of a closed term.
#[derive(Clone)]
pub enum Value {
    /// A Nat literal below 2^64 (`Nat.zero` and `Nat.succ` of a literal are
    /// literals).
    Small(u64),
    /// A Nat literal of at least 2^64.
    Big(Arc<BigUint>),
    /// A string literal.
    Str(Arc<str>),
    /// A fully applied constructor (parameters, then fields).
    Ctor(Rc<CtorApp>),
    /// A function: a closure or a partially applied primitive.
    Fun(Rc<Fun>),
    /// `Quot.mk r a`, holding `a`.
    Quot(Rc<Thunk>),
    /// A type, sort or other value that computations never inspect (an
    /// inductive type, `Pi`, `Sort`), or the head of a stuck term (an
    /// axiom or `opaque` constant). Applying it gives itself; inspecting
    /// it is an error.
    Opaque,
}

fn nat_value(n: BigUint) -> Value {
    match n.to_u64() {
        Some(x) => Value::Small(x),
        None => Value::Big(Arc::new(n)),
    }
}

pub struct CtorApp {
    pub info: Rc<CtorInfo>,
    pub args: Vec<Thunk>,
}

/// A constructor; one per constructor name and evaluator, so constructors
/// compare by pointer.
pub struct CtorInfo {
    pub name: Name,
    pub nparams: u32,
    pub nfields: u32,
}

pub enum Fun {
    /// The body of a `fun` (its bound variable is index 0) and the
    /// environment it was created in.
    Closure { body: Rc<Code>, env: Env },
    /// A primitive waiting for more arguments.
    Partial { prim: Prim, args: Vec<Thunk> },
}

#[derive(Clone)]
pub enum Prim {
    Ctor(Rc<CtorInfo>),
    Rec(Rc<RecInfo>),
    Nat(NatOp),
    Succ,
    QuotMk,
    QuotLift,
    QuotInd,
}

impl Prim {
    fn arity(&self) -> usize {
        match self {
            Prim::Ctor(c) => (c.nparams + c.nfields) as usize,
            Prim::Rec(r) => r.major_idx + 1,
            Prim::Nat(op) => op.arity(),
            Prim::Succ => 1,
            Prim::QuotMk => 3,
            Prim::QuotLift => 6,
            Prim::QuotInd => 5,
        }
    }
}

pub struct Rule {
    ctor: Rc<CtorInfo>,
    nfields: usize,
    rhs: Expr,
    value: RefCell<Option<Value>>,
}

pub struct RecInfo {
    name: Name,
    major_idx: usize,
    /// `nparams + nmotives + nminors`: the arguments passed to a rule.
    pre: usize,
    k: bool,
    rules: Vec<Rule>,
    /// The rules for `Nat.zero` and `Nat.succ` (a recursor on `Nat`).
    nat_rules: Option<(usize, usize)>,
}

/// A term compiled for evaluation: constants resolved, applications as
/// spines, literals as values.
#[derive(Clone)]
pub enum Code {
    Var(u32),
    Global(Rc<Global>),
    App(Rc<(Code, Box<[Code]>)>),
    /// A `fun`: its body.
    Lam(Rc<Code>),
    /// `let`: the value, the body.
    Let(Rc<(Code, Code)>),
    Val(Value),
    Proj(Rc<Code>, u32),
    /// A closed application or projection (no bound variables of the
    /// enclosing binders): evaluated at most once per evaluator, as if it
    /// were a top-level definition (full laziness).
    Closed(Rc<(Code, RefCell<Option<Value>>)>),
    /// A free variable or metavariable.
    Stuck,
}

/// A constant, evaluated at most once.
pub struct Global {
    name: Name,
    state: RefCell<GState>,
}

enum GState {
    Unresolved,
    Evaluating,
    Done(Value),
}

/// A delayed computation, evaluated at most once.
#[derive(Clone)]
pub enum Thunk {
    Val(Value),
    Lazy(Rc<RefCell<TState>>),
}

pub enum TState {
    Pending(Code, Env),
    Forcing,
    Done(Value),
}

impl Thunk {
    pub fn done(v: Value) -> Thunk {
        Thunk::Val(v)
    }
}

/// The values of the bound variables: index 0 first.
#[derive(Clone, Default)]
pub struct Env(Option<Rc<EnvNode>>);

pub struct EnvNode {
    head: Thunk,
    tail: Env,
}

impl Env {
    fn push(&self, t: Thunk) -> Env {
        Env(Some(Rc::new(EnvNode { head: t, tail: self.clone() })))
    }
    fn get(&self, i: u32) -> Option<&Thunk> {
        let mut e = self;
        let mut i = i;
        loop {
            let n = e.0.as_deref()?;
            if i == 0 {
                return Some(&n.head);
            }
            i -= 1;
            e = &n.tail;
        }
    }
}

/// A Nat operation on small literals, exactly as [`NatOp::eval`] computes it
/// on big integers; `None` when the result (or the case) needs big integers.
pub fn small_nat_op(op: NatOp, a: u64, b: u64) -> Option<NatValue> {
    use NatOp::*;
    let n = |x: u64| Some(NatValue::Nat(BigUint::from(x)));
    match op {
        Add => a.checked_add(b).and_then(n),
        Pred => n(a.saturating_sub(1)),
        Sub => n(a.saturating_sub(b)),
        Mul => a.checked_mul(b).and_then(n),
        Pow => {
            if b > POW_LIMIT {
                return None;
            }
            a.checked_pow(u32::try_from(b).ok()?).and_then(n)
        }
        Beq => Some(NatValue::Bool(a == b)),
        Ble => Some(NatValue::Bool(a <= b)),
        Mod => n(a.checked_rem(b).unwrap_or(a)),
        Div => n(a.checked_div(b).unwrap_or(0)),
        Gcd => {
            let (mut x, mut y) = (a, b);
            while x != 0 {
                let r = y % x;
                y = std::mem::replace(&mut x, r);
            }
            n(y)
        }
        Log2 => n(if a == 0 { 0 } else { 63 - a.leading_zeros() as u64 }),
        Land => n(a & b),
        Lor => n(a | b),
        Xor => n(a ^ b),
        ShiftLeft => {
            if b >= 64 {
                return None;
            }
            let r = a << b;
            if r >> b == a { n(r) } else { None }
        }
        ShiftRight => n(if b >= 64 { 0 } else { a >> b }),
    }
}

/// Evaluates closed terms of one environment. Not thread-safe (values
/// share `Rc`s); use one evaluator per thread.
pub struct Evaluator<'e> {
    env: &'e Environment,
    globals: RefCell<FxHashMap<Name, Rc<Global>>>,
    ctors: RefCell<FxHashMap<Name, Rc<CtorInfo>>>,
    bool_false: Rc<CtorInfo>,
    bool_true: Rc<CtorInfo>,
    nat_zero: Name,
    nat_succ: Name,
    depth: Cell<u32>,
    max_depth: u32,
    steps: Cell<u64>,
    max_steps: Cell<u64>,
}

impl<'e> Evaluator<'e> {
    /// An evaluator for `env`, which must have the kernel's `Nat` and
    /// `Bool` extensions (standard `Nat` and `Bool`).
    pub fn new(env: &'e Environment) -> Result<Evaluator<'e>, String> {
        let ext = env.extensions();
        if !ext.nat || !ext.bool {
            return Err("the environment lacks the standard `Nat` and `Bool`".into());
        }
        let ctors = RefCell::new(FxHashMap::default());
        let info = |n: &str| -> Rc<CtorInfo> {
            let i = Rc::new(CtorInfo { name: Name::from(n), nparams: 0, nfields: 0 });
            ctors.borrow_mut().insert(Name::from(n), i.clone());
            i
        };
        let bool_false = info("Bool.false");
        let bool_true = info("Bool.true");
        Ok(Evaluator {
            env,
            globals: RefCell::new(FxHashMap::default()),
            ctors,
            bool_false,
            bool_true,
            nat_zero: Name::from("Nat.zero"),
            nat_succ: Name::from("Nat.succ"),
            depth: Cell::new(0),
            max_depth: 200_000,
            steps: Cell::new(0),
            max_steps: Cell::new(u64::MAX),
        })
    }

    /// Set the recursion-depth budget (the evaluator recurses natively:
    /// run it on a thread with a stack of about 2 KiB per unit).
    pub fn set_max_depth(&mut self, d: u32) {
        self.max_depth = d;
    }

    /// Limit the number of evaluation steps of each later call to
    /// [`Evaluator::eval`].
    pub fn set_max_steps(&self, n: u64) {
        self.max_steps.set(n);
    }

    /// Steps used by the last evaluation.
    pub fn steps(&self) -> u64 {
        self.steps.get()
    }

    /// Evaluate a closed term to its weak-head normal form.
    pub fn eval(&self, e: &Expr) -> EResult<Value> {
        if e.has_fvar() || e.has_loose_bvars() || e.has_mvar() {
            return stuck("the term is not closed");
        }
        self.steps.set(0);
        self.depth.set(0);
        let c = self.compile(e);
        self.eval_code(&c, &Env::default())
    }

    /// Force a thunk (a constructor's argument). After an error the thunk
    /// is pending again.
    pub fn force(&self, t: &Thunk) -> EResult<Value> {
        let cell = match t {
            Thunk::Val(v) => return Ok(v.clone()),
            Thunk::Lazy(cell) => cell,
        };
        let (code, env) = {
            let st = cell.borrow();
            match &*st {
                TState::Done(v) => return Ok(v.clone()),
                TState::Forcing => return Err(EvalError::Loop),
                TState::Pending(c, e) => (c.clone(), e.clone()),
            }
        };
        *cell.borrow_mut() = TState::Forcing;
        match self.eval_code(&code, &env) {
            Ok(v) => {
                *cell.borrow_mut() = TState::Done(v.clone());
                Ok(v)
            }
            Err(e) => {
                *cell.borrow_mut() = TState::Pending(code, env);
                Err(e)
            }
        }
    }

    // ------------------------------------------------------------------
    // Reading values

    /// `Bool.true`/`Bool.false` as a Rust `bool`.
    pub fn as_bool(&self, v: &Value) -> Option<bool> {
        match v {
            Value::Ctor(c) if Rc::ptr_eq(&c.info, &self.bool_true) => Some(true),
            Value::Ctor(c) if Rc::ptr_eq(&c.info, &self.bool_false) => Some(false),
            _ => None,
        }
    }

    pub fn as_nat(v: &Value) -> Option<BigUint> {
        match v {
            Value::Small(n) => Some(BigUint::from(*n)),
            Value::Big(n) => Some((**n).clone()),
            _ => None,
        }
    }

    /// The constructor's name, for a constructor application (`Nat.zero`
    /// and `Nat.succ` for Nat literals).
    pub fn ctor_name(&self, v: &Value) -> Option<Name> {
        match v {
            Value::Ctor(c) => Some(c.info.name.clone()),
            Value::Small(0) => Some(self.nat_zero.clone()),
            Value::Small(_) | Value::Big(_) => Some(self.nat_succ.clone()),
            _ => None,
        }
    }

    /// Field `i` (0-based, after the parameters) of a constructor
    /// application.
    pub fn field(&self, v: &Value, i: usize) -> EResult<Value> {
        match v {
            Value::Ctor(c) => match c.args.get(c.info.nparams as usize + i) {
                Some(t) => self.force(t),
                None => stuck(format!("{} has no field {i}", c.info.name)),
            },
            _ => stuck("not a constructor application"),
        }
    }

    /// The elements of a `List` value.
    pub fn list(&self, v: &Value) -> EResult<Vec<Value>> {
        let mut out = vec![];
        let mut v = v.clone();
        loop {
            let name = self.ctor_name(&v).map(|n| n.to_string());
            match name.as_deref() {
                Some("List.nil") => return Ok(out),
                Some("List.cons") => {
                    out.push(self.field(&v, 0)?);
                    v = self.field(&v, 1)?;
                }
                _ => return stuck("not a list"),
            }
        }
    }

    // ------------------------------------------------------------------
    // Compilation

    fn global(&self, n: &Name) -> Rc<Global> {
        if let Some(g) = self.globals.borrow().get(n) {
            return g.clone();
        }
        let g = Rc::new(Global { name: n.clone(), state: RefCell::new(GState::Unresolved) });
        self.globals.borrow_mut().insert(n.clone(), g.clone());
        g
    }

    fn ctor_info(&self, n: &Name) -> EResult<Rc<CtorInfo>> {
        if let Some(c) = self.ctors.borrow().get(n) {
            return Ok(c.clone());
        }
        let Some(ConstantInfo::Constructor(cv)) = self.env.get(n) else {
            return stuck(format!("{n} is not a constructor"));
        };
        let c = Rc::new(CtorInfo { name: n.clone(), nparams: cv.nparams, nfields: cv.nfields });
        self.ctors.borrow_mut().insert(n.clone(), c.clone());
        Ok(c)
    }

    /// Compile a term. Shared subterms are compiled once.
    pub fn compile(&self, e: &Expr) -> Code {
        let mut memo: FxHashMap<usize, Code> = FxHashMap::default();
        self.compile_in(e, &mut memo)
    }

    fn compile_in(&self, e: &Expr, memo: &mut FxHashMap<usize, Code>) -> Code {
        let shared = e.is_shared() && matches!(e.kind(), ExprKind::App(..) | ExprKind::Lam(..) | ExprKind::Let(..));
        if shared && let Some(c) = memo.get(&e.ptr_id()) {
            return c.clone();
        }
        let c = match e.kind() {
            ExprKind::BVar(i) => Code::Var(*i),
            ExprKind::Const(n, _) => Code::Global(self.global(n)),
            ExprKind::App(..) => {
                let mut args = vec![];
                let mut f = e;
                while let ExprKind::App(g, a) = f.kind() {
                    args.push(a);
                    f = g;
                }
                let head = self.compile_in(f, memo);
                let args: Vec<Code> = args.iter().rev().map(|a| self.compile_in(a, memo)).collect();
                Code::App(Rc::new((head, args.into_boxed_slice())))
            }
            ExprKind::Lam(_, _, _, b) => Code::Lam(Rc::new(self.compile_in(b, memo))),
            ExprKind::Pi(..) | ExprKind::Sort(_) => Code::Val(Value::Opaque),
            ExprKind::Let(_, _, v, b) => Code::Let(Rc::new((self.compile_in(v, memo), self.compile_in(b, memo)))),
            ExprKind::Lit(Literal::Nat(n)) => Code::Val(nat_value((**n).clone())),
            ExprKind::Lit(Literal::Str(s)) => Code::Val(Value::Str(s.clone())),
            ExprKind::Proj(_, i, x) => Code::Proj(Rc::new(self.compile_in(x, memo)), *i),
            ExprKind::FVar(_) | ExprKind::MVar(_) => Code::Stuck,
        };
        let c = if !e.has_loose_bvars() && matches!(e.kind(), ExprKind::App(..) | ExprKind::Proj(..)) {
            Code::Closed(Rc::new((c, RefCell::new(None))))
        } else {
            c
        };
        if shared {
            memo.insert(e.ptr_id(), c.clone());
        }
        c
    }

    // ------------------------------------------------------------------
    // Evaluation

    fn enter(&self) -> EResult<()> {
        let d = self.depth.get() + 1;
        if d > self.max_depth {
            return Err(EvalError::Depth);
        }
        self.depth.set(d);
        let s = self.steps.get() + 1;
        if s > self.max_steps.get() {
            return Err(EvalError::Steps);
        }
        self.steps.set(s);
        Ok(())
    }

    fn eval_code(&self, c: &Code, env: &Env) -> EResult<Value> {
        self.enter()?;
        let r = self.eval_core(c, env);
        self.depth.set(self.depth.get() - 1);
        r
    }

    fn eval_core(&self, c: &Code, env: &Env) -> EResult<Value> {
        let mut c = c;
        let mut env = env.clone();
        loop {
            match c {
                Code::Var(i) => {
                    return match env.get(*i) {
                        Some(t) => self.force(&t.clone()),
                        None => stuck("loose bound variable"),
                    };
                }
                Code::Global(g) => return self.global_value(g),
                Code::App(app) => {
                    let f = self.eval_code(&app.0, &env)?;
                    let args: Vec<Thunk> = app.1.iter().map(|a| self.delay(a, &env)).collect();
                    return self.apply(f, args);
                }
                Code::Lam(body) => return Ok(Value::Fun(Rc::new(Fun::Closure { body: body.clone(), env }))),
                Code::Let(lb) => {
                    let t = self.delay(&lb.0, &env);
                    env = env.push(t);
                    c = &lb.1;
                }
                Code::Val(v) => return Ok(v.clone()),
                Code::Proj(x, i) => {
                    let v = self.eval_code(x, &env)?;
                    let v = self.lit_to_ctor(v)?;
                    return match &v {
                        Value::Ctor(k) => match k.args.get(k.info.nparams as usize + *i as usize) {
                            Some(t) => self.force(t),
                            None => stuck(format!("projection {i} of {}", k.info.name)),
                        },
                        _ => stuck("projection of a value that is not a constructor application"),
                    };
                }
                Code::Closed(cl) => {
                    if let Some(v) = &*cl.1.borrow() {
                        return Ok(v.clone());
                    }
                    let v = self.eval_code(&cl.0, &Env::default())?;
                    *cl.1.borrow_mut() = Some(v.clone());
                    return Ok(v);
                }
                Code::Stuck => return stuck("free variable or metavariable"),
            }
        }
    }

    /// A thunk for `c` in `env`: a variable shares the bound thunk, and
    /// values, evaluated constants and functions are values right away.
    fn delay(&self, c: &Code, env: &Env) -> Thunk {
        match c {
            Code::Var(i) => match env.get(*i) {
                Some(t) => t.clone(),
                None => Thunk::Lazy(Rc::new(RefCell::new(TState::Pending(c.clone(), env.clone())))),
            },
            Code::Val(v) => Thunk::Val(v.clone()),
            Code::Lam(body) => Thunk::Val(Value::Fun(Rc::new(Fun::Closure { body: body.clone(), env: env.clone() }))),
            Code::Global(g) => match &*g.state.borrow() {
                GState::Done(v) => Thunk::Val(v.clone()),
                _ => Thunk::Lazy(Rc::new(RefCell::new(TState::Pending(c.clone(), Env::default())))),
            },
            Code::Closed(cl) => match &*cl.1.borrow() {
                Some(v) => Thunk::Val(v.clone()),
                None => Thunk::Lazy(Rc::new(RefCell::new(TState::Pending(c.clone(), Env::default())))),
            },
            _ => Thunk::Lazy(Rc::new(RefCell::new(TState::Pending(c.clone(), env.clone())))),
        }
    }

    /// Apply `f` to `args`.
    fn apply(&self, mut f: Value, args: Vec<Thunk>) -> EResult<Value> {
        let mut i = 0;
        while i < args.len() {
            let fun = match &f {
                Value::Fun(fun) => fun.clone(),
                Value::Opaque => return Ok(f),
                _ => return stuck("applying a value that is not a function"),
            };
            match &*fun {
                Fun::Closure { body, env } => {
                    let mut env = env.push(args[i].clone());
                    i += 1;
                    let mut body: &Code = body;
                    while i < args.len() {
                        let Code::Lam(b) = body else { break };
                        env = env.push(args[i].clone());
                        i += 1;
                        body = b;
                    }
                    f = self.eval_code(body, &env)?;
                }
                Fun::Partial { prim, args: have } => {
                    let arity = prim.arity();
                    let take = (arity - have.len()).min(args.len() - i);
                    let mut all = Vec::with_capacity(have.len() + take);
                    all.extend_from_slice(have);
                    all.extend_from_slice(&args[i..i + take]);
                    i += take;
                    f = if all.len() < arity {
                        Value::Fun(Rc::new(Fun::Partial { prim: prim.clone(), args: all }))
                    } else {
                        self.enter()?;
                        let r = self.fire(prim, all);
                        self.depth.set(self.depth.get() - 1);
                        r?
                    };
                }
            }
        }
        Ok(f)
    }

    fn bool_value(&self, b: bool) -> Value {
        let info = if b { &self.bool_true } else { &self.bool_false };
        Value::Ctor(Rc::new(CtorApp { info: info.clone(), args: vec![] }))
    }

    /// A Nat or string literal in constructor form (the kernel's
    /// `lit_to_ctor`) for a string; other values unchanged.
    fn lit_to_ctor(&self, v: Value) -> EResult<Value> {
        match v {
            Value::Str(s) => {
                if !self.env.extensions().string {
                    return stuck("string literal without the String extension");
                }
                let c = self.compile(&kernel::string::str_lit_to_ctor(&s));
                self.eval_code(&c, &Env::default())
            }
            v => Ok(v),
        }
    }

    fn nat_op(&self, op: NatOp, args: &[Thunk]) -> EResult<Value> {
        let a = self.force(&args[0])?;
        let b = if op.arity() == 2 { self.force(&args[1])? } else { Value::Small(0) };
        let r = match (&a, &b) {
            (Value::Small(x), Value::Small(y)) => match small_nat_op(op, *x, *y) {
                Some(NatValue::Nat(n)) => return Ok(nat_value(n)),
                Some(NatValue::Bool(t)) => return Ok(self.bool_value(t)),
                None => op.eval(&BigUint::from(*x), &BigUint::from(*y)),
            },
            _ => {
                let big = |v: &Value| -> EResult<BigUint> {
                    match v {
                        Value::Small(x) => Ok(BigUint::from(*x)),
                        Value::Big(x) => Ok((**x).clone()),
                        _ => stuck("a Nat operation on a value that is not a literal"),
                    }
                };
                op.eval(&big(&a)?, &big(&b)?)
            }
        };
        match r {
            Some(NatValue::Nat(n)) => Ok(nat_value(n)),
            Some(NatValue::Bool(t)) => Ok(self.bool_value(t)),
            None => stuck(format!("{} on literals the kernel does not compute", op.name())),
        }
    }

    /// A saturated primitive.
    fn fire(&self, prim: &Prim, args: Vec<Thunk>) -> EResult<Value> {
        match prim {
            Prim::Ctor(info) => Ok(Value::Ctor(Rc::new(CtorApp { info: info.clone(), args }))),
            Prim::Succ => match self.force(&args[0])? {
                Value::Small(n) if n < u64::MAX => Ok(Value::Small(n + 1)),
                Value::Small(n) => Ok(Value::Big(Arc::new(BigUint::from(n) + 1u32))),
                Value::Big(n) => Ok(Value::Big(Arc::new(&*n + 1u32))),
                _ => stuck("Nat.succ of a value that is not a literal"),
            },
            Prim::Nat(op) => self.nat_op(*op, &args),
            Prim::QuotMk => Ok(Value::Quot(Rc::new(args[2].clone()))),
            Prim::QuotLift | Prim::QuotInd => {
                let (mk, f) = if matches!(prim, Prim::QuotLift) { (5, 3) } else { (4, 3) };
                match self.force(&args[mk])? {
                    Value::Quot(a) => {
                        let f = self.force(&args[f])?;
                        self.apply(f, vec![(*a).clone()])
                    }
                    _ => stuck("Quot.lift/Quot.ind on a value that is not Quot.mk"),
                }
            }
            Prim::Rec(r) => {
                let (idx, fields): (usize, Vec<Thunk>) = if r.k {
                    if r.rules.len() != 1 || r.rules[0].nfields != 0 {
                        return stuck(format!("K-like {} without exactly one rule", r.name));
                    }
                    (0, vec![])
                } else {
                    let major = self.force(&args[r.major_idx])?;
                    let major = self.lit_to_ctor(major)?;
                    match &major {
                        Value::Small(_) | Value::Big(_) => {
                            let Some((z, s)) = r.nat_rules else {
                                return stuck(format!("{} on a Nat literal", r.name));
                            };
                            match &major {
                                Value::Small(0) => (z, vec![]),
                                Value::Small(n) => (s, vec![Thunk::Val(Value::Small(n - 1))]),
                                Value::Big(n) => (s, vec![Thunk::Val(nat_value(&**n - 1u32))]),
                                _ => unreachable!("a Nat literal"),
                            }
                        }
                        Value::Ctor(c) => {
                            let Some(i) = r.rules.iter().position(|rl| Rc::ptr_eq(&rl.ctor, &c.info)) else {
                                return stuck(format!("{} on {}", r.name, c.info.name));
                            };
                            let nf = r.rules[i].nfields;
                            if c.info.nfields as usize != nf || c.args.len() != c.info.nparams as usize + nf {
                                return stuck(format!("{} on {}: field count", r.name, c.info.name));
                            }
                            (i, c.args[c.args.len() - nf..].to_vec())
                        }
                        _ => return stuck(format!("{} on a value that is not a constructor", r.name)),
                    }
                };
                let rhs = self.rule_rhs(&r.rules[idx])?;
                let mut call = Vec::with_capacity(r.pre + fields.len());
                call.extend_from_slice(&args[..r.pre]);
                call.extend(fields);
                self.apply(rhs, call)
            }
        }
    }

    fn rule_rhs(&self, rule: &Rule) -> EResult<Value> {
        if let Some(v) = &*rule.value.borrow() {
            return Ok(v.clone());
        }
        let c = self.compile(&rule.rhs);
        let v = self.eval_code(&c, &Env::default())?;
        *rule.value.borrow_mut() = Some(v.clone());
        Ok(v)
    }

    fn global_value(&self, g: &Global) -> EResult<Value> {
        match &*g.state.borrow() {
            GState::Done(v) => return Ok(v.clone()),
            GState::Evaluating => return Err(EvalError::Loop),
            GState::Unresolved => {}
        }
        *g.state.borrow_mut() = GState::Evaluating;
        match self.resolve(&g.name) {
            Ok(v) => {
                *g.state.borrow_mut() = GState::Done(v.clone());
                Ok(v)
            }
            Err(e) => {
                *g.state.borrow_mut() = GState::Unresolved;
                Err(e)
            }
        }
    }

    /// The value of a constant.
    fn resolve(&self, n: &Name) -> EResult<Value> {
        let Some(ci) = self.env.get(n) else { return stuck(format!("unknown constant {n}")) };
        let ext = self.env.extensions();
        let partial = |prim: Prim| Value::Fun(Rc::new(Fun::Partial { prim, args: vec![] }));
        Ok(match ci {
            ConstantInfo::Definition { value, .. } | ConstantInfo::Theorem { value, .. } => {
                match NatOp::from_name(n).filter(|op| ext.nat_op(*op) && ci.lparams().is_empty()) {
                    Some(op) => partial(Prim::Nat(op)),
                    None => {
                        let c = self.compile(value);
                        self.eval_code(&c, &Env::default())?
                    }
                }
            }
            ConstantInfo::Constructor(cv) => {
                if *n == self.nat_zero {
                    Value::Small(0)
                } else if *n == self.nat_succ {
                    partial(Prim::Succ)
                } else {
                    let info = self.ctor_info(n)?;
                    if cv.nparams + cv.nfields == 0 {
                        Value::Ctor(Rc::new(CtorApp { info, args: vec![] }))
                    } else {
                        partial(Prim::Ctor(info))
                    }
                }
            }
            ConstantInfo::Recursor(rv) => {
                let mut rules = vec![];
                let mut nat_rules = (None, None);
                for (i, r) in rv.rules.iter().enumerate() {
                    if r.ctor == self.nat_zero {
                        nat_rules.0 = Some(i);
                    } else if r.ctor == self.nat_succ {
                        nat_rules.1 = Some(i);
                    }
                    let ctor = if r.ctor == self.nat_zero || r.ctor == self.nat_succ {
                        // Nat values are literals, never constructor applications.
                        Rc::new(CtorInfo { name: r.ctor.clone(), nparams: 0, nfields: r.nfields })
                    } else {
                        self.ctor_info(&r.ctor)?
                    };
                    rules.push(Rule { ctor, nfields: r.nfields as usize, rhs: r.rhs.clone(), value: RefCell::new(None) });
                }
                let nat_rules = match nat_rules {
                    (Some(z), Some(s)) if rules[z].nfields == 0 && rules[s].nfields == 1 => Some((z, s)),
                    _ => None,
                };
                partial(Prim::Rec(Rc::new(RecInfo {
                    name: n.clone(),
                    major_idx: rv.major_idx() as usize,
                    pre: (rv.nparams + rv.nmotives + rv.nminors) as usize,
                    k: rv.k,
                    rules,
                    nat_rules,
                })))
            }
            ConstantInfo::Quot { kind, .. } => {
                if !ext.quot {
                    return stuck("quotients without the quotient extension");
                }
                match kind {
                    QuotKind::Type => Value::Opaque,
                    QuotKind::Mk => partial(Prim::QuotMk),
                    QuotKind::Lift => partial(Prim::QuotLift),
                    QuotKind::Ind => partial(Prim::QuotInd),
                }
            }
            ConstantInfo::Inductive(_) | ConstantInfo::Axiom(_) | ConstantInfo::Opaque { .. } => Value::Opaque,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The small-literal fast path computes what the kernel computes.
    #[test]
    fn small_nat_ops_agree_with_the_kernel() {
        let ops = [
            NatOp::Add,
            NatOp::Pred,
            NatOp::Sub,
            NatOp::Mul,
            NatOp::Pow,
            NatOp::Beq,
            NatOp::Ble,
            NatOp::Mod,
            NatOp::Div,
            NatOp::Gcd,
            NatOp::Log2,
            NatOp::Land,
            NatOp::Lor,
            NatOp::Xor,
            NatOp::ShiftLeft,
            NatOp::ShiftRight,
        ];
        let mut vals: Vec<u64> = vec![0, 1, 2, 3, 7, 8, 31, 32, 33, 63, 64, 65, 127, 128, 255, 256, 1 << 20, 1 << 24, (1 << 24) + 1];
        for k in [31u32, 32, 33, 62, 63] {
            vals.extend([(1u64 << k) - 1, 1u64 << k, (1u64 << k) + 1]);
        }
        vals.extend([u64::MAX, u64::MAX - 1, 0x5a5a_5a5a_5a5a_5a00, 0xffff_ffff, 0x1_0000_0000]);
        let mut x: u64 = 0x9e37_79b9_7f4a_7c15;
        for _ in 0..200 {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            vals.push(x);
            vals.push(x >> (x % 64));
        }
        for op in ops {
            for &a in &vals {
                for &b in &vals {
                    if matches!(op, NatOp::Pow) && b > 70 {
                        continue;
                    }
                    if let Some(r) = small_nat_op(op, a, b) {
                        assert_eq!(Some(r), op.eval(&BigUint::from(a), &BigUint::from(b)), "{op:?} {a} {b}");
                    }
                }
            }
        }
    }
}

