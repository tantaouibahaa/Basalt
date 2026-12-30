//! The runtime of the extracted checker (`extracted.rs`): call-by-need
//! values, application, constructors and natural numbers.
//!
//! The extractor (`extract/`) translates Basalt's elaborated definitions into
//! Rust over these values:
//!
//! * every argument is passed as a [`Th`], a thunk evaluated at most once
//!   (call by need, the order in which the kernel's `decide` evaluates);
//! * a constructor application is a [`Ctor`]: the constructor's position in
//!   its inductive type and its fields (the parameters are dropped);
//! * natural numbers are [`N`], machine words or big integers, and the
//!   sixteen accelerated operations are computed here, as the kernel does
//!   (DESIGN.md §9a);
//! * types and proofs are [`V::Erased`]: no computation inspects them.
//!
//! This file is part of the trusted base of `basalt-refcheck` (see
//! `selfcheck/README.md`, "The extracted checker").

#![forbid(unsafe_code)]

use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};
use std::cell::{Cell, OnceCell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;

/// A value, evaluated to weak head normal form.
#[derive(Clone)]
pub enum V {
    /// A type or a proof.
    Erased,
    /// A natural number (`Nat.zero`, `Nat.succ`, literals).
    Nat(N),
    /// A constructor applied to all its fields.
    Ctor(Rc<Ctor>),
    /// A function (possibly partially applied).
    Fun(Rc<Fun>),
}

/// A natural number.
#[derive(Clone, PartialEq, Eq)]
pub enum N {
    S(u64),
    B(Rc<BigUint>),
}

/// A constructor value.
pub struct Ctor {
    /// The constructor's position among its type's constructors.
    pub tag: u32,
    pub fields: Vec<Th>,
    /// The value's number in the table of distinct values, once computed
    /// (see [`memo`]).
    canon: OnceCell<u64>,
}

/// The code of a function of `arity` arguments.
pub type Code = Rc<dyn Fn(&[Th]) -> V>;

/// A function value: its code and the arguments it already has.
pub struct Fun {
    arity: usize,
    code: Code,
    args: Vec<Th>,
}

/// A thunk: a value computed at most once, when first needed.
pub struct Thunk {
    val: OnceCell<V>,
    code: Cell<Option<Box<dyn FnOnce() -> V>>>,
}

pub type Th = Rc<Thunk>;

impl Thunk {
    /// The value, computing it if needed.
    #[inline]
    pub fn force(&self) -> &V {
        if let Some(v) = self.val.get() {
            return v;
        }
        let f = self
            .code
            .take()
            .expect("refcheck: a value depends on itself");
        let v = f();
        let _ = self.val.set(v);
        self.val.get().expect("set above")
    }

    /// The value, cloned.
    #[inline]
    pub fn get(&self) -> V {
        self.force().clone()
    }
}

/// A thunk of a computation.
#[inline]
pub fn lazy(f: impl FnOnce() -> V + 'static) -> Th {
    Rc::new(Thunk {
        val: OnceCell::new(),
        code: Cell::new(Some(Box::new(f))),
    })
}

/// A thunk of a value.
#[inline]
pub fn val(v: V) -> Th {
    let cell = OnceCell::new();
    let _ = cell.set(v);
    Rc::new(Thunk {
        val: cell,
        code: Cell::new(None),
    })
}

thread_local! {
    static ERASED: Th = val(V::Erased);
}

/// The thunk of a type or a proof.
#[inline]
pub fn erased() -> Th {
    ERASED.with(Rc::clone)
}

/// A function of `arity` arguments.
#[inline]
pub fn fun(arity: usize, code: impl Fn(&[Th]) -> V + 'static) -> V {
    V::Fun(Rc::new(Fun {
        arity,
        code: Rc::new(code),
        args: Vec::new(),
    }))
}

/// Apply `f` to `args` (none of them forced).
pub fn apply(mut f: V, mut args: Vec<Th>) -> V {
    loop {
        if args.is_empty() {
            return f;
        }
        let V::Fun(fun) = f else {
            stuck("applied a value that is not a function")
        };
        let mut all = if fun.args.is_empty() {
            args
        } else {
            let mut all = fun.args.clone();
            all.extend(args);
            all
        };
        if all.len() < fun.arity {
            return V::Fun(Rc::new(Fun {
                arity: fun.arity,
                code: fun.code.clone(),
                args: all,
            }));
        }
        let rest = all.split_off(fun.arity);
        f = (fun.code)(&all);
        args = rest;
    }
}

/// Evaluation reached something the extracted code never inspects (a type,
/// a proof, an axiom): the program is not what the extractor assumed.
#[cold]
pub fn stuck(what: &str) -> ! {
    panic!("refcheck: evaluation is stuck: {what}")
}

/// The eliminator of an empty type was reached.
#[cold]
pub fn unreachable(what: &str) -> V {
    stuck(&format!("eliminated a value of the empty type {what}"))
}

/// A constructor value.
#[inline]
pub fn ctor(tag: u32, fields: Vec<Th>) -> V {
    V::Ctor(Rc::new(Ctor {
        tag,
        fields,
        canon: OnceCell::new(),
    }))
}

/// A constructor as a function of its parameters and fields.
pub fn ctor_fn(tag: u32, nparams: usize, nfields: usize) -> V {
    fun(nparams + nfields, move |a| ctor(tag, a[nparams..].to_vec()))
}

/// The constructor value `v` is.
#[inline]
pub fn as_ctor(v: &V) -> &Rc<Ctor> {
    match v {
        V::Ctor(c) => c,
        _ => stuck("a recursor's major premise or a projection's argument is not a constructor"),
    }
}

/// Field `i` of a structure value.
#[inline]
pub fn proj(v: &V, i: usize) -> V {
    as_ctor(v).fields[i].get()
}

/// `Bool.false` (tag 0) or `Bool.true` (tag 1).
#[inline]
pub fn bool(b: bool) -> V {
    ctor(u32::from(b), Vec::new())
}

// ---------------------------------------------------------------------------
// Natural numbers.

impl N {
    fn norm(b: BigUint) -> N {
        match b.to_u64() {
            Some(s) => N::S(s),
            None => N::B(Rc::new(b)),
        }
    }

    fn big(&self) -> BigUint {
        match self {
            N::S(s) => BigUint::from(*s),
            N::B(b) => (**b).clone(),
        }
    }

    fn is_zero(&self) -> bool {
        matches!(self, N::S(0))
    }
}

/// A small literal.
#[inline]
pub fn nat(n: u64) -> V {
    V::Nat(N::S(n))
}

/// A literal, in decimal.
pub fn nat_dec(s: &str) -> V {
    V::Nat(N::norm(s.parse::<BigUint>().expect("decimal literal")))
}

/// A number from a big integer.
pub fn nat_big(b: BigUint) -> V {
    V::Nat(N::norm(b))
}

/// The number `v` is.
#[inline]
pub fn as_nat(v: &V) -> &N {
    match v {
        V::Nat(n) => n,
        _ => stuck("expected a natural number"),
    }
}

/// The number as a machine word, if it fits.
pub fn nat_u64(v: &V) -> Option<u64> {
    match as_nat(v) {
        N::S(s) => Some(*s),
        N::B(_) => None,
    }
}

/// `Nat.succ`.
#[inline]
pub fn succ(v: V) -> V {
    match as_nat(&v) {
        N::S(s) if *s < u64::MAX => nat(s + 1),
        n => nat_big(n.big() + BigUint::one()),
    }
}

/// `Nat.succ` as a function.
pub fn succ_fn() -> V {
    fun(1, |a| succ(a[0].get()))
}

/// A number as a constructor: `None` for `Nat.zero`, the predecessor for
/// `Nat.succ`.
#[inline]
pub fn nat_case(v: &V) -> Option<V> {
    match as_nat(v) {
        N::S(0) => None,
        N::S(s) => Some(nat(s - 1)),
        N::B(b) => Some(nat_big((**b).clone() - BigUint::one())),
    }
}

/// The accelerated operations (DESIGN.md §9a), by number.
pub const NAT_OPS: [&str; 16] = [
    "Nat.add",
    "Nat.pred",
    "Nat.sub",
    "Nat.mul",
    "Nat.pow",
    "Nat.beq",
    "Nat.ble",
    "Nat.mod",
    "Nat.div",
    "Nat.gcd",
    "Nat.log2",
    "Nat.land",
    "Nat.lor",
    "Nat.xor",
    "Nat.shiftLeft",
    "Nat.shiftRight",
];

/// The arity of operation `op`.
pub fn nat_op_arity(op: usize) -> usize {
    if op == 1 || op == 10 { 1 } else { 2 }
}

/// An exponent or a shift as a machine word (larger ones are out of
/// reach of any computation).
fn small_exp(b: &N) -> u32 {
    match b {
        N::S(s) => u32::try_from(*s).unwrap_or_else(|_| stuck("exponent or shift too large")),
        N::B(_) => stuck("exponent or shift too large"),
    }
}

/// Operation `op` on numbers: the value of its reference body (DESIGN.md
/// §9a), which defines each one by a `Nat.rec` loop.
pub fn nat_op(op: usize, a: &V, b: &V) -> V {
    let x = as_nat(a);
    if let (N::S(m), Some(N::S(n))) = (x, if nat_op_arity(op) == 2 { Some(as_nat(b)) } else { Some(&N::S(0)) }) {
        let (m, n) = (*m, *n);
        let small = match op {
            0 => m.checked_add(n).map(nat),
            1 => Some(nat(m.saturating_sub(1))),
            2 => Some(nat(m.saturating_sub(n))),
            3 => m.checked_mul(n).map(nat),
            5 => Some(bool(m == n)),
            6 => Some(bool(m <= n)),
            7 => Some(nat(if n == 0 { m } else { m % n })),
            8 => Some(nat(m.checked_div(n).unwrap_or(0))),
            9 => {
                let (mut x, mut y) = (m, n);
                while x != 0 {
                    let r = y % x;
                    y = x;
                    x = r;
                }
                Some(nat(y))
            }
            10 => Some(nat(if m == 0 { 0 } else { 63 - u64::from(m.leading_zeros()) })),
            11 => Some(nat(m & n)),
            12 => Some(nat(m | n)),
            13 => Some(nat(m ^ n)),
            15 => Some(nat(if n >= 64 { 0 } else { m >> n })),
            _ => None,
        };
        if let Some(v) = small {
            return v;
        }
    }
    let m = x.big();
    let n = if nat_op_arity(op) == 2 { as_nat(b).big() } else { BigUint::zero() };
    match op {
        0 => nat_big(m + n),
        1 => nat_big(if m.is_zero() { m } else { m - BigUint::one() }),
        2 => nat_big(if m >= n { m - n } else { BigUint::zero() }),
        3 => nat_big(m * n),
        4 => {
            if m.is_zero() || m.is_one() {
                // 0^0 = 1, 0^(k+1) = 0, 1^k = 1.
                return nat(u64::from(m.is_one() || as_nat(b).is_zero()));
            }
            nat_big(m.pow(small_exp(as_nat(b))))
        }
        5 => bool(m == n),
        6 => bool(m <= n),
        7 => nat_big(if n.is_zero() { m } else { m % n }),
        8 => nat_big(if n.is_zero() { BigUint::zero() } else { m / n }),
        9 => {
            let (mut x, mut y) = (m, n);
            while !x.is_zero() {
                let r = &y % &x;
                y = std::mem::replace(&mut x, r);
            }
            nat_big(y)
        }
        10 => nat(if m.is_zero() { 0 } else { m.bits() - 1 }),
        11 => nat_big(m & n),
        12 => nat_big(m | n),
        13 => nat_big(m ^ n),
        14 => {
            if m.is_zero() {
                return nat(0);
            }
            nat_big(m << small_exp(as_nat(b)))
        }
        15 => match n.to_u64() {
            Some(s) if s < m.bits() => nat_big(m >> s),
            _ => nat(0),
        },
        _ => stuck("unknown Nat operation"),
    }
}

/// Operation `op` as a function.
pub fn nat_op_fn(op: usize) -> V {
    let arity = nat_op_arity(op);
    fun(arity, move |a| {
        if arity == 1 {
            nat_op(op, &a[0].get(), &nat(0))
        } else {
            nat_op(op, &a[0].get(), &a[1].get())
        }
    })
}

// ---------------------------------------------------------------------------
// Sharing across calls.

/// What identifies a value for sharing: a number, a function's identity,
/// the number of a constructor value in the table of distinct values
/// (two constructor values get the same number only if they are equal:
/// same constructor, fields with the same keys), or a constructor value's
/// identity. Every type and proof is the same erased value, which nothing
/// inspects.
#[derive(Clone, PartialEq, Eq, Hash)]
enum K {
    E,
    N(u64),
    B(Vec<u64>),
    F(usize),
    C(u64),
    P(usize),
}

/// The most entries in one generation of the table and of the memo.
const LIMIT: usize = 1 << 20;

/// A map that forgets what has not been used for a while: when the young
/// generation is full it becomes the old one, and the old one is dropped. An
/// entry found in the old generation moves back to the young one. Dropping
/// everything at once would lose the shared results of the proof being
/// checked, which can then take exponentially long.
struct Recent<A, B> {
    young: HashMap<A, B>,
    old: HashMap<A, B>,
    limit: usize,
}

impl<A: Eq + std::hash::Hash, B> Recent<A, B> {
    fn new(limit: usize) -> Self {
        Recent {
            young: HashMap::new(),
            old: HashMap::new(),
            limit,
        }
    }

    fn get(&mut self, k: &A) -> Option<&B> {
        if let Some((k, v)) = self.old.remove_entry(k) {
            self.insert(k, v);
        }
        self.young.get(k)
    }

    fn insert(&mut self, k: A, v: B) {
        if self.young.len() >= self.limit {
            self.old = std::mem::take(&mut self.young);
        }
        self.young.insert(k, v);
    }
}

/// The distinct constructor values met lately: their numbers, and the
/// functions among their fields, kept alive so that their identities
/// (addresses) are not reused while they are in the table. Forgetting an
/// entry only costs time: numbers are never reused, so a value met again
/// afterwards gets a fresh number, never another value's.
struct Table {
    ids: Recent<(u32, Vec<K>), (u64, Vec<V>)>,
    next: u64,
}

thread_local! {
    static TABLE: RefCell<Table> = RefCell::new(Table { ids: Recent::new(LIMIT), next: 0 });
}

/// The key of a value, evaluating it in full (it is data).
fn key_of(v: &V) -> K {
    match v {
        V::Erased => K::E,
        V::Nat(N::S(n)) => K::N(*n),
        V::Nat(N::B(b)) => K::B(b.to_u64_digits()),
        V::Fun(f) => K::F(Rc::as_ptr(f).cast::<u8>() as usize),
        V::Ctor(c) => {
            if let Some(id) = c.canon.get() {
                return K::C(*id);
            }
            let fields: Vec<K> = c.fields.iter().map(|f| key_of(f.force())).collect();
            let funs: Vec<V> = c
                .fields
                .iter()
                .filter(|f| matches!(f.force(), V::Fun(_)))
                .map(|f| f.get())
                .collect();
            let id = TABLE.with(|t| {
                let mut t = t.borrow_mut();
                let key = (c.tag, fields);
                if let Some((id, _)) = t.ids.get(&key) {
                    return *id;
                }
                let id = t.next;
                t.next += 1;
                t.ids.insert(key, (id, funs));
                id
            });
            let _ = c.canon.set(id);
            K::C(id)
        }
    }
}

/// The memo: a definition and its arguments' keys, to the arguments (kept
/// alive) and the result.
type Memo = Recent<(usize, Vec<K>), (Vec<V>, V)>;

thread_local! {
    static MEMO: RefCell<Memo> = RefCell::new(Recent::new(LIMIT));
}

/// `f()`, the body of definition `id` applied to `args`, computed once for
/// arguments with equal values, as the kernel's caches share the
/// evaluation of equal terms: the extracted code is pure, so equal
/// arguments give equal results. Each argument is evaluated (it is data, so
/// this ends) and compared by its identity, or, when
/// its flag is set, in full, by its structure (it is data, evaluated in
/// full first). The entry keeps the arguments alive, so their identities
/// are not reused while it exists.
pub fn memo(id: usize, args: &[(&Th, bool)], f: impl FnOnce() -> V) -> V {
    let vals: Vec<V> = args.iter().map(|(t, _)| t.get()).collect();
    let keys = vals
        .iter()
        .zip(args)
        .map(|(v, (_, deep))| match v {
            V::Ctor(c) if !deep && !c.fields.is_empty() => K::P(Rc::as_ptr(c) as usize),
            _ => key_of(v),
        })
        .collect::<Vec<K>>();
    let key = (id, keys);
    if let Some(v) = MEMO.with(|m| m.borrow_mut().get(&key).map(|e| e.1.clone())) {
        return v;
    }
    let v = f();
    MEMO.with(|m| m.borrow_mut().insert(key, (vals, v.clone())));
    v
}

#[cfg(test)]
mod tests {
    use super::Recent;

    #[test]
    fn recent_keeps_what_is_used() {
        let mut m = Recent::new(2);
        for i in 0..100 {
            m.insert(i, i * i);
            assert_eq!(m.get(&0), Some(&0), "used at every step");
            assert_eq!(m.get(&i), Some(&(i * i)));
            assert!(m.young.len() <= 2 && m.old.len() <= 2);
        }
        assert_eq!(m.get(&50), None);
    }
}
