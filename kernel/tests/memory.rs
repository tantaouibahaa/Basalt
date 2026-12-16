//! Memory limits (DESIGN.md §7a, §9a): declarations whose checking would
//! exhaust the machine's memory end in `MemoryLimit`, quickly and within a
//! bounded amount of memory. This test binary counts every allocation and
//! aborts past `LIMIT`, so a regression fails here instead of swamping the
//! machine.

use kernel::nat::NatOp;
use kernel::{BinderInfo, Constructor, Declaration, Environment, Expr, InductiveDecl, InductiveType, Level, Name, TypeChecker};
use num_bigint::BigUint;
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

/// Bytes the whole test binary may have allocated at once.
const LIMIT: usize = 2 << 30;

struct Bounded;
static CURRENT: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);

impl Bounded {
    fn grow(n: usize) -> bool {
        let now = CURRENT.fetch_add(n, Ordering::Relaxed) + n;
        PEAK.fetch_max(now, Ordering::Relaxed);
        now <= LIMIT
    }
}

// SAFETY: forwards to `System`; refusing an allocation (null) is allowed.
unsafe impl GlobalAlloc for Bounded {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        if !Bounded::grow(l.size()) {
            CURRENT.fetch_sub(l.size(), Ordering::Relaxed);
            return std::ptr::null_mut();
        }
        let p = unsafe { System.alloc(l) };
        if p.is_null() {
            CURRENT.fetch_sub(l.size(), Ordering::Relaxed);
        }
        p
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        unsafe { System.dealloc(p, l) };
        CURRENT.fetch_sub(l.size(), Ordering::Relaxed);
    }
    unsafe fn realloc(&self, p: *mut u8, l: Layout, new: usize) -> *mut u8 {
        if new > l.size() && !Bounded::grow(new - l.size()) {
            CURRENT.fetch_sub(new - l.size(), Ordering::Relaxed);
            return std::ptr::null_mut();
        }
        let q = unsafe { System.realloc(p, l, new) };
        match (q.is_null(), new > l.size()) {
            (true, true) => {
                CURRENT.fetch_sub(new - l.size(), Ordering::Relaxed);
            }
            (false, false) => {
                CURRENT.fetch_sub(l.size() - new, Ordering::Relaxed);
            }
            _ => {}
        }
        q
    }
}

#[global_allocator]
static ALLOC: Bounded = Bounded;

fn n(s: &str) -> Name {
    Name::from(s)
}
fn c(s: &str) -> Expr {
    Expr::cnst(n(s), Vec::<Level>::new())
}
fn nat() -> Expr {
    c("Nat")
}
fn bool_() -> Expr {
    c("Bool")
}
fn lam(ty: Expr, body: Expr) -> Expr {
    Expr::lam(n("x"), BinderInfo::Default, ty, body)
}
fn call(f: &str, args: &[Expr]) -> Expr {
    Expr::apps(c(f), args.iter().cloned())
}
fn lit(v: BigUint) -> Expr {
    Expr::nat_lit(v)
}

fn inductive(lparams: Vec<Name>, nparams: u32, name: &str, ty: Expr, ctors: Vec<(&str, Expr)>) -> Declaration {
    Declaration::Inductive(InductiveDecl {
        lparams,
        nparams,
        types: vec![InductiveType {
            name: n(name),
            ty,
            ctors: ctors.into_iter().map(|(k, ty)| Constructor { name: n(k), ty }).collect(),
        }],
    })
}

/// `Nat`, `Bool`, `Eq`, and the reference `Nat.add` and `Nat.mul`
/// (accelerated).
fn env() -> Environment {
    let mut env = Environment::new();
    let ty = Expr::sort(Level::one());
    env.add(inductive(vec![], 0, "Nat", ty.clone(), vec![("Nat.zero", nat()), ("Nat.succ", Expr::arrow(nat(), nat()))]))
        .unwrap();
    env.add(inductive(vec![], 0, "Bool", ty, vec![("Bool.false", bool_()), ("Bool.true", bool_())])).unwrap();
    let u = Level::param(n("u"));
    let eq = |a: Expr, x: Expr, y: Expr| Expr::apps(Expr::cnst(n("Eq"), vec![u.clone()]), [a, x, y]);
    let pi = |ty: Expr, b: Expr| Expr::pi(n("x"), BinderInfo::Default, ty, b);
    let eq_ty = pi(Expr::sort(u.clone()), pi(Expr::bvar(0), pi(Expr::bvar(1), Expr::prop())));
    let refl_ty = pi(Expr::sort(u.clone()), pi(Expr::bvar(0), eq(Expr::bvar(1), Expr::bvar(0), Expr::bvar(0))));
    env.add(inductive(vec![n("u")], 2, "Eq", eq_ty, vec![("Eq.refl", refl_ty)])).unwrap();
    for op in [NatOp::Add, NatOp::Mul] {
        let d = Declaration::Definition {
            name: op.name(),
            lparams: vec![],
            ty: op.ref_type(),
            value: op.ref_value(),
            hint: None,
        };
        env.add(d).unwrap();
        assert!(env.extensions().nat_op(op));
    }
    env
}

/// `Nat.rec.{1} (fun _ => motive) base step major`.
fn nat_rec(motive: Expr, base: Expr, step: Expr, major: Expr) -> Expr {
    Expr::apps(Expr::cnst(n("Nat.rec"), vec![Level::one()]), [lam(nat(), motive), base, step, major])
}

/// The case-mutation mutant of `Nat.beq` (difftest, `nat_accel_big`), whose
/// inner recursion runs on `Nat.mul m₀ m` instead of `m₀` (`m` the second
/// argument):
/// ```text
/// fun n m => Nat.rec (fun _ => Nat → Bool)
///   (fun m => Nat.rec (fun _ => Bool) Bool.true (fun _ _ => Bool.false) m)
///   (fun _ ih m₀ => Nat.rec (fun _ => Bool) Bool.false (fun m' _ => ih m') (Nat.mul m₀ m)) n m
/// ```
/// It is not the reference body, so it is unfolded, and each step of the
/// outer recursion multiplies the numeral the inner one runs on.
fn growing_beq() -> Expr {
    let b = Expr::bvar;
    let base = lam(nat(), nat_rec(bool_(), c("Bool.true"), lam(nat(), lam(bool_(), c("Bool.false"))), b(0)));
    // Under `n m _ ih m₀`: m₀ = #0, ih = #1, m = #3.
    let inner_step = lam(nat(), lam(bool_(), Expr::app(b(3), b(1))));
    let major = call("Nat.mul", &[b(0), b(3)]);
    let step = lam(
        nat(),
        lam(Expr::arrow(nat(), bool_()), lam(nat(), nat_rec(bool_(), c("Bool.false"), inner_step, major))),
    );
    lam(nat(), lam(nat(), Expr::app(nat_rec(Expr::arrow(nat(), bool_()), base, step, b(1)), b(0))))
}

fn quick<T>(what: &str, f: impl FnOnce() -> T) -> T {
    let start = Instant::now();
    let r = f();
    assert!(start.elapsed() < Duration::from_secs(30), "{what} took {:?}", start.elapsed());
    r
}

/// `theorem t : Nat.beq' 10^30 10^30 = true := rfl` with the mutant: before
/// the memory budget the kernel kept every intermediate numeral alive in
/// its caches and used gigabytes within seconds; now it is `MemoryLimit`.
#[test]
fn growing_numerals_hit_the_memory_budget() {
    let mut env = env();
    let d = Declaration::Definition {
        name: n("beq'"),
        lparams: vec![],
        ty: Expr::arrow(nat(), Expr::arrow(nat(), bool_())),
        value: growing_beq(),
        hint: None,
    };
    env.add(d).unwrap();
    let t = lit(BigUint::from(10u32).pow(30));
    let eq = |x: Expr, y: Expr| Expr::apps(Expr::cnst(n("Eq"), vec![Level::one()]), [bool_(), x, y]);
    let thm = Declaration::Theorem {
        name: n("t"),
        lparams: vec![],
        ty: eq(call("beq'", &[t.clone(), t]), c("Bool.true")),
        value: Expr::apps(Expr::cnst(n("Eq.refl"), vec![Level::one()]), [bool_(), c("Bool.true")]),
    };
    let err = quick("the mutant", || env.add(thm)).expect_err("must not be decided");
    eprintln!("peak allocation: {} MiB", PEAK.load(Ordering::Relaxed) >> 20);
    assert_eq!(err.code(), "MemoryLimit", "{err}");
    assert!(err.is_resource());
    // Nothing was added, and the environment is usable afterwards.
    assert!(env.get(&n("t")).is_none());
    let mut tc = TypeChecker::new(&env, &[]);
    let two = call("Nat.mul", &[lit(BigUint::from(1u32)), lit(BigUint::from(2u32))]);
    assert!(tc.is_def_eq(&two, &lit(BigUint::from(2u32))).unwrap());
}

/// A result longer than `nat::MAX_BITS` is refused before it is computed
/// (`(2^(2^24))^8` would have 2^27 bits); results up to it are computed.
#[test]
fn huge_results_are_refused_before_evaluation() {
    let mut env = env();
    let pow = NatOp::Pow;
    env.add(Declaration::Definition { name: pow.name(), lparams: vec![], ty: pow.ref_type(), value: pow.ref_value(), hint: None })
        .unwrap();
    assert!(env.extensions().nat_op(pow));
    let big = call("Nat.pow", &[lit(BigUint::from(2u32)), lit(BigUint::from(1u32 << 24))]);
    let mut tc = TypeChecker::new(&env, &[]);
    let w = quick("2^(2^24)", || tc.whnf(&big)).unwrap();
    assert_eq!(w, lit(BigUint::from(1u32) << (1usize << 24)));
    for k in [8u32, 1 << 24] {
        let huge = call("Nat.pow", &[big.clone(), lit(BigUint::from(k))]);
        let err = quick("(2^(2^24))^k", || TypeChecker::new(&env, &[]).whnf(&huge)).expect_err("too big");
        assert_eq!(err.code(), "MemoryLimit", "{err}");
        let huge = call("Nat.mul", &[huge.clone(), lit(BigUint::from(1u32))]);
        assert_eq!(TypeChecker::new(&env, &[]).whnf(&huge).expect_err("too big").code(), "MemoryLimit");
    }
}
