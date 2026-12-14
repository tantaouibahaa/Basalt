//! Big-integer acceleration of Nat operations on literals.
//!
//! **[soundness]** Lean's kernel accelerates `Nat.add` and the others by
//! *name*, trusting the library's definitions. We accelerate an operation
//! only if its declaration is a definition whose type and value are
//! alpha-equal to the reference terms below, and if the operations those
//! terms depend on are already accelerated. That way the GMP result is,
//! by construction, the value that ordinary reduction would compute.
//!
//! Reference definitions (recursion on the second argument, as in Lean):
//! ```text
//! Nat.add n m := Nat.rec (fun _ => Nat) n (fun _ ih => Nat.succ ih) m
//! Nat.pred n  := Nat.rec (fun _ => Nat) Nat.zero (fun k _ => k) n
//! Nat.sub n m := Nat.rec (fun _ => Nat) n (fun _ ih => Nat.pred ih) m
//! Nat.mul n m := Nat.rec (fun _ => Nat) Nat.zero (fun _ ih => Nat.add ih n) m
//! Nat.pow n m := Nat.rec (fun _ => Nat) (Nat.succ Nat.zero) (fun _ ih => Nat.mul ih n) m
//! ```

use crate::env::names;
use crate::expr::{BinderInfo, Expr};
use crate::level::Level;
use crate::name::Name;
use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NatOp {
    Add,
    Pred,
    Sub,
    Mul,
    Pow,
}

/// Exponents above this are left to ordinary (lazy) reduction, as in Lean.
pub const POW_LIMIT: u64 = 1 << 24;

impl NatOp {
    pub const ALL: [NatOp; 5] = [NatOp::Add, NatOp::Pred, NatOp::Sub, NatOp::Mul, NatOp::Pow];

    pub fn name(self) -> Name {
        Name::from(match self {
            NatOp::Add => "Nat.add",
            NatOp::Pred => "Nat.pred",
            NatOp::Sub => "Nat.sub",
            NatOp::Mul => "Nat.mul",
            NatOp::Pow => "Nat.pow",
        })
    }

    pub fn from_name(n: &Name) -> Option<NatOp> {
        NatOp::ALL.into_iter().find(|op| &op.name() == n)
    }

    pub fn arity(self) -> usize {
        if self == NatOp::Pred { 1 } else { 2 }
    }

    /// Operations the reference body refers to (must be accelerated first).
    pub fn deps(self) -> &'static [NatOp] {
        match self {
            NatOp::Add | NatOp::Pred => &[],
            NatOp::Sub => &[NatOp::Pred],
            NatOp::Mul => &[NatOp::Add],
            NatOp::Pow => &[NatOp::Mul],
        }
    }

    pub fn ref_type(self) -> Expr {
        let nat = nat();
        if self.arity() == 1 { Expr::arrow(nat.clone(), nat) } else { Expr::arrow(nat.clone(), Expr::arrow(nat.clone(), nat)) }
    }

    pub fn ref_value(self) -> Expr {
        let nat = nat();
        let motive = Expr::lam(Name::from("_"), BinderInfo::Default, nat.clone(), nat.clone());
        let rec = Expr::cnst(Name::from("Nat.rec"), vec![Level::one()]);
        let lam = |x: &str, body: Expr| Expr::lam(Name::from(x), BinderInfo::Default, nat.clone(), body);
        let succ = |e: Expr| Expr::app(Expr::cnst(names::nat_succ(), Vec::<Level>::new()), e);
        let zero = Expr::cnst(names::nat_zero(), Vec::<Level>::new());
        let op = |o: NatOp, args: [Expr; 2]| Expr::apps(Expr::cnst(o.name(), Vec::<Level>::new()), args);
        // Under `fun n m`: n = #1, m = #0. Under the step's `fun _ ih`: ih = #0, n = #3.
        let two = |base: Expr, step_body: Expr| {
            lam("n", lam("m", Expr::apps(rec.clone(), [motive.clone(), base, lam("_", lam("ih", step_body)), Expr::bvar(0)])))
        };
        match self {
            NatOp::Add => two(Expr::bvar(1), succ(Expr::bvar(0))),
            NatOp::Sub => two(Expr::bvar(1), Expr::app(Expr::cnst(NatOp::Pred.name(), Vec::<Level>::new()), Expr::bvar(0))),
            NatOp::Mul => two(zero, op(NatOp::Add, [Expr::bvar(0), Expr::bvar(3)])),
            NatOp::Pow => two(succ(zero), op(NatOp::Mul, [Expr::bvar(0), Expr::bvar(3)])),
            NatOp::Pred => {
                // fun n => Nat.rec (fun _ => Nat) Nat.zero (fun k _ => k) n
                lam("n", Expr::apps(rec, [motive, zero, lam("k", lam("_", Expr::bvar(1))), Expr::bvar(0)]))
            }
        }
    }

    /// The result as a term (a Nat literal).
    pub fn eval_expr(self, a: &BigUint, b: &BigUint) -> Option<Expr> {
        self.eval(a, b).map(Expr::nat_lit)
    }

    /// Compute on literals; `None` if the result should not be computed
    /// eagerly (huge exponent).
    pub fn eval(self, a: &BigUint, b: &BigUint) -> Option<BigUint> {
        Some(match self {
            NatOp::Add => a + b,
            NatOp::Pred => {
                if a.is_zero() {
                    BigUint::zero()
                } else {
                    a - BigUint::one()
                }
            }
            NatOp::Sub => {
                if a >= b {
                    a - b
                } else {
                    BigUint::zero()
                }
            }
            NatOp::Mul => a * b,
            NatOp::Pow => {
                let e = b.to_u64().filter(|e| *e <= POW_LIMIT)?;
                a.pow(e as u32)
            }
        })
    }
}

fn nat() -> Expr {
    Expr::cnst(names::nat(), Vec::<Level>::new())
}
