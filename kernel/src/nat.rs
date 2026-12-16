//! Big-integer acceleration of Nat operations on literals.
//!
//! **[soundness]** Lean's kernel accelerates `Nat.add` and the others by
//! *name*, trusting the library's definitions. We accelerate an operation
//! only if its declaration is a definition whose type and value are
//! alpha-equal to the reference terms below, the operations those terms
//! use are already accelerated, and (where the body mentions `Bool`) `Bool`
//! has exactly the standard shape. So the big-integer result is, by
//! construction, the value ordinary reduction of that body computes; the
//! argument for each operation is in DESIGN.md §9a.
//!
//! Reference definitions (`Nat.rec` / `Bool.rec` at level 1; `2` stands for
//! `Nat.succ (Nat.succ Nat.zero)`, `if c then a else b` for
//! `Bool.rec (fun _ => Nat) b a c`):
//! ```text
//! Nat.add n m := Nat.rec (fun _ => Nat) n (fun _ ih => Nat.succ ih) m
//! Nat.pred n  := Nat.rec (fun _ => Nat) Nat.zero (fun k _ => k) n
//! Nat.sub n m := Nat.rec (fun _ => Nat) n (fun _ ih => Nat.pred ih) m
//! Nat.mul n m := Nat.rec (fun _ => Nat) Nat.zero (fun _ ih => Nat.add ih n) m
//! Nat.pow n m := Nat.rec (fun _ => Nat) (Nat.succ Nat.zero) (fun _ ih => Nat.mul ih n) m
//! Nat.beq n m := Nat.rec (fun _ => Nat → Bool)
//!                  (fun m => Nat.rec (fun _ => Bool) Bool.true (fun _ _ => Bool.false) m)
//!                  (fun _ ih m => Nat.rec (fun _ => Bool) Bool.false (fun m' _ => ih m') m) n m
//! Nat.ble n m := Nat.rec (fun _ => Nat → Bool)
//!                  (fun _ => Bool.true)
//!                  (fun _ ih m => Nat.rec (fun _ => Bool) Bool.false (fun m' _ => ih m') m) n m
//! Nat.mod n m := Nat.rec (fun _ => Nat) n (fun _ r => if Nat.ble m r then Nat.sub r m else r) n
//! Nat.div n m := if Nat.beq m Nat.zero then Nat.zero else
//!                  Nat.rec (fun _ => Nat) Nat.zero
//!                    (fun _ q => if Nat.ble (Nat.mul (Nat.succ q) m) n then Nat.succ q else q) n
//! Nat.gcd n m := Nat.rec (fun _ => Nat → Nat → Nat) (fun _ y => y)
//!                  (fun _ g x y => if Nat.beq x Nat.zero then y else g (Nat.mod y x) x) n n m
//! Nat.log2 n  := Nat.rec (fun _ => Nat → Nat) (fun _ => Nat.zero)
//!                  (fun _ l x => if Nat.ble 2 x then Nat.succ (l (Nat.div x 2)) else Nat.zero) n n
//! Nat.land n m := bitwise (fun a b => Nat.mul a b)
//! Nat.lor n m  := bitwise (fun a b => Nat.sub (Nat.add a b) (Nat.mul a b))
//! Nat.xor n m  := bitwise (fun a b => Nat.mod (Nat.add a b) 2)
//!   where bitwise bit := Nat.rec (fun _ => Nat → Nat → Nat) (fun _ _ => Nat.zero)
//!                  (fun _ r x y => Nat.add (Nat.mul 2 (r (Nat.div x 2) (Nat.div y 2)))
//!                                          (bit (Nat.mod x 2) (Nat.mod y 2)))
//!                  (Nat.add n m) n m        -- `bit` is inlined, not a lambda
//! Nat.shiftLeft n m  := Nat.mul n (Nat.pow 2 m)
//! Nat.shiftRight n m := Nat.div n (Nat.pow 2 m)
//! ```

use crate::env::names;
use crate::expr::{BinderInfo, Expr, FVarId};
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
    Beq,
    Ble,
    Mod,
    Div,
    Gcd,
    Log2,
    Land,
    Lor,
    Xor,
    ShiftLeft,
    ShiftRight,
}

/// The value of an accelerated operation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NatValue {
    Nat(BigUint),
    Bool(bool),
}

impl NatValue {
    /// As a term: a Nat literal, or `Bool.true` / `Bool.false`.
    pub fn to_expr(&self) -> Expr {
        match self {
            NatValue::Nat(n) => Expr::nat_lit(n.clone()),
            NatValue::Bool(true) => cnst(names::bool_true()),
            NatValue::Bool(false) => cnst(names::bool_false()),
        }
    }
}

/// Exponents (and shift amounts) above this are left to ordinary (lazy)
/// reduction, as in Lean.
pub const POW_LIMIT: u64 = 1 << 24;

/// No accelerated result (nor `Nat.succ` of a numeral) longer than this many
/// bits (8 MiB) is computed: the checker bounds the result with
/// `NatOp::result_bits` first and reports `KernelError::MemoryLimit` above
/// it (DESIGN.md §9a). `2^(2^24)`, the largest power of two the exponent
/// limit allows, has `2^24 + 1` bits.
pub const MAX_BITS: u64 = 1 << 26;

impl NatOp {
    /// In dependency order: every operation comes after the ones it uses.
    pub const ALL: [NatOp; 16] = [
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

    pub fn name(self) -> Name {
        thread_local! {
            static NAMES: Vec<Name> = NatOp::ALL.iter().map(|op| Name::from(op.name_str())).collect();
        }
        NAMES.with(|ns| ns[self as usize].clone())
    }

    fn name_str(self) -> &'static str {
        match self {
            NatOp::Add => "Nat.add",
            NatOp::Pred => "Nat.pred",
            NatOp::Sub => "Nat.sub",
            NatOp::Mul => "Nat.mul",
            NatOp::Pow => "Nat.pow",
            NatOp::Beq => "Nat.beq",
            NatOp::Ble => "Nat.ble",
            NatOp::Mod => "Nat.mod",
            NatOp::Div => "Nat.div",
            NatOp::Gcd => "Nat.gcd",
            NatOp::Log2 => "Nat.log2",
            NatOp::Land => "Nat.land",
            NatOp::Lor => "Nat.lor",
            NatOp::Xor => "Nat.xor",
            NatOp::ShiftLeft => "Nat.shiftLeft",
            NatOp::ShiftRight => "Nat.shiftRight",
        }
    }

    pub fn from_name(n: &Name) -> Option<NatOp> {
        thread_local! {
            static NAMES: Vec<(Name, NatOp)> = NatOp::ALL.iter().map(|op| (Name::from(op.name_str()), *op)).collect();
        }
        // Name equality compares cached hashes first, so this is cheap.
        NAMES.with(|ns| ns.iter().find(|(m, _)| m == n).map(|(_, op)| *op))
    }

    pub fn arity(self) -> usize {
        if matches!(self, NatOp::Pred | NatOp::Log2) {
            1
        } else {
            2
        }
    }

    /// Returns `Bool` rather than `Nat`.
    pub fn returns_bool(self) -> bool {
        matches!(self, NatOp::Beq | NatOp::Ble)
    }

    /// The reference body mentions `Bool`, `Bool.true`, `Bool.false` or
    /// `Bool.rec`, so `Bool` must have the standard shape.
    pub fn needs_bool(self) -> bool {
        matches!(
            self,
            NatOp::Beq | NatOp::Ble | NatOp::Mod | NatOp::Div | NatOp::Gcd | NatOp::Log2
        )
    }

    /// Operations the reference body refers to (must be accelerated first).
    pub fn deps(self) -> &'static [NatOp] {
        use NatOp::*;
        match self {
            Add | Pred | Beq | Ble => &[],
            Sub => &[Pred],
            Mul => &[Add],
            Pow => &[Mul],
            Mod => &[Ble, Sub],
            Div => &[Beq, Ble, Mul],
            Gcd => &[Beq, Mod],
            Log2 => &[Ble, Div],
            Land => &[Add, Mul, Div, Mod],
            Lor => &[Add, Sub, Mul, Div, Mod],
            Xor => &[Add, Mul, Div, Mod],
            ShiftLeft => &[Mul, Pow],
            ShiftRight => &[Div, Pow],
        }
    }

    pub fn ref_type(self) -> Expr {
        let res = if self.returns_bool() {
            cnst(names::bool())
        } else {
            nat()
        };
        if self.arity() == 1 {
            Expr::arrow(nat(), res)
        } else {
            Expr::arrow(nat(), Expr::arrow(nat(), res))
        }
    }

    pub fn ref_value(self) -> Expr {
        use NatOp::*;
        let natnat = || Expr::arrow(nat(), nat());
        let op1 = |o: NatOp, a: Expr| Expr::app(cnst(o.name()), a);
        let op2 = |o: NatOp, a: Expr, b: Expr| Expr::apps(cnst(o.name()), [a, b]);
        let two = || succ(succ(zero()));
        match self {
            Pred => lam("n", nat(), |n| {
                nat_rec(
                    nat(),
                    zero(),
                    lam("k", nat(), |k| lam("_", nat(), |_| k)),
                    n,
                )
            }),
            Log2 => lam("n", nat(), |n| {
                let step = lam("_", nat(), |_| {
                    lam("l", natnat(), |l| {
                        lam("x", nat(), |x| {
                            let rec = succ(Expr::app(l, op2(Div, x.clone(), two())));
                            ite(op2(Ble, two(), x), rec, zero())
                        })
                    })
                });
                Expr::app(
                    nat_rec(natnat(), lam("_", nat(), |_| zero()), step, n.clone()),
                    n,
                )
            }),
            _ => lam("n", nat(), |n| {
                lam("m", nat(), |m| match self {
                    Add => nat_rec(nat(), n, lam("_", nat(), |_| lam("ih", nat(), succ)), m),
                    Sub => nat_rec(
                        nat(),
                        n,
                        lam("_", nat(), |_| lam("ih", nat(), |ih| op1(Pred, ih))),
                        m,
                    ),
                    Mul => nat_rec(
                        nat(),
                        zero(),
                        lam("_", nat(), |_| lam("ih", nat(), |ih| op2(Add, ih, n))),
                        m,
                    ),
                    Pow => nat_rec(
                        nat(),
                        succ(zero()),
                        lam("_", nat(), |_| lam("ih", nat(), |ih| op2(Mul, ih, n))),
                        m,
                    ),
                    Beq | Ble => {
                        let motive_ty = Expr::arrow(nat(), cnst(names::bool()));
                        let base = if self == Beq {
                            lam("m", nat(), |m| {
                                nat_rec(
                                    cnst(names::bool()),
                                    tt(),
                                    lam("_", nat(), |_| lam("_", cnst(names::bool()), |_| ff())),
                                    m,
                                )
                            })
                        } else {
                            lam("_", nat(), |_| tt())
                        };
                        let step = lam("_", nat(), |_| {
                            lam("ih", motive_ty.clone(), |ih| {
                                lam("m", nat(), |m| {
                                    let inner = lam("m'", nat(), |m2| {
                                        lam("_", cnst(names::bool()), |_| Expr::app(ih, m2))
                                    });
                                    nat_rec(cnst(names::bool()), ff(), inner, m)
                                })
                            })
                        });
                        Expr::app(nat_rec(motive_ty, base, step, n), m)
                    }
                    Mod => {
                        let step = lam("_", nat(), |_| {
                            lam("r", nat(), |r| {
                                ite(
                                    op2(Ble, m.clone(), r.clone()),
                                    op2(Sub, r.clone(), m.clone()),
                                    r,
                                )
                            })
                        });
                        nat_rec(nat(), n.clone(), step, n)
                    }
                    Div => {
                        let step = lam("_", nat(), |_| {
                            lam("q", nat(), |q| {
                                let c = op2(Ble, op2(Mul, succ(q.clone()), m.clone()), n.clone());
                                ite(c, succ(q.clone()), q)
                            })
                        });
                        let lp = nat_rec(nat(), zero(), step, n.clone());
                        ite(op2(Beq, m, zero()), zero(), lp)
                    }
                    Gcd => {
                        let ty3 = Expr::arrow(nat(), natnat());
                        let base = lam("_", nat(), |_| lam("y", nat(), |y| y));
                        let step = lam("_", nat(), |_| {
                            lam("g", ty3.clone(), |g| {
                                lam("x", nat(), |x| {
                                    lam("y", nat(), |y| {
                                        let rec = Expr::apps(
                                            g,
                                            [op2(Mod, y.clone(), x.clone()), x.clone()],
                                        );
                                        ite(op2(Beq, x, zero()), y, rec)
                                    })
                                })
                            })
                        });
                        Expr::apps(nat_rec(ty3, base, step, n.clone()), [n, m])
                    }
                    Land | Lor | Xor => {
                        let ty3 = Expr::arrow(nat(), natnat());
                        let base = lam("_", nat(), |_| lam("_", nat(), |_| zero()));
                        let bit = |a: Expr, b: Expr| match self {
                            Land => op2(Mul, a, b),
                            Lor => op2(Sub, op2(Add, a.clone(), b.clone()), op2(Mul, a, b)),
                            _ => op2(Mod, op2(Add, a, b), two()),
                        };
                        let step = lam("_", nat(), |_| {
                            lam("r", ty3.clone(), |r| {
                                lam("x", nat(), |x| {
                                    lam("y", nat(), |y| {
                                        let high = Expr::apps(
                                            r,
                                            [
                                                op2(Div, x.clone(), two()),
                                                op2(Div, y.clone(), two()),
                                            ],
                                        );
                                        op2(
                                            Add,
                                            op2(Mul, two(), high),
                                            bit(op2(Mod, x, two()), op2(Mod, y, two())),
                                        )
                                    })
                                })
                            })
                        });
                        let fuel = op2(Add, n.clone(), m.clone());
                        Expr::apps(nat_rec(ty3, base, step, fuel), [n, m])
                    }
                    ShiftLeft => op2(Mul, n, op2(Pow, two(), m)),
                    ShiftRight => op2(Div, n, op2(Pow, two(), m)),
                    Pred | Log2 => unreachable!("unary"),
                })
            }),
        }
    }

    /// An upper bound on the length in bits of `eval(a, b)`, computed from
    /// the arguments' lengths without evaluating (0 for a `Bool` result and
    /// where `eval` declines).
    pub fn result_bits(self, a: &BigUint, b: &BigUint) -> u64 {
        use NatOp::*;
        let (bn, bm) = (a.bits(), b.bits());
        let small = |x: &BigUint| x.to_u64().filter(|x| *x <= POW_LIMIT);
        match self {
            Beq | Ble => 0,
            Add => bn.max(bm) + 1,
            Mul if bn == 0 || bm == 0 => 0,
            Mul => bn + bm,
            Pow => match small(b) {
                None => 0,
                Some(e) if e == 0 || bn <= 1 => 1,
                Some(e) => bn.saturating_mul(e),
            },
            ShiftLeft => match small(b) {
                None => 0,
                Some(_) if bn == 0 => 0,
                Some(s) => bn + s,
            },
            Log2 => 64,
            // At most the longer argument (`b` is zero for unary operations).
            Pred | Sub | Mod | Div | Gcd | Land | Lor | Xor | ShiftRight => bn.max(bm),
        }
    }

    /// Compute on literals; `None` if the result should not be computed
    /// eagerly (huge exponent or shift). For unary operations `b` is ignored.
    pub fn eval(self, a: &BigUint, b: &BigUint) -> Option<NatValue> {
        use NatOp::*;
        Some(NatValue::Nat(match self {
            Add => a + b,
            Pred => {
                if a.is_zero() {
                    BigUint::zero()
                } else {
                    a - BigUint::one()
                }
            }
            Sub => {
                if a >= b {
                    a - b
                } else {
                    BigUint::zero()
                }
            }
            Mul => a * b,
            Pow => {
                let e = b.to_u64().filter(|e| *e <= POW_LIMIT)?;
                a.pow(e as u32)
            }
            Beq => return Some(NatValue::Bool(a == b)),
            Ble => return Some(NatValue::Bool(a <= b)),
            Mod => {
                if b.is_zero() {
                    a.clone()
                } else {
                    a % b
                }
            }
            Div => {
                if b.is_zero() {
                    BigUint::zero()
                } else {
                    a / b
                }
            }
            Gcd => {
                // Euclid, exactly the reference recursion: gcd 0 y = y,
                // gcd x y = gcd (y mod x) x.
                let (mut x, mut y) = (a.clone(), b.clone());
                while !x.is_zero() {
                    let r = &y % &x;
                    y = std::mem::replace(&mut x, r);
                }
                y
            }
            Log2 => {
                if a.is_zero() {
                    BigUint::zero()
                } else {
                    BigUint::from(a.bits() - 1)
                }
            }
            Land => a & b,
            Lor => a | b,
            Xor => a ^ b,
            ShiftLeft => {
                let s = b.to_u64().filter(|s| *s <= POW_LIMIT)?;
                a << s
            }
            ShiftRight => match b.to_u64() {
                Some(s) if s < a.bits() => a >> s,
                _ => BigUint::zero(),
            },
        }))
    }

    /// The result as a term (a Nat literal or `Bool.true`/`Bool.false`).
    pub fn eval_expr(self, a: &BigUint, b: &BigUint) -> Option<Expr> {
        self.eval(a, b).map(|v| v.to_expr())
    }
}

fn cnst(n: Name) -> Expr {
    Expr::cnst(n, Vec::<Level>::new())
}
fn nat() -> Expr {
    cnst(names::nat())
}
fn zero() -> Expr {
    cnst(names::nat_zero())
}
fn succ(e: Expr) -> Expr {
    Expr::app(cnst(names::nat_succ()), e)
}
fn tt() -> Expr {
    cnst(names::bool_true())
}
fn ff() -> Expr {
    cnst(names::bool_false())
}

/// `fun (x : ty) => body(x)`, built with a temporary free variable.
fn lam(x: &str, ty: Expr, body: impl FnOnce(Expr) -> Expr) -> Expr {
    let id = FVarId::fresh();
    let b = body(Expr::fvar(id)).abstract_fvars(&[id]);
    Expr::lam(Name::from(x), BinderInfo::Default, ty, b)
}

/// `Nat.rec.{1} (fun _ => motive_ty) base step major`.
fn nat_rec(motive_ty: Expr, base: Expr, step: Expr, major: Expr) -> Expr {
    let motive = lam("_", nat(), |_| motive_ty);
    Expr::apps(
        Expr::cnst(Name::from("Nat.rec"), vec![Level::one()]),
        [motive, base, step, major],
    )
}

/// `if c then a else b` := `Bool.rec.{1} (fun _ => Nat) b a c` (`Bool.false`
/// is the first constructor).
fn ite(c: Expr, a: Expr, b: Expr) -> Expr {
    let motive = lam("_", cnst(names::bool()), |_| nat());
    Expr::apps(
        Expr::cnst(names::bool_rec(), vec![Level::one()]),
        [motive, b, a, c],
    )
}
