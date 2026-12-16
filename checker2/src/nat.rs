//! Nat literal acceleration (DESIGN.md §9a). Sixteen operations are
//! evaluated with big integers on numerals. Each is enabled only when its
//! declared definition is alpha-equal to the reference body below, every
//! operation that body mentions is already enabled, and, if the body
//! mentions `Bool`, `Bool` has the standard shape. The reference bodies are
//! structural `Nat.rec` loops whose values the evaluator computes exactly,
//! so acceleration never disagrees with unfolding.

use crate::env::{Env, Kind as CK};
use crate::expr::*;
use crate::level::{self, Level};
use crate::name::{Name, Part};
use num_bigint::BigUint;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Op {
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

use Op::*;

const ALL: [Op; 16] = [Add, Pred, Sub, Mul, Pow, Beq, Ble, Mod, Div, Gcd, Log2, Land, Lor, Xor, ShiftLeft, ShiftRight];

/// `Nat.pow` and `Nat.shiftLeft` with a larger exponent/shift are not evaluated.
const MAX_EXP: u32 = 1 << 24;

/// No accelerated result (nor `Nat.succ` of a numeral) longer than this many
/// bits (8 MiB) is built: `TC::reduce_nat` checks `Op::result_bits` first and
/// stops with `RESOURCE` above it. `2^(2^24)`, the largest power of two the
/// exponent limit allows, has `2^24 + 1` bits.
pub const MAX_BITS: u64 = 1 << 26;

pub enum Val {
    Nat(BigUint),
    Bool(bool),
}

impl Op {
    pub fn name(self) -> &'static str {
        match self {
            Add => "Nat.add",
            Pred => "Nat.pred",
            Sub => "Nat.sub",
            Mul => "Nat.mul",
            Pow => "Nat.pow",
            Beq => "Nat.beq",
            Ble => "Nat.ble",
            Mod => "Nat.mod",
            Div => "Nat.div",
            Gcd => "Nat.gcd",
            Log2 => "Nat.log2",
            Land => "Nat.land",
            Lor => "Nat.lor",
            Xor => "Nat.xor",
            ShiftLeft => "Nat.shiftLeft",
            ShiftRight => "Nat.shiftRight",
        }
    }

    pub fn of(n: &Name) -> Option<Op> {
        ALL.into_iter().find(|op| Name::of(op.name()) == *n)
    }

    pub fn arity(self) -> usize {
        if matches!(self, Pred | Log2) { 1 } else { 2 }
    }

    /// An upper bound on the length in bits of `eval(args)`, computed
    /// without evaluating (0 for a `Bool` result or where `eval` declines).
    pub fn result_bits(self, args: &[&BigUint]) -> u64 {
        let bn = args[0].bits();
        let bm = args.get(1).map_or(0, |m| m.bits());
        match self {
            Beq | Ble => 0,
            Add => bn.max(bm) + 1,
            Mul if bn == 0 || bm == 0 => 0,
            Mul => bn + bm,
            Pow => match small_exp(args[1]) {
                None => 0,
                Some(e) if e == 0 || bn <= 1 => 1,
                Some(e) => bn.saturating_mul(u64::from(e)),
            },
            ShiftLeft => match small_exp(args[1]) {
                None => 0,
                Some(_) if bn == 0 => 0,
                Some(s) => bn + u64::from(s),
            },
            Log2 => 64,
            // At most the larger argument.
            Pred | Sub | Mod | Div | Gcd | Land | Lor | Xor | ShiftRight => bn.max(bm),
        }
    }

    /// The value on numerals; `None` beyond the exponent limit.
    pub fn eval(self, args: &[&BigUint]) -> Option<Val> {
        let n = args[0];
        let m = || args[1];
        let zero = BigUint::default();
        let sub = |a: &BigUint, b: &BigUint| if a > b { a - b } else { BigUint::default() };
        let small = small_exp;
        Some(Val::Nat(match self {
            Add => n + m(),
            Pred => sub(n, &BigUint::from(1u32)),
            Sub => sub(n, m()),
            Mul => n * m(),
            Pow => n.pow(small(m())?),
            Beq => return Some(Val::Bool(n == m())),
            Ble => return Some(Val::Bool(n <= m())),
            Mod if *m() == zero => n.clone(),
            Mod => n % m(),
            Div if *m() == zero => zero,
            Div => n / m(),
            Gcd => {
                let (mut x, mut y) = (n.clone(), m().clone());
                while x != zero {
                    (x, y) = (&y % &x, x);
                }
                y
            }
            Log2 => BigUint::from(n.bits().saturating_sub(1)),
            Land => n & m(),
            Lor => n | m(),
            Xor => n ^ m(),
            ShiftLeft => n << small(m())?,
            ShiftRight => match u64::try_from(m()) {
                Ok(s) if s < n.bits() => n >> s,
                _ => zero,
            },
        }))
    }

    /// The reference body (DESIGN.md §9a, verbatim).
    pub fn reference(self) -> Expr {
        let b = &mut B(0);
        let nat = || c("Nat");
        let zero = || c("Nat.zero");
        let two = || succ(succ(zero()));
        let nn = || pi(nat(), nat());
        let nnn = || pi(nat(), nn());
        let bin = |op: Op, x: Expr, y: Expr| apps(c(op.name()), [x, y]);
        match self {
            Add => b.lam2(nat(), nat(), |b, n, m| {
                let s = b.lam2(nat(), nat(), |b, _, ih| succ(b.v(ih)));
                rec(nat(), b.v(n), s, b.v(m), vec![])
            }),
            Pred => b.lam(nat(), |b, n| {
                let s = b.lam2(nat(), nat(), |b, k, _| b.v(k));
                rec(nat(), zero(), s, b.v(n), vec![])
            }),
            Sub | Mul | Pow => b.lam2(nat(), nat(), |b, n, m| {
                let (z, s) = match self {
                    Sub => (b.v(n), b.lam2(nat(), nat(), |b, _, ih| app(c("Nat.pred"), b.v(ih)))),
                    Mul => (zero(), b.lam2(nat(), nat(), |b, _, ih| bin(Add, b.v(ih), b.v(n)))),
                    _ => (succ(zero()), b.lam2(nat(), nat(), |b, _, ih| bin(Mul, b.v(ih), b.v(n)))),
                };
                rec(nat(), z, s, b.v(m), vec![])
            }),
            Beq | Ble => b.lam2(nat(), nat(), |b, n, m| {
                let nb = pi(nat(), c("Bool"));
                let z = if self == Beq {
                    b.lam(nat(), |b, m| {
                        let s = b.lam2(nat(), c("Bool"), |_, _, _| c("Bool.false"));
                        rec(c("Bool"), c("Bool.true"), s, b.v(m), vec![])
                    })
                } else {
                    b.lam(nat(), |_, _| c("Bool.true"))
                };
                let s = b.lam3(nat(), nb.clone(), nat(), |b, _, ih, m| {
                    let s = b.lam2(nat(), c("Bool"), |b, m2, _| app(b.v(ih), b.v(m2)));
                    rec(c("Bool"), c("Bool.false"), s, b.v(m), vec![])
                });
                rec(nb, z, s, b.v(n), vec![b.v(m)])
            }),
            Mod => b.lam2(nat(), nat(), |b, n, m| {
                let s = b.lam2(nat(), nat(), |b, _, r| ite(bin(Ble, b.v(m), b.v(r)), bin(Sub, b.v(r), b.v(m)), b.v(r)));
                rec(nat(), b.v(n), s, b.v(n), vec![])
            }),
            Div => b.lam2(nat(), nat(), |b, n, m| {
                let s = b.lam2(nat(), nat(), |b, _, q| {
                    let sq = || succ(b.v(q));
                    ite(bin(Ble, bin(Mul, sq(), b.v(m)), b.v(n)), sq(), b.v(q))
                });
                let lp = rec(nat(), zero(), s, b.v(n), vec![]);
                ite(bin(Beq, b.v(m), zero()), zero(), lp)
            }),
            Gcd => b.lam2(nat(), nat(), |b, n, m| {
                let z = b.lam2(nat(), nat(), |b, _, y| b.v(y));
                let s = b.lam2(nat(), nnn(), |b, _, g| {
                    b.lam2(nat(), nat(), |b, x, y| {
                        let call = apps(b.v(g), [bin(Mod, b.v(y), b.v(x)), b.v(x)]);
                        ite(bin(Beq, b.v(x), zero()), b.v(y), call)
                    })
                });
                rec(nnn(), z, s, b.v(n), vec![b.v(n), b.v(m)])
            }),
            Log2 => b.lam(nat(), |b, n| {
                let z = b.lam(nat(), |_, _| zero());
                let s = b.lam3(nat(), nn(), nat(), |b, _, l, x| {
                    let more = succ(app(b.v(l), bin(Div, b.v(x), two())));
                    ite(bin(Ble, two(), b.v(x)), more, zero())
                });
                rec(nn(), z, s, b.v(n), vec![b.v(n)])
            }),
            Land | Lor | Xor => b.lam2(nat(), nat(), |b, n, m| {
                let z = b.lam2(nat(), nat(), |_, _, _| zero());
                let s = b.lam2(nat(), nnn(), |b, _, r| {
                    b.lam2(nat(), nat(), |b, x, y| {
                        let half = |v| bin(Div, b.v(v), two());
                        let high = bin(Mul, two(), apps(b.v(r), [half(x), half(y)]));
                        let (a, d) = (|| bin(Mod, b.v(x), two()), || bin(Mod, b.v(y), two()));
                        let bit = match self {
                            Land => bin(Mul, a(), d()),
                            Lor => bin(Sub, bin(Add, a(), d()), bin(Mul, a(), d())),
                            _ => bin(Mod, bin(Add, a(), d()), two()),
                        };
                        bin(Add, high, bit)
                    })
                });
                rec(nnn(), z, s, bin(Add, b.v(n), b.v(m)), vec![b.v(n), b.v(m)])
            }),
            ShiftLeft | ShiftRight => b.lam2(nat(), nat(), |b, n, m| {
                let outer = if self == ShiftLeft { Mul } else { Div };
                bin(outer, b.v(n), bin(Pow, two(), b.v(m)))
            }),
        }
    }
}

/// An exponent or shift within the limit.
fn small_exp(x: &BigUint) -> Option<u32> {
    u32::try_from(x).ok().filter(|e| *e <= MAX_EXP)
}

fn c(s: &str) -> Expr {
    cnst(Name::of(s), vec![])
}

fn succ(e: Expr) -> Expr {
    app(c("Nat.succ"), e)
}

/// `Nat.rec.{1} (fun _ => t) z s major extra..`.
fn rec(t: Expr, z: Expr, s: Expr, major: Expr, extra: Vec<Expr>) -> Expr {
    let r = cnst(Name::of("Nat.rec"), vec![level::one()]);
    apps(r, [lam(c("Nat"), t), z, s, major].into_iter().chain(extra))
}

/// `if c then a else b`, i.e. `Bool.rec (fun _ => Nat) b a c`.
fn ite(cond: Expr, a: Expr, b: Expr) -> Expr {
    let r = cnst(Name::of("Bool.rec"), vec![level::one()]);
    apps(r, [lam(c("Bool"), c("Nat")), b, a, cond])
}

/// Builds terms with named binders: `lam(T, |b, x| body)` binds `x` (a de
/// Bruijn level) and `b.v(x)` is its index at the current depth.
struct B(u32);

impl B {
    fn v(&self, lvl: u32) -> Expr {
        bvar(self.0 - 1 - lvl)
    }

    fn lam(&mut self, d: Expr, f: impl FnOnce(&mut B, u32) -> Expr) -> Expr {
        let x = self.0;
        self.0 += 1;
        let body = f(self, x);
        self.0 -= 1;
        lam(d, body)
    }

    fn lam2(&mut self, d1: Expr, d2: Expr, f: impl FnOnce(&mut B, u32, u32) -> Expr) -> Expr {
        self.lam(d1, |b, x| b.lam(d2, |b, y| f(b, x, y)))
    }

    fn lam3(&mut self, d1: Expr, d2: Expr, d3: Expr, f: impl FnOnce(&mut B, u32, u32, u32) -> Expr) -> Expr {
        self.lam(d1, |b, x| b.lam2(d2, d3, |b, y, z| f(b, x, y, z)))
    }
}

/// After the definition `n` was added: enable its acceleration if it is one
/// of the operations, with the reference body and enabled dependencies.
pub fn maybe_enable(env: &mut Env, n: &Name) {
    let Some(op) = Op::of(n) else { return };
    let Some(CK::Def { value, .. }) = env.get(n).filter(|c| c.lparams.is_empty()).map(|c| &c.kind) else {
        return;
    };
    let reference = op.reference();
    let mut ok = env.nat && eq(value, &reference);
    for_each_const(&reference, &mut |d: &Name, _: &[Level]| {
        let is_bool = d.0.first() == Some(&Part::Str("Bool".into()));
        if (is_bool && !env.bool) || Op::of(d).is_some_and(|_| !env.accel.contains_key(d)) {
            ok = false;
        }
    });
    if ok {
        env.accel.insert(n.clone(), op);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ev(op: Op, args: &[u64]) -> Option<String> {
        let args: Vec<BigUint> = args.iter().map(|a| BigUint::from(*a)).collect();
        let args: Vec<&BigUint> = args.iter().collect();
        op.eval(&args).map(|v| match v {
            Val::Nat(n) => n.to_string(),
            Val::Bool(b) => b.to_string(),
        })
    }

    #[test]
    fn boundary_values() {
        let s = |x: &str| Some(x.to_string());
        assert_eq!(ev(Pred, &[0]), s("0"));
        assert_eq!(ev(Sub, &[3, 5]), s("0"));
        assert_eq!(ev(Mod, &[7, 0]), s("7"));
        assert_eq!(ev(Mod, &[0, 0]), s("0"));
        assert_eq!(ev(Div, &[7, 0]), s("0"));
        assert_eq!(ev(Gcd, &[0, 0]), s("0"));
        assert_eq!(ev(Gcd, &[0, 6]), s("6"));
        assert_eq!(ev(Gcd, &[6, 0]), s("6"));
        assert_eq!(ev(Gcd, &[12, 18]), s("6"));
        assert_eq!(ev(Log2, &[0]), s("0"));
        assert_eq!(ev(Log2, &[1]), s("0"));
        assert_eq!(ev(Log2, &[1024]), s("10"));
        assert_eq!(ev(Lor, &[12, 10]), s("14"));
        assert_eq!(ev(ShiftRight, &[5, u64::MAX]), s("0"));
        assert_eq!(ev(Ble, &[3, 3]), s("true"));
        assert_eq!(ev(Beq, &[3, 4]), s("false"));
        // Exponents and shifts above 2^24 are left to ordinary reduction.
        assert_eq!(ev(Pow, &[1, 1 << 24]), s("1"));
        assert_eq!(ev(Pow, &[1, (1 << 24) + 1]), None);
        assert_eq!(ev(ShiftLeft, &[0, (1 << 24) + 1]), None);
    }

    #[test]
    fn result_bits_bounds_every_result() {
        let mut xs: Vec<BigUint> =
            [0u64, 1, 2, 3, 7, 64, 255, 256, 1 << 40, u64::MAX].iter().map(|x| BigUint::from(*x)).collect();
        xs.push(BigUint::from(3u32).pow(100));
        xs.push(BigUint::from(1u32) << 200u32);
        for op in ALL {
            for a in &xs {
                for b in &xs {
                    let args = [a, b];
                    let args = &args[..op.arity()];
                    if let Some(Val::Nat(v)) = op.eval(args) {
                        assert!(v.bits() <= op.result_bits(args), "{op:?} {a} {b}");
                    }
                }
            }
        }
        // Checked before anything is built.
        let huge = BigUint::from(1u32) << (MAX_BITS - 1);
        assert!(Mul.result_bits(&[&huge, &huge]) > MAX_BITS);
        assert!(Pow.result_bits(&[&BigUint::from(3u32), &BigUint::from(MAX_EXP)]) <= MAX_BITS);
        assert!(Pow.result_bits(&[&huge, &BigUint::from(2u32)]) > MAX_BITS);
        assert!(ShiftLeft.result_bits(&[&huge, &BigUint::from(MAX_EXP)]) > MAX_BITS);
        assert_eq!(Mul.result_bits(&[&BigUint::default(), &huge]), 0);
    }

    #[test]
    fn references_mention_exactly_the_documented_dependencies() {
        let deps = |op: Op| {
            let mut v = vec![];
            for_each_const(&op.reference(), &mut |n: &Name, _: &[Level]| {
                if let Some(d) = Op::of(n)
                    && !v.contains(&d.name())
                {
                    v.push(d.name());
                }
            });
            v.sort();
            v.join(" ")
        };
        assert_eq!(deps(Add), "");
        assert_eq!(deps(Sub), "Nat.pred");
        assert_eq!(deps(Mod), "Nat.ble Nat.sub");
        assert_eq!(deps(Div), "Nat.beq Nat.ble Nat.mul");
        assert_eq!(deps(Gcd), "Nat.beq Nat.mod");
        assert_eq!(deps(Log2), "Nat.ble Nat.div");
        assert_eq!(deps(Lor), "Nat.add Nat.div Nat.mod Nat.mul Nat.sub");
        assert_eq!(deps(Xor), "Nat.add Nat.div Nat.mod Nat.mul");
        assert_eq!(deps(ShiftRight), "Nat.div Nat.pow");
        for op in ALL {
            assert!(op.reference().lbr == 0, "{op:?}");
        }
    }
}
