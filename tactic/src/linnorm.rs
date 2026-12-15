//! A proof-producing normalizer for linear `Nat` expressions.
//!
//! Every expression built from `+`, `succ`, numerals and multiplication by
//! a numeral is put in the canonical form
//! `c₁ * x₁ + (c₂ * x₂ + (… + k))` — atoms in increasing index order, all
//! coefficients `cᵢ ≥ 1`, the constant `k` last (possibly `0`) — together
//! with a proof of `e = canonical`. The proof uses only Prelude lemmas
//! (`Nat.add_assoc`, `Nat.add_left_comm`, `Nat.add_add_add_comm`,
//! `Nat.right_distrib`, `Nat.left_distrib`, `Nat.mul_assoc`,
//! `Nat.one_mul`, `Nat.zero_mul`, `Nat.mul_comm`) and `congrArg`/`congr`;
//! arithmetic on numerals (`2 * 3`, `c₁ + c₂`) is left to the kernel's
//! definitional unfolding (GMP-accelerated). Any other subterm is an
//! atom (compared syntactically).

use crate::tacm::c0;
use kernel::{Expr, ExprKind, Level, Literal, Name};
use num_bigint::BigUint;
use num_traits::{One, Zero};

/// A linear form `Σ cᵢ xᵢ + k` with `cᵢ > 0`, sorted by atom index.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Lin {
    pub mons: Vec<(usize, BigUint)>,
    pub k: BigUint,
}

pub fn nat() -> Expr {
    c0("Nat")
}

pub fn lit(k: &BigUint) -> Expr {
    Expr::nat_lit(k.clone())
}

pub fn add(a: Expr, b: Expr) -> Expr {
    Expr::apps(c0("Nat.add"), [a, b])
}

pub fn mul(a: Expr, b: Expr) -> Expr {
    Expr::apps(c0("Nat.mul"), [a, b])
}

fn one() -> Level {
    Level::one()
}

/// `@Eq.trans Nat a b c p q`, with `None` meaning "by definition".
pub fn trans(a: &Expr, b: &Expr, c: &Expr, p: Option<Expr>, q: Option<Expr>) -> Option<Expr> {
    match (p, q) {
        (None, q) => q,
        (p, None) => p,
        (Some(p), Some(q)) => Some(Expr::apps(
            Expr::cnst(Name::from("Eq.trans"), vec![one()]),
            [nat(), a.clone(), b.clone(), c.clone(), p, q],
        )),
    }
}

pub fn refl(a: &Expr) -> Expr {
    Expr::apps(Expr::cnst(Name::from("Eq.refl"), vec![one()]), [nat(), a.clone()])
}

pub fn symm(a: &Expr, b: &Expr, p: Expr) -> Expr {
    Expr::apps(Expr::cnst(Name::from("Eq.symm"), vec![one()]), [nat(), a.clone(), b.clone(), p])
}

/// `a1 + b1 = a2 + b2` from `a1 = a2` and `b1 = b2`.
pub fn cong_add(a1: &Expr, a2: &Expr, b1: &Expr, b2: &Expr, p: Option<Expr>, q: Option<Expr>) -> Option<Expr> {
    if p.is_none() && q.is_none() {
        return None;
    }
    let p = p.unwrap_or_else(|| refl(a1));
    let q = q.unwrap_or_else(|| refl(b1));
    let nn = Expr::arrow(nat(), nat());
    let f = Expr::apps(
        Expr::cnst(Name::from("congrArg"), vec![one(), one()]),
        [nat(), nn.clone(), a1.clone(), a2.clone(), c0("Nat.add"), p],
    );
    Some(Expr::apps(
        Expr::cnst(Name::from("congr"), vec![one(), one()]),
        [
            nat(),
            nat(),
            Expr::app(c0("Nat.add"), a1.clone()),
            Expr::app(c0("Nat.add"), a2.clone()),
            b1.clone(),
            b2.clone(),
            f,
            q,
        ],
    ))
}

/// `f a1 b1 = f a2 b2` from `a1 = a2` and `b1 = b2`, for a binary `Nat`
/// operation `f`.
fn cong_op(f: &str, a1: &Expr, a2: &Expr, b1: &Expr, b2: &Expr, p: Option<Expr>, q: Option<Expr>) -> Option<Expr> {
    if p.is_none() && q.is_none() {
        return None;
    }
    let p = p.unwrap_or_else(|| refl(a1));
    let q = q.unwrap_or_else(|| refl(b1));
    let nn = Expr::arrow(nat(), nat());
    let g = Expr::apps(Expr::cnst(Name::from("congrArg"), vec![one(), one()]), [nat(), nn, a1.clone(), a2.clone(), c0(f), p]);
    Some(Expr::apps(
        Expr::cnst(Name::from("congr"), vec![one(), one()]),
        [nat(), nat(), Expr::app(c0(f), a1.clone()), Expr::app(c0(f), a2.clone()), b1.clone(), b2.clone(), g, q],
    ))
}

/// `b ^ e` for constants, if small enough to evaluate (as the kernels do:
/// literal powers are computed, not unfolded).
pub fn const_pow(b: &Lin, e: &Lin) -> Option<BigUint> {
    if !b.mons.is_empty() || !e.mons.is_empty() {
        return None;
    }
    let e: u32 = e.k.clone().try_into().ok()?;
    // At most 2^20 bits.
    if b.k > BigUint::one() && u64::from(e) * b.k.bits() > 1 << 20 {
        return None;
    }
    Some(b.k.pow(e))
}

/// `a1 * b1 = a2 * b2` from `a1 = a2` and `b1 = b2`.
pub fn cong_mul(a1: &Expr, a2: &Expr, b1: &Expr, b2: &Expr, p: Option<Expr>, q: Option<Expr>) -> Option<Expr> {
    if p.is_none() && q.is_none() {
        return None;
    }
    let p = p.unwrap_or_else(|| refl(a1));
    let q = q.unwrap_or_else(|| refl(b1));
    let nn = Expr::arrow(nat(), nat());
    let f = Expr::apps(
        Expr::cnst(Name::from("congrArg"), vec![one(), one()]),
        [nat(), nn, a1.clone(), a2.clone(), c0("Nat.mul"), p],
    );
    Some(Expr::apps(
        Expr::cnst(Name::from("congr"), vec![one(), one()]),
        [
            nat(),
            nat(),
            Expr::app(c0("Nat.mul"), a1.clone()),
            Expr::app(c0("Nat.mul"), a2.clone()),
            b1.clone(),
            b2.clone(),
            f,
            q,
        ],
    ))
}

fn lem(n: &str, args: &[&Expr]) -> Expr {
    Expr::apps(c0(n), args.iter().map(|e| (*e).clone()))
}

pub fn nat_lit_value(e: &Expr) -> Option<BigUint> {
    match e.kind() {
        ExprKind::Lit(Literal::Nat(n)) => Some((**n).clone()),
        ExprKind::Const(n, _) if *n == Name::from("Nat.zero") => Some(BigUint::zero()),
        _ => None,
    }
}

/// The normalizer state: the atom table.
#[derive(Default)]
pub struct Normalizer {
    pub atoms: Vec<Expr>,
}

/// A normalized expression: its linear form, canonical expression and a
/// proof of `original = canonical` (`None`: definitional).
#[derive(Clone, Debug)]
pub struct Normed {
    pub lin: Lin,
    pub e: Expr,
    pub pf: Option<Expr>,
}

impl Normalizer {
    /// The atom standing for `e`: `a / d` and `a % d` with a divisor that
    /// is a constant but not a numeral (`a % 2 ^ 12`) are the atoms
    /// `a / k`, `a % k` for its value `k` (`a % 4096`), as in Lean's
    /// `omega`, so that they get the facts of division by a literal and
    /// meet the same atom written with the literal. The two are
    /// definitionally equal: the kernel compares the divisors, which are
    /// closed, by evaluation.
    fn atom_form(&mut self, e: &Expr) -> Expr {
        let (f, args) = e.get_app_fn_args();
        if args.len() == 2
            && (f.is_const_named(&Name::from("Nat.div")) || f.is_const_named(&Name::from("Nat.mod")))
            && nat_lit_value(&args[1]).is_none()
        {
            let d = self.lin_of(&args[1]);
            if d.mons.is_empty() {
                return Expr::apps(f.clone(), [args[0].clone(), lit(&d.k)]);
            }
        }
        e.clone()
    }

    pub fn atom(&mut self, e: &Expr) -> usize {
        let e = &self.atom_form(e);
        if let Some(i) = self.atoms.iter().position(|a| a == e) {
            return i;
        }
        self.atoms.push(e.clone());
        self.atoms.len() - 1
    }

    /// The canonical expression of `l`.
    pub fn canon(&self, l: &Lin) -> Expr {
        let mut acc = lit(&l.k);
        for (i, c) in l.mons.iter().rev() {
            acc = add(mul(lit(c), self.atoms[*i].clone()), acc);
        }
        acc
    }

    fn tail(&self, l: &Lin) -> Lin {
        Lin { mons: l.mons[1..].to_vec(), k: l.k.clone() }
    }

    fn mon(&self, i: usize, c: &BigUint) -> Expr {
        mul(lit(c), self.atoms[i].clone())
    }

    /// The linear form of `e`, as computed by [`Self::norm`], without the
    /// proof.
    pub fn lin_of(&mut self, e: &Expr) -> Lin {
        if let Some(k) = nat_lit_value(e) {
            return Lin { mons: vec![], k };
        }
        let (f, args) = e.get_app_fn_args();
        if let Some((n, _)) = f.as_const() {
            let ns = n.to_string();
            if ns == "Nat.add" && args.len() == 2 {
                let a = self.lin_of(&args[0]);
                let b = self.lin_of(&args[1]);
                return lin_add(&a, &b);
            }
            if ns == "Nat.succ" && args.len() == 1 {
                let a = self.lin_of(&args[0]);
                return lin_add(&a, &Lin { mons: vec![], k: BigUint::one() });
            }
            if ns == "Nat.mul" && args.len() == 2 {
                let a = self.lin_of(&args[0]);
                let b = self.lin_of(&args[1]);
                if a.mons.is_empty() {
                    return lin_scale(&a.k, &b);
                }
                if b.mons.is_empty() {
                    return lin_scale(&b.k, &a);
                }
            }
            if ns == "Nat.pow" && args.len() == 2 {
                let a = self.lin_of(&args[0]);
                let b = self.lin_of(&args[1]);
                if let Some(k) = const_pow(&a, &b) {
                    return Lin { mons: vec![], k };
                }
            }
        }
        let i = self.atom(e);
        Lin { mons: vec![(i, BigUint::one())], k: BigUint::zero() }
    }

    /// Normalize `e` (syntactically: `Nat.add`, `Nat.mul`, `Nat.succ`,
    /// numerals; everything else is an atom).
    pub fn norm(&mut self, e: &Expr) -> Normed {
        if let Some(k) = nat_lit_value(e) {
            return Normed { lin: Lin { mons: vec![], k: k.clone() }, e: lit(&k), pf: None };
        }
        // Already canonical: no proof needed.
        let (f, _) = e.get_app_fn_args();
        if f.is_const_named(&Name::from_dotted("Nat.add")) {
            let l = self.lin_of(e);
            if self.canon(&l) == *e {
                return Normed { e: e.clone(), lin: l, pf: None };
            }
        }
        let (f, args) = e.get_app_fn_args();
        if let Some((n, _)) = f.as_const() {
            let ns = n.to_string();
            if ns == "Nat.add" && args.len() == 2 {
                let a = self.norm(&args[0]);
                let b = self.norm(&args[1]);
                let p1 = cong_add(&args[0], &a.e, &args[1], &b.e, a.pf.clone(), b.pf.clone());
                let mid = add(a.e.clone(), b.e.clone());
                let m = self.merge(&a.lin, &b.lin);
                let pf = trans(e, &mid, &m.e, p1, m.pf);
                return Normed { lin: m.lin, e: m.e, pf };
            }
            if ns == "Nat.succ" && args.len() == 1 {
                // `succ a` is definitionally `a + 1`.
                let a1 = add(args[0].clone(), lit(&BigUint::one()));
                let r = self.norm(&a1);
                return Normed { lin: r.lin, e: r.e, pf: r.pf };
            }
            if ns == "Nat.mul" && args.len() == 2 {
                let a = self.norm(&args[0]);
                let b = self.norm(&args[1]);
                if a.lin.mons.is_empty() {
                    // k * b
                    let p1 = cong_mul(&args[0], &a.e, &args[1], &b.e, a.pf.clone(), b.pf.clone());
                    let mid = mul(a.e.clone(), b.e.clone());
                    let s = self.scale(&a.lin.k, &b.lin);
                    let pf = trans(e, &mid, &s.e, p1, s.pf);
                    return Normed { lin: s.lin, e: s.e, pf };
                }
                if b.lin.mons.is_empty() {
                    // a * k = k * a
                    let p1 = cong_mul(&args[0], &a.e, &args[1], &b.e, a.pf.clone(), b.pf.clone());
                    let mid = mul(a.e.clone(), b.e.clone());
                    let mid2 = mul(b.e.clone(), a.e.clone());
                    let pc = Some(lem("Nat.mul_comm", &[&a.e, &b.e]));
                    let s = self.scale(&b.lin.k, &a.lin);
                    let pf = trans(e, &mid, &s.e, p1, trans(&mid, &mid2, &s.e, pc, s.pf));
                    return Normed { lin: s.lin, e: s.e, pf };
                }
            }
        }
        // `b ^ e` with constant `b`, `e`: evaluated (`Nat.pow` on literals
        // reduces by definition).
        if let Some((n, _)) = f.as_const()
            && n.to_string() == "Nat.pow"
            && args.len() == 2
        {
            let a = self.norm(&args[0]);
            let b = self.norm(&args[1]);
            if let Some(k) = const_pow(&a.lin, &b.lin) {
                let pf = cong_op("Nat.pow", &args[0], &a.e, &args[1], &b.e, a.pf.clone(), b.pf.clone());
                return Normed { lin: Lin { mons: vec![], k: k.clone() }, e: lit(&k), pf };
            }
        }
        // An atom: `x = 1 * x + 0`, proved as `(1 * x + 0 = 1 * x = x)⁻¹`
        // rather than by `1 * x ≡ 1 * x + 0`: the kernel decides that
        // definitional equation by unfolding `Nat.mul` first, which puts
        // `x` in weak head normal form, and for an atom such as `y - 5000`
        // that is thousands of unary `Nat.pred` steps.
        let i = self.atom(e);
        let one = BigUint::one();
        let lin = Lin { mons: vec![(i, one.clone())], k: BigUint::zero() };
        let c = self.canon(&lin);
        // `a` is `e` or, by definition, equal to it (`atom_form`).
        let a = self.atoms[i].clone();
        let m = mul(lit(&one), a.clone());
        let fwd = trans(&c, &m, e, Some(lem("Nat.add_zero", &[&m])), Some(lem("Nat.one_mul", &[&a])));
        let pf = symm(&c, e, fwd.expect("both steps are proofs"));
        Normed { lin, e: c, pf: Some(pf) }
    }

    /// `A + B = C` for canonical `A`, `B`.
    pub fn merge(&self, la: &Lin, lb: &Lin) -> Normed {
        let a = self.canon(la);
        let b = self.canon(lb);
        let ab = add(a.clone(), b.clone());
        match (la.mons.first(), lb.mons.first()) {
            (None, None) => {
                let lin = Lin { mons: vec![], k: &la.k + &lb.k };
                Normed { e: lit(&lin.k), lin, pf: None }
            }
            (None, Some((j, cj))) => {
                // K + (t + B') = t + (K + B')
                let t = self.mon(*j, cj);
                let b1 = self.tail(lb);
                let eb1 = self.canon(&b1);
                let p1 = lem("Nat.add_left_comm", &[&a, &t, &eb1]);
                let r = self.merge(la, &b1);
                let mid = add(t.clone(), add(a.clone(), eb1.clone()));
                let mut mons = vec![(*j, cj.clone())];
                mons.extend(r.lin.mons.iter().cloned());
                let lin = Lin { mons, k: r.lin.k.clone() };
                let e = add(t.clone(), r.e.clone());
                let p2 = cong_add(&t, &t, &add(a.clone(), eb1.clone()), &r.e, None, r.pf);
                Normed { lin, e: e.clone(), pf: trans(&ab, &mid, &e, Some(p1), p2) }
            }
            (Some((i, ci)), None) => {
                // (s + A') + K = s + (A' + K)
                let s = self.mon(*i, ci);
                let a1 = self.tail(la);
                let ea1 = self.canon(&a1);
                let p1 = lem("Nat.add_assoc", &[&s, &ea1, &b]);
                let r = self.merge(&a1, lb);
                let mid = add(s.clone(), add(ea1.clone(), b.clone()));
                let mut mons = vec![(*i, ci.clone())];
                mons.extend(r.lin.mons.iter().cloned());
                let lin = Lin { mons, k: r.lin.k.clone() };
                let e = add(s.clone(), r.e.clone());
                let p2 = cong_add(&s, &s, &add(ea1, b.clone()), &r.e, None, r.pf);
                Normed { lin, e: e.clone(), pf: trans(&ab, &mid, &e, Some(p1), p2) }
            }
            (Some((i, ci)), Some((j, cj))) => {
                let s = self.mon(*i, ci);
                let t = self.mon(*j, cj);
                let a1 = self.tail(la);
                let b1 = self.tail(lb);
                let ea1 = self.canon(&a1);
                let eb1 = self.canon(&b1);
                if i < j {
                    let p1 = lem("Nat.add_assoc", &[&s, &ea1, &b]);
                    let r = self.merge(&a1, lb);
                    let mid = add(s.clone(), add(ea1.clone(), b.clone()));
                    let mut mons = vec![(*i, ci.clone())];
                    mons.extend(r.lin.mons.iter().cloned());
                    let lin = Lin { mons, k: r.lin.k.clone() };
                    let e = add(s.clone(), r.e.clone());
                    let p2 = cong_add(&s, &s, &add(ea1, b.clone()), &r.e, None, r.pf);
                    Normed { lin, e: e.clone(), pf: trans(&ab, &mid, &e, Some(p1), p2) }
                } else if i > j {
                    let p1 = lem("Nat.add_left_comm", &[&a, &t, &eb1]);
                    let r = self.merge(la, &b1);
                    let mid = add(t.clone(), add(a.clone(), eb1.clone()));
                    let mut mons = vec![(*j, cj.clone())];
                    mons.extend(r.lin.mons.iter().cloned());
                    let lin = Lin { mons, k: r.lin.k.clone() };
                    let e = add(t.clone(), r.e.clone());
                    let p2 = cong_add(&t, &t, &add(a.clone(), eb1), &r.e, None, r.pf);
                    Normed { lin, e: e.clone(), pf: trans(&ab, &mid, &e, Some(p1), p2) }
                } else {
                    // (s + A') + (t + B') = (s + t) + (A' + B')
                    let p1 = lem("Nat.add_add_add_comm", &[&s, &ea1, &t, &eb1]);
                    let mid = add(add(s.clone(), t.clone()), add(ea1.clone(), eb1.clone()));
                    let c = ci + cj;
                    let x = self.atoms[*i].clone();
                    let st = self.mon(*i, &c);
                    // c₁ * x + c₂ * x = (c₁ + c₂) * x  (≡ c * x)
                    let pd = Expr::apps(
                        Expr::cnst(Name::from("Eq.symm"), vec![one()]),
                        [nat(), mul(add(lit(ci), lit(cj)), x.clone()), add(s.clone(), t.clone()), lem("Nat.right_distrib", &[&lit(ci), &lit(cj), &x])],
                    );
                    let r = self.merge(&a1, &b1);
                    let mut mons = vec![(*i, c.clone())];
                    mons.extend(r.lin.mons.iter().cloned());
                    let lin = Lin { mons, k: r.lin.k.clone() };
                    let e = add(st.clone(), r.e.clone());
                    let p2 = cong_add(&add(s.clone(), t.clone()), &st, &add(ea1, eb1), &r.e, Some(pd), r.pf);
                    Normed { lin, e: e.clone(), pf: trans(&ab, &mid, &e, Some(p1), p2) }
                }
            }
        }
    }

    /// `k * A = C` for canonical `A`.
    pub fn scale(&self, k: &BigUint, la: &Lin) -> Normed {
        let a = self.canon(la);
        let ka = mul(lit(k), a.clone());
        if k.is_zero() {
            let z = BigUint::zero();
            return Normed { lin: Lin { mons: vec![], k: z.clone() }, e: lit(&z), pf: Some(lem("Nat.zero_mul", &[&a])) };
        }
        if k.is_one() {
            return Normed { lin: la.clone(), e: a.clone(), pf: Some(lem("Nat.one_mul", &[&a])) };
        }
        match la.mons.first() {
            None => {
                let lin = Lin { mons: vec![], k: k * &la.k };
                Normed { e: lit(&lin.k), lin, pf: None }
            }
            Some((i, c)) => {
                let s = self.mon(*i, c);
                let a1 = self.tail(la);
                let ea1 = self.canon(&a1);
                // k * (s + A') = k * s + k * A'
                let p1 = lem("Nat.left_distrib", &[&lit(k), &s, &ea1]);
                let mid = add(mul(lit(k), s.clone()), mul(lit(k), ea1.clone()));
                let x = self.atoms[*i].clone();
                let kc = k * c;
                let ks = self.mon(*i, &kc);
                // k * (c * x) = (k * c) * x  (≡ kc * x)
                let pm = Expr::apps(
                    Expr::cnst(Name::from("Eq.symm"), vec![one()]),
                    [nat(), mul(mul(lit(k), lit(c)), x.clone()), mul(lit(k), s.clone()), lem("Nat.mul_assoc", &[&lit(k), &lit(c), &x])],
                );
                let r = self.scale(k, &a1);
                let mut mons = vec![(*i, kc.clone())];
                mons.extend(r.lin.mons.iter().cloned());
                let lin = Lin { mons, k: r.lin.k.clone() };
                let e = add(ks.clone(), r.e.clone());
                let p2 = cong_add(&mul(lit(k), s.clone()), &ks, &mul(lit(k), ea1), &r.e, Some(pm), r.pf);
                Normed { lin, e: e.clone(), pf: trans(&ka, &mid, &e, Some(p1), p2) }
            }
        }
    }
}

fn lin_add(a: &Lin, b: &Lin) -> Lin {
    let mut mons: Vec<(usize, BigUint)> = Vec::new();
    let (mut i, mut j) = (0, 0);
    while i < a.mons.len() || j < b.mons.len() {
        match (a.mons.get(i), b.mons.get(j)) {
            (Some(x), Some(y)) if x.0 == y.0 => {
                mons.push((x.0, &x.1 + &y.1));
                i += 1;
                j += 1;
            }
            (Some(x), Some(y)) if x.0 < y.0 => {
                mons.push(x.clone());
                i += 1;
            }
            (Some(x), None) => {
                mons.push(x.clone());
                i += 1;
            }
            (_, Some(y)) => {
                mons.push(y.clone());
                j += 1;
            }
            (None, None) => break,
        }
    }
    Lin { mons, k: &a.k + &b.k }
}

fn lin_scale(k: &BigUint, a: &Lin) -> Lin {
    if k.is_zero() {
        return Lin::default();
    }
    Lin { mons: a.mons.iter().map(|(i, c)| (*i, k * c)).collect(), k: k * &a.k }
}
