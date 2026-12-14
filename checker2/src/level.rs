//! Universe levels and a complete decision procedure for `∀σ. ⟦a⟧σ ≥ ⟦b⟧σ`.
//!
//! The algorithm rests on two exact facts.
//!
//! * **Zero sets.** For every level `l` there is a "zero condition" `zc(l)`:
//!   either `Never`, or a set `S` of parameters such that `⟦l⟧σ = 0` iff every
//!   parameter in `S` is `0` under `σ` (`S = ∅` means always zero). It is
//!   computed structurally: `zc(0) = ∅`, `zc(succ _) = Never`, `zc(p) = {p}`,
//!   `zc(max a b) = zc(a) ∪ zc(b)` (Never absorbs), `zc(imax a b) = zc(b)`.
//! * **Monotonicity.** Every level is monotone in every parameter.
//!
//! To decide `a ≥ b` we split `b` into atoms `succ^k(x)` (pushing `succ`
//! through `max`), and decide `a ≥ succ^k(x)` for each atom:
//!
//! * `x = 0`: by monotonicity the minimum of `a` is at `σ = 0`.
//! * `x = p`: by monotonicity, other parameters can be set to `0`; then `a`
//!   is a function of `σ(p) = n` alone. At `n = 0` evaluate; for `n = m+1`
//!   every `imax` in `a` has a fixed zero status, so `a = max(c, m + d)` and
//!   we need `d ≥ k + 1`.
//! * `x = imax c e`: if `zc(e)` is `Never` the atom is `max c e`; if it is `∅`
//!   the atom is `0`; otherwise pick `p ∈ zc(e)` and check both `p := 0` and
//!   `p := p+1` (substituted into `a` and the atom). Both branches shrink the
//!   zero set of `e`, so this terminates.

use crate::name::Name;
use std::rc::Rc;

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Level {
    Zero,
    Succ(Rc<Level>),
    Max(Rc<Level>, Rc<Level>),
    IMax(Rc<Level>, Rc<Level>),
    Param(Name),
}

use Level::*;

pub fn succ(l: &Level) -> Level {
    Succ(Rc::new(l.clone()))
}
pub fn max(a: &Level, b: &Level) -> Level {
    Max(Rc::new(a.clone()), Rc::new(b.clone()))
}
pub fn imax(a: &Level, b: &Level) -> Level {
    IMax(Rc::new(a.clone()), Rc::new(b.clone()))
}
pub fn one() -> Level {
    succ(&Zero)
}

impl Level {
    pub fn depth(&self) -> usize {
        match self {
            Zero | Param(_) => 1,
            Succ(a) => 1 + a.depth(),
            Max(a, b) | IMax(a, b) => 1 + a.depth().max(b.depth()),
        }
    }

    pub fn has_param(&self) -> bool {
        match self {
            Zero => false,
            Param(_) => true,
            Succ(a) => a.has_param(),
            Max(a, b) | IMax(a, b) => a.has_param() || b.has_param(),
        }
    }

    /// Every parameter of `self` satisfies `ok`.
    pub fn params_ok(&self, ok: &dyn Fn(&Name) -> bool) -> bool {
        match self {
            Zero => true,
            Param(p) => ok(p),
            Succ(a) => a.params_ok(ok),
            Max(a, b) | IMax(a, b) => a.params_ok(ok) && b.params_ok(ok),
        }
    }

    /// Replace parameters by `f(p)` where it returns `Some`.
    pub fn subst(&self, f: &dyn Fn(&Name) -> Option<Level>) -> Level {
        match self {
            Zero => Zero,
            Param(p) => f(p).unwrap_or_else(|| self.clone()),
            Succ(a) => succ(&a.subst(f)),
            Max(a, b) => max(&a.subst(f), &b.subst(f)),
            IMax(a, b) => imax(&a.subst(f), &b.subst(f)),
        }
    }

    /// Instantiate parameters `ps` by `ls` (by position).
    pub fn instantiate(&self, ps: &[Name], ls: &[Level]) -> Level {
        if !self.has_param() {
            return self.clone();
        }
        self.subst(&|p| ps.iter().position(|q| q == p).map(|i| ls[i].clone()))
    }

    /// Value under an assignment (saturating).
    pub fn eval(&self, sigma: &dyn Fn(&Name) -> u64) -> u64 {
        match self {
            Zero => 0,
            Param(p) => sigma(p),
            Succ(a) => a.eval(sigma).saturating_add(1),
            Max(a, b) => a.eval(sigma).max(b.eval(sigma)),
            IMax(a, b) => {
                let vb = b.eval(sigma);
                if vb == 0 { 0 } else { a.eval(sigma).max(vb) }
            }
        }
    }
}

/// The zero condition of a level (see the module doc). `None` = never zero.
fn zero_cond(l: &Level) -> Option<Vec<Name>> {
    match l {
        Zero => Some(vec![]),
        Succ(_) => None,
        Param(p) => Some(vec![p.clone()]),
        Max(a, b) => {
            let mut x = zero_cond(a)?;
            for p in zero_cond(b)? {
                if !x.contains(&p) {
                    x.push(p);
                }
            }
            Some(x)
        }
        IMax(_, b) => zero_cond(b),
    }
}

fn subst1(l: &Level, p: &Name, r: &Level) -> Level {
    l.subst(&|q| if q == p { Some(r.clone()) } else { None })
}

/// `∀σ. a ≥ b`.
pub fn geq(a: &Level, b: &Level) -> bool {
    geq_k(a, b, 0)
}

/// `∀σ. a ≥ b + k`.
fn geq_k(a: &Level, b: &Level, k: u64) -> bool {
    match b {
        Zero => a.eval(&|_| 0) >= k,
        Succ(x) => geq_k(a, x, k + 1),
        Max(x, y) => geq_k(a, x, k) && geq_k(a, y, k),
        Param(p) => geq_param(a, p, k),
        IMax(x, y) => match zero_cond(y) {
            None => geq_k(a, x, k) && geq_k(a, y, k),
            Some(s) if s.is_empty() => geq_k(a, &Zero, k),
            Some(s) => {
                let p = &s[0];
                let z = subst1(b, p, &Zero);
                let sp = succ(&Param(p.clone()));
                let s1 = subst1(b, p, &sp);
                geq_k(&subst1(a, p, &Zero), &z, k) && geq_k(&subst1(a, p, &sp), &s1, k)
            }
        },
    }
}

/// `∀σ. a ≥ σ(p) + k`.
fn geq_param(a: &Level, p: &Name, k: u64) -> bool {
    // σ(p) = 0 (and, by monotonicity, everything else 0).
    if a.eval(&|_| 0) < k {
        return false;
    }
    // σ(p) = m + 1, others 0: a = max(c, m + d).
    let (_, d) = shape_at_succ(a, p);
    matches!(d, Some(d) if d > k)
}

/// For `σ(p) = m + 1` and all other parameters `0`, return `(c, d)` such that
/// `⟦a⟧σ = max(c, m + d)` for all `m` (`d = None`: constant `c`).
fn shape_at_succ(a: &Level, p: &Name) -> (u64, Option<u64>) {
    match a {
        Zero => (0, None),
        Param(q) => {
            if q == p {
                (0, Some(1))
            } else {
                (0, None)
            }
        }
        Succ(x) => {
            let (c, d) = shape_at_succ(x, p);
            (c.saturating_add(1), d.map(|d| d.saturating_add(1)))
        }
        Max(x, y) => join(shape_at_succ(x, p), shape_at_succ(y, p)),
        IMax(x, y) => {
            let nonzero = match zero_cond(y) {
                None => true,
                Some(s) => s.contains(p),
            };
            if nonzero { join(shape_at_succ(x, p), shape_at_succ(y, p)) } else { (0, None) }
        }
    }
}

fn join(a: (u64, Option<u64>), b: (u64, Option<u64>)) -> (u64, Option<u64>) {
    let d = match (a.1, b.1) {
        (Some(x), Some(y)) => Some(x.max(y)),
        (x, None) => x,
        (None, y) => y,
    };
    (a.0.max(b.0), d)
}

pub fn equiv(a: &Level, b: &Level) -> bool {
    a == b || (geq(a, b) && geq(b, a))
}

pub fn is_zero(l: &Level) -> bool {
    geq(&Zero, l)
}

pub fn is_nonzero(l: &Level) -> bool {
    geq(l, &one())
}

pub fn display(l: &Level) -> String {
    match l {
        Zero => "0".into(),
        Param(p) => p.to_string(),
        Succ(_) => {
            let mut n = 0;
            let mut x = l;
            while let Succ(y) = x {
                n += 1;
                x = y;
            }
            match x {
                Zero => n.to_string(),
                _ => format!("{}+{}", display(x), n),
            }
        }
        Max(a, b) => format!("(max {} {})", display(a), display(b)),
        IMax(a, b) => format!("(imax {} {})", display(a), display(b)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            self.0 >> 33
        }
    }

    fn random_level(r: &mut Rng, depth: u32, params: &[Name]) -> Level {
        let choice = if depth == 0 { r.next() % 2 } else { r.next() % 6 };
        match choice {
            0 => Zero,
            1 => Param(params[(r.next() % params.len() as u64) as usize].clone()),
            2 => succ(&random_level(r, depth - 1, params)),
            3 => max(&random_level(r, depth - 1, params), &random_level(r, depth - 1, params)),
            _ => imax(&random_level(r, depth - 1, params), &random_level(r, depth - 1, params)),
        }
    }

    fn brute(a: &Level, b: &Level, params: &[Name], bound: u64) -> bool {
        let n = params.len();
        let total = (bound + 1).pow(n as u32);
        for code in 0..total {
            let mut c = code;
            let mut vals = vec![0u64; n];
            for v in vals.iter_mut() {
                *v = c % (bound + 1);
                c /= bound + 1;
            }
            let sigma = |p: &Name| vals[params.iter().position(|q| q == p).unwrap()];
            if a.eval(&sigma) < b.eval(&sigma) {
                return false;
            }
        }
        true
    }

    #[test]
    fn decision_matches_brute_force() {
        let params = [Name::of("u"), Name::of("v"), Name::of("w")];
        let mut r = Rng(12345);
        let mut agree_true = 0;
        for _ in 0..30000 {
            let a = random_level(&mut r, 4, &params);
            let b = random_level(&mut r, 4, &params);
            // Offsets are at most 4, so a counterexample (if any) exists with
            // values at most 6: beyond that only the slopes matter.
            let expected = brute(&a, &b, &params, 7);
            assert_eq!(geq(&a, &b), expected, "{} >= {}", display(&a), display(&b));
            if expected {
                agree_true += 1;
            }
        }
        assert!(agree_true > 1000);
    }

    #[test]
    fn known_cases() {
        let u = Param(Name::of("u"));
        let v = Param(Name::of("v"));
        assert!(geq(&max(&u, &v), &u));
        assert!(!geq(&u, &max(&u, &v)));
        assert!(equiv(&imax(&u, &succ(&v)), &max(&u, &succ(&v))));
        assert!(equiv(&imax(&u, &Zero), &Zero));
        assert!(geq(&max(&one(), &u), &imax(&u, &u)));
        assert!(equiv(&imax(&u, &u), &u));
        assert!(!geq(&u, &one()));
        assert!(is_zero(&imax(&succ(&u), &Zero)));
        assert!(is_nonzero(&max(&one(), &u)));
        assert!(equiv(&imax(&imax(&u, &v), &v), &imax(&u, &v)));
        assert!(!geq(&imax(&u, &v), &u));
    }

    #[test]
    fn many_params_is_fast() {
        // max of 40 params ≥ imax chains over the same params.
        let ps: Vec<Level> = (0..40).map(|i| Param(Name::of(&format!("p{i}")))).collect();
        let mut lhs = Zero;
        let mut rhs = Zero;
        let mut chain = Zero;
        for (i, p) in ps.iter().enumerate() {
            lhs = max(&lhs, p);
            rhs = max(&rhs, &imax(p, &ps[(i + 1) % ps.len()]));
            chain = imax(p, &max(&chain, p));
        }
        assert!(geq(&lhs, &rhs));
        assert!(geq(&lhs, &chain));
        assert!(!geq(&rhs, &succ(&lhs)));
    }
}
