//! The integer core of `omega`: a proof-producing variant of Pugh's omega
//! test over the `Nat` facts collected by [`crate::omega`].
//!
//! **Problem.** A conjunction of rows `Σ cᵢ·xᵢ + c ≥ 0` (integer
//! coefficients, atoms `xᵢ : Nat`, so also `xᵢ ≥ 0`). Every row is a
//! non-negative integer combination `Σ mⱼ·(Rⱼ - Lⱼ)` of *basis facts*
//! `Lⱼ ≤ Rⱼ` with proofs; the multipliers `mⱼ` are tracked, so a row can be
//! turned back into a proved fact at any time (*materialization*:
//! `Nat.mul_le_mul_left`, `Nat.add_le_add`, normalization with
//! [`crate::linnorm`] and cancellation of the common part with
//! `Nat.le_of_add_le_add_left`). The procedure refutes the problem over
//! the integers, and it is complete: it fails only if the problem has an
//! integer solution (or the work budget is exhausted).
//!
//! **Steps** (repeated until a contradiction or a solution):
//! 1. *Normalization and tightening.* A row whose coefficients are all
//!    zero is either trivial or, if `c < 0`, the contradiction (proved by
//!    `Nat.not_le_of_ble_eq_false`). Otherwise let `g` be the gcd of the
//!    coefficients; if `g > 1` the row becomes `Σ (cᵢ/g)·xᵢ + ⌊c/g⌋ ≥ 0`.
//!    When `g ∤ c` this is a real integer step (a Chvátal–Gomory cut): the
//!    row is materialized as `g·P + a ≤ g·Q + b` and rounded with
//!    `Nat.le_of_mul_le_mul_add_lt : r < g → g*p ≤ g*q + r → p ≤ q`; the
//!    result is a new basis fact. This is what refutes `2*x = 7`,
//!    `2*x + 1 = 2*y` and parity facts.
//! 2. *Equalities* are pairs of rows `e ≥ 0`, `-e ≥ 0`.
//!    - If `e` has a variable with coefficient `±1`, that variable is
//!      eliminated exactly: every other row is added to `|a|·(±e)`.
//!    - Otherwise (after step 1 the coefficients have gcd 1) let `m` be the
//!      smallest coefficient, of `x`, and `y` a variable whose coefficient
//!      is not a multiple of `m`. If `y` is bounded (`lo ≤ y ≤ hi` with a
//!      small range) we case split on its value; otherwise we introduce
//!      `q = y / m`, `r = y % m` with `m*q + r = y`, `r < m`
//!      (`Nat.div_mod_facts`) and split on the value of `r`. In each case
//!      `y` is replaced by `m·q + r₀`, whose coefficient in `e` is a
//!      multiple of `m`; when no such `y` is left, step 1 divides `e` by
//!      `m` (or refutes it), and `x` gets coefficient `±1`. This replaces
//!      Pugh's balanced-mod substitution (which needs negative variables)
//!      by finitely many residue cases.
//! 3. *Inequalities.* A variable with no lower or no upper bound is
//!    dropped with its rows. A variable all of whose lower (or upper)
//!    bounds have coefficient 1 is eliminated by Fourier–Motzkin, which is
//!    exact on the integers in that case. Otherwise, for the cheapest
//!    variable `x`:
//!    - the *real shadow* (plain Fourier–Motzkin) is tried first; if it is
//!      refuted, so is the problem;
//!    - otherwise the *grey shadow*: with `m` the largest upper-bound
//!      coefficient of `x`, for every lower bound `β ≤ b·x` and
//!      `K = ⌊(m·b - m - b)/m⌋ ≥ 0` we split on `b·x - β = i` for
//!      `i = 0..K` (each case has an equality, handled by step 2);
//!    - in the remaining case every such lower bound is strengthened to
//!      `β + K + 1 ≤ b·x`, and Fourier–Motzkin on the strengthened rows
//!      implies Pugh's *dark shadow* `b·α - a·β ≥ (a-1)(b-1)` for every
//!      pair (`a·(K+1) ≥ (a-1)(b-1)` because `a ≤ m`), so the eliminated
//!      problem is refuted iff the dark shadow is.
//!
//! Every split is `Decidable.byCases` on a `Nat.le` fact (`Nat.decLe`),
//! with `Nat.lt_of_not_le` in the negative branch; so the final proof is a
//! case tree whose leaves are linear combinations and roundings, all
//! checked by the kernel.

use crate::linnorm::{Lin, add, lit, mul, nat};
use crate::omega::{Fact, Omega};
use crate::tacm::{TacM, c0, err};
use elab::EResult;
use kernel::expr::FVarId;
use kernel::{BinderInfo, Expr, ExprKind, Level, Name};
use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};
use std::collections::HashMap;

/// Most rows produced by one Fourier–Motzkin step.
const MAX_ROWS: usize = 4000;
/// Most calls of [`TacM::solve`] in one `omega` run.
const MAX_WORK: usize = 4000;

/// The rest of a refutation, given the rows of one branch.
type Cont<'k, T> = dyn FnMut(&mut T, &mut Omega, &mut Vec<Fact>, Vec<Row>) -> EResult<Option<Expr>> + 'k;

/// `Σ coef·x + c ≥ 0`, equal to `Σ mult[j] · (R_j - L_j)`.
#[derive(Clone, Debug)]
pub(crate) struct Row {
    coef: Vec<i128>,
    c: i128,
    mult: Vec<i128>,
}

fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn padded(v: &[i128], n: usize) -> Vec<i128> {
    let mut v = v.to_vec();
    if v.len() < n {
        v.resize(n, 0);
    }
    v
}

impl Row {
    fn at(&self, i: usize) -> i128 {
        self.coef.get(i).copied().unwrap_or(0)
    }

    fn is_const(&self) -> bool {
        self.coef.iter().all(|c| *c == 0)
    }

    /// `x·self + y·other` (`x, y > 0`), divided by the common divisor of
    /// everything (which keeps the multipliers integral).
    fn comb(&self, x: i128, other: &Row, y: i128) -> Option<Row> {
        let n = self.coef.len().max(other.coef.len());
        let nm = self.mult.len().max(other.mult.len());
        let (a, b) = (padded(&self.coef, n), padded(&other.coef, n));
        let (ma, mb) = (padded(&self.mult, nm), padded(&other.mult, nm));
        let f = |p: i128, q: i128| x.checked_mul(p)?.checked_add(y.checked_mul(q)?);
        let mut coef = Vec::with_capacity(n);
        for i in 0..n {
            coef.push(f(a[i], b[i])?);
        }
        let mut mult = Vec::with_capacity(nm);
        for i in 0..nm {
            mult.push(f(ma[i], mb[i])?);
        }
        let c = f(self.c, other.c)?;
        let mut r = Row { coef, c, mult };
        r.reduce();
        Some(r)
    }

    /// Divide by the common divisor of coefficients, constant and
    /// multipliers (an exact rescaling).
    fn reduce(&mut self) {
        let mut g = self.c;
        for x in self.coef.iter().chain(self.mult.iter()) {
            g = gcd(g, *x);
        }
        if g > 1 {
            for x in self.coef.iter_mut().chain(self.mult.iter_mut()) {
                *x /= g;
            }
            self.c /= g;
        }
    }

    /// Fourier–Motzkin resolvent of a lower bound `self` (`coef[v] > 0`)
    /// and an upper bound `n` (`coef[v] < 0`).
    fn resolve(&self, n: &Row, v: usize) -> Option<Row> {
        let a = self.at(v);
        let b = -n.at(v);
        self.comb(b, n, a)
    }
}

/// A linear form `Σ coef·x + c` as the proposition `A ≤ B` with
/// `B - A` equal to it.
fn sides(st: &Omega, coef: &[i128], c: i128) -> Option<(Expr, Expr)> {
    let mut l = Lin::default();
    let mut r = Lin::default();
    for (i, x) in coef.iter().enumerate() {
        if *x > 0 {
            r.mons.push((i, BigUint::from(*x as u128)));
        } else if *x < 0 {
            l.mons.push((i, BigUint::from(x.unsigned_abs())));
        }
    }
    if c >= 0 {
        r.k = BigUint::from(c as u128);
    } else {
        l.k = BigUint::from(c.unsigned_abs());
    }
    Some((st.norm.canon(&l), st.norm.canon(&r)))
}

fn le(a: Expr, b: Expr) -> Expr {
    Expr::apps(c0("Nat.le"), [a, b])
}

fn big(x: i128) -> BigUint {
    BigUint::from(x.unsigned_abs())
}

impl<'e, 'a> TacM<'e, 'a> {
    /// Refute `facts` (plus `0 ≤ x` for every atom) over the integers.
    pub(crate) fn omega_solve(&mut self, st: &mut Omega, facts: &[Fact]) -> EResult<Option<Expr>> {
        let mut basis: Vec<Fact> = facts.to_vec();
        for x in st.norm.atoms.clone() {
            let f = self.zero_le_fact(st, &x);
            basis.push(f);
        }
        let mut rows = Vec::new();
        for j in 0..basis.len() {
            match self.row_of(st, &basis, j) {
                Some(r) => rows.push(r),
                None => return Ok(None),
            }
        }
        // `Int` atoms: `toNat a` and `negPart a` always occur as
        // `c·(toNat a - negPart a)`; such a pair is one unbounded integer
        // variable (any integer is a difference of naturals), so their
        // `0 ≤ _` rows are dropped and only the first atom is eliminated.
        st.pairs.clear();
        let atoms = st.norm.atoms.clone();
        let nf = facts.len();
        for (p, a) in atoms.iter().enumerate() {
            let Some(x) = crate::omega::app1(a, "Int.toNat") else { continue };
            let Some(n) = atoms.iter().position(|b| crate::omega::app1(b, "Int.negPart").as_ref() == Some(&x)) else {
                continue;
            };
            if rows[..nf].iter().all(|r| r.at(n) == -r.at(p)) {
                st.pairs.push((p, n));
            }
        }
        let dropped: Vec<usize> = st.pairs.iter().flat_map(|(p, n)| [nf + p, nf + n]).collect();
        let rows: Vec<Row> = rows.into_iter().enumerate().filter(|(j, _)| !dropped.contains(j)).map(|(_, r)| r).collect();
        st.work = 0;
        st.binders.clear();
        // Without the integer case splits unless this is the second run
        // (see `omega_refute_twice`).
        st.cheap = !st.full;
        let r = self.solve(st, &mut basis, rows);
        st.cheap = false;
        let r = r.map(|p| p.map(|p| close_deferred(&p, &st.binders)));
        st.binders.clear();
        r
    }

    fn zero_le_fact(&mut self, st: &mut Omega, x: &Expr) -> Fact {
        let i = st.norm.atom(x);
        let z = BigUint::zero();
        Fact {
            l: lit(&z),
            r: x.clone(),
            pf: Expr::app(c0("Nat.zero_le"), x.clone()),
            ll: Lin { mons: vec![], k: z.clone() },
            lr: Lin { mons: vec![(i, BigUint::one())], k: z },
        }
    }

    fn row_of(&self, st: &Omega, basis: &[Fact], j: usize) -> Option<Row> {
        let f = &basis[j];
        let mut coef = vec![0i128; st.norm.atoms.len()];
        for (i, c) in &f.lr.mons {
            coef[*i] += c.to_i128()?;
        }
        for (i, c) in &f.ll.mons {
            coef[*i] -= c.to_i128()?;
        }
        let c = f.lr.k.to_i128()? - f.ll.k.to_i128()?;
        let mut mult = vec![0i128; j + 1];
        mult[j] = 1;
        Some(Row { coef, c, mult })
    }

    /// A proof of `a = b` for two expressions with the same normal form
    /// (`None`: they are syntactically equal).
    fn eq_by_norm(&mut self, st: &mut Omega, a: &Expr, b: &Expr) -> EResult<Option<Expr>> {
        if a == b {
            return Ok(None);
        }
        let na = st.norm.norm(a);
        let nb = st.norm.norm(b);
        if na.lin != nb.lin {
            return err(self.span, "omega: internal error (normal forms differ)");
        }
        let back = nb.pf.map(|p| crate::linnorm::symm(b, &nb.e, p));
        Ok(crate::linnorm::trans(a, &na.e, b, na.pf, back))
    }

    /// `h : a ≤ b` rewritten to `a2 ≤ b2` (same normal forms).
    fn rewrite_le(&mut self, st: &mut Omega, h: Expr, a: &Expr, b: &Expr, a2: &Expr, b2: &Expr) -> EResult<Expr> {
        let pa = self.eq_by_norm(st, a, a2)?;
        let pb = self.eq_by_norm(st, b, b2)?;
        if pa.is_none() && pb.is_none() {
            return Ok(h);
        }
        let pa = pa.unwrap_or_else(|| crate::linnorm::refl(a));
        let pb = pb.unwrap_or_else(|| crate::linnorm::refl(b));
        let np = Expr::arrow(nat(), Expr::prop());
        let f = Expr::apps(
            Expr::cnst(Name::from("congrArg"), vec![Level::one(), Level::one()]),
            [nat(), np, a.clone(), a2.clone(), c0("Nat.le"), pa],
        );
        let eq = Expr::apps(
            Expr::cnst(Name::from("congr"), vec![Level::one(), Level::one()]),
            [nat(), Expr::prop(), Expr::app(c0("Nat.le"), a.clone()), Expr::app(c0("Nat.le"), a2.clone()), b.clone(), b2.clone(), f, pb],
        );
        Ok(Expr::apps(
            Expr::cnst(Name::from("Eq.mp"), vec![Level::zero()]),
            [le(a.clone(), b.clone()), le(a2.clone(), b2.clone()), eq, h],
        ))
    }

    /// The row as a proved fact `L ≤ R` in canonical form, with no atom
    /// on both sides and a constant on at most one side.
    fn materialize(&mut self, st: &mut Omega, basis: &[Fact], row: &Row) -> EResult<Fact> {
        let (sl, sr, sp) = self.combination(basis, row)?;
        let nl = st.norm.lin_of(&sl);
        let nr = st.norm.lin_of(&sr);
        self.clean(st, sl, sr, sp, nl, nr)
    }

    /// `Σ m·L ≤ Σ m·R` for the multipliers of `row`.
    fn combination(&mut self, basis: &[Fact], row: &Row) -> EResult<(Expr, Expr, Expr)> {
        let mut acc: Option<(Expr, Expr, Expr)> = None;
        for (j, m) in row.mult.iter().enumerate() {
            if *m == 0 {
                continue;
            }
            let f = &basis[j];
            let (l, r, p) = if *m == 1 {
                (f.l.clone(), f.r.clone(), f.pf.clone())
            } else {
                let k = lit(&big(*m));
                (
                    mul(k.clone(), f.l.clone()),
                    mul(k.clone(), f.r.clone()),
                    Expr::apps(c0("Nat.mul_le_mul_left"), [f.l.clone(), f.r.clone(), k, f.pf.clone()]),
                )
            };
            acc = Some(match acc {
                None => (l, r, p),
                Some((sl, sr, sp)) => {
                    let pf = Expr::apps(c0("Nat.add_le_add"), [sl.clone(), sr.clone(), l.clone(), r.clone(), sp, p]);
                    (add(sl, l), add(sr, r), pf)
                }
            });
        }
        let Some(acc) = acc else {
            return err(self.span, "omega: internal error (empty certificate)");
        };
        Ok(acc)
    }

    /// `h : sl ≤ sr` (linear forms `nl`, `nr`) without the common part.
    fn clean(&mut self, st: &mut Omega, sl: Expr, sr: Expr, sp: Expr, nl: Lin, nr: Lin) -> EResult<Fact> {
        // Split off the common part.
        let (mut lc, mut rc, mut common) = (Lin::default(), Lin::default(), Lin::default());
        let mut idx: Vec<usize> = nl.mons.iter().chain(nr.mons.iter()).map(|(i, _)| *i).collect();
        idx.sort_unstable();
        idx.dedup();
        let get = |l: &Lin, i: usize| l.mons.iter().find(|(j, _)| *j == i).map(|(_, c)| c.clone()).unwrap_or_default();
        for i in idx {
            let (a, b) = (get(&nl, i), get(&nr, i));
            let m = a.clone().min(b.clone());
            if !m.is_zero() {
                common.mons.push((i, m.clone()));
            }
            if a > m {
                lc.mons.push((i, a - &m));
            }
            if b > m {
                rc.mons.push((i, b - &m));
            }
        }
        let mk = nl.k.clone().min(nr.k.clone());
        lc.k = &nl.k - &mk;
        rc.k = &nr.k - &mk;
        common.k = mk;
        let cl = st.norm.canon(&lc);
        let cr = st.norm.canon(&rc);
        let pf = if common.mons.is_empty() && common.k.is_zero() {
            self.rewrite_le(st, sp, &sl, &sr, &cl, &cr)?
        } else {
            let cc = st.norm.canon(&common);
            let (l2, r2) = (add(cc.clone(), cl.clone()), add(cc.clone(), cr.clone()));
            let h = self.rewrite_le(st, sp, &sl, &sr, &l2, &r2)?;
            Expr::apps(c0("Nat.le_of_add_le_add_left"), [cc, cl.clone(), cr.clone(), h])
        };
        Ok(Fact { l: cl, r: cr, pf, ll: lc, lr: rc })
    }

    /// Round a materialized fact whose coefficients are all multiples of
    /// `g`: `g·P + a ≤ g·Q + b` becomes `P + ⌈(a-b)/g⌉ ≤ Q` or
    /// `P ≤ Q + ⌊(b-a)/g⌋`.
    fn tighten(&mut self, st: &mut Omega, f: &Fact, g: i128) -> EResult<Fact> {
        let gb = big(g);
        let div = |l: &Lin| Lin { mons: l.mons.iter().map(|(i, c)| (*i, c / &gb)).collect(), k: BigUint::zero() };
        let (mut pl, mut ql) = (div(&f.ll), div(&f.lr));
        let (h, sl, sr, rem) = if f.ll.k.is_zero() {
            ql.k = &f.lr.k / &gb;
            (f.pf.clone(), f.l.clone(), f.r.clone(), &f.lr.k % &gb)
        } else {
            let fq = (&f.ll.k + &gb - BigUint::one()) / &gb;
            let s = &gb * &fq - &f.ll.k;
            pl.k = fq;
            let sl = add(f.l.clone(), lit(&s));
            let sr = add(f.r.clone(), lit(&s));
            let h = Expr::apps(c0("Nat.add_le_add_right"), [f.l.clone(), f.r.clone(), f.pf.clone(), lit(&s)]);
            (h, sl, sr, s)
        };
        let p = st.norm.canon(&pl);
        let q = st.norm.canon(&ql);
        let e1 = mul(lit(&gb), p.clone());
        let e2 = add(mul(lit(&gb), q.clone()), lit(&rem));
        let h2 = self.rewrite_le(st, h, &sl, &sr, &e1, &e2)?;
        let tt = Expr::apps(Expr::cnst(Name::from("Eq.refl"), vec![Level::one()]), [c0("Bool"), c0("Bool.true")]);
        let hr = Expr::apps(c0("Nat.le_of_ble_eq_true"), [lit(&(&rem + BigUint::one())), lit(&gb), tt]);
        let pf = Expr::apps(c0("Nat.le_of_mul_le_mul_add_lt"), [lit(&gb), p.clone(), q.clone(), lit(&rem), hr, h2]);
        Ok(Fact { l: p, r: q, pf, ll: pl, lr: ql })
    }

    /// The proof of `False` from a constant row `c ≥ 0` with `c < 0`.
    fn omega_contra(&mut self, st: &mut Omega, basis: &[Fact], row: &Row) -> EResult<Expr> {
        // Both sides have the same monomials: rewrite to canonical forms
        // and cancel them one by one (cheaper than `clean`).
        let (sl, sr, sp) = self.combination(basis, row)?;
        let nl = st.norm.lin_of(&sl);
        let nr = st.norm.lin_of(&sr);
        if nl.mons != nr.mons || nl.k <= nr.k {
            return err(self.span, "omega: internal error (certificate mismatch)");
        }
        let (cl, cr) = (st.norm.canon(&nl), st.norm.canon(&nr));
        let mut h = self.rewrite_le(st, sp, &sl, &sr, &cl, &cr)?;
        let (mut lin_l, mut lin_r) = (nl, nr);
        while let Some((i, c)) = lin_l.mons.first().cloned() {
            let m = mul(lit(&c), st.norm.atoms[i].clone());
            lin_l.mons.remove(0);
            lin_r.mons.remove(0);
            let rl = st.norm.canon(&lin_l);
            let rr = st.norm.canon(&lin_r);
            h = Expr::apps(c0("Nat.le_of_add_le_add_left"), [m, rl, rr, h]);
        }
        let ff = Expr::apps(Expr::cnst(Name::from("Eq.refl"), vec![Level::one()]), [c0("Bool"), c0("Bool.false")]);
        let contra = Expr::apps(c0("Nat.not_le_of_ble_eq_false"), [lit(&lin_l.k), lit(&lin_r.k), ff]);
        Ok(Expr::app(contra, h))
    }

    /// Push a fact to the basis and return its row.
    fn push_fact(&mut self, st: &Omega, basis: &mut Vec<Fact>, f: Fact) -> Option<Row> {
        basis.push(f);
        self.row_of(st, basis, basis.len() - 1)
    }

    /// Steps 1–3 of the module documentation. Rounded facts become local
    /// hypotheses `h : L ≤ R` (bound by a β-redex around the result), so
    /// that a fact used many times is proved once.
    fn solve(&mut self, st: &mut Omega, basis: &mut Vec<Fact>, rows: Vec<Row>) -> EResult<Option<Expr>> {
        st.work += 1;
        if st.work > MAX_WORK {
            return Ok(None);
        }
        let len = self.el.meta.num_locals();
        let blen = basis.len();
        let mut hs = Vec::new();
        let r = self.solve_loop(st, basis, rows, &mut hs);
        basis.truncate(blen);
        let r = match r {
            Ok(Some(mut p)) => {
                for (h, ty, pf) in hs.into_iter().rev() {
                    p = Expr::app(deferred_lam(st, &h, ty, p), pf);
                }
                Ok(Some(p))
            }
            other => other,
        };
        self.el.meta.pop_locals_to(len);
        r
    }

    fn solve_loop(
        &mut self,
        st: &mut Omega,
        basis: &mut Vec<Fact>,
        rows: Vec<Row>,
        hs: &mut Vec<(Expr, Expr, Expr)>,
    ) -> EResult<Option<Expr>> {
        let mut rows = rows;
        loop {
            // 1. Normalize, tighten, deduplicate.
            let n = st.norm.atoms.len();
            let mut table: HashMap<Vec<i128>, usize> = HashMap::new();
            let mut out: Vec<Row> = Vec::new();
            for mut r in rows {
                r.coef = padded(&r.coef, n);
                if r.is_const() {
                    if r.c < 0 {
                        return self.omega_contra(st, basis, &r).map(Some);
                    }
                    continue;
                }
                let g = r.coef.iter().fold(0, |g, x| gcd(g, *x));
                if g > 1 {
                    if r.c.rem_euclid(g) == 0 && r.mult.iter().all(|m| m % g == 0) {
                        for x in r.coef.iter_mut().chain(r.mult.iter_mut()) {
                            *x /= g;
                        }
                        r.c /= g;
                    } else {
                        let f = self.materialize(st, basis, &r)?;
                        let mut t = self.tighten(st, &f, g)?;
                        let ty = le(t.l.clone(), t.r.clone());
                        let h = self.el.meta.push_local(Name::from("h✝"), BinderInfo::Default, ty.clone());
                        hs.push((h.clone(), ty, std::mem::replace(&mut t.pf, h)));
                        let Some(nr) = self.push_fact(st, basis, t) else { return Ok(None) };
                        r = nr;
                        r.coef = padded(&r.coef, n);
                    }
                }
                match table.get(&r.coef) {
                    Some(&k) if out[k].c <= r.c => {}
                    Some(&k) => out[k] = r,
                    None => {
                        table.insert(r.coef.clone(), out.len());
                        out.push(r);
                    }
                }
            }
            rows = out;
            // Opposite rows: a contradiction or an equality.
            let mut eqs: Vec<(usize, usize)> = Vec::new();
            for (i, r) in rows.iter().enumerate() {
                let neg: Vec<i128> = r.coef.iter().map(|x| -x).collect();
                if let Some(&j) = table.get(&neg)
                    && j > i
                {
                    let s = r.c + rows[j].c;
                    if s < 0 {
                        let Some(sum) = r.comb(1, &rows[j], 1) else { return Ok(None) };
                        return self.omega_contra(st, basis, &sum).map(Some);
                    }
                    if s == 0 {
                        eqs.push((i, j));
                    }
                }
            }
            // 2. Equalities: fewest variables first.
            if !eqs.is_empty() {
                let nvars = |r: &Row| r.coef.iter().filter(|x| **x != 0).count();
                eqs.sort_by_key(|(i, _)| nvars(&rows[*i]));
                let unit = eqs.iter().find_map(|&(i, j)| (0..n).find(|v| rows[i].at(*v).abs() == 1).map(|v| (i, j, v)));
                if let Some((i, j, v)) = unit {
                    let Some(next) = eliminate_with_eq(&rows, i, j, v) else { return Ok(None) };
                    rows = next;
                    continue;
                }
                let (i, j) = eqs[0];
                return self.solve_eq(st, basis, rows, i, j);
            }
            // 3. Inequalities.
            let mut best: Option<(usize, bool, usize)> = None;
            let mut unbounded = None;
            for v in 0..n {
                if st.pairs.iter().any(|(_, q)| *q == v) {
                    continue;
                }
                let lo: Vec<i128> = rows.iter().map(|r| r.at(v)).filter(|c| *c > 0).collect();
                let hi: Vec<i128> = rows.iter().map(|r| -r.at(v)).filter(|c| *c > 0).collect();
                if lo.is_empty() && hi.is_empty() {
                    continue;
                }
                if lo.is_empty() || hi.is_empty() {
                    unbounded = Some(v);
                    break;
                }
                let exact = lo.iter().all(|c| *c == 1) || hi.iter().all(|c| *c == 1);
                let cost = lo.len() * hi.len();
                let better = match best {
                    None => true,
                    Some((_, e, c)) => (exact && !e) || (exact == e && cost < c),
                };
                if better {
                    best = Some((v, exact, cost));
                }
            }
            if let Some(v) = unbounded {
                rows.retain(|r| r.at(v) == 0);
                continue;
            }
            let Some((v, exact, _)) = best else {
                return Ok(None);
            };
            if exact {
                let Some(next) = fm_step(&rows, v) else { return Ok(None) };
                rows = next;
                continue;
            }
            return self.solve_inexact(st, basis, rows, v);
        }
    }

    /// An equality `rows[i]` (`rows[j]` its negation) without a unit
    /// coefficient: one Euclid step (see step 2 of the module docs).
    fn solve_eq(&mut self, st: &mut Omega, basis: &mut Vec<Fact>, rows: Vec<Row>, i: usize, j: usize) -> EResult<Option<Expr>> {
        let e = rows[i].clone();
        let n = e.coef.len();
        let Some(x) = (0..n).filter(|v| e.at(*v) != 0).min_by_key(|v| e.at(*v).abs()) else {
            return Ok(None);
        };
        let m = e.at(x).abs();
        let bad: Vec<usize> = (0..n).filter(|v| *v != x && e.at(*v) % m != 0).collect();
        let Some(&y0) = bad.first() else {
            // Cannot happen after normalization (the gcd would be `m`).
            return Ok(None);
        };
        let _ = y0;
        if !self.has_const("Nat.div_mod_facts") {
            return Ok(None);
        }
        // Paired `Int` variables of `S` become two `Nat` variables again.
        let mut rows = rows;
        for &y in &bad {
            if let Some(k) = st.pairs.iter().position(|(p, q)| *p == y || *q == y) {
                let (p, q) = st.pairs.remove(k);
                for a in [p, q] {
                    let x = st.norm.atoms[a].clone();
                    let f = self.zero_le_fact(st, &x);
                    let Some(row) = self.push_fact(st, basis, f) else { return Ok(None) };
                    rows.push(row);
                }
            }
        }
        // `S = Σ (a_y mod m)·y`, `q = S / m`, `r = S % m`.
        let mut sl = Lin::default();
        for v in 0..n {
            if v != x {
                let a = e.at(v).rem_euclid(m);
                if a != 0 {
                    sl.mons.push((v, big(a)));
                }
            }
        }
        let se = st.norm.canon(&sl);
        let ml = lit(&big(m));
        let q = Expr::apps(c0("Nat.div"), [se.clone(), ml.clone()]);
        let r = Expr::apps(c0("Nat.mod"), [se.clone(), ml.clone()]);
        let eq_ty = |l: Expr, r: Expr| Expr::apps(Expr::cnst(Name::from("Eq"), vec![Level::one()]), [nat(), l, r]);
        let lhs = add(mul(ml.clone(), q.clone()), r.clone());
        let tt = Expr::apps(Expr::cnst(Name::from("Eq.refl"), vec![Level::one()]), [c0("Bool"), c0("Bool.true")]);
        let pos = Expr::apps(c0("Nat.le_of_ble_eq_true"), [lit(&BigUint::one()), ml.clone(), tt]);
        let both = Expr::apps(c0("Nat.div_mod_facts"), [se.clone(), ml.clone(), pos]);
        let eq = eq_ty(lhs.clone(), se.clone());
        let lt = Expr::apps(c0("Nat.lt"), [r.clone(), ml.clone()]);
        let pe = Expr::apps(c0("And.left"), [eq.clone(), lt.clone(), both.clone()]);
        let pl = Expr::apps(c0("And.right"), [eq, lt, both]);
        let sy = crate::linnorm::symm(&lhs, &se, pe.clone());
        // `m*q + r ≤ S`, `S ≤ m*q + r`, `r + 1 ≤ m`, `0 ≤ q`, `0 ≤ r`.
        let new = [
            (lhs.clone(), se.clone(), Expr::apps(c0("Nat.le_of_eq"), [lhs.clone(), se.clone(), pe])),
            (se.clone(), lhs.clone(), Expr::apps(c0("Nat.le_of_eq"), [se.clone(), lhs, sy])),
            (Expr::app(c0("Nat.succ"), r.clone()), ml, pl),
        ];
        let mut fr = Vec::new();
        for (l, rr, pf) in new {
            let ll = st.norm.lin_of(&l);
            let lr = st.norm.lin_of(&rr);
            let Some(row) = self.push_fact(st, basis, Fact { l, r: rr, pf, ll, lr }) else { return Ok(None) };
            fr.push(row);
        }
        for a in [&q, &r] {
            let f = self.zero_le_fact(st, a);
            let Some(row) = self.push_fact(st, basis, f) else { return Ok(None) };
            fr.push(row);
        }
        // `S - m*q - e ≥ 0` and `m - 1 + m*q - S + e ≥ 0`: every
        // coefficient is a multiple of `m`, and rounding gives an equality
        // in which `x` has coefficient `±1`.
        let (Some(l1), Some(u1)) = (fr[4].comb(1, &fr[0], 1), fr[2].comb(1, &fr[1], 1)) else { return Ok(None) };
        let (Some(l2), Some(u2)) = (l1.comb(1, &rows[j], 1), u1.comb(1, &rows[i], 1)) else { return Ok(None) };
        rows.extend(fr);
        rows.push(l2);
        rows.push(u2);
        self.solve(st, basis, rows)
    }

    /// Split on the value of `v = Σ coef·x` in `lo..=hi` (both bounds are
    /// implied by `rows`): `v ≤ lo`, else `v ≤ lo + 1`, ...
    fn split_values(
        &mut self,
        st: &mut Omega,
        basis: &mut Vec<Fact>,
        rows: Vec<Row>,
        coef: &[i128],
        lo: i128,
        hi: i128,
    ) -> EResult<Option<Expr>> {
        if lo >= hi {
            return self.solve(st, basis, rows);
        }
        // `v ≤ lo` is `lo - v ≥ 0`.
        let neg: Vec<i128> = coef.iter().map(|c| -c).collect();
        let coef = coef.to_vec();
        self.omega_by_cases(
            st,
            basis,
            rows,
            &neg,
            lo,
            |tm, st, basis, rows| tm.solve(st, basis, rows),
            |tm, st, basis, rows| tm.split_values(st, basis, rows, &coef, lo + 1, hi),
        )
    }

    /// Case split on `w = Σ coef·x + c ≥ 0`: `pos` gets the row `w ≥ 0`,
    /// `neg` the row `-w - 1 ≥ 0`.
    #[allow(clippy::too_many_arguments)]
    fn omega_by_cases(
        &mut self,
        st: &mut Omega,
        basis: &mut Vec<Fact>,
        rows: Vec<Row>,
        coef: &[i128],
        c: i128,
        pos: impl FnOnce(&mut Self, &mut Omega, &mut Vec<Fact>, Vec<Row>) -> EResult<Option<Expr>>,
        neg: impl FnOnce(&mut Self, &mut Omega, &mut Vec<Fact>, Vec<Row>) -> EResult<Option<Expr>>,
    ) -> EResult<Option<Expr>> {
        let Some((a, b)) = sides(st, coef, c) else { return Ok(None) };
        let p = le(a.clone(), b.clone());
        let np = Expr::app(c0("Not"), p.clone());
        let branch = |tm: &mut Self,
                          st: &mut Omega,
                          basis: &mut Vec<Fact>,
                          hyp: &Expr,
                          mk: &dyn Fn(Expr) -> (Expr, Expr, Expr),
                          k: &mut Cont<'_, Self>|
         -> EResult<Option<Expr>> {
            let len = tm.el.meta.num_locals();
            let blen = basis.len();
            let pairs = st.pairs.clone();
            let h = tm.el.meta.push_local(Name::from("h✝"), BinderInfo::Default, hyp.clone());
            let (l, r, pf) = mk(h.clone());
            let ll = st.norm.lin_of(&l);
            let lr = st.norm.lin_of(&r);
            let res = match tm.push_fact(st, basis, Fact { l, r, pf, ll, lr }) {
                Some(row) => {
                    let mut rows = rows.clone();
                    rows.push(row);
                    k(tm, st, basis, rows)
                }
                None => Ok(None),
            };
            basis.truncate(blen);
            st.pairs = pairs;
            let res = res.map(|p| p.map(|p| deferred_lam(st, &h, hyp.clone(), p)));
            tm.el.meta.pop_locals_to(len);
            res
        };
        let (a2, b2) = (a.clone(), b.clone());
        let mut pos = Some(pos);
        let mut neg = Some(neg);
        let mut kpos = |tm: &mut Self, st: &mut Omega, basis: &mut Vec<Fact>, rows: Vec<Row>| match pos.take() {
            Some(f) => f(tm, st, basis, rows),
            None => Ok(None),
        };
        let mut kneg = |tm: &mut Self, st: &mut Omega, basis: &mut Vec<Fact>, rows: Vec<Row>| match neg.take() {
            Some(f) => f(tm, st, basis, rows),
            None => Ok(None),
        };
        let mk_pos = |h: Expr| (a2.clone(), b2.clone(), h);
        let Some(p1) = branch(self, st, basis, &p, &mk_pos, &mut kpos)? else { return Ok(None) };
        let (a3, b3) = (a.clone(), b.clone());
        let mk_neg = |h: Expr| {
            (Expr::app(c0("Nat.succ"), b3.clone()), a3.clone(), Expr::apps(c0("Nat.lt_of_not_le"), [a3.clone(), b3.clone(), h]))
        };
        let Some(p2) = branch(self, st, basis, &np, &mk_neg, &mut kneg)? else { return Ok(None) };
        let inst = Expr::apps(c0("Nat.decLe"), [a.clone(), b.clone()]);
        Ok(Some(Expr::apps(
            Expr::cnst(Name::from("Decidable.byCases"), vec![Level::zero()]),
            [p, c0("False"), inst, p1, p2],
        )))
    }

    /// Step 3 for a variable `v` without an exact elimination: real
    /// shadow, then grey shadow splits, then the dark shadow.
    fn solve_inexact(&mut self, st: &mut Omega, basis: &mut Vec<Fact>, rows: Vec<Row>, v: usize) -> EResult<Option<Expr>> {
        let cheap = st.cheap;
        st.cheap = true;
        let real = match fm_step(&rows, v) {
            Some(real) => self.solve(st, basis, real),
            None => Ok(None),
        };
        st.cheap = cheap;
        if let Some(p) = real? {
            return Ok(Some(p));
        }
        if cheap {
            return Ok(None);
        }
        let m = rows.iter().map(|r| -r.at(v)).max().unwrap_or(0);
        let lowers: Vec<(Vec<i128>, i128, i128)> = rows
            .iter()
            .filter(|r| r.at(v) > 0)
            .filter_map(|r| {
                let b = r.at(v);
                let k = (m * b - m - b).div_euclid(m);
                (k >= 0).then(|| (r.coef.clone(), r.c, k))
            })
            .collect();
        self.grey(st, basis, rows, v, &lowers)
    }

    /// For each lower bound `w ≥ 0` with its `K`: `w = 0`, ..., `w = K`,
    /// else `w ≥ K + 1` and on to the next; finally the dark shadow.
    fn grey(
        &mut self,
        st: &mut Omega,
        basis: &mut Vec<Fact>,
        rows: Vec<Row>,
        v: usize,
        lowers: &[(Vec<i128>, i128, i128)],
    ) -> EResult<Option<Expr>> {
        let Some(((coef, c, k), rest)) = lowers.split_first() else {
            let Some(dark) = fm_step(&rows, v) else { return Ok(None) };
            return self.solve(st, basis, dark);
        };
        // `w ≤ K` is `K - w ≥ 0`.
        let neg: Vec<i128> = coef.iter().map(|x| -x).collect();
        let (coef, c, k) = (coef.clone(), *c, *k);
        self.omega_by_cases(
            st,
            basis,
            rows,
            &neg,
            k - c,
            |tm, st, basis, rows| {
                // `w ∈ [0, K]`: split on its value.
                let mut wc = coef.clone();
                wc.resize(st.norm.atoms.len(), 0);
                tm.split_values_shift(st, basis, rows, &wc, c, k)
            },
            |tm, st, basis, rows| tm.grey(st, basis, rows, v, rest),
        )
    }

    /// [`Self::split_values`] for `w = Σ coef·x + c` with `w ∈ [0, K]`.
    fn split_values_shift(
        &mut self,
        st: &mut Omega,
        basis: &mut Vec<Fact>,
        rows: Vec<Row>,
        coef: &[i128],
        c: i128,
        k: i128,
    ) -> EResult<Option<Expr>> {
        // `Σ coef·x ∈ [-c, K - c]`.
        self.split_values(st, basis, rows, coef, -c, k - c)
    }
}

/// `fun h : ty => body` with `h` left free in `body`; [`close_deferred`]
/// binds it.
fn deferred_lam(st: &mut Omega, h: &Expr, ty: Expr, body: Expr) -> Expr {
    let lam = Expr::lam(Name::from("h✝"), BinderInfo::Default, ty, body);
    if let Some(fv) = h.as_fvar() {
        st.binders.insert(lam.ptr_id(), fv);
    }
    lam
}

/// Replace the hypotheses of deferred lambdas by bound variables, in one
/// pass (abstracting at every case split would traverse the subproofs
/// once per enclosing split).
fn close_deferred(e: &Expr, binders: &HashMap<usize, FVarId>) -> Expr {
    fn go(
        e: &Expr,
        depth: u32,
        stack: &mut Vec<(FVarId, u32)>,
        b: &HashMap<usize, FVarId>,
        cache: &mut HashMap<(usize, u32), Expr>,
    ) -> Expr {
        if !e.has_fvar() {
            return e.clone();
        }
        let key = (e.ptr_id(), depth);
        let shared = e.is_shared();
        if shared && let Some(r) = cache.get(&key) {
            return r.clone();
        }
        let r = match e.kind() {
            ExprKind::FVar(id) => match stack.iter().rev().find(|(x, _)| x == id) {
                Some((_, lvl)) => Expr::bvar(depth - lvl - 1),
                None => e.clone(),
            },
            ExprKind::App(f, a) => Expr::app(go(f, depth, stack, b, cache), go(a, depth, stack, b, cache)),
            ExprKind::Lam(n, bi, t, body) | ExprKind::Pi(n, bi, t, body) => {
                let t2 = go(t, depth, stack, b, cache);
                let bound = if e.is_lambda() { b.get(&e.ptr_id()).copied() } else { None };
                if let Some(fv) = bound {
                    stack.push((fv, depth));
                }
                let b2 = go(body, depth + 1, stack, b, cache);
                if bound.is_some() {
                    stack.pop();
                }
                if e.is_lambda() { Expr::lam(n.clone(), *bi, t2, b2) } else { Expr::pi(n.clone(), *bi, t2, b2) }
            }
            ExprKind::Let(n, t, v, body) => {
                let t2 = go(t, depth, stack, b, cache);
                let v2 = go(v, depth, stack, b, cache);
                let b2 = go(body, depth + 1, stack, b, cache);
                Expr::let_(n.clone(), t2, v2, b2)
            }
            ExprKind::Proj(s, i, x) => Expr::proj(s.clone(), *i, go(x, depth, stack, b, cache)),
            _ => e.clone(),
        };
        if shared {
            cache.insert(key, r.clone());
        }
        r
    }
    if binders.is_empty() {
        return e.clone();
    }
    go(e, 0, &mut Vec::new(), binders, &mut HashMap::new())
}

/// Eliminate `v` (coefficient `±1` in the equality `rows[i]`, whose
/// negation is `rows[j]`) from every other row.
fn eliminate_with_eq(rows: &[Row], i: usize, j: usize, v: usize) -> Option<Vec<Row>> {
    let mut out = Vec::new();
    for (k, r) in rows.iter().enumerate() {
        if k == i || k == j {
            continue;
        }
        let a = r.at(v);
        if a == 0 {
            out.push(r.clone());
            continue;
        }
        // Use the side whose `v` coefficient has the opposite sign.
        let e = if rows[i].at(v) * a < 0 { &rows[i] } else { &rows[j] };
        out.push(r.comb(1, e, a.abs())?);
    }
    Some(out)
}

/// One Fourier–Motzkin step on `v`.
fn fm_step(rows: &[Row], v: usize) -> Option<Vec<Row>> {
    let mut next: Vec<Row> = rows.iter().filter(|r| r.at(v) == 0).cloned().collect();
    let pos: Vec<&Row> = rows.iter().filter(|r| r.at(v) > 0).collect();
    let neg: Vec<&Row> = rows.iter().filter(|r| r.at(v) < 0).collect();
    for p in &pos {
        for n in &neg {
            next.push(p.resolve(n, v)?);
            if next.len() > MAX_ROWS {
                return None;
            }
        }
    }
    Some(next)
}
