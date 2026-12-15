//! `ring` and `ring_nf`: equalities of commutative (semi)ring expressions
//! over `Nat` and `Int`.
//!
//! **Normal form.** A polynomial is a sum of monomials `c * M` with
//! `c > 0` a numeral and `M` a right-nested product `x₁ * (x₂ * …)` of
//! atoms in a fixed order (with repetition for powers), in the canonical
//! linear form of [`crate::linnorm`] — the monomials `M` are the atoms of
//! the linear normalizer, so sums are merged by the same proof-producing
//! code as in `omega`. Products are expanded by distributivity:
//! `(s + A) * B = s * B + A * B` (`Nat.right_distrib`),
//! `s * (t + B) = s * t + s * B` (`Nat.left_distrib`),
//! `(c * M) * (d * N) = (c * d) * (M * N)` (`Nat.mul_mul_mul_comm`), and
//! `M * N` is sorted with `Nat.mul_assoc`, `Nat.mul_comm` and
//! `Nat.mul_left_comm`. `x ^ k` for a numeral `k` unfolds definitionally to
//! `x ^ (k-1) * x`; numeral arithmetic is left to the kernel. Every other
//! subterm (including `-`, `/`, `%` on `Nat`) is an atom.
//!
//! **`Int`.** An `Int` equation is first turned into a `Nat` equation by
//! the translation of [`crate::omega_int`]: every atom is a difference
//! `subNatNat p n`, and `+`, `-`, `*`, negation and `=` on differences
//! become `Nat` polynomial identities (`Int.subNatNat_mul`,
//! `Int.subNatNat_eq_iff`, ...). A polynomial identity holds over `Int`
//! iff the translated one holds over `Nat`, so `ring` is complete for
//! commutative ring identities over `Int` (and semiring identities over
//! `Nat`).
//!
//! `ring` closes `a = b` when both sides have the same normal form;
//! `ring_nf` rewrites both sides of a `Nat` relation (`=`, `≤`, `<`, `≠`)
//! to their normal forms (closing the goal if it becomes `a = a`).

use crate::linnorm::{Lin, Normalizer, Normed, add, cong_add, cong_mul, lit, mul, nat, nat_lit_value, refl, symm, trans};
use crate::tacm::{TacM, c0, err};
use elab::EResult;
use kernel::expr::MVarId;
use kernel::{Expr, Level, Name};
use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};
use std::collections::HashMap;

fn lem(n: &str, args: &[&Expr]) -> Expr {
    Expr::apps(c0(n), args.iter().map(|e| (*e).clone()))
}

fn app_args(e: &Expr, n: &str, k: usize) -> Option<Vec<Expr>> {
    let (f, args) = e.get_app_fn_args();
    (f.is_const_named(&Name::from_dotted(n)) && args.len() == k).then(|| args.to_vec())
}

/// `congrArg (fun x => k * x) p : k * a = k * b`.
fn cong_left_mul(k: &Expr, a: &Expr, b: &Expr, p: Option<Expr>) -> Option<Expr> {
    cong_mul(k, k, a, b, None, p)
}

/// The polynomial normalizer.
#[derive(Default)]
pub struct Ring {
    pub norm: Normalizer,
    /// The atoms of the monomials.
    base: Vec<Expr>,
    /// For each atom of `norm`: its monomial (sorted base atom indices).
    monos: HashMap<usize, Vec<usize>>,
}

impl Ring {
    fn base_atom(&mut self, e: &Expr) -> usize {
        if let Some(i) = self.base.iter().position(|a| a == e) {
            return i;
        }
        self.base.push(e.clone());
        self.base.len() - 1
    }

    fn mono_expr(&self, m: &[usize]) -> Expr {
        let mut acc = self.base[m[m.len() - 1]].clone();
        for i in m[..m.len() - 1].iter().rev() {
            acc = mul(self.base[*i].clone(), acc);
        }
        acc
    }

    /// The linear-normalizer atom of a monomial.
    fn mono_atom(&mut self, m: &[usize]) -> usize {
        let e = self.mono_expr(m);
        let i = self.norm.atom(&e);
        self.monos.insert(i, m.to_vec());
        i
    }

    fn mono_of(&self, i: usize) -> Vec<usize> {
        self.monos.get(&i).cloned().unwrap_or_default()
    }

    /// `M * N = MN` for sorted monomials.
    fn mono_mul(&self, m: &[usize], n: &[usize]) -> (Vec<usize>, Option<Expr>) {
        let (x, m1) = (m[0], &m[1..]);
        let (y, n1) = (n[0], &n[1..]);
        let (em, en) = (self.mono_expr(m), self.mono_expr(n));
        if x <= y {
            if m1.is_empty() {
                let mut r = vec![x];
                r.extend_from_slice(n);
                return (r, None);
            }
            // (x * M') * N = x * (M' * N)
            let (ex, em1) = (self.base[x].clone(), self.mono_expr(m1));
            let p1 = lem("Nat.mul_assoc", &[&ex, &em1, &en]);
            let (r, p) = self.mono_mul(m1, n);
            let er = self.mono_expr(&r);
            let mid = mul(ex.clone(), mul(em1, en.clone()));
            let mut out = vec![x];
            out.extend(r);
            let fin = self.mono_expr(&out);
            let p2 = cong_left_mul(&ex, &mid_arg(&mid), &er, p);
            (out, trans(&mul(em, en), &mid, &fin, Some(p1), p2))
        } else if n1.is_empty() {
            // M * y = y * M
            let mut out = vec![y];
            out.extend_from_slice(m);
            (out, Some(lem("Nat.mul_comm", &[&em, &en])))
        } else {
            // M * (y * N') = y * (M * N')
            let (ey, en1) = (self.base[y].clone(), self.mono_expr(n1));
            let p1 = lem("Nat.mul_left_comm", &[&em, &ey, &en1]);
            let (r, p) = self.mono_mul(m, n1);
            let er = self.mono_expr(&r);
            let mid = mul(ey.clone(), mul(em.clone(), en1));
            let mut out = vec![y];
            out.extend(r);
            let fin = self.mono_expr(&out);
            let p2 = cong_left_mul(&ey, &mid_arg(&mid), &er, p);
            (out, trans(&mul(em, en), &mid, &fin, Some(p1), p2))
        }
    }

    /// `(c * M) * B = R` for a canonical `B` (`lb`).
    fn mul_mono(&mut self, c: &BigUint, mi: usize, lb: &Lin) -> Normed {
        let s = mul(lit(c), self.norm.atoms[mi].clone());
        let b = self.norm.canon(lb);
        let sb = mul(s.clone(), b.clone());
        let Some((j, d)) = lb.mons.first().cloned() else {
            // s * k = k * s, and `s ≡ s + 0`.
            let one = Lin { mons: vec![(mi, c.clone())], k: BigUint::zero() };
            let r = self.norm.scale(&lb.k, &one);
            let p1 = lem("Nat.mul_comm", &[&s, &b]);
            let mid = mul(b.clone(), s.clone());
            return Normed { lin: r.lin, e: r.e.clone(), pf: trans(&sb, &mid, &r.e, Some(p1), r.pf) };
        };
        // s * (t + B') = s * t + s * B'
        let t = mul(lit(&d), self.norm.atoms[j].clone());
        let tail = Lin { mons: lb.mons[1..].to_vec(), k: lb.k.clone() };
        let eb1 = self.norm.canon(&tail);
        let p1 = lem("Nat.left_distrib", &[&s, &t, &eb1]);
        let mid = add(mul(s.clone(), t.clone()), mul(s.clone(), eb1.clone()));
        // s * t = (c * d) * (M * N) = cd * MN
        let (m, n) = (self.mono_of(mi), self.mono_of(j));
        let (mn, pmn) = self.mono_mul(&m, &n);
        let k = self.mono_atom(&mn);
        let cd = c * &d;
        let (em, en) = (self.norm.atoms[mi].clone(), self.norm.atoms[j].clone());
        let emn = self.norm.atoms[k].clone();
        let st_lin = Lin { mons: vec![(k, cd.clone())], k: BigUint::zero() };
        let st_e = self.norm.canon(&st_lin);
        let q1 = lem("Nat.mul_mul_mul_comm", &[&lit(c), &em, &lit(&d), &en]);
        let cdl = mul(lit(c), lit(&d));
        let q2 = cong_left_mul(&cdl, &mul(em, en), &emn, pmn);
        let st = mul(s.clone(), t.clone());
        let mid2 = mul(cdl.clone(), mul(self.norm.atoms[mi].clone(), self.norm.atoms[j].clone()));
        let pst = trans(&st, &mid2, &st_e, Some(q1), q2);
        let rest = self.mul_mono(c, mi, &tail);
        let p2 = cong_add(&st, &st_e, &mul(s.clone(), eb1), &rest.e, pst, rest.pf.clone());
        let merged = self.norm.merge(&st_lin, &rest.lin);
        let mid3 = add(st_e, rest.e.clone());
        let pf = trans(&sb, &mid, &merged.e, Some(p1), trans(&mid, &mid3, &merged.e, p2, merged.pf));
        Normed { lin: merged.lin, e: merged.e, pf }
    }

    /// `A * B = R` for canonical `A`, `B`.
    fn mul_poly(&mut self, la: &Lin, lb: &Lin) -> Normed {
        let a = self.norm.canon(la);
        let b = self.norm.canon(lb);
        let ab = mul(a.clone(), b.clone());
        if la.mons.is_empty() {
            return self.norm.scale(&la.k, lb);
        }
        if lb.mons.is_empty() {
            let s = self.norm.scale(&lb.k, la);
            let mid = mul(b.clone(), a.clone());
            let pc = lem("Nat.mul_comm", &[&a, &b]);
            return Normed { lin: s.lin, e: s.e.clone(), pf: trans(&ab, &mid, &s.e, Some(pc), s.pf) };
        }
        // (s + A') * B = s * B + A' * B
        let (i, c) = la.mons[0].clone();
        let s = mul(lit(&c), self.norm.atoms[i].clone());
        let tail = Lin { mons: la.mons[1..].to_vec(), k: la.k.clone() };
        let ea1 = self.norm.canon(&tail);
        let p1 = lem("Nat.right_distrib", &[&s, &ea1, &b]);
        let mid = add(mul(s.clone(), b.clone()), mul(ea1.clone(), b.clone()));
        let r1 = self.mul_mono(&c, i, lb);
        let r2 = self.mul_poly(&tail, lb);
        let p2 = cong_add(&mul(s, b.clone()), &r1.e, &mul(ea1, b), &r2.e, r1.pf.clone(), r2.pf.clone());
        let merged = self.norm.merge(&r1.lin, &r2.lin);
        let mid2 = add(r1.e.clone(), r2.e.clone());
        let pf = trans(&ab, &mid, &merged.e, Some(p1), trans(&mid, &mid2, &merged.e, p2, merged.pf));
        Normed { lin: merged.lin, e: merged.e, pf }
    }

    /// Normalize a `Nat` expression (in the primitive forms of
    /// [`crate::canon`]).
    pub fn rnorm(&mut self, e: &Expr) -> Normed {
        if nat_lit_value(e).is_some() {
            return self.norm.norm(e);
        }
        if let Some(args) = app_args(e, "Nat.add", 2) {
            let a = self.rnorm(&args[0]);
            let b = self.rnorm(&args[1]);
            let p1 = cong_add(&args[0], &a.e, &args[1], &b.e, a.pf.clone(), b.pf.clone());
            let mid = add(a.e.clone(), b.e.clone());
            let m = self.norm.merge(&a.lin, &b.lin);
            return Normed { lin: m.lin, e: m.e.clone(), pf: trans(e, &mid, &m.e, p1, m.pf) };
        }
        if let Some(args) = app_args(e, "Nat.succ", 1) {
            return self.rnorm(&add(args[0].clone(), lit(&BigUint::one())));
        }
        if let Some(args) = app_args(e, "Nat.mul", 2) {
            let a = self.rnorm(&args[0]);
            let b = self.rnorm(&args[1]);
            let p1 = cong_mul(&args[0], &a.e, &args[1], &b.e, a.pf.clone(), b.pf.clone());
            let mid = mul(a.e.clone(), b.e.clone());
            let m = self.mul_poly(&a.lin, &b.lin);
            return Normed { lin: m.lin, e: m.e.clone(), pf: trans(e, &mid, &m.e, p1, m.pf) };
        }
        if let Some(args) = app_args(e, "Nat.pow", 2)
            && let Some(k) = nat_lit_value(&args[1]).and_then(|k| k.to_u32())
            && k <= 64
        {
            // `x ^ (k+1) ≡ x ^ k * x`, `x ^ 0 ≡ 1`.
            let unfolded = if k == 0 {
                lit(&BigUint::one())
            } else {
                mul(Expr::apps(c0("Nat.pow"), [args[0].clone(), lit(&BigUint::from(k - 1))]), args[0].clone())
            };
            let r = self.rnorm(&unfolded);
            return Normed { lin: r.lin, e: r.e, pf: r.pf };
        }
        // An atom: a monomial of degree one.
        let b = self.base_atom(e);
        let i = self.mono_atom(&[b]);
        let _ = i;
        self.norm.norm(e)
    }

    /// The readable form of a normal form: `x * y + 2 * z + 3`, with
    /// `1 * M` as `M` and no `+ 0`, in the standard instance forms.
    fn pretty(&self, l: &Lin) -> Expr {
        let mut terms: Vec<Expr> = Vec::new();
        for (i, c) in &l.mons {
            let m = self.norm.atoms[*i].clone();
            terms.push(if c.is_one() { m } else { mul(lit(c), m) });
        }
        if !l.k.is_zero() || terms.is_empty() {
            terms.push(lit(&l.k));
        }
        let mut acc = terms.remove(0);
        for t in terms {
            acc = add(acc, t);
        }
        acc
    }
}

fn mid_arg(e: &Expr) -> Expr {
    // `x * A` ↦ `A`
    let (_, args) = e.get_app_fn_args();
    args[1].clone()
}

/// `@HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) a b` etc. for the
/// primitive operations (definitionally equal), and `OfNat` numerals.
fn surface(e: &Expr) -> Expr {
    let lvl = || vec![Level::zero()];
    let h = |cls: &str, inst: &str, base: &str, a: Expr, b: Expr| {
        let i = Expr::apps(Expr::cnst(Name::from_dotted(inst), lvl()), [nat(), c0(base)]);
        Expr::apps(Expr::cnst(Name::from_dotted(cls), vec![Level::zero(), Level::zero(), Level::zero()]), [nat(), nat(), nat(), i, a, b])
    };
    if let Some(k) = nat_lit_value(e) {
        let l = lit(&k);
        return Expr::apps(
            Expr::cnst(Name::from_dotted("OfNat.ofNat"), lvl()),
            [nat(), l.clone(), Expr::app(c0("instOfNatNat"), l)],
        );
    }
    if let Some(a) = app_args(e, "Nat.add", 2) {
        return h("HAdd.hAdd", "instHAdd", "instAddNat", surface(&a[0]), surface(&a[1]));
    }
    if let Some(a) = app_args(e, "Nat.mul", 2) {
        return h("HMul.hMul", "instHMul", "instMulNat", surface(&a[0]), surface(&a[1]));
    }
    e.clone()
}

impl<'e, 'a> TacM<'e, 'a> {
    /// `ring`: close `a = b` (over `Nat` or `Int`).
    pub fn ring(&mut self, g: MVarId, nf: bool) -> EResult<()> {
        for c in ["Nat.mul_left_comm", "Nat.mul_mul_mul_comm", "Nat.right_distrib", "Nat.left_distrib"] {
            if !self.has_const(c) {
                return err(self.span, format!("ring: the Prelude lemma `{c}` is missing"));
            }
        }
        let t = self.goal_type(g)?;
        let t = self.instantiate(&t);
        let is_int_eq = app_args(&t, "Eq", 3).is_some_and(|a| a[0].is_const_named(&Name::from("Int")));
        let g = if is_int_eq {
            if nf {
                return err(self.span, "ring_nf: only `Nat` goals are supported (use `ring` to close `Int` equations)");
            }
            // Only the equation itself matters.
            let lctx = self.goal_lctx(g)?;
            let tag = self.goal_tag(g);
            let ng = self.mk_goal(lctx, t.clone(), tag);
            let hyps: Vec<_> = self.hyps(ng)?.iter().map(|d| d.fvar).collect();
            let mut ng2 = ng;
            for x in hyps.into_iter().rev() {
                ng2 = self.try_clear(ng2, x);
            }
            self.assign(g, Expr::mvar(ng));
            let Some(ng3) = self.omega_int_preprocess(ng2)? else {
                self.replace_main(vec![]);
                return Ok(());
            };
            self.omega_intros(ng3)?
        } else {
            g
        };
        let t = self.goal_type(g)?;
        let t = crate::canon::canon(&self.instantiate(&t));
        let (f, args) = t.get_app_fn_args();
        let rel = f.as_const().map(|(n, _)| n.to_string()).unwrap_or_default();
        let ok = match (rel.as_str(), args.len()) {
            ("Eq", 3) => self.in_goal(g, |tm| Ok(tm.whnf(&args[0]).is_const_named(&Name::from("Nat"))))?,
            ("Nat.le" | "Nat.lt", 2) => nf,
            ("Ne", 3) => nf && self.in_goal(g, |tm| Ok(tm.whnf(&args[0]).is_const_named(&Name::from("Nat"))))?,
            _ => false,
        };
        if !ok {
            let p = self.pp_g(g, &t);
            return err(self.span, format!("ring failed: the goal is not an equation over Nat or Int\n  {p}"));
        }
        let (a, b) = (args[args.len() - 2].clone(), args[args.len() - 1].clone());
        let mut r = Ring::default();
        let na = r.rnorm(&a);
        let nb = r.rnorm(&b);
        if rel == "Eq" && na.lin == nb.lin {
            let back = nb.pf.clone().map(|p| symm(&b, &nb.e, p));
            let pf = trans(&a, &na.e, &b, na.pf.clone(), back).unwrap_or_else(|| refl(&a));
            self.assign(g, pf);
            self.replace_main(vec![]);
            return Ok(());
        }
        if !nf {
            let (pa, pb) = (self.pp_g(g, &surface(&r.pretty(&na.lin))), self.pp_g(g, &surface(&r.pretty(&nb.lin))));
            return err(self.span, format!("ring failed: the normal forms differ\n  {pa}\n  ≠ {pb}"));
        }
        // ring_nf: rewrite both sides to their readable normal forms.
        let (ra, rb) = (surface(&r.pretty(&na.lin)), surface(&r.pretty(&nb.lin)));
        let pa = self.side_eq(&mut r, &a, &na, &ra);
        let pb = self.side_eq(&mut r, &b, &nb, &rb);
        let head = Expr::apps(f.clone(), args[..args.len() - 2].iter().cloned());
        let new_t = Expr::apps(head.clone(), [ra.clone(), rb.clone()]);
        if new_t == t {
            return err(self.span, "ring_nf failed to make progress");
        }
        // `R a b = R a' b'` by congruence.
        let np = Expr::arrow(nat(), Expr::prop());
        let one = Level::one();
        let c1 = Expr::apps(
            Expr::cnst(Name::from("congrArg"), vec![one.clone(), one.clone()]),
            [nat(), np, a.clone(), ra.clone(), head.clone(), pa],
        );
        let eq = Expr::apps(
            Expr::cnst(Name::from("congr"), vec![one.clone(), one]),
            [nat(), Expr::prop(), Expr::app(head.clone(), a.clone()), Expr::app(head, ra), b.clone(), rb, c1, pb],
        );
        let lctx = self.goal_lctx(g)?;
        let tag = self.goal_tag(g);
        let ng = self.mk_goal(lctx, new_t.clone(), tag);
        self.assign(
            g,
            Expr::apps(Expr::cnst(Name::from("Eq.mpr"), vec![Level::zero()]), [t.clone(), new_t, eq, Expr::mvar(ng)]),
        );
        // Close `x = x`.
        if self.try_close_rfl(ng)? {
            self.replace_main(vec![]);
        } else {
            self.replace_main(vec![ng]);
        }
        Ok(())
    }

    /// `side = pretty` from `side = canonical` and `pretty = canonical`.
    fn side_eq(&mut self, r: &mut Ring, side: &Expr, n: &Normed, pretty: &Expr) -> Expr {
        let np = r.rnorm(&crate::canon::canon(pretty));
        let back = np.pf.map(|p| symm(pretty, &np.e, p));
        trans(side, &n.e, pretty, n.pf.clone(), back).unwrap_or_else(|| refl(side))
    }

    fn try_close_rfl(&mut self, g: MVarId) -> EResult<bool> {
        let t = self.goal_type(g)?;
        let t = self.instantiate(&t);
        if let Some(a) = app_args(&t, "Eq", 3)
            && a[1] == a[2]
        {
            let l = Expr::apps(Expr::cnst(Name::from("Eq.refl"), vec![Level::one()]), [a[0].clone(), a[1].clone()]);
            self.assign(g, l);
            return Ok(true);
        }
        Ok(false)
    }
}
