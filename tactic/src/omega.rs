//! `omega`: linear arithmetic over `Nat`.
//!
//! **Approach** (a proof-producing Fourier–Motzkin procedure; Lean's
//! `omega` uses the omega test with a reflected certificate checker, which
//! we do not have):
//! 1. *Preprocessing.* Leading `∀`/`→` of the goal are introduced; a goal
//!    other than `False` is negated with `Decidable.by_contra` (the goal
//!    must be decidable — all linear propositions are, via `Nat.decLe`
//!    etc.). Every hypothesis is then classified: `a ≤ b`, `a < b`
//!    (definitionally `a + 1 ≤ b`), `a ≥ b`, `a > b` and `a = b` become
//!    facts `L ≤ R` (equalities give two); `¬(a ≤ b)`, `¬(a < b)` use
//!    `Nat.lt_of_not_le`/`Nat.le_of_not_lt`; `a ≠ b` becomes
//!    `a < b ∨ b < a`; `∧` is split; `∨`, `→`, `↔`, `¬(p ∧ q)` and
//!    `¬(p → q)` are case-split (with `Or.elim` / `Decidable.byCases`).
//!    Case splits are deferred until the facts without them fail.
//! 2. *Linear forms.* Both sides are normalized ([`crate::linnorm`]); every
//!    atom `x` also contributes the fact `0 ≤ x` (`Nat.zero_le`).
//! 3. *Fourier–Motzkin* over the rationals, tracking for each derived row
//!    the non-negative integer multipliers of the original facts. A row
//!    `0 ≤ c` with `c < 0` yields multipliers `mⱼ` such that
//!    `Σ mⱼ·Lⱼ` and `Σ mⱼ·Rⱼ` have the same atom coefficients and constants
//!    `kL > kR`.
//! 4. *Proof.* `Nat.mul_le_mul_left` and `Nat.add_le_add` give
//!    `Σ mⱼ·Lⱼ ≤ Σ mⱼ·Rⱼ`; both sides are rewritten to their canonical forms
//!    `P + kL ≤ P + kR` (`Eq.mp` with the normalizer's proofs);
//!    `Nat.le_of_add_le_add_left` cancels the monomials of `P`; and
//!    `Nat.not_le_of_ble_eq_false kL kR (Eq.refl false)` refutes `kL ≤ kR`
//!    by kernel evaluation.
//!
//! Gaps: FM is complete for the rationals only — problems needing integer
//! reasoning (`2 * x = 1`, parity, the "dark shadow") are not proved;
//! `-`, `/`, `%` and non-linear products are treated as atoms.

use crate::linnorm::{Lin, Normalizer, add, mul, nat};
use crate::tacm::{TacM, c0, err};
use elab::EResult;
use kernel::expr::MVarId;
use kernel::{BinderInfo, Expr, ExprKind, Level, Name};
use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};

const MAX_ROWS: usize = 4000;
const MAX_SPLITS: usize = 64;

/// A fact `l ≤ r` with its proof.
#[derive(Clone, Debug)]
struct Fact {
    l: Expr,
    r: Expr,
    pf: Expr,
    ll: Lin,
    lr: Lin,
}

/// The facts of one branch, plus opaque propositions and negations.
#[derive(Clone, Debug, Default)]
struct Ctx {
    facts: Vec<Fact>,
    /// Subtraction atoms `a - b` whose case split has been queued.
    subs: Vec<Expr>,
    props: Vec<(Expr, Expr)>,
    nprops: Vec<(Expr, Expr)>,
}

#[derive(Clone, Debug)]
struct Row {
    /// Coefficients by atom: `Σ coef·x + c ≥ 0`.
    coef: Vec<i128>,
    c: i128,
    mult: Vec<i128>,
}

/// Extra hypotheses of a branch, from the branch's new local.
type Extra<'x, T> = dyn FnMut(&mut T, &Expr) -> Vec<(Expr, Expr)> + 'x;

/// A deferred case split.
#[derive(Clone, Debug)]
enum Split {
    /// `pf : p ∨ q`.
    Or(Expr, Expr, Expr),
    /// Decide `p`: `pos(hp)` / `neg(hn)` facts are pushed by `then`.
    ByCases(Expr, SplitK, Expr),
}

/// What to do in each branch of a `ByCases` split on `p` (the extra
/// expression is the original hypothesis proof).
#[derive(Clone, Debug)]
enum SplitK {
    /// `pf : p → q`: `hp ⊢ q := pf hp`, `hn ⊢ ¬p := hn`.
    Imp(Expr),
    /// `pf : ¬(p ∧ q)`: `hp ⊢ ¬q := fun h => pf ⟨hp, h⟩`, `hn ⊢ ¬p`.
    NotAnd(Expr),
    /// `pf : ¬(p → q)`: `hp ⊢ ¬q := fun h => pf (fun _ => h)`, `hn ⊢ False := pf (fun h => absurd h hn)`.
    NotImp(Expr),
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

fn eq_parts(e: &Expr) -> Option<(Expr, Expr, Expr)> {
    let (f, args) = e.get_app_fn_args();
    if f.is_const_named(&Name::from("Eq")) && args.len() == 3 {
        Some((args[0].clone(), args[1].clone(), args[2].clone()))
    } else {
        None
    }
}

fn app2(e: &Expr, n: &str) -> Option<(Expr, Expr)> {
    let (f, args) = e.get_app_fn_args();
    if f.is_const_named(&Name::from(n)) && args.len() == 2 {
        Some((args[0].clone(), args[1].clone()))
    } else {
        None
    }
}

fn app1(e: &Expr, n: &str) -> Option<Expr> {
    let (f, args) = e.get_app_fn_args();
    if f.is_const_named(&Name::from(n)) && args.len() == 1 { Some(args[0].clone()) } else { None }
}

fn succ(e: Expr) -> Expr {
    Expr::app(c0("Nat.succ"), e)
}

fn le(a: Expr, b: Expr) -> Expr {
    Expr::apps(c0("Nat.le"), [a, b])
}

struct Omega {
    norm: Normalizer,
    splits_done: usize,
}

impl<'e, 'a> TacM<'e, 'a> {
    pub fn omega(&mut self, g: MVarId) -> EResult<()> {
        for c in [
            "Nat.le_of_eq",
            "Nat.lt_of_not_le",
            "Nat.le_of_not_lt",
            "Nat.lt_or_gt_of_ne",
            "Nat.mul_le_mul_left",
            "Nat.add_le_add",
            "Nat.le_of_add_le_add_left",
            "Nat.not_le_of_ble_eq_false",
            "Nat.add_add_add_comm",
            "Nat.right_distrib",
            "Nat.left_distrib",
            "Nat.mul_assoc",
            "Nat.one_mul",
            "Decidable.by_contra",
            "Decidable.byCases",
        ] {
            if !self.has_const(c) {
                return err(self.span, format!("omega: the Prelude lemma `{c}` is missing"));
            }
        }
        // Introduce leading binders; with the `Int` library loaded, turn
        // `Int` facts into `Nat` facts first (`omega_int`).
        let g = self.omega_intros(g)?;
        let Some(g) = self.omega_int_preprocess(g)? else { return Ok(()) };
        let g = self.omega_intros(g)?;
        let target = self.goal_type(g)?;
        let target = self.instantiate(&target);
        let lctx = self.goal_lctx(g)?;
        let hyps = self.hyps(g)?;
        let pf = self.in_lctx(lctx, |tm| {
            let mut st = Omega { norm: Normalizer::default(), splits_done: 0 };
            let mut pending: Vec<(Expr, Expr)> = Vec::new();
            for d in &hyps {
                if d.is_let() {
                    continue;
                }
                let ty = tm.instantiate(&d.ty);
                if tm.is_prop(&ty) {
                    pending.push((ty, Expr::fvar(d.fvar)));
                }
            }
            if target.is_const_named(&Name::from("False")) {
                return tm.omega_refute(&mut st, Ctx::default(), pending);
            }
            // by_contra
            let dty = Expr::app(c0("Decidable"), target.clone());
            let mut steps = 0;
            let Some(inst) = tm.el.synth_instance(&dty, 0, &mut steps) else {
                let p = tm.el.pp(&target);
                return err(tm.span, format!("omega: the goal is not a linear arithmetic fact over Nat\n  {p}"));
            };
            let inst = tm.instantiate(&inst);
            let not_t = Expr::app(c0("Not"), target.clone());
            let len = tm.el.meta.num_locals();
            let h = tm.el.meta.push_local(Name::from("h✝"), BinderInfo::Default, not_t.clone());
            pending.push((not_t, h.clone()));
            let r = tm.omega_refute(&mut st, Ctx::default(), pending);
            let r = r.and_then(|p| tm.el.meta.mk_lambda_fvars(&[h], &p).map_err(|e| tm.el.merr(tm.span, e)));
            tm.el.meta.pop_locals_to(len);
            let body = r?;
            Ok(Expr::apps(c0("Decidable.by_contra"), [target.clone(), inst, body]))
        })?;
        self.assign(g, pf);
        Ok(())
    }

    /// Introduce the leading `∀`/`→`/`¬` binders of the goal.
    fn omega_intros(&mut self, g: MVarId) -> EResult<MVarId> {
        let mut g = g;
        loop {
            let t = self.goal_type(g)?;
            let t = self.instantiate(&t);
            let tw = if t.is_pi() { t.clone() } else { self.in_goal(g, |tm| Ok(tm.whnf_r(&t)))? };
            let is_not = app1(&t, "Not").is_some() || app2(&t, "Ne").is_some() || {
                let (f, a) = t.get_app_fn_args();
                f.is_const_named(&Name::from("Ne")) && a.len() == 3
            };
            if tw.is_pi() || is_not {
                let (_, ng) = self.intro1(g, None)?;
                g = ng;
            } else {
                break;
            }
        }
        Ok(g)
    }

    fn fact(&mut self, st: &mut Omega, l: Expr, r: Expr, pf: Expr) -> Fact {
        let ll = st.norm.norm(&l).lin;
        let lr = st.norm.norm(&r).lin;
        Fact { l, r, pf, ll, lr }
    }

    fn is_nat(&mut self, ty: &Expr) -> bool {
        let w = self.whnf(ty);
        w.is_const_named(&Name::from("Nat"))
    }

    /// Classify `p` (proved by `pf`): push facts, return a deferred split,
    /// or a direct proof of `False`.
    #[allow(clippy::too_many_arguments)]
    fn omega_classify(
        &mut self,
        st: &mut Omega,
        p: &Expr,
        pf: &Expr,
        cx: &mut Ctx,
        pending: &mut Vec<(Expr, Expr)>,
        splits: &mut Vec<Split>,
        unfold: bool,
    ) -> EResult<Option<Expr>> {
        let p = crate::canon::canon(&self.instantiate(p));
        if p.is_const_named(&Name::from("False")) {
            return Ok(Some(pf.clone()));
        }
        if p.is_const_named(&Name::from("True")) {
            return Ok(None);
        }
        if let Some((a, b)) = app2(&p, "Nat.le") {
            let f = self.fact(st, a, b, pf.clone());
            cx.facts.push(f);
            return Ok(None);
        }
        if let Some((a, b)) = app2(&p, "Nat.lt") {
            let f = self.fact(st, succ(a), b, pf.clone());
            cx.facts.push(f);
            return Ok(None);
        }
        if let Some((ty, a, b)) = eq_parts(&p) {
            if self.is_nat(&ty) {
                let f1 = self.fact(st, a.clone(), b.clone(), Expr::apps(c0("Nat.le_of_eq"), [a.clone(), b.clone(), pf.clone()]));
                let sy = crate::linnorm::symm(&a, &b, pf.clone());
                let f2 = self.fact(st, b.clone(), a.clone(), Expr::apps(c0("Nat.le_of_eq"), [b, a, sy]));
                cx.facts.push(f1);
                cx.facts.push(f2);
            }
            return Ok(None);
        }
        if let Some((x, y)) = app2(&p, "And") {
            pending.push((x.clone(), Expr::apps(c0("And.left"), [x.clone(), y.clone(), pf.clone()])));
            pending.push((y.clone(), Expr::apps(c0("And.right"), [x, y, pf.clone()])));
            return Ok(None);
        }
        if let Some((x, y)) = app2(&p, "Or") {
            splits.push(Split::Or(x, y, pf.clone()));
            return Ok(None);
        }
        if let Some((x, y)) = app2(&p, "Iff") {
            let imp1 = Expr::arrow(x.clone(), y.clone());
            let imp2 = Expr::arrow(y.clone(), x.clone());
            pending.push((imp1, Expr::apps(c0("Iff.mp"), [x.clone(), y.clone(), pf.clone()])));
            pending.push((imp2, Expr::apps(c0("Iff.mpr"), [x, y, pf.clone()])));
            return Ok(None);
        }
        // Negations.
        let neg = if let Some(x) = app1(&p, "Not") {
            Some(x)
        } else {
            let (f, args) = p.get_app_fn_args();
            if f.is_const_named(&Name::from("Ne")) && args.len() == 3 {
                let lv = f.as_const().map(|(_, l)| l.to_vec()).unwrap_or_default();
                Some(Expr::apps(Expr::cnst(Name::from("Eq"), lv), args.iter().cloned()))
            } else if let ExprKind::Pi(_, _, d, b) = p.kind()
                && !b.has_loose_bvars()
                && b.is_const_named(&Name::from("False"))
            {
                Some(d.clone())
            } else {
                None
            }
        };
        if let Some(x) = neg {
            return self.omega_neg(st, &x, pf, cx, pending, splits);
        }
        if let ExprKind::Pi(_, _, d, b) = p.kind()
            && !b.has_loose_bvars()
            && self.is_prop(d)
            && self.is_prop(b)
        {
            splits.push(Split::ByCases(d.clone(), SplitK::Imp(b.clone()), pf.clone()));
            return Ok(None);
        }
        if unfold {
            let w = self.whnf_r(&p);
            if w != p {
                return self.omega_classify(st, &w, pf, cx, pending, splits, false);
            }
        }
        // An opaque proposition: contradicts a known negation.
        for (q, npf) in &cx.nprops {
            if self.el.meta.is_def_eq_no_assign(q, &p).unwrap_or(false) {
                return Ok(Some(Expr::app(npf.clone(), pf.clone())));
            }
        }
        cx.props.push((p, pf.clone()));
        Ok(None)
    }

    fn omega_neg(
        &mut self,
        st: &mut Omega,
        x: &Expr,
        pf: &Expr,
        cx: &mut Ctx,
        pending: &mut Vec<(Expr, Expr)>,
        splits: &mut Vec<Split>,
    ) -> EResult<Option<Expr>> {
        let x = crate::canon::canon(&self.instantiate(x));
        if x.is_const_named(&Name::from("True")) {
            return Ok(Some(Expr::app(pf.clone(), c0("True.intro"))));
        }
        if let Some((a, b)) = app2(&x, "Nat.le") {
            // b < a, i.e. succ b ≤ a
            let f = self.fact(st, succ(b.clone()), a.clone(), Expr::apps(c0("Nat.lt_of_not_le"), [a, b, pf.clone()]));
            cx.facts.push(f);
            return Ok(None);
        }
        if let Some((a, b)) = app2(&x, "Nat.lt") {
            let f = self.fact(st, b.clone(), a.clone(), Expr::apps(c0("Nat.le_of_not_lt"), [a, b, pf.clone()]));
            cx.facts.push(f);
            return Ok(None);
        }
        if let Some((ty, a, b)) = eq_parts(&x) {
            if self.is_nat(&ty) {
                let lt = |u: &Expr, v: &Expr| Expr::apps(c0("Nat.lt"), [u.clone(), v.clone()]);
                splits.push(Split::Or(lt(&a, &b), lt(&b, &a), Expr::apps(c0("Nat.lt_or_gt_of_ne"), [a, b, pf.clone()])));
            }
            return Ok(None);
        }
        if let Some((y, z)) = app2(&x, "Or") {
            let ny = Expr::app(c0("Not"), y.clone());
            let nz = Expr::app(c0("Not"), z.clone());
            let h = Expr::bvar(0);
            let inl = Expr::apps(c0("Or.inl"), [y.clone(), z.clone(), h.clone()]);
            let inr = Expr::apps(c0("Or.inr"), [y.clone(), z.clone(), h]);
            pending.push((ny, Expr::lam(Name::from("h"), BinderInfo::Default, y.clone(), Expr::app(pf.clone(), inl))));
            pending.push((nz, Expr::lam(Name::from("h"), BinderInfo::Default, z.clone(), Expr::app(pf.clone(), inr))));
            return Ok(None);
        }
        if let Some((y, z)) = app2(&x, "And") {
            splits.push(Split::ByCases(y, SplitK::NotAnd(z), pf.clone()));
            return Ok(None);
        }
        if let Some(y) = app1(&x, "Not") {
            // ¬¬y: y by contradiction (if decidable).
            if let Some(inst) = self.decidable_inst(&y) {
                pending.push((y.clone(), Expr::apps(c0("Decidable.by_contra"), [y, inst, pf.clone()])));
            }
            return Ok(None);
        }
        if let ExprKind::Pi(_, _, d, b) = x.kind()
            && !b.has_loose_bvars()
            && self.is_prop(d)
            && self.is_prop(b)
        {
            if b.is_const_named(&Name::from("False")) {
                // ¬¬d
                if let Some(inst) = self.decidable_inst(d) {
                    pending.push((d.clone(), Expr::apps(c0("Decidable.by_contra"), [d.clone(), inst, pf.clone()])));
                }
                return Ok(None);
            }
            splits.push(Split::ByCases(d.clone(), SplitK::NotImp(b.clone()), pf.clone()));
            return Ok(None);
        }
        let (f, args) = x.get_app_fn_args();
        if f.is_const_named(&Name::from("Ne")) && args.len() == 3 {
            let lv = f.as_const().map(|(_, l)| l.to_vec()).unwrap_or_default();
            let e = Expr::apps(Expr::cnst(Name::from("Eq"), lv), args.iter().cloned());
            if let Some(inst) = self.decidable_inst(&e) {
                pending.push((e.clone(), Expr::apps(c0("Decidable.by_contra"), [e, inst, pf.clone()])));
            }
            return Ok(None);
        }
        let w = self.whnf_r(&x);
        if w != x {
            return self.omega_neg(st, &w, pf, cx, pending, splits);
        }
        for (q, ppf) in &cx.props {
            if self.el.meta.is_def_eq_no_assign(q, &x).unwrap_or(false) {
                return Ok(Some(Expr::app(pf.clone(), ppf.clone())));
            }
        }
        cx.nprops.push((x, pf.clone()));
        Ok(None)
    }

    fn decidable_inst(&mut self, p: &Expr) -> Option<Expr> {
        let dty = Expr::app(c0("Decidable"), p.clone());
        let mut steps = 0;
        let s = self.save();
        match self.el.synth_instance(&dty, 0, &mut steps) {
            Some(i) => Some(self.instantiate(&i)),
            None => {
                self.restore(&s);
                None
            }
        }
    }

    /// A proof of `False` from the facts and pending hypotheses.
    fn omega_refute(&mut self, st: &mut Omega, mut cx: Ctx, mut pending: Vec<(Expr, Expr)>) -> EResult<Expr> {
        let mut splits = Vec::new();
        loop {
            while let Some((p, pf)) = pending.pop() {
                if let Some(f) = self.omega_classify(st, &p, &pf, &mut cx, &mut pending, &mut splits, true)? {
                    return Ok(f);
                }
            }
            // Truncated subtraction `a - b`: split with `Nat.sub_cases a b`.
            let mut any = false;
            for x in st.norm.atoms.clone() {
                let (f, args) = x.get_app_fn_args();
                if f.is_const_named(&Name::from("Nat.sub")) && args.len() == 2 && !cx.subs.contains(&x) && self.has_const("Nat.sub_cases") {
                    cx.subs.push(x.clone());
                    let (a, b) = (args[0].clone(), args[1].clone());
                    let eq = |l: Expr, r: Expr| Expr::apps(Expr::cnst(Name::from("Eq"), vec![Level::one()]), [nat(), l, r]);
                    let and = |l: Expr, r: Expr| Expr::apps(c0("And"), [l, r]);
                    let left = and(le(b.clone(), a.clone()), eq(add(x.clone(), b.clone()), a.clone()));
                    let right = and(Expr::apps(c0("Nat.lt"), [a.clone(), b.clone()]), eq(x.clone(), crate::linnorm::lit(&BigUint::zero())));
                    splits.push(Split::Or(left, right, Expr::apps(c0("Nat.sub_cases"), [a, b])));
                    any = true;
                }
            }
            // `a / k` and `a % k` for a literal `k > 0`:
            // `k * (a / k) + a % k = a ∧ a % k < k` (`Nat.div_mod_facts`).
            for x in st.norm.atoms.clone() {
                let (f, args) = x.get_app_fn_args();
                let is_div = f.is_const_named(&Name::from("Nat.div"));
                if !(is_div || f.is_const_named(&Name::from("Nat.mod"))) || args.len() != 2 || !self.has_const("Nat.div_mod_facts") {
                    continue;
                }
                let Some(k) = crate::linnorm::nat_lit_value(&args[1]) else { continue };
                if k.is_zero() {
                    continue;
                }
                let (a, kl) = (args[0].clone(), crate::linnorm::lit(&k));
                let key = Expr::apps(c0("Nat.div"), [a.clone(), kl.clone()]);
                if cx.subs.contains(&key) {
                    continue;
                }
                cx.subs.push(key.clone());
                let _ = is_div;
                let md = Expr::apps(c0("Nat.mod"), [a.clone(), kl.clone()]);
                let eq = Expr::apps(
                    Expr::cnst(Name::from("Eq"), vec![Level::one()]),
                    [nat(), add(Expr::apps(c0("Nat.mul"), [kl.clone(), key]), md.clone()), a.clone()],
                );
                let lt = Expr::apps(c0("Nat.lt"), [md, kl.clone()]);
                let pos = Expr::apps(
                    c0("Nat.le_of_ble_eq_true"),
                    [crate::linnorm::lit(&BigUint::one()), kl.clone(), Expr::apps(Expr::cnst(Name::from_dotted("Eq.refl"), vec![Level::one()]), [c0("Bool"), c0("Bool.true")])],
                );
                let pf = Expr::apps(c0("Nat.div_mod_facts"), [a, kl, pos]);
                pending.push((Expr::apps(c0("And"), [eq, lt]), pf));
                any = true;
            }
            if !any || pending.is_empty() {
                break;
            }
        }
        if let Some(pf) = self.omega_fm(st, &cx.facts)? {
            return Ok(pf);
        }
        let facts = cx;
        // Split on the first deferred case split (the others are kept).
        let Some(sp) = splits.first().cloned() else {
            return self.omega_fail(st, &facts.facts);
        };
        let rest: Vec<Split> = splits[1..].to_vec();
        st.splits_done += 1;
        if st.splits_done > MAX_SPLITS {
            return err(self.span, "omega: too many case splits");
        }
        // Re-queue the remaining splits as pending hypotheses.
        let requeue = |v: &[Split]| -> Vec<(Expr, Expr)> {
            v.iter()
                .map(|s| match s {
                    Split::Or(x, y, pf) => (Expr::apps(c0("Or"), [x.clone(), y.clone()]), pf.clone()),
                    Split::ByCases(d, SplitK::Imp(b), pf) => (Expr::arrow(d.clone(), b.clone()), pf.clone()),
                    Split::ByCases(d, SplitK::NotAnd(b), pf) => {
                        (Expr::app(c0("Not"), Expr::apps(c0("And"), [d.clone(), b.clone()])), pf.clone())
                    }
                    Split::ByCases(d, SplitK::NotImp(b), pf) => {
                        (Expr::app(c0("Not"), Expr::arrow(d.clone(), b.clone())), pf.clone())
                    }
                })
                .collect()
        };
        match sp {
            Split::Or(x, y, pf) => {
                let left = self.omega_branch(st, &facts, requeue(&rest), &x, &mut |_, h| vec![(x.clone(), h.clone())])?;
                let right = self.omega_branch(st, &facts, requeue(&rest), &y, &mut |_, h| vec![(y.clone(), h.clone())])?;
                Ok(Expr::apps(c0("Or.elim"), [x.clone(), y.clone(), c0("False"), pf, left, right]))
            }
            Split::ByCases(d, k, pf) => {
                let Some(inst) = self.decidable_inst(&d) else {
                    // Not decidable: drop this split and continue.
                    return self.omega_refute(st, facts, requeue(&rest));
                };
                let nd = Expr::app(c0("Not"), d.clone());
                let pos = match &k {
                    SplitK::Imp(b) => {
                        let (b, pf) = (b.clone(), pf.clone());
                        self.omega_branch(st, &facts, requeue(&rest), &d, &mut |_, h| vec![(b.clone(), Expr::app(pf.clone(), h.clone()))])?
                    }
                    SplitK::NotAnd(b) => {
                        let (b, pf, d2) = (b.clone(), pf.clone(), d.clone());
                        self.omega_branch(st, &facts, requeue(&rest), &d, &mut |_, h| {
                            let and = Expr::apps(c0("And.intro"), [d2.clone(), b.clone(), h.lift_loose_bvars(0, 1), Expr::bvar(0)]);
                            let lam = Expr::lam(Name::from("h"), BinderInfo::Default, b.clone(), Expr::app(pf.clone(), and));
                            vec![(Expr::app(c0("Not"), b.clone()), lam)]
                        })?
                    }
                    SplitK::NotImp(b) => {
                        let (b, pf, d2) = (b.clone(), pf.clone(), d.clone());
                        self.omega_branch(st, &facts, requeue(&rest), &d, &mut |_, _h| {
                            let k = Expr::lam(Name::from("x"), BinderInfo::Default, d2.clone(), Expr::bvar(1));
                            let lam = Expr::lam(Name::from("h"), BinderInfo::Default, b.clone(), Expr::app(pf.clone(), k));
                            vec![(Expr::app(c0("Not"), b.clone()), lam)]
                        })?
                    }
                };
                let neg = match &k {
                    SplitK::NotImp(b) => {
                        // pf (fun h => absurd h hn) : False
                        let (b, pf, d2) = (b.clone(), pf.clone(), d.clone());
                        self.omega_branch(st, &facts, requeue(&rest), &nd, &mut |_, hn| {
                            let ab = Expr::apps(
                                Expr::cnst(Name::from("absurd"), vec![Level::zero()]),
                                [d2.clone(), b.clone(), Expr::bvar(0), hn.lift_loose_bvars(0, 1)],
                            );
                            let lam = Expr::lam(Name::from("h"), BinderInfo::Default, d2.clone(), ab);
                            vec![(c0("False"), Expr::app(pf.clone(), lam))]
                        })?
                    }
                    _ => {
                        let nd2 = nd.clone();
                        self.omega_branch(st, &facts, requeue(&rest), &nd, &mut |_, hn| vec![(nd2.clone(), hn.clone())])?
                    }
                };
                Ok(Expr::apps(
                    Expr::cnst(Name::from("Decidable.byCases"), vec![Level::zero()]),
                    [d.clone(), c0("False"), inst, pos, neg],
                ))
            }
        }
    }

    /// `fun h : hyp => <refutation with the extra pending hypotheses>`.
    fn omega_branch(
        &mut self,
        st: &mut Omega,
        facts: &Ctx,
        mut pending: Vec<(Expr, Expr)>,
        hyp: &Expr,
        extra: &mut Extra<'_, Self>,
    ) -> EResult<Expr> {
        let len = self.el.meta.num_locals();
        let h = self.el.meta.push_local(Name::from("h✝"), BinderInfo::Default, hyp.clone());
        pending.extend(extra(self, &h));
        let r = self.omega_refute(st, facts.clone(), pending);
        let r = r.and_then(|p| self.el.meta.mk_lambda_fvars(&[h], &p).map_err(|e| self.el.merr(self.span, e)));
        self.el.meta.pop_locals_to(len);
        r
    }

    fn omega_fail(&mut self, st: &mut Omega, facts: &[Fact]) -> EResult<Expr> {
        let mut lines = Vec::new();
        for f in facts {
            let (a, b) = (self.el.pp(&f.l), self.el.pp(&f.r));
            lines.push(format!("  {a} ≤ {b}"));
        }
        let _ = st;
        err(
            self.span,
            format!(
                "omega could not prove the goal: no contradiction found from the facts{}",
                if lines.is_empty() { " (none)".to_string() } else { format!("\n{}", lines.join("\n")) }
            ),
        )
    }

    /// Fourier–Motzkin; on success the proof of `False`.
    fn omega_fm(&mut self, st: &mut Omega, facts: &[Fact]) -> EResult<Option<Expr>> {
        let natoms = st.norm.atoms.len();
        // Facts: the given ones plus `0 ≤ x` for every atom.
        let mut all: Vec<Fact> = facts.to_vec();
        for (i, x) in st.norm.atoms.clone().into_iter().enumerate() {
            let z = BigUint::zero();
            all.push(Fact {
                l: crate::linnorm::lit(&z),
                r: x.clone(),
                pf: Expr::app(c0("Nat.zero_le"), x),
                ll: Lin { mons: vec![], k: z.clone() },
                lr: Lin { mons: vec![(i, BigUint::one())], k: z },
            });
        }
        let nf = all.len();
        let mut rows = Vec::new();
        for (j, f) in all.iter().enumerate() {
            let mut coef = vec![0i128; natoms];
            let to = |b: &BigUint| b.to_i128();
            for (i, c) in &f.lr.mons {
                let Some(c) = to(c) else { return Ok(None) };
                coef[*i] += c;
            }
            for (i, c) in &f.ll.mons {
                let Some(c) = to(c) else { return Ok(None) };
                coef[*i] -= c;
            }
            let (Some(kr), Some(kl)) = (to(&f.lr.k), to(&f.ll.k)) else { return Ok(None) };
            let mut mult = vec![0i128; nf];
            mult[j] = 1;
            rows.push(Row { coef, c: kr - kl, mult });
        }
        let found = fm(rows, natoms);
        let Some(row) = found else { return Ok(None) };
        // Build the proof.
        let mut acc: Option<(Expr, Expr, Expr)> = None;
        for (j, m) in row.mult.iter().enumerate() {
            if *m == 0 {
                continue;
            }
            let f = &all[j];
            let mb = BigUint::from(*m as u128);
            let (l, r, p) = if *m == 1 {
                (f.l.clone(), f.r.clone(), f.pf.clone())
            } else {
                let k = crate::linnorm::lit(&mb);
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
        let Some((sl, sr, sp)) = acc else { return Ok(None) };
        let nl = st.norm.norm(&sl);
        let nr = st.norm.norm(&sr);
        if nl.lin.mons != nr.lin.mons || nl.lin.k <= nr.lin.k {
            return err(self.span, "omega: internal error (certificate mismatch)");
        }
        // Rewrite `sl ≤ sr` to `cl ≤ cr`.
        let cl = nl.e.clone();
        let cr = nr.e.clone();
        let mut h = if nl.pf.is_none() && nr.pf.is_none() {
            sp
        } else {
            let el = nl.pf.clone().unwrap_or_else(|| crate::linnorm::refl(&sl));
            let er = nr.pf.clone().unwrap_or_else(|| crate::linnorm::refl(&sr));
            let np = Expr::arrow(nat(), Expr::prop());
            let f = Expr::apps(
                Expr::cnst(Name::from("congrArg"), vec![Level::one(), Level::one()]),
                [nat(), np, sl.clone(), cl.clone(), c0("Nat.le"), el],
            );
            let eq = Expr::apps(
                Expr::cnst(Name::from("congr"), vec![Level::one(), Level::one()]),
                [nat(), Expr::prop(), Expr::app(c0("Nat.le"), sl.clone()), Expr::app(c0("Nat.le"), cl.clone()), sr.clone(), cr.clone(), f, er],
            );
            Expr::apps(Expr::cnst(Name::from("Eq.mp"), vec![Level::zero()]), [le(sl.clone(), sr.clone()), le(cl.clone(), cr.clone()), eq, sp])
        };
        // Cancel the common monomials.
        let mut lin_l = nl.lin.clone();
        let mut lin_r = nr.lin.clone();
        while let Some((i, c)) = lin_l.mons.first().cloned() {
            let m = mul(crate::linnorm::lit(&c), st.norm.atoms[i].clone());
            lin_l.mons.remove(0);
            lin_r.mons.remove(0);
            let rl = st.norm.canon(&lin_l);
            let rr = st.norm.canon(&lin_r);
            h = Expr::apps(c0("Nat.le_of_add_le_add_left"), [m, rl, rr, h]);
        }
        let kl = crate::linnorm::lit(&lin_l.k);
        let kr = crate::linnorm::lit(&lin_r.k);
        let refl_false = Expr::apps(Expr::cnst(Name::from("Eq.refl"), vec![Level::one()]), [c0("Bool"), c0("Bool.false")]);
        let contra = Expr::apps(c0("Nat.not_le_of_ble_eq_false"), [kl, kr, refl_false]);
        Ok(Some(Expr::app(contra, h)))
    }
}

/// Fourier–Motzkin elimination with multiplier tracking. Returns a row
/// `0 ≤ c` with `c < 0` if the system is infeasible over the rationals.
fn fm(mut rows: Vec<Row>, natoms: usize) -> Option<Row> {
    let mut eliminated = vec![false; natoms];
    loop {
        for r in &rows {
            if r.c < 0 && r.coef.iter().all(|c| *c == 0) {
                return Some(r.clone());
            }
        }
        // Choose the variable with the fewest generated rows.
        let mut best: Option<(usize, usize)> = None;
        for (v, done) in eliminated.iter().enumerate() {
            if *done {
                continue;
            }
            let pos = rows.iter().filter(|r| r.coef[v] > 0).count();
            let neg = rows.iter().filter(|r| r.coef[v] < 0).count();
            if pos == 0 && neg == 0 {
                continue;
            }
            let cost = pos * neg;
            if best.is_none_or(|(_, c)| cost < c) {
                best = Some((v, cost));
            }
        }
        let (v, _) = best?;
        eliminated[v] = true;
        let mut next: Vec<Row> = rows.iter().filter(|r| r.coef[v] == 0).cloned().collect();
        let pos: Vec<&Row> = rows.iter().filter(|r| r.coef[v] > 0).collect();
        let neg: Vec<&Row> = rows.iter().filter(|r| r.coef[v] < 0).collect();
        for p in &pos {
            for n in &neg {
                let a = p.coef[v];
                let b = -n.coef[v];
                let comb = |x: i128, y: i128| -> Option<i128> { b.checked_mul(x)?.checked_add(a.checked_mul(y)?) };
                let mut coef = Vec::with_capacity(natoms);
                let mut ok = true;
                for i in 0..natoms {
                    match comb(p.coef[i], n.coef[i]) {
                        Some(c) => coef.push(c),
                        None => ok = false,
                    }
                }
                let c = comb(p.c, n.c);
                let mut mult = Vec::with_capacity(p.mult.len());
                for i in 0..p.mult.len() {
                    match comb(p.mult[i], n.mult[i]) {
                        Some(c) => mult.push(c),
                        None => ok = false,
                    }
                }
                let (true, Some(c)) = (ok, c) else { continue };
                let mut g = c;
                for x in coef.iter().chain(mult.iter()) {
                    g = gcd(g, *x);
                }
                let mut r = Row { coef, c, mult };
                if g > 1 {
                    for x in r.coef.iter_mut() {
                        *x /= g;
                    }
                    for x in r.mult.iter_mut() {
                        *x /= g;
                    }
                    r.c /= g;
                }
                next.push(r);
                if next.len() > MAX_ROWS {
                    return None;
                }
            }
        }
        rows = next;
    }
}
