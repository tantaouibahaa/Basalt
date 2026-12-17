//! `omega`: linear integer arithmetic over `Nat` (and `Int`, via
//! [`crate::omega_int`]).
//!
//! **Approach** (Lean's `omega` runs the omega test and checks a reflected
//! certificate; we have no reflection, so every step produces a proof
//! term):
//! 1. *Preprocessing.* Leading `∀`/`→` of the goal are introduced; a goal
//!    other than `False` is negated with `Decidable.by_contra` (all linear
//!    propositions are decidable, via `Nat.decLe` etc.); any other goal is
//!    proved with `False.elim` from the hypotheses alone, as Lean's
//!    `falseOrByContra` does (without its classical fallback). Every
//!    hypothesis is then classified: `a ≤ b`, `a < b` (definitionally
//!    `a + 1 ≤ b`), `a ≥ b`, `a > b` and `a = b` become
//!    facts `L ≤ R` (equalities give two); `¬(a ≤ b)`, `¬(a < b)` use
//!    `Nat.lt_of_not_le`/`Nat.le_of_not_lt`; `a ≠ b` becomes
//!    `a < b ∨ b < a`; `∧` is split; `∨`, `→`, `↔`, `¬(p ∧ q)` and
//!    `¬(p → q)` are case-split (with `Or.elim` / `Decidable.byCases`).
//!    Case splits are deferred until the facts without them fail.
//! 2. *Linear forms.* Both sides are normalized ([`crate::linnorm`]); every
//!    atom `x` also contributes the fact `0 ≤ x` (`Nat.zero_le`). Atoms
//!    `a - b`, `a / k`, `a % k` (numeral `k > 0`) get their defining facts
//!    (`Nat.sub_cases`, `Nat.div_mod_facts`).
//! 3. *The integer core* ([`crate::omega_solve`]): a proof-producing
//!    omega test — Fourier–Motzkin with multiplier tracking, Chvátal–Gomory
//!    rounding (`Nat.le_of_mul_le_mul_add_lt`), exact elimination of
//!    equalities (Euclid steps through `S / m`, `S % m` for equalities
//!    without a unit coefficient), and Pugh's dark and grey shadows for
//!    inexact eliminations. It is complete for linear arithmetic over the
//!    integers: on a conjunction of linear facts it fails only if they have
//!    a solution in `Nat` (or a work bound is hit). The algorithm is
//!    documented in that module.
//! 4. *Proof.* A case tree (`Decidable.byCases` on `Nat.le` facts) whose
//!    leaves are linear combinations `Σ mⱼ·Lⱼ ≤ Σ mⱼ·Rⱼ`
//!    (`Nat.mul_le_mul_left`, `Nat.add_le_add`) rewritten to canonical
//!    forms (`Eq.mp` with the normalizer's proofs), with the common
//!    monomials cancelled (`Nat.le_of_add_le_add_left`), and
//!    `Nat.not_le_of_ble_eq_false kL kR (Eq.refl false)` refuting
//!    `kL ≤ kR` by kernel evaluation.
//!
//! The case splits of the integer core are only tried when the cheap run
//! (rational Fourier–Motzkin with rounding and exact equality elimination,
//! no splits) fails. Non-linear products are atoms.

use crate::linnorm::{Lin, Normalizer, add, nat};
use crate::tacm::{TacM, c0, err};
use elab::EResult;
use kernel::expr::MVarId;
use kernel::{BinderInfo, Expr, ExprKind, Level, Name};
use num_bigint::BigUint;
use num_traits::{One, Zero};

const MAX_SPLITS: usize = 64;

/// A fact `l ≤ r` with its proof.
#[derive(Clone, Debug)]
pub(crate) struct Fact {
    pub(crate) l: Expr,
    pub(crate) r: Expr,
    pub(crate) pf: Expr,
    pub(crate) ll: Lin,
    pub(crate) lr: Lin,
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

pub(crate) fn app1(e: &Expr, n: &str) -> Option<Expr> {
    let (f, args) = e.get_app_fn_args();
    if f.is_const_named(&Name::from(n)) && args.len() == 1 { Some(args[0].clone()) } else { None }
}

fn succ(e: Expr) -> Expr {
    Expr::app(c0("Nat.succ"), e)
}

fn le(a: Expr, b: Expr) -> Expr {
    Expr::apps(c0("Nat.le"), [a, b])
}

pub(crate) struct Omega {
    pub(crate) norm: Normalizer,
    splits_done: usize,
    /// Work done by the integer core ([`crate::omega_solve`]).
    pub(crate) work: usize,
    /// `(toNat a, negPart a)` atom pairs treated as one integer variable.
    pub(crate) pairs: Vec<(usize, usize)>,
    /// Real shadows only (no grey/dark shadow case splits).
    pub(crate) cheap: bool,
    /// Whether the case splits are allowed at all in this run.
    pub(crate) full: bool,
    /// Lambdas of the integer core whose bodies still mention their bound
    /// hypothesis as a free variable (closed in one pass at the end).
    pub(crate) binders: std::collections::HashMap<usize, kernel::expr::FVarId>,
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
            "Nat.le_of_ble_eq_true",
            "Nat.le_of_mul_le_mul_add_lt",
            "Nat.add_le_add_right",
            "Nat.decLe",
            "Nat.add_add_add_comm",
            "Nat.right_distrib",
            "Nat.left_distrib",
            "Nat.mul_assoc",
            "Nat.one_mul",
            "Nat.add_zero",
            "Decidable.by_contra",
            "Decidable.byCases",
            "False.elim",
        ] {
            if !self.has_const(c) {
                return err(self.span, format!("omega: the Prelude lemma `{c}` is missing"));
            }
        }
        // A goal with metavariables (`rw [f (by omega)]` where `f`'s
        // arguments were never determined) is not a linear fact yet: fail at
        // once rather than search with the unknowns as atoms.
        let t0 = self.goal_type(g)?;
        let t0 = self.instantiate(&t0);
        if elab::util::has_expr_mvar(&t0) {
            let p = self.el.pp(&t0);
            return err(
                self.span,
                format!("omega: the goal contains metavariables (give the arguments that determine them explicitly)\n  {p}"),
            );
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
            let mut st = Omega {
                norm: Normalizer::default(),
                splits_done: 0,
                work: 0,
                pairs: Vec::new(),
                cheap: false,
                full: false,
                binders: Default::default(),
            };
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
                return tm.omega_refute_twice(&mut st, pending);
            }
            // by_contra. As Lean's `falseOrByContra`, a goal that is not a
            // decidable proposition (`Q`, a type) is proved by `False.elim`
            // from the hypotheses alone (Lean falls back to classical
            // `byContradiction` for an undecidable proposition; we keep
            // proofs constructive and drop the negated goal instead).
            let inst = if tm.is_prop(&target) {
                let dty = Expr::app(c0("Decidable"), target.clone());
                let mut steps = 0;
                tm.el.synth_instance(&dty, 0, &mut steps)
            } else {
                None
            };
            let Some(inst) = inst else {
                let u = tm.get_level(&target)?;
                let pf = tm.omega_refute_twice(&mut st, pending).map_err(|mut e| {
                    let p = tm.el.pp(&target);
                    e.msg.push_str(&format!(
                        "\nthe goal is not a decidable proposition, so only the hypotheses were used:\n  {p}"
                    ));
                    e
                })?;
                return Ok(Expr::apps(Expr::cnst(Name::from_dotted("False.elim"), vec![u]), [target.clone(), pf]));
            };
            let inst = tm.instantiate(&inst);
            let not_t = Expr::app(c0("Not"), target.clone());
            let len = tm.el.meta.num_locals();
            let h = tm.el.meta.push_local(Name::from("h✝"), BinderInfo::Default, not_t.clone());
            pending.push((not_t, h.clone()));
            let r = tm.omega_refute_twice(&mut st, pending);
            let r = r.and_then(|p| tm.el.meta.mk_lambda_fvars(&[h], &p).map_err(|e| tm.el.merr(tm.span, e)));
            tm.el.meta.pop_locals_to(len);
            let body = r?;
            Ok(Expr::apps(c0("Decidable.by_contra"), [target.clone(), inst, body]))
        })?;
        let pf = self.instantiate(&pf);
        let env = self.el.env();
        let pf = crate::canon::uncanon(&pf, &|n| env.get(n).map(|c| c.lparams().len()));
        self.assign(g, pf);
        Ok(())
    }

    /// Introduce the leading `∀`/`→`/`¬` binders of the goal.
    pub(crate) fn omega_intros(&mut self, g: MVarId) -> EResult<MVarId> {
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

    /// [`Self::omega_refute`] without the integer case splits of
    /// [`crate::omega_solve`] (cheap, and enough for most goals), then with
    /// them.
    fn omega_refute_twice(&mut self, st: &mut Omega, pending: Vec<(Expr, Expr)>) -> EResult<Expr> {
        match self.omega_refute(st, Ctx::default(), pending.clone()) {
            Ok(p) => Ok(p),
            Err(e) => {
                st.full = true;
                st.splits_done = 0;
                self.omega_refute(st, Ctx::default(), pending).map_err(|_| e)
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
        if let Some(pf) = self.omega_solve(st, &cx.facts)? {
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
            let (a, b) = (self.el.pp(&surface(&f.l)), self.el.pp(&surface(&f.r)));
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
}


/// `e` with the `Nat` operations the normalizer produces (`Nat.add a b`,
/// `Nat.succ a`, ...) written back as the arithmetic operators (`a + b`,
/// `a + 1`, ...), for messages.
pub(crate) fn surface(e: &Expr) -> Expr {
    e.replace(&mut |s, _| {
        let (f, args) = s.get_app_fn_args();
        let (n, _) = f.as_const()?;
        let ops = [
            ("Nat.add", "HAdd.hAdd", "instHAdd", "instAddNat"),
            ("Nat.sub", "HSub.hSub", "instHSub", "instSubNat"),
            ("Nat.mul", "HMul.hMul", "instHMul", "instMulNat"),
            ("Nat.div", "HDiv.hDiv", "instHDiv", "instDivNat"),
            ("Nat.mod", "HMod.hMod", "instHMod", "instModNat"),
        ];
        let binop = |op: &str, inst: &str, nat_inst: &str, a: Expr, b: Expr| {
            let z = Level::zero();
            let inst = Expr::apps(Expr::cnst(Name::from_dotted(inst), vec![z.clone()]), [nat(), c0(nat_inst)]);
            Expr::apps(Expr::cnst(Name::from_dotted(op), vec![z.clone(), z.clone(), z]), [nat(), nat(), nat(), inst, a, b])
        };
        let ns = n.to_string();
        if ns == "Nat.succ" && args.len() == 1 {
            return Some(binop("HAdd.hAdd", "instHAdd", "instAddNat", surface(&args[0]), Expr::nat_lit(BigUint::one())));
        }
        let &(_, op, inst, nat_inst) = ops.iter().find(|(m, ..)| *m == ns)?;
        if args.len() != 2 {
            return None;
        }
        Some(binop(op, inst, nat_inst, surface(&args[0]), surface(&args[1])))
    })
}
