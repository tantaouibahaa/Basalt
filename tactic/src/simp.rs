//! The simplifier (`simp`, `simp only`, `simp at`, `simp [*]`, `simpa`,
//! `dsimp`, `simp_all`) and `unfold`.
//!
//! **Algorithm** (Lean's `Simp.main`, simplified). `visit e` returns `e'`
//! and an optional proof of `e = e'` (`None` when `e'` is definitionally
//! equal to `e`, e.g. after β-reduction or literal arithmetic):
//! 1. *pre*: head β-reduction, `let` ζ-reduction;
//! 2. *congruence*: the arguments of an application that are not types,
//!    instances, proofs or depended upon are simplified, and the proofs
//!    are combined with `congrArg`/`congrFun`/`congr`. Non-dependent
//!    implications use `implies_congr`; `∀`-binders and λ-bodies are
//!    entered only when `forall_congr`/`funext` are declared;
//! 3. *post*: rewriting at the root with the first applicable lemma
//!    (`∀ xs, l = r`; `↔` via `propext`; other propositions `p` as
//!    `p = True` via `eq_true`, `¬p` as `p = False` via `eq_false`),
//!    matched up to instances-transparency defeq, with instance arguments
//!    synthesized and propositional hypotheses discharged by assumption.
//!    Permutation lemmas (`a + b = b + a`) only rewrite to a smaller term,
//!    so they terminate. Built-in steps: ground `Nat` arithmetic on
//!    literals (closed by the kernel's GMP evaluation, so the proof is
//!    `rfl`), literal comparisons, `a = a` ↦ `True`, unfolding of the
//!    definitions given in the lemma list (structural definitions only when
//!    their major premise is a constructor, folding the recursive calls
//!    back, so their equations hold by `rfl`). If something was rewritten,
//!    the result is visited again.
//!
//! Every step counts against a budget (`MAX_STEPS`), so `simp` always
//! terminates. The goal `T` simplified to `T'` with `h : T = T'` is
//! replaced by `Eq.mpr h ?new`; it is closed when `T'` is `True`.

use crate::core::kname;
use crate::tacm::{TacM, c0, err};
use elab::EResult;
use elab::util::beta;
use kernel::env::ConstantInfo;
use kernel::expr::MVarId;
use kernel::nat::NatOp;
use kernel::{BinderInfo, Expr, ExprKind, FVarId, Level, Literal, Name};
use rustc_hash::FxHashMap;
use syntax::{Location, SimpArg, Term};

const MAX_STEPS: usize = 20_000;
const MAX_DISCHARGE_DEPTH: usize = 2;

#[derive(Clone, Debug, PartialEq, Eq)]
enum Head {
    Pi,
    Const(Name, usize),
    FVar(FVarId, usize),
    Lit,
    Any,
}

#[derive(Clone)]
pub struct Lemma {
    /// A global lemma: re-instantiated (fresh universe levels) at each use.
    pub cname: Option<Name>,
    pub proof: Expr,
    pub ty: Expr,
    pub rev: bool,
    pub name: String,
    head: Head,
    perm: bool,
}

#[derive(Clone, Default)]
pub struct SimpCfg {
    pub lemmas: Vec<Lemma>,
    pub unfold: Vec<Name>,
    /// `unfold`: unfold even when the major premise is not a constructor.
    pub unfold_always: bool,
    /// Built-in simplifications (literals, `a = a`).
    pub builtins: bool,
}

#[derive(Clone, Debug)]
pub struct Res {
    pub e: Expr,
    pub pf: Option<Expr>,
}

fn lit_of(e: &Expr) -> Option<num_bigint::BigUint> {
    match e.kind() {
        ExprKind::Lit(Literal::Nat(n)) => Some((**n).clone()),
        ExprKind::Const(n, _) if *n == Name::from("Nat.zero") => Some(num_bigint::BigUint::from(0u32)),
        _ => None,
    }
}

/// Head of the left-hand side of a lemma type (after the binders).
fn lemma_head(ty: &Expr, rev: bool) -> (Head, bool) {
    let mut t = ty;
    while let ExprKind::Pi(_, _, _, b) = t.kind() {
        t = b;
    }
    let (f, args) = t.get_app_fn_args();
    let (lhs, rhs) = if f.is_const_named(&Name::from("Eq")) && args.len() == 3 {
        (args[1].clone(), Some(args[2].clone()))
    } else if f.is_const_named(&Name::from("Iff")) && args.len() == 2 {
        (args[0].clone(), Some(args[1].clone()))
    } else if f.is_const_named(&Name::from("Ne")) && args.len() == 3 {
        (Expr::apps(Expr::cnst(Name::from("Eq"), Vec::<Level>::new()), args.clone()), None)
    } else if f.is_const_named(&Name::from("Not")) && args.len() == 1 {
        (args[0].clone(), None)
    } else {
        (t.clone(), None)
    };
    let (lhs, rhs) = match (rev, rhs) {
        (true, Some(r)) => (r, Some(lhs)),
        (_, r) => (lhs, r),
    };
    let h = lhs.get_app_fn();
    let n = lhs.get_app_num_args();
    let head = match h.kind() {
        ExprKind::Pi(..) => Head::Pi,
        ExprKind::Const(c, _) => Head::Const(c.clone(), n),
        ExprKind::FVar(x) => Head::FVar(*x, n),
        ExprKind::Lit(_) => Head::Lit,
        _ => Head::Any,
    };
    let perm = match rhs {
        Some(r) => shape(&lhs) == shape(&r) && lhs != r,
        None => false,
    };
    (head, perm)
}

/// The term with every bound variable replaced by `#0` (for detecting
/// permutation lemmas).
fn shape(e: &Expr) -> Expr {
    e.replace(&mut |s, _| match s.kind() {
        ExprKind::BVar(_) => Some(Expr::bvar(0)),
        _ => None,
    })
}

fn head_of(e: &Expr) -> Head {
    let h = e.get_app_fn();
    let n = e.get_app_num_args();
    match h.kind() {
        ExprKind::Pi(..) => Head::Pi,
        ExprKind::Const(c, _) => Head::Const(c.clone(), n),
        ExprKind::FVar(x) => Head::FVar(*x, n),
        ExprKind::Lit(_) => Head::Lit,
        _ => Head::Any,
    }
}

pub struct Simp<'s, 'e, 'a> {
    pub tm: &'s mut TacM<'e, 'a>,
    cfg: SimpCfg,
    steps: usize,
    cache: FxHashMap<Expr, Res>,
    discharge_depth: usize,
}

impl<'s, 'e, 'a> Simp<'s, 'e, 'a> {
    pub fn new(tm: &'s mut TacM<'e, 'a>, cfg: SimpCfg) -> Self {
        Simp { tm, cfg, steps: 0, cache: FxHashMap::default(), discharge_depth: 0 }
    }

    fn tick(&mut self) -> EResult<()> {
        self.steps += 1;
        if self.steps > MAX_STEPS {
            return err(self.tm.span, format!("simp failed: maximum number of steps exceeded ({MAX_STEPS})"));
        }
        Ok(())
    }

    fn level(&mut self, ty: &Expr) -> EResult<Level> {
        self.tm.get_level(ty)
    }

    /// `p₁ : a = b`, `p₂ : b = c` ↦ `a = c` (at type `ty`).
    fn trans(&mut self, ty: &Expr, a: &Expr, r1: Res, r2: Res) -> EResult<Res> {
        let pf = match (r1.pf, r2.pf) {
            (None, p) => p,
            (p, None) => p,
            (Some(p1), Some(p2)) => {
                let u = self.level(ty)?;
                Some(Expr::apps(
                    Expr::cnst(Name::from("Eq.trans"), vec![u]),
                    [ty.clone(), a.clone(), r1.e.clone(), r2.e.clone(), p1, p2],
                ))
            }
        };
        Ok(Res { e: r2.e, pf })
    }

    pub fn visit(&mut self, e: &Expr) -> EResult<Res> {
        self.tick()?;
        if let Some(r) = self.cache.get(e) {
            return Ok(r.clone());
        }
        let r = self.visit_core(e)?;
        self.cache.insert(e.clone(), r.clone());
        Ok(r)
    }

    fn visit_core(&mut self, e0: &Expr) -> EResult<Res> {
        let e = self.tm.instantiate(e0);
        let e = self.pre(&e);
        let ty = self.tm.infer(&e)?;
        let r1 = self.congr(&e)?;
        let r1 = Res { e: self.pre(&r1.e), pf: r1.pf };
        match self.post(&r1.e)? {
            Some(r2) if r2.e != r1.e => {
                let r12 = self.trans(&ty, &e, r1, r2)?;
                let r3 = self.visit(&r12.e)?;
                self.trans(&ty, &e, r12, r3)
            }
            _ => Ok(r1),
        }
    }

    /// β / ζ at the head, and projections / recursors on constructors.
    fn pre(&mut self, e: &Expr) -> Expr {
        let mut e = e.clone();
        loop {
            match e.kind() {
                ExprKind::App(..) if e.get_app_fn().is_lambda() => e = elab::util::head_beta(&e),
                ExprKind::App(..) if self.proj_fn_app(&e).is_some() => {
                    e = self.proj_fn_app(&e).expect("checked");
                }
                ExprKind::Let(_, _, v, b) => e = b.instantiate1(v),
                ExprKind::Proj(..) => {
                    let w = self.tm.el.meta.whnf_core(&e);
                    if w == e {
                        return e;
                    }
                    e = w;
                }
                _ => return e,
            }
        }
    }

    /// `S.f ps (S.mk ps as) xs ↦ aᵢ xs` for a structure projection
    /// function `S.f` (Lean's `dsimp` projection reduction).
    fn proj_fn_app(&mut self, e: &Expr) -> Option<Expr> {
        let (h, args) = e.get_app_fn_args();
        let (n, _) = h.as_const()?;
        if n.is_anon() {
            return None;
        }
        let si = self.tm.el.st.structures.get(&n.prefix())?;
        let field = elab::state::last_part(n);
        let i = si.fields.iter().position(|f| elab::state::last_part(f) == field)?;
        if args.len() <= si.nparams {
            return None;
        }
        let ctor = si.ctor.clone();
        let np = si.nparams;
        let s = self.tm.el.meta.whnf_core(&args[np]);
        let (ch, cargs) = s.get_app_fn_args();
        if !ch.is_const_named(&ctor) || cargs.len() != np + si.fields.len() {
            return None;
        }
        Some(Expr::apps(cargs[np + i].clone(), args[np + 1..].iter().cloned()))
    }

    fn congr(&mut self, e: &Expr) -> EResult<Res> {
        match e.kind() {
            ExprKind::App(..) => self.congr_app(e),
            ExprKind::Pi(n, bi, d, b) => {
                if !self.tm.is_prop(e) {
                    return Ok(Res { e: e.clone(), pf: None });
                }
                if !b.has_loose_bvars() && self.tm.is_prop(d) {
                    // p → q
                    let rd = self.visit(d)?;
                    let rb = self.visit(b)?;
                    if rd.pf.is_none() && rb.pf.is_none() {
                        return Ok(Res { e: Expr::pi(n.clone(), *bi, rd.e, rb.e), pf: None });
                    }
                    if !self.tm.has_const("implies_congr") {
                        return Ok(Res { e: e.clone(), pf: None });
                    }
                    let pd = self.refl_or(d, rd.pf.clone())?;
                    let pb = self.refl_or(b, rb.pf.clone())?;
                    let new = Expr::pi(n.clone(), *bi, rd.e.clone(), rb.e.clone());
                    let pf = Expr::apps(
                        Expr::cnst(Name::from("implies_congr"), vec![Level::zero(), Level::zero()]),
                        [d.clone(), rd.e, b.clone(), rb.e, pd, pb],
                    );
                    return Ok(Res { e: new, pf: Some(pf) });
                }
                // ∀ x, p x
                if !self.tm.has_const("forall_congr") {
                    return Ok(Res { e: e.clone(), pf: None });
                }
                let len = self.tm.el.meta.num_locals();
                let x = self.tm.el.meta.push_local(n.clone(), *bi, d.clone());
                let body = b.instantiate1(&x);
                let r = self.visit(&body);
                let out = match r {
                    Ok(r) => {
                        let new_body = self.tm.el.meta.mk_pi_fvars(std::slice::from_ref(&x), &r.e);
                        match (new_body, r.pf) {
                            (Ok(nb), None) => Ok(Res { e: nb, pf: None }),
                            (Ok(nb), Some(p)) => {
                                let lam_p = self.tm.el.meta.mk_lambda_fvars(std::slice::from_ref(&x), &p);
                                let lam_old = Expr::lam(n.clone(), *bi, d.clone(), b.clone());
                                let ExprKind::Pi(_, _, _, nbb) = nb.kind() else { unreachable!("pi") };
                                let lam_new = Expr::lam(n.clone(), *bi, d.clone(), nbb.clone());
                                match lam_p {
                                    Ok(lp) => {
                                        let u = self.level(d)?;
                                        let pf = Expr::apps(
                                            Expr::cnst(Name::from("forall_congr"), vec![u]),
                                            [d.clone(), lam_old, lam_new, lp],
                                        );
                                        Ok(Res { e: nb, pf: Some(pf) })
                                    }
                                    Err(_) => Ok(Res { e: e.clone(), pf: None }),
                                }
                            }
                            (Err(_), _) => Ok(Res { e: e.clone(), pf: None }),
                        }
                    }
                    Err(er) => Err(er),
                };
                self.tm.el.meta.pop_locals_to(len);
                out
            }
            ExprKind::Lam(n, bi, d, b) => {
                if !self.tm.has_const("funext") {
                    return Ok(Res { e: e.clone(), pf: None });
                }
                let len = self.tm.el.meta.num_locals();
                let x = self.tm.el.meta.push_local(n.clone(), *bi, d.clone());
                let body = b.instantiate1(&x);
                let out = (|| {
                    let r = self.visit(&body)?;
                    let new = self.tm.el.meta.mk_lambda_fvars(std::slice::from_ref(&x), &r.e).map_err(|e| self.tm.el.merr(self.tm.span, e))?;
                    let Some(p) = r.pf else { return Ok(Res { e: new, pf: None }) };
                    let lp = self.tm.el.meta.mk_lambda_fvars(std::slice::from_ref(&x), &p).map_err(|e| self.tm.el.merr(self.tm.span, e))?;
                    let pf = self.tm.mk_app("funext", &[lp])?;
                    Ok(Res { e: new, pf: Some(pf) })
                })();
                self.tm.el.meta.pop_locals_to(len);
                out
            }
            _ => Ok(Res { e: e.clone(), pf: None }),
        }
    }

    /// `Sort u` (u ≠ 0) or `… → Sort u`: arguments of this type are types.
    fn is_type_former_type(&mut self, d: &Expr) -> bool {
        let mut t = self.tm.whnf(d);
        loop {
            match t.kind() {
                ExprKind::Sort(l) => return !l.is_zero(),
                ExprKind::Pi(_, _, _, b) => t = b.clone(),
                _ => return false,
            }
        }
    }

    fn refl_or(&mut self, e: &Expr, pf: Option<Expr>) -> EResult<Expr> {
        match pf {
            Some(p) => Ok(p),
            None => {
                let ty = self.tm.infer(e)?;
                let u = self.level(&ty)?;
                Ok(Expr::apps(Expr::cnst(Name::from("Eq.refl"), vec![u]), [ty, e.clone()]))
            }
        }
    }

    fn congr_app(&mut self, e: &Expr) -> EResult<Res> {
        let (f, args) = e.get_app_fn_args();
        if f.as_mvar().is_some() {
            return Ok(Res { e: e.clone(), pf: None });
        }
        let mut fty = self.tm.infer(f)?;
        let mut orig = f.clone();
        let mut cur = f.clone();
        let mut pf: Option<Expr> = None;
        let mut changed = false;
        for a in &args {
            if !fty.is_pi() {
                fty = self.tm.whnf(&fty);
            }
            let ExprKind::Pi(n, bi, d, b) = fty.kind() else {
                return Ok(Res { e: e.clone(), pf: None });
            };
            let (n, bi, d, b) = (n.clone(), *bi, d.clone(), b.clone());
            let dep = b.has_loose_bvar(0);
            let simplify = !dep && bi != BinderInfo::InstImplicit && !self.is_type_former_type(&d) && !self.tm.is_prop(&d);
            let r = if simplify { self.visit(a)? } else { Res { e: a.clone(), pf: None } };
            if r.e != *a {
                changed = true;
            }
            let new_orig = Expr::app(orig.clone(), a.clone());
            let new_cur = Expr::app(cur.clone(), r.e.clone());
            pf = match (pf, r.pf) {
                (None, None) => None,
                (Some(p), None) => {
                    let u = self.level(&d)?;
                    let bt = b.instantiate1(a);
                    let v = self.level(&bt)?;
                    let beta_fn = Expr::lam(n.clone(), bi, d.clone(), b.clone());
                    Some(Expr::apps(
                        Expr::cnst(Name::from("congrFun"), vec![u, v]),
                        [d.clone(), beta_fn, orig.clone(), cur.clone(), p, a.clone()],
                    ))
                }
                (None, Some(pa)) => {
                    let u = self.level(&d)?;
                    let v = self.level(&b)?;
                    Some(Expr::apps(
                        Expr::cnst(Name::from("congrArg"), vec![u, v]),
                        [d.clone(), b.clone(), a.clone(), r.e.clone(), cur.clone(), pa],
                    ))
                }
                (Some(p), Some(pa)) => {
                    let u = self.level(&d)?;
                    let v = self.level(&b)?;
                    Some(Expr::apps(
                        Expr::cnst(Name::from("congr"), vec![u, v]),
                        [d.clone(), b.clone(), orig.clone(), cur.clone(), a.clone(), r.e.clone(), p, pa],
                    ))
                }
            };
            orig = new_orig;
            cur = new_cur;
            fty = b.instantiate1(a);
        }
        if !changed {
            return Ok(Res { e: e.clone(), pf: None });
        }
        Ok(Res { e: cur, pf })
    }

    // ------------------------------------------------------------------
    // Rewriting at the root

    fn post(&mut self, e: &Expr) -> EResult<Option<Res>> {
        if self.cfg.builtins
            && let Some(r) = self.builtin(e)?
        {
            return Ok(Some(r));
        }
        let eqn = match e.get_app_fn().as_const() {
            Some((n, _)) if self.cfg.unfold.contains(n) => self.tm.el.st.eqn_lemmas.get(n).cloned(),
            _ => None,
        };
        if let Some(eqn) = &eqn
            && let Some(r) = self.unfold_eqn(e, eqn)?
        {
            return Ok(Some(r));
        }
        // Where the equation does not apply, the other lemmas still do.
        if let Some((n, _)) = e.get_app_fn().as_const()
            && self.cfg.unfold.contains(n)
            && eqn.is_none()
        {
            let always = self.cfg.unfold_always;
            if let Some(v) = self.tm.unfold_app(e, !always) {
                return Ok(Some(Res { e: v, pf: None }));
            }
        }
        // Recursors on constructors (left by unfolding).
        if let Some((n, _)) = e.get_app_fn().as_const()
            && matches!(self.tm.env().get(n), Some(ConstantInfo::Recursor(_)))
        {
            let w = self.tm.el.meta.whnf_core(e);
            if w != *e {
                return Ok(Some(Res { e: w, pf: None }));
            }
        }
        let h = head_of(e);
        let n = self.cfg.lemmas.len();
        for i in 0..n {
            let l = &self.cfg.lemmas[i];
            let ok = match (&l.head, &h) {
                (Head::Any, _) => true,
                (a, b) => a == b,
            };
            if !ok {
                continue;
            }
            let l = l.clone();
            if let Some(r) = self.try_lemma(&l, e)? {
                return Ok(Some(r));
            }
        }
        Ok(None)
    }

    /// Unfold a definition by well-founded recursion with its equation
    /// `f.eq_def`. Unless unfolding is forced (`unfold`), this only happens
    /// when the unfolded body then reduces at its head (an `if` whose
    /// condition simplifies to `True` / `False`, or a `match` on a
    /// constructor), so `simp [f]` does not unfold recursive calls forever.
    fn unfold_eqn(&mut self, e: &Expr, eqn: &Name) -> EResult<Option<Res>> {
        let s = self.tm.save();
        let r = self.unfold_eqn_core(e, eqn);
        match r {
            Ok(Some(r)) => Ok(Some(r)),
            Ok(None) | Err(_) => {
                self.tm.restore(&s);
                Ok(None)
            }
        }
    }

    fn unfold_eqn_core(&mut self, e: &Expr, eqn: &Name) -> EResult<Option<Res>> {
        let c = self.tm.mk_const(eqn)?;
        let cty = self.tm.infer(&c)?;
        let mut k = 0;
        let mut t = &cty;
        while let ExprKind::Pi(_, _, _, b) = t.kind() {
            k += 1;
            t = b;
        }
        let args = e.get_app_args();
        if args.len() != k {
            return Ok(None);
        }
        let pf0 = Expr::apps(c, args.iter().cloned());
        let pty = self.tm.infer(&pf0)?;
        let pty = self.tm.instantiate(&pty);
        let (_, eargs) = pty.get_app_fn_args();
        if eargs.len() != 3 || !self.tm.is_def_eq(&eargs[1], e)? {
            return Ok(None);
        }
        let rhs = self.tm.instantiate(&eargs[2]);
        let ty = self.tm.infer(e)?;
        let mut cur = Res { e: rhs, pf: Some(self.tm.instantiate(&pf0)) };
        let mut progressed = false;
        for _ in 0..32 {
            match self.reduce_head(&cur.e)? {
                Some(r) => {
                    cur = self.trans(&ty, e, cur, r)?;
                    progressed = true;
                }
                None => break,
            }
        }
        if self.cfg.unfold_always || (progressed && !self.stuck_head(&cur.e)) { Ok(Some(cur)) } else { Ok(None) }
    }

    /// `x` is an undecided `if` or a recursor application (a `match` whose
    /// discriminant is not a constructor).
    fn stuck_head(&mut self, x: &Expr) -> bool {
        let (h, args) = x.get_app_fn_args();
        let Some((hn, _)) = h.as_const() else { return false };
        let hs = hn.to_string();
        ((hs == "ite" || hs == "dite") && args.len() == 5) || matches!(self.tm.env().get(hn), Some(ConstantInfo::Recursor(_)))
    }

    /// One reduction at the head of `x`: a decided `if`, or a recursor on
    /// a constructor.
    fn reduce_head(&mut self, x: &Expr) -> EResult<Option<Res>> {
        let x = self.pre(x);
        let (h, args) = x.get_app_fn_args();
        let Some((hn, ls)) = h.as_const() else { return Ok(None) };
        let hs = hn.to_string();
        if (hs == "ite" || hs == "dite") && args.len() == 5 {
            let c = args[1].clone();
            let r = self.visit(&c)?;
            let is_true = r.e.is_const_named(&Name::from("True"));
            let is_false = r.e.is_const_named(&Name::from("False"));
            if !is_true && !is_false {
                return Ok(None);
            }
            let hc = match (&r.pf, is_true) {
                (Some(p), true) => Expr::apps(c0("of_eq_true"), [c.clone(), p.clone()]),
                (Some(p), false) => Expr::apps(c0("of_eq_false"), [c.clone(), p.clone()]),
                (None, true) => c0("True.intro"),
                (None, false) => return Ok(None),
            };
            let lemma = match (hs.as_str(), is_true) {
                ("ite", true) => "if_pos",
                ("ite", false) => "if_neg",
                ("dite", true) => "dif_pos",
                _ => "dif_neg",
            };
            if !self.tm.has_const(lemma) {
                return Ok(None);
            }
            let pf = Expr::apps(
                Expr::cnst(Name::from(lemma), ls.to_vec()),
                [c, args[2].clone(), hc.clone(), args[0].clone(), args[3].clone(), args[4].clone()],
            );
            let branch = if is_true { &args[3] } else { &args[4] };
            let new = if hs == "dite" { elab::util::head_beta(&Expr::app(branch.clone(), hc)) } else { branch.clone() };
            return Ok(Some(Res { e: new, pf: Some(pf) }));
        }
        if let Some(ConstantInfo::Recursor(rv)) = self.tm.env().get(hn) {
            let mi = rv.major_idx() as usize;
            if args.len() <= mi {
                return Ok(None);
            }
            let w = self.tm.whnf(&args[mi]);
            let is_ctor = matches!(w.kind(), ExprKind::Lit(_))
                || w.get_app_fn().as_const().is_some_and(|(c, _)| matches!(self.tm.env().get(c), Some(ConstantInfo::Constructor(_))));
            if !is_ctor {
                return Ok(None);
            }
            let mut a2 = args.to_vec();
            a2[mi] = w;
            let x2 = Expr::apps(h.clone(), a2);
            let r = self.tm.el.meta.whnf_core(&x2);
            if r == x2 {
                return Ok(None);
            }
            return Ok(Some(Res { e: r, pf: None }));
        }
        Ok(None)
    }

    fn try_lemma(&mut self, l: &Lemma, e: &Expr) -> EResult<Option<Res>> {
        let s = self.tm.save();
        let r = self.try_lemma_core(l, e);
        match r {
            Ok(Some(r)) => Ok(Some(r)),
            Ok(None) | Err(_) => {
                self.tm.restore(&s);
                Ok(None)
            }
        }
    }

    fn try_lemma_core(&mut self, l: &Lemma, e: &Expr) -> EResult<Option<Res>> {
        let (proof0, ty0) = match &l.cname {
            Some(c) => {
                let p = self.tm.mk_const(c)?;
                let t = self.tm.infer(&p)?;
                (p, t)
            }
            None => (l.proof.clone(), l.ty.clone()),
        };
        let (ms, bis, concl) = self.tm.forall_meta_core(&ty0, usize::MAX, false)?;
        let concl = self.tm.instantiate(&concl);
        let mut proof = Expr::apps(proof0, ms.iter().cloned());
        let (f, args) = concl.get_app_fn_args();
        let (mut lhs, mut rhs, kind) = if f.is_const_named(&Name::from("Eq")) && args.len() == 3 {
            (args[1].clone(), args[2].clone(), 0)
        } else if f.is_const_named(&Name::from("Iff")) && args.len() == 2 {
            if !self.tm.has_const("propext") {
                return Ok(None);
            }
            (args[0].clone(), args[1].clone(), 1)
        } else if f.is_const_named(&Name::from("Ne")) && args.len() == 3 {
            if !self.tm.has_const("eq_false") {
                return Ok(None);
            }
            let lv = f.as_const().map(|(_, l)| l.to_vec()).unwrap_or_default();
            (Expr::apps(Expr::cnst(Name::from("Eq"), lv), args.iter().cloned()), c0("False"), 3)
        } else if f.is_const_named(&Name::from("Not")) && args.len() == 1 {
            if !self.tm.has_const("eq_false") {
                return Ok(None);
            }
            (args[0].clone(), c0("False"), 3)
        } else {
            if !self.tm.has_const("eq_true") {
                return Ok(None);
            }
            (concl.clone(), c0("True"), 2)
        };
        if l.rev && kind <= 1 {
            std::mem::swap(&mut lhs, &mut rhs);
        }
        let ok = self
            .tm
            .el
            .meta
            .with_transparency(elab::Transparency::Instances, |m| m.is_def_eq(&lhs, e))
            .map_err(|x| self.tm.el.merr(self.tm.span, x))?;
        if !ok {
            return Ok(None);
        }
        // Remaining arguments: instances, then hypotheses.
        for (m, bi) in ms.iter().zip(&bis) {
            let mi = self.tm.instantiate(m);
            if mi.as_mvar().is_none() {
                continue;
            }
            if *bi == BinderInfo::InstImplicit {
                self.tm.synth_inst_mvar(&mi)?;
                continue;
            }
            let mty = self.tm.infer(&mi)?;
            if !self.tm.is_prop(&mty) || !self.discharge(&mi, &mty)? {
                return Ok(None);
            }
        }
        let rhs = self.tm.instantiate(&rhs);
        let lhs = self.tm.instantiate(&lhs);
        if elab::util::has_expr_mvar(&rhs) {
            return Ok(None);
        }
        if l.perm && !expr_lt(&rhs, e) {
            return Ok(None);
        }
        proof = self.tm.instantiate(&proof);
        let pf = match kind {
            0 if !l.rev => proof,
            0 => {
                let ty = self.tm.infer(&lhs)?;
                let u = self.level(&ty)?;
                Expr::apps(Expr::cnst(Name::from("Eq.symm"), vec![u]), [ty, rhs.clone(), lhs.clone(), proof])
            }
            1 => {
                let (a, b) = if l.rev { (rhs.clone(), lhs.clone()) } else { (lhs.clone(), rhs.clone()) };
                let p = Expr::apps(c0("propext"), [a.clone(), b.clone(), proof]);
                if l.rev {
                    Expr::apps(Expr::cnst(Name::from("Eq.symm"), vec![Level::one()]), [Expr::prop(), b, a, p])
                } else {
                    p
                }
            }
            2 => Expr::apps(c0("eq_true"), [lhs.clone(), proof]),
            _ => Expr::apps(c0("eq_false"), [lhs.clone(), proof]),
        };
        Ok(Some(Res { e: rhs, pf: Some(pf) }))
    }

    /// Prove the hypothesis `?m : p` of a conditional lemma.
    fn discharge(&mut self, m: &Expr, p: &Expr) -> EResult<bool> {
        let p = self.tm.instantiate(p);
        if elab::util::has_expr_mvar(&p) {
            return Ok(false);
        }
        let decls = self.tm.el.meta.lctx().decls().to_vec();
        for d in decls.iter().rev() {
            if self.tm.is_aux(d.fvar) {
                continue;
            }
            if self.tm.el.meta.is_def_eq_no_assign(&d.ty, &p).unwrap_or(false) {
                return self.tm.is_def_eq(m, &Expr::fvar(d.fvar));
            }
        }
        if self.discharge_depth >= MAX_DISCHARGE_DEPTH {
            return Ok(false);
        }
        self.discharge_depth += 1;
        let r = self.visit(&p);
        self.discharge_depth -= 1;
        let r = r?;
        if r.e.is_const_named(&Name::from("True")) {
            let v = match r.pf {
                Some(pf) => Expr::apps(Expr::cnst(Name::from("Eq.mpr"), vec![Level::zero()]), [p.clone(), c0("True"), pf, c0("True.intro")]),
                None => c0("True.intro"),
            };
            return self.tm.is_def_eq(m, &v);
        }
        Ok(false)
    }

    // ------------------------------------------------------------------
    // Built-in steps

    fn builtin(&mut self, e: &Expr) -> EResult<Option<Res>> {
        let orig = e;
        // `HAdd.hAdd Nat Nat Nat _ a b` etc. are seen as `Nat.add a b` (they
        // are definitionally equal).
        let prim = crate::canon::nat_prim(e);
        let e = prim.as_ref().unwrap_or(e);
        let (f, args) = e.get_app_fn_args();
        let Some((n, _)) = f.as_const() else { return Ok(None) };
        let ns = n.to_string();
        // Ground Nat arithmetic: the kernel evaluates it, so the proof is rfl.
        if let Some(op) = NatOp::from_name(n)
            && args.len() == op.arity()
            && args.iter().all(|a| lit_of(a).is_some())
            && self.tm.env().extensions().nat_op(op)
        {
            let w = self.tm.el.meta.whnf(e);
            if lit_of(&w).is_some() || w.is_const_named(&Name::from("Bool.true")) || w.is_const_named(&Name::from("Bool.false")) {
                return Ok(Some(Res { e: w, pf: None }));
            }
        }
        if ns == "Nat.succ" && args.len() == 1 && lit_of(&args[0]).is_some() {
            let k = lit_of(&args[0]).expect("lit") + 1u32;
            return Ok(Some(Res { e: Expr::nat_lit(k), pf: None }));
        }
        // `a = a` ↦ True; literal (in)equalities and comparisons.
        if ns == "Eq" && args.len() == 3 {
            let (a, b) = (self.tm.instantiate(&args[1]), self.tm.instantiate(&args[2]));
            if a == b && self.tm.has_const("eq_self") {
                let u = f.as_const().map(|(_, l)| l.to_vec()).unwrap_or_default();
                let pf = Expr::apps(Expr::cnst(Name::from("eq_self"), u), [args[0].clone(), a]);
                return Ok(Some(Res { e: c0("True"), pf: Some(pf) }));
            }
            if args[0].is_const_named(&Name::from("Nat"))
                && let (Some(x), Some(y)) = (lit_of(&a), lit_of(&b))
            {
                return Ok(self.lit_prop(e, x == y, "Nat.eq_of_beq_eq_true", "Nat.ne_of_beq_eq_false", &a, &b));
            }
        }
        if (ns == "Nat.le" || ns == "Nat.lt") && args.len() == 2
            && let (Some(x), Some(y)) = (lit_of(&args[0]), lit_of(&args[1]))
        {
            let (a, b) = if ns == "Nat.lt" { (Expr::nat_lit(x.clone() + 1u32), args[1].clone()) } else { (args[0].clone(), args[1].clone()) };
            let holds = if ns == "Nat.lt" { x < y } else { x <= y };
            return Ok(self.lit_prop(orig, holds, "Nat.le_of_ble_eq_true", "Nat.not_le_of_ble_eq_false", &a, &b));
        }
        if ns == "Not" && args.len() == 1 {
            if args[0].is_const_named(&Name::from("True")) && self.tm.has_const("not_true_eq_false") {
                return Ok(Some(Res { e: c0("False"), pf: Some(c0("not_true_eq_false")) }));
            }
            if args[0].is_const_named(&Name::from("False")) && self.tm.has_const("not_false_eq_true") {
                return Ok(Some(Res { e: c0("True"), pf: Some(c0("not_false_eq_true")) }));
            }
        }
        Ok(None)
    }

    /// A literal proposition `e` that `holds` or not: `e = True` /
    /// `e = False` from the Bool-valued decision lemmas, evaluated by the
    /// kernel.
    fn lit_prop(&mut self, e: &Expr, holds: bool, yes: &str, no: &str, a: &Expr, b: &Expr) -> Option<Res> {
        let bool_refl = |v: &str| Expr::apps(Expr::cnst(Name::from("Eq.refl"), vec![Level::one()]), [c0("Bool"), c0(v)]);
        if holds {
            if !self.tm.has_const(yes) || !self.tm.has_const("eq_true") {
                return None;
            }
            let p = Expr::apps(c0(yes), [a.clone(), b.clone(), bool_refl("Bool.true")]);
            Some(Res { e: c0("True"), pf: Some(Expr::apps(c0("eq_true"), [e.clone(), p])) })
        } else {
            if !self.tm.has_const(no) || !self.tm.has_const("eq_false") {
                return None;
            }
            let p = Expr::apps(c0(no), [a.clone(), b.clone(), bool_refl("Bool.false")]);
            Some(Res { e: c0("False"), pf: Some(Expr::apps(c0("eq_false"), [e.clone(), p])) })
        }
    }
}

/// A total order on terms (for permutation lemmas).
fn expr_lt(a: &Expr, b: &Expr) -> bool {
    let (sa, sb) = (format!("{a}"), format!("{b}"));
    (sa.len(), &sa) < (sb.len(), &sb)
}

impl<'e, 'a> TacM<'e, 'a> {
    /// Unfold `f args` (see the module docs of `simp`). With `smart_only`,
    /// a structural definition is unfolded only when its major premise is
    /// a constructor (then the recursive calls are folded back).
    pub fn unfold_app(&mut self, e: &Expr, smart_only: bool) -> Option<Expr> {
        let (f, args) = e.get_app_fn_args();
        let (n, ls) = f.as_const()?;
        if let Some(r) = self.unfold_mutual(n, ls, &args) {
            return r;
        }
        let info = self.env().get(n)?;
        let ConstantInfo::Definition { value, .. } = info else { return None };
        let v = value.instantiate_lparams(info.lparams(), ls);
        let mut lam_n = 0;
        let mut body = &v;
        while let ExprKind::Lam(_, _, _, b) = body.kind() {
            lam_n += 1;
            body = b;
        }
        if args.len() < lam_n {
            return if smart_only { None } else { Some(beta(&v, &args)) };
        }
        let plain = Some(self.el.meta.whnf_core(&beta(&v, &args)));
        let (rh, rargs) = body.get_app_fn_args();
        let Some((rn, _)) = rh.as_const() else { return plain };
        let Some(ConstantInfo::Recursor(rv)) = self.env().get(rn) else { return plain };
        let rv = rv.clone();
        let mi = rv.major_idx() as usize;
        if rv.nmotives != 1 || rargs.len() <= mi {
            return if smart_only { None } else { plain };
        }
        let ni = rv.nindices as usize;
        let pos_of = |x: &Expr| -> Option<usize> {
            match x.kind() {
                ExprKind::BVar(i) if (*i as usize) < lam_n => Some(lam_n - 1 - *i as usize),
                _ => None,
            }
        };
        let Some(p) = pos_of(&rargs[mi]) else { return if smart_only { None } else { plain } };
        let mut extra_pos = Vec::new();
        for x in &rargs[mi + 1..] {
            match pos_of(x) {
                Some(q) => extra_pos.push(q),
                None => return if smart_only { None } else { plain },
            }
        }
        let mut idx_pos = Vec::new();
        for x in &rargs[mi - ni..mi] {
            match pos_of(x) {
                Some(q) => idx_pos.push(q),
                None => return if smart_only { None } else { plain },
            }
        }
        let Some((cv, _, cargs)) = self.ctor_app(&args[p]) else { return if smart_only { None } else { plain } };
        let inst = beta(&v, &args[..lam_n]);
        let (_, iargs) = inst.get_app_fn_args();
        if iargs.len() != rargs.len() {
            return if smart_only { None } else { plain };
        }
        let np = rv.nparams as usize;
        let motive = iargs[np].clone();
        let minor = iargs[np + 1 + cv.cidx as usize].clone();
        let fields: Vec<Expr> = cargs[cv.nparams as usize..].to_vec();
        // Recursive fields: those whose type is headed by the inductive.
        let mut ct = cv.cval.ty.clone();
        for _ in 0..cv.nparams {
            let ExprKind::Pi(_, _, _, b) = ct.kind() else { return plain };
            ct = b.clone();
        }
        let mut rec_fields = Vec::new();
        for fld in fields.iter() {
            let ExprKind::Pi(_, _, d, b) = ct.kind() else { return plain };
            if d.get_app_fn().is_const_named(&cv.induct) {
                rec_fields.push(fld.clone());
            } else if let ExprKind::Pi(..) = d.kind() {
                let mut t = d;
                while let ExprKind::Pi(_, _, _, b2) = t.kind() {
                    t = b2;
                }
                if t.get_app_fn().is_const_named(&cv.induct) {
                    return if smart_only { None } else { plain };
                }
            }
            ct = b.clone();
        }
        let m = extra_pos.len();
        let mut ihs = Vec::new();
        for y in rec_fields {
            // The indices of the recursive field's type.
            let yidx: Vec<Expr> = if ni == 0 {
                Vec::new()
            } else {
                let Ok(yt) = self.infer(&y) else { return if smart_only { None } else { plain } };
                let yt = self.whnf(&yt);
                let ya = yt.get_app_args();
                if ya.len() < ni {
                    return if smart_only { None } else { plain };
                }
                ya[ya.len() - ni..].to_vec()
            };
            let mt = elab::util::head_beta(&Expr::app(Expr::apps(motive.clone(), yidx.iter().cloned()), y.clone()));
            let mut doms = Vec::new();
            let mut t = mt;
            for _ in 0..m {
                if !t.is_pi() {
                    t = self.whnf(&t);
                }
                let ExprKind::Pi(nm, bi, d, b) = t.kind() else { return if smart_only { None } else { plain } };
                doms.push((nm.clone(), *bi, d.clone()));
                t = b.clone();
            }
            let mut call_args: Vec<Expr> = args[..lam_n].to_vec();
            call_args[p] = y.clone();
            for (q, ix) in idx_pos.iter().zip(yidx.iter()) {
                call_args[*q] = ix.clone();
            }
            for (k, q) in extra_pos.iter().enumerate() {
                call_args[*q] = Expr::bvar((m - 1 - k) as u32);
            }
            let mut ih = Expr::apps(f.clone(), call_args);
            for (nm, bi, d) in doms.into_iter().rev() {
                ih = Expr::lam(nm, bi, d, ih);
            }
            ihs.push(ih);
        }
        let mut all: Vec<Expr> = fields;
        all.extend(ihs);
        all.extend(iargs[mi + 1..].iter().cloned());
        let r = beta(&minor, &all);
        let r = Expr::apps(r, args[lam_n..].iter().cloned());
        Some(self.el.meta.whnf_core(&r))
    }

    /// `fᵢ a rest` for a function of a mutual block (`fᵢ x := (g x).i`):
    /// unfold `g a` on a constructor, project, and fold the projections of
    /// `g` back into calls of the block's functions. `None` if `fᵢ` is not
    /// such a function.
    fn unfold_mutual(&mut self, n: &Name, ls: &[Level], args: &[Expr]) -> Option<Option<Expr>> {
        let (g, fs) = self.el.st.mutual_folds.iter().find(|(_, fs)| fs.contains(n)).map(|(g, fs)| (g.clone(), fs.clone()))?;
        let i = fs.iter().position(|f| f == n)?;
        if args.is_empty() {
            return Some(None);
        }
        let gc = Expr::cnst(g.clone(), ls.to_vec());
        let Some(u) = self.unfold_app(&Expr::app(gc.clone(), args[0].clone()), true) else {
            return Some(None);
        };
        let k = fs.len();
        let proj = |j: usize, e: Expr| -> Expr {
            let mut e = e;
            for _ in 0..j.min(k - 1) {
                e = Expr::proj(Name::from("PProd"), 1, e);
            }
            if j < k - 1 { Expr::proj(Name::from("PProd"), 0, e) } else { e }
        };
        let r = reduce_pprod_proj(&proj(i, u));
        let folded = r.replace(&mut |s, _| {
            let mut path = Vec::new();
            let mut cur = s;
            while let ExprKind::Proj(sn, idx, x) = cur.kind() {
                if *sn != Name::from("PProd") {
                    return None;
                }
                path.push(*idx);
                cur = x;
            }
            let (h, a) = cur.get_app_fn_args();
            if !h.is_const_named(&g) || a.len() != 1 {
                return None;
            }
            path.reverse();
            let ones = path.iter().take_while(|x| **x == 1).count();
            let j = if ones == path.len() && ones == k - 1 {
                k - 1
            } else if ones + 1 == path.len() && path[ones] == 0 && ones < k - 1 {
                ones
            } else {
                return None;
            };
            Some(Expr::app(Expr::cnst(fs[j].clone(), ls.to_vec()), a[0].clone()))
        });
        Some(Some(Expr::apps(folded, args[1..].iter().cloned())))
    }

    /// Lemmas from simp arguments, `[*]`, and the `@[simp]` set.
    fn simp_lemmas(&mut self, g: MVarId, only: bool, args: &[SimpArg]) -> EResult<SimpCfg> {
        let mut cfg = SimpCfg { builtins: true, ..Default::default() };
        let mut erased: Vec<Name> = Vec::new();
        for a in args {
            if let SimpArg::Erase(n) = a {
                erased.push(Name::from_dotted(&n.dotted()));
            }
        }
        if !only {
            let names: Vec<Name> = self.el.st.simp_lemmas.clone();
            for n in names {
                if erased.iter().any(|e| *e == n || n.to_string().ends_with(&format!(".{e}"))) {
                    continue;
                }
                let Some(info) = self.env().get(&n) else { continue };
                let ty = info.ty().clone();
                if matches!(info, ConstantInfo::Definition { .. }) && !self.el.meta.is_prop(&ty).unwrap_or(false) {
                    cfg.unfold.push(n);
                    continue;
                }
                let proof = self.in_goal(g, |tm| tm.mk_const(&n))?;
                let ty = self.in_goal(g, |tm| tm.infer(&proof))?;
                push_lemma(&mut cfg, Some(n.clone()), proof, ty, false, n.to_string());
            }
        }
        for a in args {
            match a {
                SimpArg::Erase(_) => {}
                SimpArg::Star(_) => {
                    for d in self.hyps(g)? {
                        if d.is_let() {
                            continue;
                        }
                        let isp = self.in_goal(g, |tm| Ok(tm.is_prop(&d.ty)))?;
                        if isp {
                            push_lemma(&mut cfg, None, Expr::fvar(d.fvar), d.ty.clone(), false, d.name.to_string());
                        }
                    }
                }
                SimpArg::Lemma { rev, term, span } => {
                    // A definition name: unfold it; a theorem name: the constant.
                    if let syntax::TermKind::Ident { name, univs: None } = &term.kind {
                        let k = Name::from_dotted(&name.dotted());
                        let r = self.el.resolve_global(&k);
                        let is_local = self.find_hyp(g, &kname(&name.dotted())).is_ok() && name.parts.len() == 1;
                        if !is_local
                            && let Some(elab::app::Resolved::Const(c)) = r
                            && let Some(info) = self.env().get(&c)
                        {
                            let is_def = matches!(info, ConstantInfo::Definition { .. });
                            let ty = info.ty().clone();
                            let is_thm = self.el.meta.is_prop(&ty).unwrap_or(false);
                            if is_def && !is_thm {
                                cfg.unfold.push(c);
                                continue;
                            }
                            if is_thm || !is_def {
                                let proof = self.in_goal(g, |tm| tm.mk_const(&c))?;
                                let ty = self.in_goal(g, |tm| tm.infer(&proof))?;
                                push_lemma(&mut cfg, Some(c.clone()), proof, ty, *rev, c.to_string());
                                continue;
                            }
                        }
                    }
                    let saved = self.span;
                    self.span = *span;
                    let e = self.elab_in(g, term, None);
                    self.span = saved;
                    let e = e?;
                    let ty = self.in_goal(g, |tm| tm.infer(&e))?;
                    let name = self.el.pp(&e);
                    push_lemma(&mut cfg, None, e, ty, *rev, name);
                }
            }
        }
        Ok(cfg)
    }

    /// Simplify `e` in goal `g`'s context.
    pub fn simp_in(&mut self, g: MVarId, e: &Expr, cfg: &SimpCfg) -> EResult<Res> {
        let lctx = self.goal_lctx(g)?;
        self.in_lctx(lctx, |tm| {
            let mut s = Simp::new(tm, cfg.clone());
            s.visit(e)
        })
    }

    /// Simplify the target of `g`. `Ok(None)`: closed.
    pub fn simp_target(&mut self, g: MVarId, cfg: &SimpCfg) -> EResult<(Option<MVarId>, bool)> {
        let t = self.goal_type(g)?;
        let r = self.simp_in(g, &t, cfg)?;
        let r_e = self.instantiate(&r.e);
        if r.pf.is_none() && r_e == t {
            return Ok((Some(g), false));
        }
        let lctx = self.goal_lctx(g)?;
        let tag = self.goal_tag(g);
        let closed = r_e.is_const_named(&Name::from("True"));
        let eq_refl = {
            let (f, args) = r_e.get_app_fn_args();
            f.is_const_named(&Name::from("Eq")) && args.len() == 3 && args[1] == args[2]
        };
        let new_val = if closed {
            None
        } else {
            Some(self.mk_goal(lctx.clone(), r_e.clone(), tag))
        };
        let inner = match new_val {
            Some(m) => Expr::mvar(m),
            None => c0("True.intro"),
        };
        let v = match r.pf {
            Some(pf) => {
                let u = self.in_lctx(lctx.clone(), |tm| tm.get_level(&t))?;
                Expr::apps(Expr::cnst(Name::from("Eq.mpr"), vec![u]), [t.clone(), r_e.clone(), pf, inner])
            }
            None => inner,
        };
        self.assign(g, v);
        if let (Some(m), true) = (new_val, eq_refl) {
            let s = self.save();
            if self.rfl(m, elab::Transparency::Reducible).is_ok() {
                return Ok((None, true));
            }
            self.restore(&s);
        }
        Ok((new_val, true))
    }

    /// Simplify hypothesis `h`. Returns the goal (`None`: closed) and
    /// whether something changed.
    pub fn simp_hyp(&mut self, g: MVarId, h: FVarId, cfg: &SimpCfg) -> EResult<(Option<MVarId>, bool)> {
        let lctx = self.goal_lctx(g)?;
        let hty = lctx.get(h).map(|d| d.ty.clone()).expect("hyp");
        let hty = self.instantiate(&hty);
        // Do not use `h` to rewrite itself.
        let mut cfg2 = cfg.clone();
        cfg2.lemmas.retain(|l| l.proof.as_fvar() != Some(h));
        let r = self.simp_in(g, &hty, &cfg2)?;
        let r_e = self.instantiate(&r.e);
        if r.pf.is_none() && r_e == hty {
            return Ok((Some(g), false));
        }
        let proof = match r.pf {
            Some(pf) => {
                let u = self.in_lctx(lctx.clone(), |tm| tm.get_level(&hty))?;
                Expr::apps(Expr::cnst(Name::from("Eq.mp"), vec![u]), [hty.clone(), r_e.clone(), pf, Expr::fvar(h)])
            }
            None => Expr::fvar(h),
        };
        if r_e.is_const_named(&Name::from("False")) {
            self.close_with_false(g, proof)?;
            return Ok((None, true));
        }
        if r_e.is_const_named(&Name::from("True")) {
            return Ok((Some(self.try_clear(g, h)), true));
        }
        let (_, ng) = self.replace_hyp(g, h, r_e, proof)?;
        Ok((Some(ng), true))
    }

    pub fn simp_tac(
        &mut self,
        variant: &str,
        only: bool,
        args: &[SimpArg],
        loc: Option<&Location>,
        using: Option<&Term>,
    ) -> EResult<()> {
        let g = self.main_goal()?;
        let mut args = args.to_vec();
        let mut loc = loc.cloned();
        if variant.starts_with("simp_all") {
            args.push(SimpArg::Star(self.span));
            loc = Some(Location { hyps: Vec::new(), goal: true, wildcard: true, span: self.span });
        }
        let cfg = self.simp_lemmas(g, only, &args)?;
        let lenient = variant.starts_with("simpa") || variant == "simp_arith" || variant == "norm_num" || variant.starts_with("simp_all");
        let (hyps, goal, wildcard) = match &loc {
            None => (Vec::new(), true, false),
            Some(l) => (l.hyps.iter().map(|h| h.dotted()).collect::<Vec<_>>(), l.goal || l.wildcard, l.wildcard),
        };
        let mut progress = false;
        let mut cur = Some(g);
        if wildcard {
            for d in self.hyps(g)? {
                let Some(gq) = cur else { break };
                let isp = self.in_goal(gq, |tm| Ok(tm.is_prop(&d.ty)))?;
                if !isp || !self.goal_lctx(gq)?.contains(d.fvar) {
                    continue;
                }
                let (ng, p) = self.simp_hyp(gq, d.fvar, &cfg)?;
                progress |= p;
                cur = ng;
            }
        }
        for h in &hyps {
            let Some(gq) = cur else { break };
            let d = self.find_hyp(gq, &kname(h))?;
            let (ng, p) = self.simp_hyp(gq, d.fvar, &cfg)?;
            progress |= p;
            cur = ng;
        }
        if goal && let Some(gq) = cur {
            let (ng, p) = self.simp_target(gq, &cfg)?;
            progress |= p;
            cur = ng;
        }
        self.replace_main(cur.into_iter().collect());
        if variant.starts_with("simpa") {
            if let Some(gq) = cur {
                match using {
                    Some(u) => {
                        let e = self.elab_in(gq, u, None)?;
                        let ty = self.in_goal(gq, |tm| tm.infer(&e))?;
                        let (h, g2) = self.assert_hyp(gq, Name::from("h✝"), ty, e)?;
                        let (g3, _) = self.simp_hyp(g2, h, &cfg)?;
                        self.replace_main(g3.into_iter().collect());
                        if let Some(g3) = g3 {
                            self.assumption(g3)?;
                            self.replace_main(vec![]);
                        }
                    }
                    None => {
                        self.assumption(gq)?;
                        self.replace_main(vec![]);
                    }
                }
            }
            return Ok(());
        }
        if (variant == "simp_arith" || variant == "norm_num")
            && let Some(gq) = cur
        {
            let s = self.save();
            let r = self.decide(gq).or_else(|_| {
                self.restore(&s);
                self.omega(gq)
            });
            match r {
                Ok(()) => {
                    self.replace_main(vec![]);
                    return Ok(());
                }
                Err(e) if !progress => return Err(e),
                Err(_) => self.restore(&s),
            }
        }
        if !progress && !lenient {
            return err(self.span, "simp made no progress");
        }
        Ok(())
    }

    /// `unfold f g (at h)`.
    pub fn unfold_tac(&mut self, names: &[String], at: Option<&[syntax::TokenTree]>) -> EResult<()> {
        // Definitions by well-founded recursion: rewrite each occurrence once
        // with its `f.eq_def`.
        if at.is_none() && names.len() == 1
            && let Some(elab::app::Resolved::Const(c)) = self.el.resolve_global(&Name::from_dotted(&names[0]))
            && let Some(eqn) = self.el.st.eqn_lemmas.get(&c).cloned()
        {
            return self.unfold_eqn_tac(&c, &eqn);
        }
        let g = self.main_goal()?;
        let mut cfg = SimpCfg { unfold_always: true, ..Default::default() };
        for n in names {
            match self.el.resolve_global(&Name::from_dotted(n)) {
                Some(elab::app::Resolved::Const(c)) => cfg.unfold.push(c),
                // As in Lean, the declaration being defined is a local (the
                // recursive reference), which has nothing to unfold, even
                // when a global of the same short name exists.
                Some(elab::app::Resolved::Local(e)) => {
                    let full = self.el.pending_consts.iter().rev().find(|(_, x)| *x == e).map(|(m, _)| m.clone());
                    let mut msg = format!("unfold failed: local variable `{n}` has no definition");
                    if let Some(full) = full {
                        msg.push_str(&format!(" (`{n}` refers to `{full}`, the declaration being defined)"));
                    }
                    let root = Name::from_dotted(n);
                    if self.env().contains(&root) {
                        msg.push_str(&format!("; write `_root_.{n}` for the global `{n}`"));
                    }
                    return err(self.span, msg);
                }
                None => {
                    if let Some(c) = self.el.failed_decl(&Name::from_dotted(n)) {
                        return Err(self.el.failed_decl_error(&c, self.span));
                    }
                    return err(self.span, format!("unknown constant `{n}`"));
                }
            }
        }
        let mut cur = Some(g);
        let mut progress = false;
        match at {
            None => {
                let (ng, p) = self.simp_target(g, &cfg)?;
                progress |= p;
                cur = ng;
            }
            Some(hs) => {
                // `at h₁ h₂ ⊢` or `at *` (every hypothesis, then the goal).
                let wildcard = hs.iter().any(|t| crate::raw::leaf(t) == Some("*"));
                let goal = wildcard || hs.iter().any(|t| crate::raw::leaf(t) == Some("⊢"));
                if wildcard {
                    for d in self.hyps(g)? {
                        let Some(gq) = cur else { break };
                        if d.is_let() || !self.goal_lctx(gq)?.contains(d.fvar) {
                            continue;
                        }
                        let s = self.save();
                        match self.simp_hyp(gq, d.fvar, &cfg) {
                            Ok((ng, p)) => {
                                progress |= p;
                                cur = ng;
                            }
                            Err(_) => self.restore(&s),
                        }
                    }
                } else {
                    let named: Vec<syntax::TokenTree> =
                        hs.iter().filter(|t| crate::raw::leaf(t) != Some("⊢")).cloned().collect();
                    for h in crate::raw::names(&named)?.into_iter().flatten() {
                        let Some(gq) = cur else { break };
                        let d = self.find_hyp(gq, &kname(&h))?;
                        let (ng, p) = self.simp_hyp(gq, d.fvar, &cfg)?;
                        progress |= p;
                        cur = ng;
                    }
                }
                if goal && let Some(gq) = cur {
                    let (ng, p) = self.simp_target(gq, &cfg)?;
                    progress |= p;
                    cur = ng;
                }
            }
        }
        if !progress {
            return err(self.span, format!("unfold failed: nothing to unfold ({})", names.join(", ")));
        }
        self.replace_main(cur.into_iter().collect());
        Ok(())
    }
}

impl<'e, 'a> TacM<'e, 'a> {
    fn unfold_eqn_tac(&mut self, c: &Name, eqn: &Name) -> EResult<()> {
        let g = self.main_goal()?;
        let target = self.goal_type(g)?;
        let target = self.instantiate(&target);
        let eq_c = self.mk_const(eqn)?;
        let eq_ty = self.infer(&eq_c)?;
        let mut arity = 0;
        let mut t = &eq_ty;
        while let ExprKind::Pi(_, _, _, b) = t.kind() {
            arity += 1;
            t = b;
        }
        let mut occs: Vec<Expr> = Vec::new();
        target.for_each(&mut |s, _| {
            let (h, args) = s.get_app_fn_args();
            if h.is_const_named(c) && args.len() == arity && !s.has_loose_bvars() && !occs.contains(s) {
                occs.push(s.clone());
            }
            true
        });
        if occs.is_empty() {
            return err(self.span, format!("unfold failed: nothing to unfold ({c})"));
        }
        let mut cur = g;
        for o in occs {
            let eq_c = self.mk_const(eqn)?;
            let rule = Expr::apps(eq_c, o.get_app_args().iter().cloned());
            let s = self.save();
            match self.rewrite_target(cur, &rule, false) {
                Ok((ng, _)) => cur = ng,
                Err(_) => self.restore(&s),
            }
        }
        self.replace_main(vec![cur]);
        Ok(())
    }
}

/// Reduce projections of `PProd.mk` (only those).
fn reduce_pprod_proj(e: &Expr) -> Expr {
    match e.kind() {
        ExprKind::Proj(s, i, x) => {
            let x2 = reduce_pprod_proj(x);
            let (h, a) = x2.get_app_fn_args();
            if h.is_const_named(&Name::from_dotted("PProd.mk")) && a.len() == 4 {
                a[2 + *i as usize].clone()
            } else {
                Expr::proj(s.clone(), *i, x2)
            }
        }
        _ => e.clone(),
    }
}

pub(crate) fn push_lemma(cfg: &mut SimpCfg, cname: Option<Name>, proof: Expr, ty: Expr, rev: bool, name: String) {
    let (head, perm) = lemma_head(&ty, rev);
    cfg.lemmas.push(Lemma { cname, proof, ty, rev, name, head, perm });
}
