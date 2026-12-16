//! `decide`: synthesize `inst : Decidable p`, evaluate `Decidable.decide p
//! inst` to `true` (default transparency; the kernel re-checks it with its
//! `Nat` acceleration), and close the goal with
//! `of_decide_eq_true p inst (Eq.refl true)`.
//!
//! It fails with an error, as Lean's "failed to reduce to true/false", when
//! the instance reduces to something else (typically a term stuck on a
//! free variable), and with a resource-limit error when the reduction runs
//! into the elaborator's recursion budget (`elab::depth`), e.g. unary
//! evaluation of a large numeral that is not closed.
//!
//! **Irrelevant free variables.** Both kernels evaluate `Nat` operations
//! with big integers only on terms without free variables (DESIGN.md §9a,
//! as in Lean). A proposition such as `(PAGE_SIZE c - 1).toNat = 4095`,
//! with `PAGE_SIZE c := (4096 : UInt64)` ignoring its argument, is about
//! numerals but mentions the local `c`, so the kernels would evaluate it in
//! unary. (The elaborator evaluates it with big integers,
//! `elab/src/whnf.rs`, `reduce_nat`, and counts that in
//! `elab::depth::open_nat_evals`.) When the direct attempt fails, or
//! succeeds only through such an evaluation, and the proposition has free
//! variables, `decide` (and `rfl`, and `cases` on an equation) try again on
//! [`TacM::close_consts`] of it, where such applications are unfolded to
//! the closed terms they are equal to by definition; the proof is of the
//! closed proposition, which the kernel compares with the goal by
//! congruence and unfolding (cheap: no arithmetic on the locals).

use crate::tacm::{TacM, c0, err};
use elab::EResult;
use kernel::expr::MVarId;
use kernel::{Expr, ExprKind, Level, Name};

impl<'e, 'a> TacM<'e, 'a> {
    pub fn decide(&mut self, g: MVarId) -> EResult<()> {
        for c in ["Decidable", "Decidable.decide", "of_decide_eq_true"] {
            if !self.has_const(c) {
                return err(self.span, format!("decide: `{c}` is not declared"));
            }
        }
        let p = self.goal_type(g)?;
        let p = self.instantiate(&p);
        if elab::util::has_expr_mvar(&p) {
            let s = self.pp_g(g, &p);
            return err(self.span, format!("decide: the proposition contains metavariables\n  {s}"));
        }
        let evals = elab::depth::open_nat_evals();
        // The proof, the proposition it proves, and whether the closed
        // proposition was tried.
        let (pf, prop, closed_tried) = match self.decide_prop(g, &p) {
            // Evaluated without arithmetic on open terms: the kernels can
            // follow.
            Ok(pf) if elab::depth::open_nat_evals() == evals || !p.has_fvar() => (pf, p.clone(), false),
            // Evaluated with arithmetic on terms with locals, which the
            // kernels would only redo in unary: prefer the proposition with
            // the applications that ignore their local arguments unfolded,
            // if that is decided too (see the module documentation).
            Ok(pf) => {
                let closed = self.in_goal(g, |tm| Ok(tm.close_consts(&p)))?;
                match closed {
                    Some(p2) => match self.decide_prop(g, &p2) {
                        Ok(pf2) => (pf2, p2, true),
                        Err(_) => (pf, p.clone(), true),
                    },
                    None => (pf, p.clone(), true),
                }
            }
            Err(e) => {
                // Retry with the applications that ignore their local
                // arguments unfolded (see the module documentation).
                let closed = if p.has_fvar() { self.in_goal(g, |tm| Ok(tm.close_consts(&p)))? } else { None };
                match closed {
                    Some(p2) => (self.decide_prop(g, &p2).map_err(|_| e)?, p2, true),
                    None => return Err(e),
                }
            }
        };
        // The kernel must be able to re-check the proof (see
        // `kernel_precheck`). Only the proof chosen is checked: an open
        // attempt replaced by the closed one may be far too expensive for
        // the kernel, which evaluates open terms in unary.
        let pf = match self.in_goal(g, |tm| tm.kernel_precheck(&pf, &prop, "decide")) {
            Ok(()) => pf,
            Err(e) => {
                // The closed proposition may be within the kernel's reach.
                let closed =
                    if closed_tried || !p.has_fvar() { None } else { self.in_goal(g, |tm| Ok(tm.close_consts(&p)))? };
                let Some(p2) = closed else { return Err(e) };
                match self.decide_prop(g, &p2) {
                    Ok(pf2) if self.in_goal(g, |tm| tm.kernel_precheck(&pf2, &p2, "decide")).is_ok() => pf2,
                    _ => return Err(e),
                }
            }
        };
        self.assign(g, pf);
        Ok(())
    }

    /// `e` with the subterms that mention free variables only in places
    /// that do not matter replaced by closed terms they are definitionally
    /// equal to (see [`close_term`]); `None` if nothing changed. Subterms
    /// that really depend on a local are kept as they are.
    pub(crate) fn close_consts(&mut self, e: &Expr) -> Option<Expr> {
        let mut st = Closer::default();
        let meta = &mut self.el.meta;
        let mut changed = false;
        let r = e.replace(&mut |s, _| {
            if !s.has_fvar() {
                return Some(s.clone());
            }
            if s.has_loose_bvars() || s.as_fvar().is_some() {
                return None;
            }
            let c = close_term(meta, &mut st, s, 0)?;
            changed |= c != *s;
            Some(c)
        });
        changed.then_some(r)
    }

    /// A proof of `p` (which must be `g`'s goal up to definitional
    /// equality) by evaluating its `Decidable` instance.
    fn decide_prop(&mut self, g: MVarId, p: &Expr) -> EResult<Expr> {
        let p = p.clone();
        self.in_goal(g, |tm| {
            let dty = Expr::app(c0("Decidable"), p.clone());
            let mut steps = 0;
            let inst = match tm.el.synth_instance(&dty, 0, &mut steps) {
                Some(i) => tm.instantiate(&i),
                None => {
                    let s = tm.el.pp(&p);
                    return err(tm.span, format!("failed to synthesize\n  Decidable ({s})"));
                }
            };
            let d = Expr::apps(c0("Decidable.decide"), [p.clone(), inst.clone()]);
            let trips = elab::depth::trips();
            let v = tm.el.meta.whnf(&d);
            if elab::depth::trips() != trips {
                // The reduction gave up part way (`elab::depth`): whatever it
                // returned is not the instance's normal form.
                let s = tm.el.pp(&p);
                let limit = elab::depth::limit_message();
                return err(
                    tm.span,
                    format!("decide failed: reducing the `Decidable` instance for\n  {s}\nto `true` or `false` hit a {limit}"),
                );
            }
            if v.is_const_named(&Name::from("Bool.true")) {
                let refl = Expr::apps(Expr::cnst(Name::from("Eq.refl"), vec![Level::one()]), [c0("Bool"), c0("Bool.true")]);
                return Ok(Expr::apps(c0("of_decide_eq_true"), [p.clone(), inst, refl]));
            }
            let s = tm.el.pp(&p);
            if v.is_const_named(&Name::from("Bool.false")) {
                return err(tm.span, format!("decide failed: the proposition\n  {s}\nis false"));
            }
            let r = tm.el.pp(&v);
            err(tm.span, format!("decide failed: the instance for\n  {s}\ndid not reduce to `true` or `false`, but to\n  {r}"))
        })
    }
}

/// The start of the error [`TacM::kernel_precheck`] reports.
pub(crate) const KERNEL_LIMIT_MSG: &str = "checking the proof exceeds the kernel's resource limits";

impl<'e, 'a> TacM<'e, 'a> {
    /// Check `pf : ty` (in the current local context) with the kernel, as
    /// the declaration will be checked, and fail if the kernel runs into
    /// its resource limits (`DESIGN.md` §7a).
    ///
    /// The elaborator's recursion budget (`elab::depth`, 20000) is larger
    /// than the kernel's (`kernel::tc::DEFAULT_MAX_REC_DEPTH`, 4000), and
    /// the two reduce differently (§9a), so an evaluation that succeeds in
    /// the elaborator can still be too deep for the kernel. The tactics that
    /// prove by evaluation (`decide`, `rfl`) call this so that the error is
    /// reported at the tactic, naming the kernel's limit, instead of as a
    /// `DeepRecursion` rejection of the whole declaration. Other kernel
    /// errors are left to the declaration's own check (this only improves
    /// the error, it is not a soundness check), and so is a term that still
    /// has metavariables.
    pub(crate) fn kernel_precheck(&mut self, pf: &Expr, ty: &Expr, what: &str) -> EResult<()> {
        match self.el.meta.kernel_check(pf, Some(ty)) {
            Err(elab::MetaError::Kernel(e)) if e.is_resource() => {
                let s = self.el.pp(ty);
                let m = match &e {
                    kernel::KernelError::DeepRecursion(m) | kernel::KernelError::MemoryLimit(m) => m.clone(),
                    e => e.to_string(),
                };
                err(
                    self.span,
                    format!(
                        "{what} failed: {KERNEL_LIMIT_MSG} ({m}; the kernel's recursion limit is {}, the \
                         elaborator's {})\n  {s}\nThe elaborator's evaluation succeeded, but the kernel would \
                         reject the declaration: prove it in smaller steps (lemmas, induction, `simp`, \
                         `omega`) instead of by evaluation.",
                        self.el.meta.env().max_rec_depth(),
                        elab::depth::max_rec_depth()
                    ),
                )
            }
            _ => Ok(()),
        }
    }
}

/// Memo and work budget of [`close_term`].
#[derive(Default)]
struct Closer {
    memo: std::collections::HashMap<Expr, Option<Expr>>,
    work: usize,
}

/// Most calls of [`close_term`] for one proposition, and its deepest
/// recursion (it only runs when the direct attempt failed).
const CLOSE_WORK: usize = 20_000;
const CLOSE_DEPTH: u32 = 200;

/// A term without free variables definitionally equal to `e`, if there is
/// one this finds: an application or projection whose arguments can all be
/// closed is rebuilt from the closed arguments; otherwise `e` is put in
/// weak head normal form (default transparency) and the result is closed
/// in the same way. So `pageLo ⟨false, x⟩` becomes the closed bit list it
/// unfolds to (`x` only feeds a field that `pageLo` ignores), while
/// `x + 1` has no closed form. Reductions that hit the elaborator's
/// recursion budget give up.
fn close_term(m: &mut elab::Meta<'_>, st: &mut Closer, e: &Expr, depth: u32) -> Option<Expr> {
    if !e.has_fvar() {
        return Some(e.clone());
    }
    if e.has_loose_bvars() || e.has_mvar() || e.as_fvar().is_some() || depth > CLOSE_DEPTH {
        return None;
    }
    if let Some(r) = st.memo.get(e) {
        return r.clone();
    }
    st.work += 1;
    if st.work > CLOSE_WORK {
        return None;
    }
    let r = close_term_core(m, st, e, depth);
    st.memo.insert(e.clone(), r.clone());
    r
}

fn close_term_core(m: &mut elab::Meta<'_>, st: &mut Closer, e: &Expr, depth: u32) -> Option<Expr> {
    // Syntactically: the same head with closed arguments.
    match e.kind() {
        ExprKind::App(..) => {
            let (f, args) = e.get_app_fn_args();
            if f.as_const().is_some() {
                let mut out = Vec::with_capacity(args.len());
                for a in args.iter() {
                    match close_term(m, st, a, depth + 1) {
                        Some(c) => out.push(c),
                        None => break,
                    }
                }
                if out.len() == args.len() {
                    return Some(Expr::apps(f.clone(), out));
                }
            }
        }
        ExprKind::Proj(s, i, x) => {
            if let Some(c) = close_term(m, st, x, depth + 1) {
                return Some(Expr::proj(s.clone(), *i, c));
            }
        }
        _ => {}
    }
    // Semantically: reduce the head and try again.
    let trips = elab::depth::trips();
    let w = m.with_transparency(elab::Transparency::Default, |m| m.whnf(e));
    if elab::depth::trips() != trips || w == *e {
        return None;
    }
    close_term(m, st, &w, depth + 1)
}
