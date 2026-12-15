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

use crate::tacm::{TacM, c0, err};
use elab::EResult;
use kernel::expr::MVarId;
use kernel::{Expr, Level, Name};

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
        let pf = self.in_goal(g, |tm| {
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
        })?;
        self.assign(g, pf);
        Ok(())
    }
}
