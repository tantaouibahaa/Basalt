//! The elaborator's ground truth: hand a finished term to the kernel.
//!
//! `kernel_check` instantiates the metavariables of a term (and of an
//! expected type), closes both over the whole current local context
//! (`fun`/`let` for the term, `Π`/`let` for the type) and asks a fresh
//! `kernel::TypeChecker` to infer the term's type and compare it with the
//! expected type. Nothing the Meta layer computed is trusted.

use crate::error::{MetaError, MetaResult};
use crate::meta::Meta;
use crate::util::has_expr_mvar;
use kernel::{Expr, TypeChecker};

impl<'a> Meta<'a> {
    /// Check `e` (and that it has type `expected`, if given) with the
    /// kernel. Returns the kernel's type of the closed term.
    pub fn kernel_check(&mut self, e: &Expr, expected: Option<&Expr>) -> MetaResult<Expr> {
        let e = self.instantiate_mvars(e);
        if e.has_mvar() {
            return Err(MetaError::UnassignedMVars(e));
        }
        let lctx = self.lctx_arc();
        for d in lctx.decls() {
            for x in std::iter::once(&d.ty).chain(d.value.iter()) {
                let x = self.instantiate_mvars(x);
                if x.has_mvar() || has_expr_mvar(&x) {
                    return Err(MetaError::UnassignedMVars(x));
                }
            }
        }
        let fvars = lctx.fvars();
        let closed = self.mk_binding(&lctx, &fvars, &e, false)?;
        let lparams = self.lparams.clone();
        let mut tc = TypeChecker::new(self.env, &lparams);
        let ty = tc.infer(&closed)?;
        if let Some(exp) = expected {
            let exp = self.instantiate_mvars(exp);
            if exp.has_mvar() {
                return Err(MetaError::UnassignedMVars(exp));
            }
            let closed_exp = self.mk_binding(&lctx, &fvars, &exp, true)?;
            tc.ensure_type(&closed_exp)?;
            if !tc.is_def_eq(&ty, &closed_exp)? {
                return Err(MetaError::KernelTypeMismatch { term: closed, expected: closed_exp, got: ty });
            }
        }
        Ok(ty)
    }
}
