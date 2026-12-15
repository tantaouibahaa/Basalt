//! The elaborator's local context: the free variables in scope, in the
//! order they were introduced, with their types, optional let-values and
//! binder info.
//!
//! Free-variable ids are globally unique (`FVarId::fresh`) and a local's
//! type and value never change after creation, so a declaration can be
//! looked up by id in any context that contains it, and "context A is
//! contained in context B" is just inclusion of id sets.
//!
//! Every metavariable stores the local context it was created in. Contexts
//! are shared behind `Arc` and copied on write, so creating many
//! metavariables in the same scope is cheap.

use kernel::{BinderInfo, Expr, FVarId, Name};
use rustc_hash::FxHashMap;

#[derive(Clone, Debug)]
pub struct LocalDecl {
    pub fvar: FVarId,
    pub name: Name,
    pub bi: BinderInfo,
    pub ty: Expr,
    /// `Some` for let-bound locals.
    pub value: Option<Expr>,
}

impl LocalDecl {
    pub fn to_expr(&self) -> Expr {
        Expr::fvar(self.fvar)
    }
    pub fn is_let(&self) -> bool {
        self.value.is_some()
    }
}

#[derive(Clone, Debug, Default)]
pub struct LocalContext {
    decls: Vec<LocalDecl>,
    index: FxHashMap<FVarId, usize>,
}

impl LocalContext {
    pub fn new() -> LocalContext {
        LocalContext::default()
    }

    pub fn push(&mut self, d: LocalDecl) {
        self.index.insert(d.fvar, self.decls.len());
        self.decls.push(d);
    }

    /// Insert `d` at position `pos` (`0 ≤ pos ≤ len`), before the locals
    /// now at `pos..`. The caller guarantees that `d`'s type does not
    /// mention them.
    pub fn insert(&mut self, pos: usize, d: LocalDecl) {
        self.decls.insert(pos, d);
        for (i, d) in self.decls.iter().enumerate().skip(pos) {
            self.index.insert(d.fvar, i);
        }
    }

    /// Remove the declaration `id` (no later local may depend on it).
    pub fn remove(&mut self, id: FVarId) {
        let Some(pos) = self.index.remove(&id) else { return };
        self.decls.remove(pos);
        for (i, d) in self.decls.iter().enumerate().skip(pos) {
            self.index.insert(d.fvar, i);
        }
    }

    /// Change the user name of `id` (a display and lookup name only: the
    /// local itself, its type and value, are unchanged).
    pub fn set_name(&mut self, id: FVarId, name: Name) {
        if let Some(&i) = self.index.get(&id) {
            self.decls[i].name = name;
        }
    }

    /// Drop every declaration after the first `len`.
    pub fn truncate(&mut self, len: usize) {
        while self.decls.len() > len {
            let d = self.decls.pop().expect("nonempty");
            self.index.remove(&d.fvar);
        }
    }

    pub fn len(&self) -> usize {
        self.decls.len()
    }
    pub fn is_empty(&self) -> bool {
        self.decls.is_empty()
    }
    pub fn get(&self, id: FVarId) -> Option<&LocalDecl> {
        self.index.get(&id).map(|&i| &self.decls[i])
    }
    pub fn contains(&self, id: FVarId) -> bool {
        self.index.contains_key(&id)
    }
    /// Position of `id` in introduction order.
    pub fn position(&self, id: FVarId) -> Option<usize> {
        self.index.get(&id).copied()
    }
    pub fn decls(&self) -> &[LocalDecl] {
        &self.decls
    }
    pub fn fvars(&self) -> Vec<FVarId> {
        self.decls.iter().map(|d| d.fvar).collect()
    }

    /// Every local of `self` is also in `other`.
    pub fn is_subset_of(&self, other: &LocalContext) -> bool {
        self.decls.len() <= other.decls.len() && self.decls.iter().all(|d| other.contains(d.fvar))
    }

    /// The locals of `self` that are also in `other`, in `self`'s order.
    pub fn intersect(&self, other: &LocalContext) -> LocalContext {
        let mut r = LocalContext::new();
        for d in &self.decls {
            if other.contains(d.fvar) {
                r.push(d.clone());
            }
        }
        r
    }

    /// `self` without the locals in `remove`.
    pub fn without(&self, remove: &[FVarId]) -> LocalContext {
        let mut r = LocalContext::new();
        for d in &self.decls {
            if !remove.contains(&d.fvar) {
                r.push(d.clone());
            }
        }
        r
    }
}
