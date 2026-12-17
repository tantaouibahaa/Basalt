//! The environment: constants added by replay, plus the built-in switches
//! (Nat literals, the standard Bool, accelerated Nat operations, quotients).

use crate::expr::Expr;
use crate::name::Name;
use crate::nat::Op;
use std::collections::HashMap;
use std::rc::Rc;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QuotKind {
    Type,
    Mk,
    Lift,
    Ind,
}

/// A definition's reducibility hint (EXPORT.md §5). It only orders
/// unfolding in lazy delta (abbreviations first, opaque-hinted last, as in
/// Lean); it never decides whether something is unfolded, so it cannot
/// change a verdict.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Hint {
    Opaque,
    Regular,
    Abbrev,
}

#[derive(Debug)]
pub struct Rule {
    pub ctor: Name,
    pub nfields: usize,
    pub rhs: Expr,
}

#[derive(Debug)]
pub enum Kind {
    Axiom,
    /// A definition with its (computed) unfolding height and its hint.
    Def {
        value: Expr,
        height: u32,
        hint: Hint,
    },
    Thm {
        value: Expr,
    },
    Opaque {
        value: Expr,
    },
    Quot(QuotKind),
    Induct {
        nparams: usize,
        nindices: usize,
        all: Vec<Name>,
        ctors: Vec<Name>,
        is_rec: bool,
        is_reflexive: bool,
        is_prop: bool,
    },
    Ctor {
        induct: Name,
        cidx: usize,
        nparams: usize,
        nfields: usize,
    },
    Rec {
        all: Vec<Name>,
        induct: Name,
        nparams: usize,
        nindices: usize,
        nmotives: usize,
        nminors: usize,
        k: bool,
        rules: Vec<Rule>,
    },
}

#[derive(Debug)]
pub struct Const {
    pub name: Name,
    pub lparams: Vec<Name>,
    pub ty: Expr,
    pub kind: Kind,
}

#[derive(Default)]
pub struct Env {
    consts: HashMap<Name, Rc<Const>>,
    /// Nat literals are typeable (Nat has the standard shape).
    pub nat: bool,
    /// Bool has the standard shape (DESIGN.md §9a).
    pub bool: bool,
    /// Accelerated Nat operations (DESIGN.md §9a).
    pub accel: HashMap<Name, Op>,
    pub quot: bool,
    /// Memory budget of each checker (`tc::MEMORY` when 0): a test may
    /// raise it for one run (`check_export_report_with`).
    pub memory: u64,
}

impl Env {
    /// An empty environment whose checkers have `memory` units of memory.
    pub fn with_memory(memory: u64) -> Env {
        Env { memory, ..Env::default() }
    }

    pub fn get(&self, n: &Name) -> Option<&Rc<Const>> {
        self.consts.get(n)
    }

    pub fn contains(&self, n: &Name) -> bool {
        self.consts.contains_key(n)
    }

    pub fn insert(&mut self, c: Const) {
        self.consts.insert(c.name.clone(), Rc::new(c));
    }

    pub fn remove(&mut self, n: &Name) {
        self.consts.remove(n);
    }

    /// Structure-like for eta and iota: one type in its block, one
    /// constructor, no indices, not recursive. Returns (nparams, ctor name).
    pub fn struct_like(&self, n: &Name) -> Option<(usize, Name)> {
        match &self.get(n)?.kind {
            Kind::Induct { nparams, nindices: 0, all, ctors, is_rec: false, .. }
                if all.len() == 1 && ctors.len() == 1 =>
            {
                Some((*nparams, ctors[0].clone()))
            }
            _ => None,
        }
    }

    /// Projectable: one type in its block, one constructor, no indices.
    pub fn projectable(&self, n: &Name) -> Option<(usize, Name)> {
        match &self.get(n)?.kind {
            Kind::Induct { nparams, nindices: 0, all, ctors, .. } if all.len() == 1 && ctors.len() == 1 => {
                Some((*nparams, ctors[0].clone()))
            }
            _ => None,
        }
    }

    pub fn ctor_info(&self, n: &Name) -> Option<(Name, usize, usize)> {
        match &self.get(n)?.kind {
            Kind::Ctor { induct, nparams, nfields, .. } => Some((induct.clone(), *nparams, *nfields)),
            _ => None,
        }
    }
}
