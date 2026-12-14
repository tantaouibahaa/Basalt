//! The canonical exporter (EXPORT.md §10).
//!
//! Tables are hash-consed by *exact* structure: two expressions share an id
//! only if they agree on structure, binder names and binder infos (the
//! kernel's `Expr::eq` is alpha-equivalence, which is too coarse here). The
//! key of an expression is built from the ids of its children, so the key
//! comparison is exact and O(1) per node. All walks use explicit stacks, so
//! deep terms cannot overflow the call stack.

use crate::syntax::escape;
use kernel::env::{ConstantInfo, QuotKind, ReducibilityHint, names};
use kernel::expr::{BinderInfo, ExprKind, Literal};
use kernel::inductive::rec_name;
use kernel::level::LevelKind;
use kernel::{Declaration, Environment, Expr, Level, Name};
use num_bigint::BigUint;
use std::collections::HashMap;
use std::fmt;
use std::fmt::Write as _;
use std::sync::Arc;

/// Why a declaration cannot be exported.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WriteError {
    /// Free variables are checker-internal and never exported (§4.2).
    FreeVariable { decl: Name },
    /// A table outgrew the 2³²−1 id range.
    TooLarge,
}

impl fmt::Display for WriteError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            WriteError::FreeVariable { decl } => write!(f, "declaration `{decl}` contains a free variable or metavariable"),
            WriteError::TooLarge => write!(f, "a table exceeds 2^32-1 entries"),
        }
    }
}

impl std::error::Error for WriteError {}

/// Export `decls` in order. If `expected` is given, also write an
/// `EXPECTED` section with every constant that environment holds for the
/// derived constants of `decls` (see [`expected_constants`]).
///
/// # Panics
/// If a declaration contains a free variable (such a declaration is never
/// accepted by the kernel). Use [`try_write`] to get an error instead.
pub fn write(decls: &[Declaration], expected: Option<&Environment>) -> String {
    try_write(decls, expected).unwrap_or_else(|e| panic!("export::write: {e}"))
}

/// Fallible [`write`].
pub fn try_write(decls: &[Declaration], expected: Option<&Environment>) -> Result<String, WriteError> {
    match expected {
        None => write_parts(decls, None),
        Some(env) => write_parts(decls, Some(&expected_constants(decls, env))),
    }
}

/// Syntactic over-approximation of "this inductive block is nested": some
/// constructor type contains an application of a constant outside the block
/// with an argument that mentions the block. Over-approximating only adds a
/// harmless `FEAT` line; the checker still decides positivity.
fn is_nested_block(d: &Declaration) -> bool {
    let Declaration::Inductive(ind) = d else { return false };
    let block: Vec<&Name> = ind.types.iter().map(|t| &t.name).collect();
    let mentions = |e: &Expr| e.find_const(&mut |n| block.contains(&n));
    ind.types.iter().flat_map(|t| &t.ctors).any(|c| {
        let mut found = false;
        c.ty.for_each(&mut |e, _| {
            if found {
                return false;
            }
            if e.is_app() {
                let (h, args) = e.get_app_fn_args();
                if h.as_const().is_some_and(|(n, _)| !block.contains(&n)) && args.iter().any(&mentions) {
                    found = true;
                }
            }
            true
        });
        found
    })
}

/// Export `decls` followed, if `expected` is `Some`, by an `EXPECTED`
/// section with exactly those constants (in that order). Constants that
/// have no `X…` line kind (axioms, definitions, …) are skipped.
pub fn write_parts(decls: &[Declaration], expected: Option<&[ConstantInfo]>) -> Result<String, WriteError> {
    let mut w = Writer::new();
    w.out.push_str("PROVER-EXPORT 1 0\n");
    if decls.iter().any(is_nested_block) {
        w.out.push_str("FEAT nested-inductive\n");
    }
    for d in decls {
        w.decl(d)?;
    }
    if let Some(xs) = expected {
        w.out.push_str("EXPECTED\n");
        for c in xs {
            w.expected(c)?;
        }
    }
    w.out.push_str("END\n");
    Ok(w.out)
}

/// The derived constants of `decls` as `env` holds them, in the order the
/// `EXPECTED` section lists them (§10): per `IND` line its types, then its
/// constructors, then its recursors; per `QUOT` line the four quotient
/// constants. Names missing from `env` are skipped.
pub fn expected_constants(decls: &[Declaration], env: &Environment) -> Vec<ConstantInfo> {
    let mut out = Vec::new();
    for d in decls {
        let names: Vec<Name> = match d {
            Declaration::Inductive(ind) => {
                let mut v: Vec<Name> = ind.types.iter().map(|t| t.name.clone()).collect();
                v.extend(ind.types.iter().flat_map(|t| t.ctors.iter().map(|c| c.name.clone())));
                v.extend(ind.types.iter().map(|t| rec_name(&t.name)));
                v
            }
            Declaration::QuotInit => vec![names::quot(), names::quot_mk(), names::quot_lift(), names::quot_ind()],
            _ => continue,
        };
        out.extend(names.iter().filter_map(|n| env.get(n).cloned()));
    }
    out
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum ExprKey {
    BVar(u32),
    Sort(u32),
    Const(u32, Vec<u32>),
    App(u32, u32),
    Lam(char, u32, u32, u32),
    Pi(char, u32, u32, u32),
    Let(u32, u32, u32, u32),
    Nat(Arc<BigUint>),
    Str(Arc<str>),
    Proj(u32, u32, u32),
}

enum Work {
    Name(Name),
    Level(Level),
    Expr(Expr),
    Emit(Expr),
}

struct Writer {
    out: String,
    names: HashMap<Name, u32>,
    levels: HashMap<Level, u32>,
    exprs: HashMap<ExprKey, u32>,
    /// Node address → id. The `Expr` clone keeps the address valid.
    ptrs: HashMap<usize, (u32, Expr)>,
    next_name: u32,
    next_level: u32,
    next_expr: u32,
}

fn binfo(bi: BinderInfo) -> char {
    match bi {
        BinderInfo::Default => 'd',
        BinderInfo::Implicit => 'i',
        BinderInfo::StrictImplicit => 's',
        BinderInfo::InstImplicit => 'c',
    }
}

fn bump(n: &mut u32) -> Result<u32, WriteError> {
    let id = *n;
    *n = n.checked_add(1).ok_or(WriteError::TooLarge)?;
    Ok(id)
}

impl Writer {
    fn new() -> Writer {
        Writer {
            out: String::new(),
            names: HashMap::new(),
            levels: HashMap::new(),
            exprs: HashMap::new(),
            ptrs: HashMap::new(),
            next_name: 1,
            next_level: 1,
            next_expr: 0,
        }
    }

    fn name(&mut self, n: &Name) -> Result<u32, WriteError> {
        if n.is_anon() {
            return Ok(0);
        }
        if let Some(&id) = self.names.get(n) {
            return Ok(id);
        }
        // Collect the missing prefixes, then emit them root first.
        let mut chain = vec![n.clone()];
        let mut cur = n.prefix();
        while !cur.is_anon() && !self.names.contains_key(&cur) {
            chain.push(cur.clone());
            cur = cur.prefix();
        }
        let mut id = 0;
        for m in chain.into_iter().rev() {
            let pre = self.names.get(&m.prefix()).copied().unwrap_or(0);
            id = bump(&mut self.next_name)?;
            match m.last() {
                Some(kernel::name::NamePart::Str(s)) => writeln!(self.out, "NS {id} {pre} {}", escape(s)),
                Some(kernel::name::NamePart::Num(k)) => writeln!(self.out, "NI {id} {pre} {k}"),
                None => unreachable!("anonymous names are never emitted"),
            }
            .expect("writing to a String cannot fail");
            self.names.insert(m, id);
        }
        Ok(id)
    }

    fn level(&mut self, l: &Level) -> Result<u32, WriteError> {
        let mut stack = vec![(l.clone(), false)];
        while let Some((l, expanded)) = stack.pop() {
            if l.is_explicit_zero() || self.levels.contains_key(&l) {
                continue;
            }
            if !expanded {
                stack.push((l.clone(), true));
                match l.kind() {
                    LevelKind::Succ(a) => stack.push((a.clone(), false)),
                    LevelKind::Max(a, b) | LevelKind::IMax(a, b) => {
                        stack.push((b.clone(), false));
                        stack.push((a.clone(), false));
                    }
                    LevelKind::Zero | LevelKind::Param(_) => {}
                    LevelKind::MVar(_) => return Err(WriteError::FreeVariable { decl: Name::anon() }),
                }
                continue;
            }
            let (kind, args) = match l.kind() {
                LevelKind::Zero => unreachable!("zero is predefined"),
                LevelKind::Succ(a) => ("LS", self.lid(a).to_string()),
                LevelKind::Max(a, b) => ("LM", format!("{} {}", self.lid(a), self.lid(b))),
                LevelKind::IMax(a, b) => ("LI", format!("{} {}", self.lid(a), self.lid(b))),
                LevelKind::Param(n) => ("LP", self.name(n)?.to_string()),
                LevelKind::MVar(_) => unreachable!("rejected before emission"),
            };
            let id = bump(&mut self.next_level)?;
            writeln!(self.out, "{kind} {id} {args}").expect("writing to a String cannot fail");
            self.levels.insert(l, id);
        }
        Ok(self.lid(l))
    }

    /// Id of an already-emitted level.
    fn lid(&self, l: &Level) -> u32 {
        if l.is_explicit_zero() { 0 } else { self.levels[l] }
    }

    fn expr(&mut self, e: &Expr) -> Result<u32, WriteError> {
        let mut stack = vec![Work::Expr(e.clone())];
        while let Some(w) = stack.pop() {
            match w {
                Work::Name(n) => {
                    self.name(&n)?;
                }
                Work::Level(l) => {
                    self.level(&l)?;
                }
                Work::Expr(e) => {
                    if self.ptrs.contains_key(&e.ptr_id()) {
                        continue;
                    }
                    stack.push(Work::Emit(e.clone()));
                    // Children in reverse field order, so they pop in field order.
                    match e.kind() {
                        ExprKind::BVar(_) | ExprKind::Lit(_) => {}
                        ExprKind::FVar(_) | ExprKind::MVar(_) => {
                            return Err(WriteError::FreeVariable { decl: Name::anon() });
                        }
                        ExprKind::Sort(l) => stack.push(Work::Level(l.clone())),
                        ExprKind::Const(n, ls) => {
                            stack.extend(ls.iter().rev().map(|l| Work::Level(l.clone())));
                            stack.push(Work::Name(n.clone()));
                        }
                        ExprKind::App(f, a) => {
                            stack.push(Work::Expr(a.clone()));
                            stack.push(Work::Expr(f.clone()));
                        }
                        ExprKind::Lam(n, _, t, b) | ExprKind::Pi(n, _, t, b) => {
                            stack.push(Work::Expr(b.clone()));
                            stack.push(Work::Expr(t.clone()));
                            stack.push(Work::Name(n.clone()));
                        }
                        ExprKind::Let(n, t, v, b) => {
                            stack.push(Work::Expr(b.clone()));
                            stack.push(Work::Expr(v.clone()));
                            stack.push(Work::Expr(t.clone()));
                            stack.push(Work::Name(n.clone()));
                        }
                        ExprKind::Proj(s, _, x) => {
                            stack.push(Work::Expr(x.clone()));
                            stack.push(Work::Name(s.clone()));
                        }
                    }
                }
                Work::Emit(e) => {
                    if self.ptrs.contains_key(&e.ptr_id()) {
                        continue;
                    }
                    let key = self.key(&e);
                    let id = match self.exprs.get(&key) {
                        Some(&id) => id,
                        None => {
                            let id = bump(&mut self.next_expr)?;
                            self.emit_expr(id, &key);
                            self.exprs.insert(key, id);
                            id
                        }
                    };
                    self.ptrs.insert(e.ptr_id(), (id, e));
                }
            }
        }
        Ok(self.ptrs[&e.ptr_id()].0)
    }

    /// Key of an expression whose children have all been emitted.
    fn key(&self, e: &Expr) -> ExprKey {
        let eid = |x: &Expr| self.ptrs[&x.ptr_id()].0;
        let nid = |n: &Name| if n.is_anon() { 0 } else { self.names[n] };
        match e.kind() {
            ExprKind::BVar(i) => ExprKey::BVar(*i),
            ExprKind::FVar(_) | ExprKind::MVar(_) => unreachable!("rejected before emission"),
            ExprKind::Sort(l) => ExprKey::Sort(self.lid(l)),
            ExprKind::Const(n, ls) => ExprKey::Const(nid(n), ls.iter().map(|l| self.lid(l)).collect()),
            ExprKind::App(f, a) => ExprKey::App(eid(f), eid(a)),
            ExprKind::Lam(n, bi, t, b) => ExprKey::Lam(binfo(*bi), nid(n), eid(t), eid(b)),
            ExprKind::Pi(n, bi, t, b) => ExprKey::Pi(binfo(*bi), nid(n), eid(t), eid(b)),
            ExprKind::Let(n, t, v, b) => ExprKey::Let(nid(n), eid(t), eid(v), eid(b)),
            ExprKind::Lit(Literal::Nat(k)) => ExprKey::Nat(k.clone()),
            ExprKind::Lit(Literal::Str(s)) => ExprKey::Str(s.clone()),
            ExprKind::Proj(s, i, x) => ExprKey::Proj(nid(s), *i, eid(x)),
        }
    }

    fn emit_expr(&mut self, id: u32, key: &ExprKey) {
        let o = &mut self.out;
        match key {
            ExprKey::BVar(i) => writeln!(o, "EV {id} {i}"),
            ExprKey::Sort(l) => writeln!(o, "ES {id} {l}"),
            ExprKey::Const(n, ls) => {
                write!(o, "EC {id} {n} {}", ls.len()).and_then(|_| {
                    ls.iter().try_for_each(|l| write!(o, " {l}"))?;
                    o.write_char('\n')
                })
            }
            ExprKey::App(f, a) => writeln!(o, "EA {id} {f} {a}"),
            ExprKey::Lam(bi, n, t, b) => writeln!(o, "EL {id} {bi} {n} {t} {b}"),
            ExprKey::Pi(bi, n, t, b) => writeln!(o, "EP {id} {bi} {n} {t} {b}"),
            ExprKey::Let(n, t, v, b) => writeln!(o, "EZ {id} {n} {t} {v} {b}"),
            ExprKey::Nat(k) => writeln!(o, "EN {id} {k}"),
            ExprKey::Str(s) => writeln!(o, "ET {id} {}", escape(s)),
            ExprKey::Proj(s, i, x) => writeln!(o, "EJ {id} {s} {i} {x}"),
        }
        .expect("writing to a String cannot fail");
    }

    fn names_list(&mut self, ns: &[Name]) -> Result<String, WriteError> {
        let mut s = ns.len().to_string();
        for n in ns {
            let id = self.name(n)?;
            write!(s, " {id}").expect("writing to a String cannot fail");
        }
        Ok(s)
    }

    fn decl(&mut self, d: &Declaration) -> Result<(), WriteError> {
        let tag = |r: Result<u32, WriteError>| {
            r.map_err(|e| match e {
                WriteError::FreeVariable { .. } => WriteError::FreeVariable { decl: d.name() },
                e => e,
            })
        };
        let line = match d {
            Declaration::Axiom { name, lparams, ty } => {
                let n = self.name(name)?;
                let lps = self.names_list(lparams)?;
                let t = tag(self.expr(ty))?;
                format!("AX {n} {lps} {t}")
            }
            Declaration::Definition { name, lparams, ty, value, hint } => {
                let n = self.name(name)?;
                let lps = self.names_list(lparams)?;
                let t = tag(self.expr(ty))?;
                let v = tag(self.expr(value))?;
                let h = match hint {
                    None | Some(ReducibilityHint::Regular(_)) => 'R',
                    Some(ReducibilityHint::Abbrev) => 'A',
                    Some(ReducibilityHint::Opaque) => 'O',
                };
                format!("DEF {n} {lps} {t} {v} {h}")
            }
            Declaration::Theorem { name, lparams, ty, value } | Declaration::Opaque { name, lparams, ty, value } => {
                let kind = if matches!(d, Declaration::Theorem { .. }) { "THM" } else { "OPQ" };
                let n = self.name(name)?;
                let lps = self.names_list(lparams)?;
                let t = tag(self.expr(ty))?;
                let v = tag(self.expr(value))?;
                format!("{kind} {n} {lps} {t} {v}")
            }
            Declaration::Inductive(ind) => {
                let mut s = format!("IND {} {} {}", self.names_list(&ind.lparams)?, ind.nparams, ind.types.len());
                for t in &ind.types {
                    let n = self.name(&t.name)?;
                    let ty = tag(self.expr(&t.ty))?;
                    write!(s, " {n} {ty} {}", t.ctors.len()).expect("infallible");
                    for c in &t.ctors {
                        let cn = self.name(&c.name)?;
                        let ct = tag(self.expr(&c.ty))?;
                        write!(s, " {cn} {ct}").expect("infallible");
                    }
                }
                s
            }
            Declaration::QuotInit => "QUOT".to_string(),
        };
        self.out.push_str(&line);
        self.out.push('\n');
        Ok(())
    }

    fn expected(&mut self, c: &ConstantInfo) -> Result<(), WriteError> {
        let tag = |r: Result<u32, WriteError>| {
            r.map_err(|e| match e {
                WriteError::FreeVariable { .. } => WriteError::FreeVariable { decl: c.name().clone() },
                e => e,
            })
        };
        let flag = |b: bool| if b { '1' } else { '0' };
        let cv = c.cval();
        let line = match c {
            ConstantInfo::Inductive(v) => {
                let n = self.name(&cv.name)?;
                let lps = self.names_list(&cv.lparams)?;
                let t = tag(self.expr(&cv.ty))?;
                let all = self.names_list(&v.all)?;
                let ctors = self.names_list(&v.ctors)?;
                format!(
                    "XIND {n} {lps} {t} {} {} {all} {ctors} {} {} {}",
                    v.nparams,
                    v.nindices,
                    flag(v.is_rec),
                    flag(v.is_reflexive),
                    flag(v.is_prop)
                )
            }
            ConstantInfo::Constructor(v) => {
                let n = self.name(&cv.name)?;
                let lps = self.names_list(&cv.lparams)?;
                let t = tag(self.expr(&cv.ty))?;
                let ind = self.name(&v.induct)?;
                format!("XCTOR {n} {lps} {t} {ind} {} {} {}", v.cidx, v.nparams, v.nfields)
            }
            ConstantInfo::Recursor(v) => {
                let n = self.name(&cv.name)?;
                let lps = self.names_list(&cv.lparams)?;
                let t = tag(self.expr(&cv.ty))?;
                let all = self.names_list(&v.all)?;
                let ind = self.name(&v.induct)?;
                let mut s = format!(
                    "XREC {n} {lps} {t} {all} {ind} {} {} {} {} {} {}",
                    v.nparams,
                    v.nindices,
                    v.nmotives,
                    v.nminors,
                    flag(v.k),
                    v.rules.len()
                );
                for r in &v.rules {
                    let cn = self.name(&r.ctor)?;
                    let rhs = tag(self.expr(&r.rhs))?;
                    write!(s, " {cn} {} {rhs}", r.nfields).expect("infallible");
                }
                s
            }
            ConstantInfo::Quot { kind, .. } => {
                let n = self.name(&cv.name)?;
                let lps = self.names_list(&cv.lparams)?;
                let t = tag(self.expr(&cv.ty))?;
                let k = match kind {
                    QuotKind::Type => "type",
                    QuotKind::Mk => "mk",
                    QuotKind::Lift => "lift",
                    QuotKind::Ind => "ind",
                };
                format!("XQUOT {n} {lps} {t} {k}")
            }
            _ => return Ok(()),
        };
        self.out.push_str(&line);
        self.out.push('\n');
        Ok(())
    }
}
