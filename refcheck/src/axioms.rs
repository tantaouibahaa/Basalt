//! The axioms an export declares. The reference checker accepts any
//! well-typed axiom, `axiom cheat : False` included, so its verdict means
//! little without this list.
//!
//! This is ordinary Rust, not part of the extracted checker: it reads the
//! file with `basalt-export`, and lets the Rust kernel check the few
//! declarations a standard axiom's statement uses, to compare their shapes.

use kernel::expr::ExprKind;
use kernel::{Declaration, Environment, Expr, Name};
use std::collections::{HashMap, HashSet};

/// An axiom of an export.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Axiom {
    pub name: String,
    /// The statement, as `basalt-replay` prints it.
    pub ty: String,
    /// One of the three standard axioms (EXPORT.md §8.2), with its
    /// statement and the constants it uses as they should be.
    pub standard: bool,
}

const STANDARD: [&str; 3] = ["propext", "Quot.sound", "Classical.choice"];

/// The axioms `text` declares, in order.
///
/// # Errors
/// If the file does not parse to the end.
pub fn axioms(text: &str) -> Result<Vec<Axiom>, String> {
    let decls = export::read(text).map_err(|e| e.to_string())?.decls;
    let mut declared_by: HashMap<Name, usize> = HashMap::new();
    for (i, d) in decls.iter().enumerate() {
        for n in names(d) {
            declared_by.entry(n).or_insert(i);
        }
    }
    let mut out = vec![];
    for (i, d) in decls.iter().enumerate() {
        if let Declaration::Axiom { name, lparams, ty } = d {
            let standard = STANDARD.contains(&name.to_string().as_str())
                && needed(&decls, &declared_by, i)
                    .is_some_and(|env| export::is_standard_axiom(&env, name, lparams, ty));
            out.push(Axiom {
                name: name.to_string(),
                ty: ty.to_string(),
                standard,
            });
        }
    }
    Ok(out)
}

/// The names a declaration introduces that a statement can mention.
fn names(d: &Declaration) -> Vec<Name> {
    match d {
        Declaration::Axiom { name, .. }
        | Declaration::Definition { name, .. }
        | Declaration::Theorem { name, .. }
        | Declaration::Opaque { name, .. } => vec![name.clone()],
        Declaration::Inductive(b) => b
            .types
            .iter()
            .flat_map(|t| {
                std::iter::once(t.name.clone())
                    .chain(t.ctors.iter().map(|c| c.name.clone()))
                    .chain([t.name.str("rec")])
            })
            .collect(),
        Declaration::QuotInit => ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]
            .iter()
            .map(|s| Name::from(*s))
            .collect(),
    }
}

/// An environment of what the axiom at `i` needs, in file order, without
/// the axiom. `None` if it needs something undeclared or ill-typed.
fn needed(decls: &[Declaration], declared_by: &HashMap<Name, usize>, i: usize) -> Option<Environment> {
    let mut need: HashSet<usize> = HashSet::new();
    let mut todo = vec![i];
    while let Some(k) = todo.pop() {
        let mut uses = HashSet::new();
        match &decls[k] {
            Declaration::Axiom { ty, .. } => constants(ty, &mut uses),
            Declaration::Definition { ty, value, .. }
            | Declaration::Theorem { ty, value, .. }
            | Declaration::Opaque { ty, value, .. } => {
                constants(ty, &mut uses);
                constants(value, &mut uses);
            }
            Declaration::Inductive(b) => {
                for t in &b.types {
                    constants(&t.ty, &mut uses);
                    t.ctors.iter().for_each(|c| constants(&c.ty, &mut uses));
                }
            }
            // `Quot` is checked against `Eq` (DESIGN.md).
            Declaration::QuotInit => {
                uses.insert(Name::from("Eq"));
            }
        }
        for n in uses {
            let j = *declared_by.get(&n)?;
            if j > k {
                return None;
            }
            if j != k && need.insert(j) {
                todo.push(j);
            }
        }
    }
    let mut order: Vec<usize> = need.into_iter().collect();
    order.sort_unstable();
    let mut env = Environment::new();
    for j in order {
        env.add(decls[j].clone()).ok()?;
    }
    Some(env)
}

/// Add the constants of `e` to `out`, visiting each shared node once.
fn constants(e: &Expr, out: &mut HashSet<Name>) {
    let mut seen = HashSet::new();
    let mut todo = vec![e];
    while let Some(e) = todo.pop() {
        if !seen.insert(e.ptr_id()) {
            continue;
        }
        match e.kind() {
            ExprKind::Const(n, _) => {
                out.insert(n.clone());
            }
            ExprKind::App(a, b) | ExprKind::Lam(_, _, a, b) | ExprKind::Pi(_, _, a, b) => todo.extend([a, b]),
            ExprKind::Let(_, a, b, c) => todo.extend([a, b, c]),
            ExprKind::Proj(n, _, a) => {
                out.insert(n.clone());
                todo.push(a);
            }
            _ => {}
        }
    }
}
