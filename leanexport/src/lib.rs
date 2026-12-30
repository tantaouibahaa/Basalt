//! Rewrite a Basalt export (EXPORT.md) in the NDJSON format of
//! `lean4export` 3.1.0, so that checkers for Lean can read it.
//!
//! The declarations are the same, in the same order, except that:
//!
//! * the names in [`RENAMED`] move below `Basalt`, because Lean checkers give
//!   Lean's own meaning to the originals, which are defined differently here;
//! * a string literal is written as the constructor term it stands for
//!   (DESIGN.md §9b), since a Lean string literal has another type;
//! * derived constants (constructors, recursors, quotients) are written out,
//!   as the format requires, from the environment the kernel built.
//!
//! Nothing here is trusted for soundness by the checker that reads the
//! result, but a reader of its verdict trusts that the statement survived:
//! [`check_back`] reads the file back and compares.

#![forbid(unsafe_code)]

mod back;
mod pins;

pub use back::check as check_back;
pub use pins::pins;

use kernel::env::{ConstantInfo, ConstantVal, QuotKind, RecursorVal, ReducibilityHint, names};
use kernel::expr::{BinderInfo, ExprKind, Literal};
use kernel::level::LevelKind;
use kernel::name::NamePart;
use kernel::{Declaration, Environment, Expr, Level, Name};
use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

/// Top-level names written as `Basalt.<name>`.
pub const RENAMED: &[&str] = &["String", "Char"];

/// Options of [`write`].
#[derive(Clone, Debug, Default)]
pub struct Options {
    /// Theorems written as definitions, for checkers that never unfold a
    /// theorem. The statement and the proof do not change.
    pub transparent: HashSet<String>,
    /// Write every theorem as a definition.
    pub all_transparent: bool,
}

/// A JSON string.
fn json(s: &str) -> String {
    let mut o = String::with_capacity(s.len() + 2);
    o.push('"');
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            c if (c as u32) < 0x20 => {
                let _ = write!(o, "\\u{:04x}", c as u32);
            }
            c => o.push(c),
        }
    }
    o.push('"');
    o
}

fn list(ids: &[u32]) -> String {
    let v: Vec<String> = ids.iter().map(u32::to_string).collect();
    format!("[{}]", v.join(","))
}

fn binder(b: BinderInfo) -> &'static str {
    match b {
        BinderInfo::Default => "default",
        BinderInfo::Implicit => "implicit",
        BinderInfo::StrictImplicit => "strictImplicit",
        BinderInfo::InstImplicit => "instImplicit",
    }
}

struct Writer<'a> {
    env: &'a Environment,
    opts: &'a Options,
    out: String,
    names: HashMap<Name, u32>,
    levels: HashMap<Level, u32>,
    /// The body of an expression line to its id.
    exprs: HashMap<String, u32>,
    /// Node address to id. The `Expr` keeps the address valid.
    nodes: HashMap<usize, (u32, Expr)>,
}

impl Writer<'_> {
    fn name(&mut self, n: &Name) -> u32 {
        if n.is_anon() {
            return 0;
        }
        if let Some(&id) = self.names.get(n) {
            return id;
        }
        let prefix = n.prefix();
        let last = n.last().expect("a name that is not anonymous").clone();
        let renamed =
            prefix.is_anon() && matches!(&last, NamePart::Str(s) if RENAMED.contains(&&**s));
        let pre = if renamed {
            self.name(&Name::from("Basalt"))
        } else {
            self.name(&prefix)
        };
        let id = u32::try_from(self.names.len() + 1).expect("name table");
        let _ = match &last {
            NamePart::Str(s) => writeln!(
                self.out,
                "{{\"in\":{id},\"str\":{{\"pre\":{pre},\"str\":{}}}}}",
                json(s)
            ),
            NamePart::Num(i) => writeln!(
                self.out,
                "{{\"in\":{id},\"num\":{{\"i\":{i},\"pre\":{pre}}}}}"
            ),
        };
        self.names.insert(n.clone(), id);
        id
    }

    fn name_list(&mut self, ns: &[Name]) -> String {
        let v: Vec<u32> = ns.iter().map(|n| self.name(n)).collect();
        list(&v)
    }

    fn level(&mut self, l: &Level) -> u32 {
        if let Some(&id) = self.levels.get(l) {
            return id;
        }
        let body = match l.kind() {
            LevelKind::Zero => return 0,
            LevelKind::Succ(a) => format!("\"succ\":{}", self.level(a)),
            LevelKind::Max(a, b) => format!("\"max\":[{},{}]", self.level(a), self.level(b)),
            LevelKind::IMax(a, b) => format!("\"imax\":[{},{}]", self.level(a), self.level(b)),
            LevelKind::Param(n) => format!("\"param\":{}", self.name(n)),
            LevelKind::MVar(_) => unreachable!("the reader makes no metavariables"),
        };
        let id = u32::try_from(self.levels.len() + 1).expect("level table");
        let _ = writeln!(self.out, "{{\"il\":{id},{body}}}");
        self.levels.insert(l.clone(), id);
        id
    }

    fn expr(&mut self, e: &Expr) -> u32 {
        if let Some((id, _)) = self.nodes.get(&e.ptr_id()) {
            return *id;
        }
        let body = match e.kind() {
            ExprKind::BVar(i) => format!("\"bvar\":{i}"),
            ExprKind::Sort(l) => format!("\"sort\":{}", self.level(l)),
            ExprKind::Const(n, ls) => {
                let n = self.name(n);
                let ls: Vec<u32> = ls.iter().map(|l| self.level(l)).collect();
                format!("\"const\":{{\"name\":{n},\"us\":{}}}", list(&ls))
            }
            ExprKind::App(f, a) => {
                let (f, a) = (self.expr(f), self.expr(a));
                format!("\"app\":{{\"arg\":{a},\"fn\":{f}}}")
            }
            ExprKind::Lam(n, b, t, d) => self.binding("lam", n, *b, t, d),
            ExprKind::Pi(n, b, t, d) => self.binding("forallE", n, *b, t, d),
            ExprKind::Let(n, t, v, d) => {
                let (n, t, v, d) = (self.name(n), self.expr(t), self.expr(v), self.expr(d));
                format!(
                    "\"letE\":{{\"body\":{d},\"name\":{n},\"nondep\":false,\"type\":{t},\"value\":{v}}}"
                )
            }
            ExprKind::Lit(Literal::Nat(n)) => format!("\"natVal\":\"{n}\""),
            ExprKind::Lit(Literal::Str(s)) => {
                let id = self.expr(&kernel::string::str_lit_to_ctor(s));
                self.nodes.insert(e.ptr_id(), (id, e.clone()));
                return id;
            }
            ExprKind::Proj(s, i, x) => {
                let (s, x) = (self.name(s), self.expr(x));
                format!("\"proj\":{{\"idx\":{i},\"struct\":{x},\"typeName\":{s}}}")
            }
            ExprKind::FVar(_) | ExprKind::MVar(_) => unreachable!("the reader makes closed terms"),
        };
        let id = if let Some(&id) = self.exprs.get(&body) {
            id
        } else {
            let id = u32::try_from(self.exprs.len()).expect("expression table");
            let _ = writeln!(self.out, "{{\"ie\":{id},{body}}}");
            self.exprs.insert(body, id);
            id
        };
        self.nodes.insert(e.ptr_id(), (id, e.clone()));
        id
    }

    fn binding(&mut self, k: &str, n: &Name, b: BinderInfo, t: &Expr, d: &Expr) -> String {
        let (n, t, d) = (self.name(n), self.expr(t), self.expr(d));
        format!(
            "\"{k}\":{{\"binderInfo\":\"{}\",\"body\":{d},\"name\":{n},\"type\":{t}}}",
            binder(b)
        )
    }

    /// `"name":…,"levelParams":…,"type":…`, the fields every constant has.
    fn cval(&mut self, name: &Name, lparams: &[Name], ty: &Expr) -> String {
        let (n, ls, t) = (self.name(name), self.name_list(lparams), self.expr(ty));
        format!("\"name\":{n},\"levelParams\":{ls},\"type\":{t}")
    }

    fn constant(&mut self, c: &ConstantVal) -> String {
        self.cval(&c.name, &c.lparams, &c.ty)
    }

    fn recursor(&mut self, r: &RecursorVal) -> String {
        let c = self.constant(&r.cval);
        let all = self.name_list(&r.all);
        let rules: Vec<String> = r
            .rules
            .iter()
            .map(|u| {
                let (k, rhs) = (self.name(&u.ctor), self.expr(&u.rhs));
                format!("{{\"ctor\":{k},\"nfields\":{},\"rhs\":{rhs}}}", u.nfields)
            })
            .collect();
        format!(
            "{{{c},\"all\":{all},\"numParams\":{},\"numIndices\":{},\"numMotives\":{},\"numMinors\":{},\
             \"rules\":[{}],\"k\":{},\"isUnsafe\":false}}",
            r.nparams,
            r.nindices,
            r.nmotives,
            r.nminors,
            rules.join(","),
            r.k
        )
    }

    fn block(&mut self, types: &[Name]) {
        let (mut ts, mut cs, mut rs) = (vec![], vec![], vec![]);
        for (i, t) in types.iter().enumerate() {
            let Some(ConstantInfo::Inductive(v)) = self.env.get(t).cloned() else {
                unreachable!("an accepted block is in the environment")
            };
            let c = self.constant(&v.cval);
            let (all, ctors) = (self.name_list(&v.all), self.name_list(&v.ctors));
            ts.push(format!(
                "{{{c},\"numParams\":{},\"numIndices\":{},\"all\":{all},\"ctors\":{ctors},\"numNested\":{},\
                 \"isRec\":{},\"isUnsafe\":false,\"isReflexive\":{}}}",
                v.nparams, v.nindices, v.nnested, v.is_rec, v.is_reflexive
            ));
            for k in &v.ctors {
                let Some(ConstantInfo::Constructor(k)) = self.env.get(k).cloned() else {
                    unreachable!("an accepted constructor is in the environment")
                };
                let c = self.constant(&k.cval);
                let ind = self.name(&k.induct);
                cs.push(format!(
                    "{{{c},\"induct\":{ind},\"cidx\":{},\"numParams\":{},\"numFields\":{},\"isUnsafe\":false}}",
                    k.cidx, k.nparams, k.nfields
                ));
            }
            let mut recs = vec![t.str("rec")];
            if i == 0 {
                recs.extend((1..=v.nnested).map(|j| t.str(&format!("rec_{j}"))));
            }
            for r in recs {
                let Some(ConstantInfo::Recursor(r)) = self.env.get(&r).cloned() else {
                    unreachable!("an accepted block has its recursors in the environment")
                };
                rs.push(self.recursor(&r));
            }
        }
        let _ = writeln!(
            self.out,
            "{{\"inductive\":{{\"types\":[{}],\"ctors\":[{}],\"recs\":[{}]}}}}",
            ts.join(","),
            cs.join(","),
            rs.join(",")
        );
    }

    fn definition(&mut self, name: &Name, lparams: &[Name], ty: &Expr, value: &Expr) {
        let hint = match self.env.get(name).map(ConstantInfo::hint) {
            Some(ReducibilityHint::Abbrev) => "\"abbrev\"".to_string(),
            Some(ReducibilityHint::Regular(h)) => format!("{{\"regular\":{h}}}"),
            _ => "\"opaque\"".to_string(),
        };
        let (c, v, all) = (
            self.cval(name, lparams, ty),
            self.expr(value),
            self.name_list(std::slice::from_ref(name)),
        );
        let _ = writeln!(
            self.out,
            "{{\"def\":{{{c},\"value\":{v},\"hints\":{hint},\"safety\":\"safe\",\"all\":{all}}}}}"
        );
    }

    fn decl(&mut self, d: &Declaration) {
        match d {
            Declaration::Axiom { name, lparams, ty } => {
                let c = self.cval(name, lparams, ty);
                let _ = writeln!(self.out, "{{\"axiom\":{{{c},\"isUnsafe\":false}}}}");
            }
            Declaration::Definition {
                name,
                lparams,
                ty,
                value,
                ..
            } => self.definition(name, lparams, ty, value),
            Declaration::Theorem {
                name,
                lparams,
                ty,
                value,
            } => {
                if self.opts.all_transparent || self.opts.transparent.contains(&name.to_string()) {
                    return self.definition(name, lparams, ty, value);
                }
                let c = self.cval(name, lparams, ty);
                let (v, all) = (self.expr(value), self.name_list(std::slice::from_ref(name)));
                let _ = writeln!(self.out, "{{\"thm\":{{{c},\"value\":{v},\"all\":{all}}}}}");
            }
            Declaration::Opaque {
                name,
                lparams,
                ty,
                value,
            } => {
                let c = self.cval(name, lparams, ty);
                let (v, all) = (self.expr(value), self.name_list(std::slice::from_ref(name)));
                let _ = writeln!(
                    self.out,
                    "{{\"opaque\":{{{c},\"value\":{v},\"isUnsafe\":false,\"all\":{all}}}}}"
                );
            }
            Declaration::Inductive(b) => {
                let types: Vec<Name> = b.types.iter().map(|t| t.name.clone()).collect();
                self.block(&types);
            }
            Declaration::QuotInit => {
                for n in [
                    names::quot(),
                    names::quot_mk(),
                    names::quot_lift(),
                    names::quot_ind(),
                ] {
                    let Some(ConstantInfo::Quot { cval, kind }) = self.env.get(&n).cloned() else {
                        unreachable!("the quotient constants are in the environment")
                    };
                    let kind = match kind {
                        QuotKind::Type => "type",
                        QuotKind::Mk => "ctor",
                        QuotKind::Lift => "lift",
                        QuotKind::Ind => "ind",
                    };
                    let c = self.constant(&cval);
                    let _ = writeln!(self.out, "{{\"quot\":{{{c},\"kind\":\"{kind}\"}}}}");
                }
            }
        }
    }
}

/// `decls`, accepted into `env`, in `lean4export`'s format.
///
/// # Errors
/// If a declaration already uses a name that a renamed one would get.
pub fn write(decls: &[Declaration], env: &Environment, opts: &Options) -> Result<String, String> {
    let taken = Name::from("Basalt");
    if let Some(c) = env
        .constants()
        .into_iter()
        .find(|c| c.name().components().first() == taken.components().first())
    {
        return Err(format!(
            "`{}` is in the namespace `Basalt`, which renamed constants use",
            c.name()
        ));
    }
    let mut w = Writer {
        env,
        opts,
        out: String::new(),
        names: HashMap::new(),
        levels: HashMap::new(),
        exprs: HashMap::new(),
        nodes: HashMap::new(),
    };
    w.out.push_str(concat!(
        "{\"meta\":{\"exporter\":{\"name\":\"basalt-leanexport\",\"version\":\"",
        env!("CARGO_PKG_VERSION"),
        "\"},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"\",\"version\":\"4.33.0\"}}}\n"
    ));
    for d in decls {
        w.decl(d);
    }
    Ok(w.out)
}
