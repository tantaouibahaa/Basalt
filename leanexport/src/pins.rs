//! con-leche's pin file for Basalt's `Nat` operations.
//!
//! con-leche evaluates `Nat.div`, `Nat.mod`, … on literals only when their
//! definitions match a pinned one whose characterizing equations it can
//! check. This writes that file (`pins/*.json`, format 4) for Basalt's
//! definitions, with the proofs in `Certs.lean`.
//!
//! con-leche checks an operation's proofs before it adds the operation, so
//! a proof may only use what is declared earlier: every later definition
//! and theorem is replaced by its value. The operation itself stays; the
//! checker substitutes its value.

use kernel::expr::{ExprKind, Literal};
use kernel::level::LevelKind;
use kernel::name::NamePart;
use kernel::{Declaration, Environment, Expr, Level, Name};
use std::collections::HashMap;
use std::fmt::Write as _;

/// The operations, their fields in the pin file and their numbers of proofs.
const OPS: [(&str, &str, usize); 8] = [
    ("mod", "Mod", 3),
    ("div", "Div", 3),
    ("gcd", "Gcd", 2),
    ("shiftLeft", "ShiftLeft", 2),
    ("shiftRight", "ShiftRight", 2),
    ("land", "Land", 2),
    ("lor", "Lor", 2),
    ("xor", "Xor", 2),
];

/// Slots the file must have for constants a translated export never declares
/// (`crate::RENAMED`): with no proofs, they match nothing.
const UNUSED: [(&str, &str); 3] = [
    ("String", "string"),
    ("String.ofList", "ofList"),
    ("Char.ofNat", "charOfNat"),
];

/// A term as con-leche's share table.
#[derive(Default)]
struct Blob {
    entries: Vec<String>,
    seen: HashMap<String, usize>,
    nodes: HashMap<usize, usize>,
}

impl Blob {
    fn push(&mut self, e: String) -> usize {
        if let Some(&i) = self.seen.get(&e) {
            return i;
        }
        let i = self.entries.len();
        self.entries.push(e.clone());
        self.seen.insert(e, i);
        i
    }

    fn name(&mut self, n: &Name) -> String {
        let Some(last) = n.last() else {
            return "\"anon\"".into();
        };
        let p = self.name(&n.prefix());
        let e = match last {
            NamePart::Str(s) => format!("[\"ns\",{p},{}]", crate::json(s)),
            NamePart::Num(i) => format!("[\"nn\",{p},{i}]"),
        };
        self.push(e).to_string()
    }

    fn level(&mut self, l: &Level) -> String {
        let e = match l.kind() {
            LevelKind::Zero => return "\"lzero\"".into(),
            LevelKind::Succ(a) => format!("[\"ls\",{}]", self.level(a)),
            LevelKind::Max(a, b) => format!("[\"lM\",{},{}]", self.level(a), self.level(b)),
            LevelKind::IMax(a, b) => format!("[\"lI\",{},{}]", self.level(a), self.level(b)),
            LevelKind::Param(n) => format!("[\"lp\",{}]", self.name(n)),
            LevelKind::MVar(_) => unreachable!("the reader makes no metavariables"),
        };
        self.push(e).to_string()
    }

    fn expr(&mut self, x: &Expr) -> usize {
        if let Some(&i) = self.nodes.get(&x.ptr_id()) {
            return i;
        }
        let e = match x.kind() {
            ExprKind::BVar(i) => format!("[\"b\",{i}]"),
            ExprKind::Sort(l) => format!("[\"s\",{}]", self.level(l)),
            ExprKind::Const(n, ls) => {
                let n = self.name(n);
                let ls: Vec<String> = ls.iter().map(|l| self.level(l)).collect();
                format!("[\"c\",{n},[{}]]", ls.join(","))
            }
            ExprKind::App(f, a) => format!("[\"a\",{},{}]", self.expr(f), self.expr(a)),
            ExprKind::Lam(_, _, t, b) => format!("[\"lam\",{},{}]", self.expr(t), self.expr(b)),
            ExprKind::Pi(_, _, t, b) => format!("[\"fa\",{},{}]", self.expr(t), self.expr(b)),
            ExprKind::Let(_, t, v, b) => format!(
                "[\"le\",{},{},{}]",
                self.expr(t),
                self.expr(v),
                self.expr(b)
            ),
            ExprKind::Lit(Literal::Nat(n)) => format!("[\"ln\",{n}]"),
            ExprKind::Proj(s, i, y) => format!("[\"p\",{},{i},{}]", self.name(s), self.expr(y)),
            ExprKind::Lit(Literal::Str(_)) | ExprKind::FVar(_) | ExprKind::MVar(_) => {
                unreachable!("the certificates have no strings or free variables")
            }
        };
        let i = self.push(e);
        self.nodes.insert(x.ptr_id(), i);
        i
    }
}

fn blob(e: &Expr) -> String {
    let mut b = Blob::default();
    let root = b.expr(e);
    format!(
        "{{\"root\":{root},\"entries\":[\n{}\n]}}",
        b.entries.join(",\n")
    )
}

/// Replaces constants declared at or after `limit` by their values.
struct Inliner<'a> {
    env: &'a Environment,
    index: &'a HashMap<Name, usize>,
    limit: usize,
    op: Name,
    consts: HashMap<(Name, Vec<Level>), Expr>,
    /// Keeps the key's node alive, so its address is not reused.
    nodes: HashMap<usize, (Expr, Expr)>,
    missing: Vec<String>,
}

impl Inliner<'_> {
    fn go(&mut self, e: &Expr) -> Expr {
        if let Some((_, r)) = self.nodes.get(&e.ptr_id()) {
            return r.clone();
        }
        let r = match e.kind() {
            ExprKind::Const(n, ls)
                if *n != self.op && self.index.get(n).is_none_or(|i| *i >= self.limit) =>
            {
                let key = (n.clone(), ls.to_vec());
                if let Some(r) = self.consts.get(&key) {
                    r.clone()
                } else if let Some((v, ps)) = self
                    .env
                    .get(n)
                    .and_then(|c| Some((c.unfoldable_value()?, c.lparams())))
                {
                    let r = self.go(&v.instantiate_lparams(ps, ls));
                    self.consts.insert(key, r.clone());
                    r
                } else {
                    self.missing.push(n.to_string());
                    e.clone()
                }
            }
            ExprKind::App(f, a) => Expr::app(self.go(f), self.go(a)),
            ExprKind::Lam(n, b, t, d) => Expr::lam(n.clone(), *b, self.go(t), self.go(d)),
            ExprKind::Pi(n, b, t, d) => Expr::pi(n.clone(), *b, self.go(t), self.go(d)),
            ExprKind::Let(n, t, v, d) => Expr::let_(n.clone(), self.go(t), self.go(v), self.go(d)),
            ExprKind::Proj(s, i, x) => {
                if self.index.get(s).is_none_or(|i| *i >= self.limit) {
                    self.missing.push(s.to_string());
                }
                Expr::proj(s.clone(), *i, self.go(x))
            }
            _ => e.clone(),
        };
        self.nodes.insert(e.ptr_id(), (e.clone(), r.clone()));
        r
    }
}

/// The pin file, from the export of `Certs.lean`.
///
/// # Errors
/// If an operation or a certificate is missing, or a certificate uses an
/// inductive type or axiom declared after its operation.
pub fn pins(decls: &[Declaration], env: &Environment) -> Result<String, String> {
    let mut index = HashMap::new();
    for (i, d) in decls.iter().enumerate() {
        match d {
            Declaration::Inductive(b) => {
                for t in &b.types {
                    index.insert(t.name.clone(), i);
                    index.insert(t.name.str("rec"), i);
                    index.extend(t.ctors.iter().map(|c| (c.name.clone(), i)));
                }
            }
            Declaration::QuotInit => {
                index.extend(
                    ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"].map(|n| (Name::from_dotted(n), i)),
                );
            }
            d => {
                index.insert(d.name(), i);
            }
        }
    }
    let mut ops = vec![];
    for (op, field, n) in OPS {
        let name = Name::from("Nat").str(op);
        let value = env
            .get(&name)
            .and_then(|c| c.unfoldable_value())
            .ok_or(format!("`{name}` is not defined"))?;
        let mut proofs = vec![];
        for j in 1..=n {
            let cert = Name::from("LeanExport").str(&format!("{op}_{j}"));
            let v = env
                .get(&cert)
                .and_then(|c| c.unfoldable_value())
                .ok_or(format!("`{cert}` is not proved"))?;
            let mut inl = Inliner {
                env,
                index: &index,
                limit: index[&name],
                op: name.clone(),
                consts: HashMap::new(),
                nodes: HashMap::new(),
                missing: vec![],
            };
            let e = inl.go(v);
            if !inl.missing.is_empty() {
                inl.missing.sort();
                inl.missing.dedup();
                return Err(format!(
                    "`{cert}` uses constants declared after `{name}`: {}",
                    inl.missing.join(", ")
                ));
            }
            proofs.push(blob(&e));
        }
        ops.push(format!(
            "{{\"op\":\"{name}\",\"pinName\":\"ConLeche.nat{field}DeclPin\",\"proofsName\":\"ConLeche.nat{field}CertProofs\",\n\
             \"pin\":{},\n\"proofs\":[{}],\n\"typePins\":[]}}",
            blob(value),
            proofs.join(",\n")
        ));
    }
    for (op, field) in UNUSED {
        ops.push(format!(
            "{{\"op\":\"{op}\",\"pinName\":\"ConLeche.{field}DeclPin\",\"proofsName\":\"ConLeche.{field}CertProofs\",\n\
             \"pin\":{{\"root\":0,\"entries\":[[\"s\",\"lzero\"]]}},\"proofs\":[],\"typePins\":[]}}"
        ));
    }
    let mut out = String::new();
    let _ = write!(
        out,
        "{{\n\"format\":\"con-leche-natop-pins/4\",\n\"toolchain\":\"basalt\",\n\"leanVersion\":\"basalt\",\n\
         \"preludeFile\":\"\",\"preludeMembers\":[],\"preludeNames\":[],\"orderResidual\":[],\n\"ops\":[\n{}\n]\n}}\n",
        ops.join(",\n")
    );
    Ok(out)
}
