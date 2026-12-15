//! Conversion of an export file (`EXPORT.md`) into the formal syntax of
//! `selfcheck/Selfcheck/Syntax.lean` and `Typing.lean`, as Basalt source.
//!
//! The output defines, in a namespace of the caller's choice,
//!
//! ```text
//! def l3 : Level := ...            -- one definition per level entry and parameter list
//! def e17 : Expr := ...            -- one definition per expression entry (and parameter list)
//! def decls : List Decl := [...]   -- the declarations, in file order
//! ```
//!
//! so the table sharing of the export survives. Constant names become
//! numbers, in order of first appearance; universe parameters become their
//! position in the declaration's parameter list (EXPORT.md §4.2). Binder
//! names and binder infos are dropped (they are irrelevant to checking).
//!
//! The converter is a *reader*: it checks the syntax it relies on (tables,
//! references, the declaration line shapes) and reports what the formal
//! syntax cannot express as [`Error::Unsupported`]. It is not trusted to
//! check anything about types; it is trusted to translate faithfully (see
//! `selfcheck/README.md`).

#![forbid(unsafe_code)]

use std::collections::HashMap;
use std::fmt::Write as _;

/// Why a file could not be converted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    /// The line is malformed in a way the converter detects.
    Malformed { line: usize, msg: String },
    /// The line uses something the formal syntax does not cover yet.
    Unsupported { line: usize, msg: String },
    /// A declaration the converter itself rejects (a check the formal
    /// syntax cannot express: duplicate universe parameters).
    Invalid { line: usize, decl: usize, msg: String },
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Error::Malformed { line, msg } => write!(f, "line {line}: malformed: {msg}"),
            Error::Unsupported { line, msg } => write!(f, "line {line}: unsupported: {msg}"),
            Error::Invalid { line, decl, msg } => write!(f, "line {line} (declaration {decl}): invalid: {msg}"),
        }
    }
}

/// The result of a conversion.
#[derive(Clone, Debug)]
pub struct Converted {
    /// Basalt source: the table definitions and `decls`.
    pub lean: String,
    /// 1-based line number of each declaration, in order.
    pub decl_lines: Vec<usize>,
    /// The constant numbering: `names[i]` is constant `i`.
    pub names: Vec<String>,
}

#[derive(Clone)]
enum Lvl {
    Zero,
    Succ(usize),
    Max(usize, usize),
    IMax(usize, usize),
    Param(usize),
}

#[derive(Clone)]
enum Ex {
    BVar(String),
    Sort(usize),
    Const(usize, Vec<usize>),
    App(usize, usize),
    Lam(usize, usize),
    Pi(usize, usize),
    Let(usize, usize, usize),
    Lit(String),
    Proj(usize, String, usize),
}

/// What a declaration line becomes.
enum DeclOut {
    /// `ctor c U T [v]`.
    Simple { ctor: &'static str, name: usize, lparams: Vec<usize>, ty: usize, val: Option<usize> },
}

struct Reader {
    /// Full name of each name-table entry (`None` for the anonymous name 0).
    names: Vec<Vec<String>>,
    levels: Vec<Lvl>,
    /// Whether a level mentions a parameter.
    level_param: Vec<bool>,
    exprs: Vec<Ex>,
    expr_param: Vec<bool>,
    /// Constant numbers by full name.
    consts: HashMap<Vec<String>, usize>,
    const_names: Vec<String>,
    decls: Vec<DeclOut>,
    decl_lines: Vec<usize>,
}

fn nat(tok: &str, line: usize) -> Result<usize, Error> {
    let ok = tok == "0" || (!tok.is_empty() && !tok.starts_with('0') && tok.bytes().all(|b| b.is_ascii_digit()));
    if !ok {
        return Err(Error::Malformed { line, msg: format!("not a number: {tok}") });
    }
    tok.parse().map_err(|_| Error::Unsupported { line, msg: format!("number too large: {tok}") })
}

fn big(tok: &str, line: usize) -> Result<String, Error> {
    let ok = tok == "0" || (!tok.is_empty() && !tok.starts_with('0') && tok.bytes().all(|b| b.is_ascii_digit()));
    if !ok {
        return Err(Error::Malformed { line, msg: format!("not a number: {tok}") });
    }
    Ok(tok.to_string())
}

impl Reader {
    fn new() -> Self {
        Reader {
            names: vec![vec![]],
            levels: vec![Lvl::Zero],
            level_param: vec![false],
            exprs: vec![],
            expr_param: vec![],
            consts: HashMap::new(),
            const_names: vec![],
            decls: vec![],
            decl_lines: vec![],
        }
    }

    fn name(&self, id: usize, line: usize) -> Result<&Vec<String>, Error> {
        self.names.get(id).ok_or(Error::Malformed { line, msg: format!("unknown name {id}") })
    }

    fn nonanon(&self, id: usize, line: usize) -> Result<Vec<String>, Error> {
        let n = self.name(id, line)?;
        if n.is_empty() {
            return Err(Error::Malformed { line, msg: "anonymous name".into() });
        }
        Ok(n.clone())
    }

    fn constant(&mut self, id: usize, line: usize) -> Result<usize, Error> {
        let n = self.nonanon(id, line)?;
        let next = self.consts.len();
        let c = *self.consts.entry(n.clone()).or_insert(next);
        if c == next {
            self.const_names.push(n.join("."));
        }
        Ok(c)
    }

    fn level(&self, id: usize, line: usize) -> Result<usize, Error> {
        if id < self.levels.len() { Ok(id) } else { Err(Error::Malformed { line, msg: format!("unknown level {id}") }) }
    }

    fn expr(&self, id: usize, line: usize) -> Result<usize, Error> {
        if id < self.exprs.len() { Ok(id) } else { Err(Error::Malformed { line, msg: format!("unknown expression {id}") }) }
    }

    fn push_level(&mut self, id: usize, l: Lvl, p: bool, line: usize) -> Result<(), Error> {
        if id != self.levels.len() {
            return Err(Error::Malformed { line, msg: format!("level id {id} out of sequence") });
        }
        self.levels.push(l);
        self.level_param.push(p);
        Ok(())
    }

    fn push_expr(&mut self, id: usize, e: Ex, p: bool, line: usize) -> Result<(), Error> {
        if id != self.exprs.len() {
            return Err(Error::Malformed { line, msg: format!("expression id {id} out of sequence") });
        }
        self.exprs.push(e);
        self.expr_param.push(p);
        Ok(())
    }

    /// `count x₁ … xₙ` at `toks[i..]`; returns the items and the next index.
    fn list(toks: &[&str], i: usize, line: usize) -> Result<(Vec<usize>, usize), Error> {
        let n = nat(toks.get(i).ok_or(Error::Malformed { line, msg: "missing list".into() })?, line)?;
        let items = toks.get(i + 1..i + 1 + n).ok_or(Error::Malformed { line, msg: "short list".into() })?;
        let v = items.iter().map(|t| nat(t, line)).collect::<Result<Vec<_>, _>>()?;
        Ok((v, i + 1 + n))
    }

    fn table_line(&mut self, toks: &[&str], line: usize) -> Result<bool, Error> {
        let arity = |n: usize| -> Result<(), Error> {
            if toks.len() == n { Ok(()) } else { Err(Error::Malformed { line, msg: format!("{} expects {} fields", toks[0], n - 1) }) }
        };
        let n = |i: usize| nat(toks[i], line);
        match toks[0] {
            "NS" | "NI" => {
                arity(4)?;
                let id = n(1)?;
                if id != self.names.len() {
                    return Err(Error::Malformed { line, msg: format!("name id {id} out of sequence") });
                }
                let mut full = self.name(n(2)?, line)?.clone();
                let part = if toks[0] == "NI" {
                    nat(toks[3], line)?.to_string()
                } else {
                    let t = toks[3];
                    if t.len() < 2 || !t.starts_with('"') || !t.ends_with('"') {
                        return Err(Error::Malformed { line, msg: "bad string".into() });
                    }
                    // Kept escaped: only used for display and for equality,
                    // and the escaping is canonical (EXPORT.md §2).
                    t[1..t.len() - 1].to_string()
                };
                full.push(part);
                self.names.push(full);
            }
            "LS" => {
                arity(3)?;
                let a = self.level(n(2)?, line)?;
                self.push_level(n(1)?, Lvl::Succ(a), self.level_param[a], line)?;
            }
            "LM" | "LI" => {
                arity(4)?;
                let a = self.level(n(2)?, line)?;
                let b = self.level(n(3)?, line)?;
                let l = if toks[0] == "LM" { Lvl::Max(a, b) } else { Lvl::IMax(a, b) };
                self.push_level(n(1)?, l, self.level_param[a] || self.level_param[b], line)?;
            }
            "LP" => {
                arity(3)?;
                let nm = n(2)?;
                self.nonanon(nm, line)?;
                self.push_level(n(1)?, Lvl::Param(nm), true, line)?;
            }
            "EV" => {
                arity(3)?;
                let i = n(2)?;
                self.push_expr(n(1)?, Ex::BVar(i.to_string()), false, line)?;
            }
            "ES" => {
                arity(3)?;
                let l = self.level(n(2)?, line)?;
                self.push_expr(n(1)?, Ex::Sort(l), self.level_param[l], line)?;
            }
            "EC" => {
                let c = self.constant(n(2)?, line)?;
                let (ls, end) = Self::list(toks, 3, line)?;
                if end != toks.len() {
                    return Err(Error::Malformed { line, msg: "trailing fields".into() });
                }
                let ls = ls.into_iter().map(|l| self.level(l, line)).collect::<Result<Vec<_>, _>>()?;
                let p = ls.iter().any(|l| self.level_param[*l]);
                self.push_expr(n(1)?, Ex::Const(c, ls), p, line)?;
            }
            "EA" => {
                arity(4)?;
                let (f, a) = (self.expr(n(2)?, line)?, self.expr(n(3)?, line)?);
                self.push_expr(n(1)?, Ex::App(f, a), self.expr_param[f] || self.expr_param[a], line)?;
            }
            "EL" | "EP" => {
                arity(6)?;
                if !matches!(toks[2], "d" | "i" | "s" | "c") {
                    return Err(Error::Malformed { line, msg: "bad binder info".into() });
                }
                self.name(n(3)?, line)?;
                let (a, b) = (self.expr(n(4)?, line)?, self.expr(n(5)?, line)?);
                let e = if toks[0] == "EL" { Ex::Lam(a, b) } else { Ex::Pi(a, b) };
                self.push_expr(n(1)?, e, self.expr_param[a] || self.expr_param[b], line)?;
            }
            "EZ" => {
                arity(6)?;
                self.name(n(2)?, line)?;
                let (t, v, b) = (self.expr(n(3)?, line)?, self.expr(n(4)?, line)?, self.expr(n(5)?, line)?);
                let p = self.expr_param[t] || self.expr_param[v] || self.expr_param[b];
                self.push_expr(n(1)?, Ex::Let(t, v, b), p, line)?;
            }
            "EN" => {
                arity(3)?;
                let v = big(toks[2], line)?;
                self.push_expr(n(1)?, Ex::Lit(v), false, line)?;
            }
            "ET" => return Err(Error::Unsupported { line, msg: "string literal".into() }),
            "EJ" => {
                arity(5)?;
                let s = self.constant(n(2)?, line)?;
                let i = big(toks[3], line)?;
                let e = self.expr(n(4)?, line)?;
                self.push_expr(n(1)?, Ex::Proj(s, i, e), self.expr_param[e], line)?;
            }
            _ => return Ok(false),
        }
        Ok(true)
    }

    fn decl_line(&mut self, toks: &[&str], line: usize) -> Result<bool, Error> {
        let ctor = match toks[0] {
            "AX" => "ax",
            "DEF" => "defn",
            "THM" => "thm",
            "OPQ" => "opq",
            "IND" => return Err(Error::Unsupported { line, msg: "inductive declaration".into() }),
            "QUOT" => return Err(Error::Unsupported { line, msg: "quotients".into() }),
            _ => return Ok(false),
        };
        let decl = self.decls.len();
        let name = self.constant(nat(toks.get(1).copied().unwrap_or(""), line)?, line)?;
        let (lps, i) = Self::list(toks, 2, line)?;
        let mut seen = Vec::new();
        for l in &lps {
            let n = self.nonanon(*l, line)?;
            if seen.contains(&n) {
                return Err(Error::Invalid { line, decl, msg: "duplicate universe parameter".into() });
            }
            seen.push(n);
        }
        let want = match ctor {
            "ax" => i + 1,
            "defn" => i + 3,
            _ => i + 2,
        };
        if toks.len() != want {
            return Err(Error::Malformed { line, msg: format!("{} has the wrong number of fields", toks[0]) });
        }
        let ty = self.expr(nat(toks[i], line)?, line)?;
        let val = if ctor == "ax" { None } else { Some(self.expr(nat(toks[i + 1], line)?, line)?) };
        if ctor == "defn" && !matches!(toks[i + 2], "R" | "A" | "O") {
            return Err(Error::Malformed { line, msg: "bad hint".into() });
        }
        self.decls.push(DeclOut::Simple { ctor, name, lparams: lps, ty, val });
        self.decl_lines.push(line);
        Ok(true)
    }
}

/// Emits definitions for table entries under a parameter list, memoized.
struct Emitter<'a> {
    r: &'a Reader,
    out: String,
    /// Distinct parameter lists (as full names), numbered.
    ctxs: Vec<Vec<Vec<String>>>,
    level_done: HashMap<(usize, usize), String>,
    expr_done: HashMap<(usize, usize), String>,
}

impl Emitter<'_> {
    fn ctx(&mut self, lps: &[usize]) -> usize {
        let names: Vec<Vec<String>> = lps.iter().map(|l| self.r.names[*l].clone()).collect();
        if let Some(i) = self.ctxs.iter().position(|c| *c == names) {
            return i;
        }
        self.ctxs.push(names);
        self.ctxs.len() - 1
    }

    /// The Lean name of level `id` under parameter list `ctx`.
    fn level(&mut self, id: usize, ctx: usize) -> String {
        let key = (id, if self.r.level_param[id] { ctx } else { usize::MAX });
        if let Some(s) = self.level_done.get(&key) {
            return s.clone();
        }
        let body = match self.r.levels[id].clone() {
            Lvl::Zero => ".zero".to_string(),
            Lvl::Succ(a) => format!(".succ {}", self.level(a, ctx)),
            Lvl::Max(a, b) => format!(".max {} {}", self.level(a, ctx), self.level(b, ctx)),
            Lvl::IMax(a, b) => format!(".imax {} {}", self.level(a, ctx), self.level(b, ctx)),
            Lvl::Param(n) => {
                let ps = &self.ctxs[ctx];
                // An undeclared parameter gets a position past the list, so
                // `Level.wf` rejects it.
                let pos = ps.iter().position(|p| *p == self.r.names[n]).unwrap_or(ps.len());
                format!(".param {pos}")
            }
        };
        let name = if key.1 == usize::MAX { format!("l{id}") } else { format!("l{id}_{ctx}") };
        let _ = writeln!(self.out, "def {name} : Level := {body}");
        self.level_done.insert(key, name.clone());
        name
    }

    fn expr(&mut self, id: usize, ctx: usize) -> String {
        let key = (id, if self.r.expr_param[id] { ctx } else { usize::MAX });
        if let Some(s) = self.expr_done.get(&key) {
            return s.clone();
        }
        let body = match self.r.exprs[id].clone() {
            Ex::BVar(i) => format!(".bvar {i}"),
            Ex::Sort(l) => format!(".sort {}", self.level(l, ctx)),
            Ex::Const(c, ls) => {
                let ls: Vec<String> = ls.iter().map(|l| self.level(*l, ctx)).collect();
                format!(".const {c} [{}]", ls.join(", "))
            }
            Ex::App(f, a) => format!(".app {} {}", self.expr(f, ctx), self.expr(a, ctx)),
            Ex::Lam(a, b) => format!(".lam {} {}", self.expr(a, ctx), self.expr(b, ctx)),
            Ex::Pi(a, b) => format!(".pi {} {}", self.expr(a, ctx), self.expr(b, ctx)),
            Ex::Let(t, v, b) => format!(".letE {} {} {}", self.expr(t, ctx), self.expr(v, ctx), self.expr(b, ctx)),
            Ex::Lit(v) => format!(".lit {v}"),
            Ex::Proj(s, i, e) => format!(".proj {s} {i} {}", self.expr(e, ctx)),
        };
        let name = if key.1 == usize::MAX { format!("e{id}") } else { format!("e{id}_{ctx}") };
        let _ = writeln!(self.out, "def {name} : Expr := {body}");
        self.expr_done.insert(key, name.clone());
        name
    }
}

/// Convert an export file. `namespace` is the namespace of the output
/// (opened after `import Selfcheck.Typing`).
pub fn convert(text: &str, namespace: &str) -> Result<Converted, Error> {
    let mut r = Reader::new();
    let mut lines = text.split('\n').enumerate();
    let (_, header) = lines.next().ok_or(Error::Malformed { line: 1, msg: "empty file".into() })?;
    let h: Vec<&str> = header.split(' ').collect();
    if h.len() != 3 || h[0] != "PROVER-EXPORT" {
        return Err(Error::Malformed { line: 1, msg: "bad header".into() });
    }
    if h[1] != "1" {
        return Err(Error::Unsupported { line: 1, msg: format!("major version {}", h[1]) });
    }
    let mut ended = false;
    let mut expected = false;
    for (i, l) in lines {
        let line = i + 1;
        if ended {
            if l.is_empty() && text.ends_with("END\n") {
                continue;
            }
            return Err(Error::Malformed { line, msg: "text after END".into() });
        }
        if l.starts_with('#') {
            continue;
        }
        let toks: Vec<&str> = l.split(' ').collect();
        match toks[0] {
            "END" => {
                ended = true;
                continue;
            }
            "EXPECTED" => {
                expected = true;
                continue;
            }
            "FEAT" => return Err(Error::Unsupported { line, msg: format!("feature {}", l) }),
            _ => {}
        }
        if expected {
            // The untrusted EXPECTED section is not read, except for its
            // table lines (which later X lines would use).
            if toks[0].starts_with('X') {
                continue;
            }
        }
        if r.table_line(&toks, line)? {
            continue;
        }
        if !expected && r.decl_line(&toks, line)? {
            continue;
        }
        return Err(Error::Unsupported { line, msg: format!("line kind {}", toks[0]) });
    }
    if !ended {
        return Err(Error::Malformed { line: text.split('\n').count(), msg: "missing END".into() });
    }

    let mut em =
        Emitter { r: &r, out: String::new(), ctxs: vec![], level_done: HashMap::new(), expr_done: HashMap::new() };
    let _ = writeln!(em.out, "import Selfcheck.Typing\n\nnamespace {namespace}\n\nopen Selfcheck\n");
    let _ = writeln!(em.out, "/-! Constants:");
    for (i, n) in r.const_names.iter().enumerate() {
        let _ = writeln!(em.out, "  {i}: {}", n.replace("-/", "-\\/"));
    }
    let _ = writeln!(em.out, "-/\n");
    let mut items = Vec::new();
    for d in &r.decls {
        let DeclOut::Simple { ctor, name, lparams, ty, val } = d;
        let ctx = em.ctx(lparams);
        let t = em.expr(*ty, ctx);
        let v = val.map(|v| em.expr(v, ctx));
        let item = match v {
            None => format!(".{ctor} {name} {} {t}", lparams.len()),
            Some(v) => format!(".{ctor} {name} {} {t} {v}", lparams.len()),
        };
        items.push(item);
    }
    let _ = writeln!(em.out, "\ndef decls : List Decl := [\n  {}]\n\nend {namespace}", items.join(",\n  "));
    Ok(Converted { lean: em.out, decl_lines: r.decl_lines.clone(), names: r.const_names.clone() })
}
