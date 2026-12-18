//! Conversion of an export file (`EXPORT.md`) into the formal syntax of
//! `selfcheck/Selfcheck/Syntax.lean` and `Decls.lean`, as Basalt source.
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
//! numbers: the well-known names ([`WELL_KNOWN`]) have fixed numbers, the
//! others are numbered from [`FIRST_FREE`] in order of first appearance;
//! an inductive type `T`'s recursor is `T.rec`. Under `FEAT
//! nested-inductive` an `IND` line becomes `.nind`, with the names of the
//! block's possible auxiliary recursors `T.rec_1` … (see [`AUX_RECS`]). Universe parameters become their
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
use std::rc::Rc;

/// Why a file could not be converted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    /// The line is malformed in a way the converter detects.
    Malformed { line: usize, msg: String },
    /// The line uses something the formal syntax does not cover yet.
    Unsupported { line: usize, msg: String },
    /// A declaration the converter itself rejects (a check the formal
    /// syntax cannot express: duplicate universe parameters).
    Invalid {
        line: usize,
        decl: usize,
        msg: String,
    },
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Error::Malformed { line, msg } => write!(f, "line {line}: malformed: {msg}"),
            Error::Unsupported { line, msg } => write!(f, "line {line}: unsupported: {msg}"),
            Error::Invalid { line, decl, msg } => {
                write!(f, "line {line} (declaration {decl}): invalid: {msg}")
            }
        }
    }
}

/// A value of the formal syntax as data: a constructor of the inductive
/// types of `Syntax.lean` and `Decls.lean` (or `List`, `Prod`) applied to
/// its fields (parameters omitted), or a number in decimal. Built by the
/// same code as [`Converted::lean`], node for node, and shared as the
/// export's tables are.
#[derive(Debug, PartialEq, Eq)]
pub enum Data {
    Ctor(&'static str, Vec<Rc<Data>>),
    Nat(String),
}

fn ctor(c: &'static str, fields: Vec<Rc<Data>>) -> Rc<Data> {
    Rc::new(Data::Ctor(c, fields))
}

fn num(n: impl ToString) -> Rc<Data> {
    Rc::new(Data::Nat(n.to_string()))
}

/// `[a, b, …]` as `List.cons a (List.cons b … List.nil)`.
fn list(items: Vec<Rc<Data>>) -> Rc<Data> {
    let mut l = ctor("List.nil", vec![]);
    for x in items.into_iter().rev() {
        l = ctor("List.cons", vec![x, l]);
    }
    l
}

/// The result of a conversion.
#[derive(Clone, Debug)]
pub struct Converted {
    /// Basalt source: the table definitions and `decls`.
    pub lean: String,
    /// `decls` as data (a `List Decl`).
    pub data: Rc<Data>,
    /// 1-based line number of each declaration, in order.
    pub decl_lines: Vec<usize>,
    /// The constant numbering: `names[i]` is constant `i`.
    pub names: Vec<String>,
    /// The first line that could not be read, if any: the declarations
    /// above are those before it.
    pub stop: Option<Error>,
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

/// One type of an `IND` line: name, type, constructors, recursor.
struct IndTypeOut {
    name: usize,
    ty: usize,
    ctors: Vec<(usize, usize)>,
    rec: usize,
}

/// What a declaration line becomes.
enum DeclOut {
    /// `ctor c U T [v]`.
    Simple {
        ctor: &'static str,
        name: usize,
        lparams: Vec<usize>,
        ty: usize,
        val: Option<usize>,
    },
    /// `.ind L np [types]`, or `.nind L np [types] [aux_recs]` under
    /// `FEAT nested-inductive`.
    Ind {
        lparams: Vec<usize>,
        nparams: String,
        types: Vec<IndTypeOut>,
        aux_recs: Option<Vec<usize>>,
    },
    /// `.quot`.
    Quot,
}

/// The names with fixed numbers (`Selfcheck.WK` in `Syntax.lean`), in
/// order; every other constant is numbered from [`FIRST_FREE`] on.
pub const WELL_KNOWN: &[&str] = &[
    "Nat",
    "Nat.zero",
    "Nat.succ",
    "Eq",
    "Eq.refl",
    "Quot",
    "Quot.mk",
    "Quot.lift",
    "Quot.ind",
    "Bool",
    "Bool.false",
    "Bool.true",
    "Nat.rec",
    "Bool.rec",
    "Nat.add",
    "Nat.sub",
    "Nat.mul",
    "Nat.pow",
    "Nat.pred",
    "Nat.beq",
    "Nat.ble",
    "Nat.mod",
    "Nat.div",
    "Nat.gcd",
    "Nat.log2",
    "Nat.land",
    "Nat.lor",
    "Nat.xor",
    "Nat.shiftLeft",
    "Nat.shiftRight",
    "List",
    "List.nil",
    "List.cons",
    "Nat.isValidChar",
    "Char",
    "Char.mk",
    "String",
    "String.mk",
];

/// The first number of an ordinary constant.
pub const FIRST_FREE: usize = 40;

/// How many auxiliary recursor names (`T.rec_1` … `T.rec_32`, EXPORT.md
/// §9.3) an `IND` line under `FEAT nested-inductive` provides; a block
/// that needs more is rejected by the reference checker.
pub const AUX_RECS: usize = 32;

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
    /// The file starts with `FEAT nested-inductive`.
    nested: bool,
}

fn nat(tok: &str, line: usize) -> Result<usize, Error> {
    let ok = tok == "0"
        || (!tok.is_empty() && !tok.starts_with('0') && tok.bytes().all(|b| b.is_ascii_digit()));
    if !ok {
        return Err(Error::Malformed {
            line,
            msg: format!("not a number: {tok}"),
        });
    }
    tok.parse().map_err(|_| Error::Unsupported {
        line,
        msg: format!("number too large: {tok}"),
    })
}

fn big(tok: &str, line: usize) -> Result<String, Error> {
    let ok = tok == "0"
        || (!tok.is_empty() && !tok.starts_with('0') && tok.bytes().all(|b| b.is_ascii_digit()));
    if !ok {
        return Err(Error::Malformed {
            line,
            msg: format!("not a number: {tok}"),
        });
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
            consts: WELL_KNOWN
                .iter()
                .enumerate()
                .map(|(i, n)| (n.split('.').map(str::to_string).collect(), i))
                .collect(),
            const_names: (0..FIRST_FREE)
                .map(|i| WELL_KNOWN.get(i).map_or(String::new(), |s| s.to_string()))
                .collect(),
            decls: vec![],
            decl_lines: vec![],
            nested: false,
        }
    }

    fn name(&self, id: usize, line: usize) -> Result<&Vec<String>, Error> {
        self.names.get(id).ok_or(Error::Malformed {
            line,
            msg: format!("unknown name {id}"),
        })
    }

    fn nonanon(&self, id: usize, line: usize) -> Result<Vec<String>, Error> {
        let n = self.name(id, line)?;
        if n.is_empty() {
            return Err(Error::Malformed {
                line,
                msg: "anonymous name".into(),
            });
        }
        Ok(n.clone())
    }

    fn constant(&mut self, id: usize, line: usize) -> Result<usize, Error> {
        let n = self.nonanon(id, line)?;
        Ok(self.number(n))
    }

    /// The number of a full name.
    fn number(&mut self, n: Vec<String>) -> usize {
        let next = self.const_names.len();
        let c = *self.consts.entry(n.clone()).or_insert(next);
        if c == next {
            self.const_names.push(n.join("."));
        }
        c
    }

    fn level(&self, id: usize, line: usize) -> Result<usize, Error> {
        if id < self.levels.len() {
            Ok(id)
        } else {
            Err(Error::Malformed {
                line,
                msg: format!("unknown level {id}"),
            })
        }
    }

    fn expr(&self, id: usize, line: usize) -> Result<usize, Error> {
        if id < self.exprs.len() {
            Ok(id)
        } else {
            Err(Error::Malformed {
                line,
                msg: format!("unknown expression {id}"),
            })
        }
    }

    fn push_level(&mut self, id: usize, l: Lvl, p: bool, line: usize) -> Result<(), Error> {
        if id != self.levels.len() {
            return Err(Error::Malformed {
                line,
                msg: format!("level id {id} out of sequence"),
            });
        }
        self.levels.push(l);
        self.level_param.push(p);
        Ok(())
    }

    fn push_expr(&mut self, id: usize, e: Ex, p: bool, line: usize) -> Result<(), Error> {
        if id != self.exprs.len() {
            return Err(Error::Malformed {
                line,
                msg: format!("expression id {id} out of sequence"),
            });
        }
        self.exprs.push(e);
        self.expr_param.push(p);
        Ok(())
    }

    /// `count x₁ … xₙ` at `toks[i..]`; returns the items and the next index.
    fn list(toks: &[&str], i: usize, line: usize) -> Result<(Vec<usize>, usize), Error> {
        let n = nat(
            toks.get(i).ok_or(Error::Malformed {
                line,
                msg: "missing list".into(),
            })?,
            line,
        )?;
        let items = toks.get(i + 1..i + 1 + n).ok_or(Error::Malformed {
            line,
            msg: "short list".into(),
        })?;
        let v = items
            .iter()
            .map(|t| nat(t, line))
            .collect::<Result<Vec<_>, _>>()?;
        Ok((v, i + 1 + n))
    }

    fn table_line(&mut self, toks: &[&str], line: usize) -> Result<bool, Error> {
        let arity = |n: usize| -> Result<(), Error> {
            if toks.len() == n {
                Ok(())
            } else {
                Err(Error::Malformed {
                    line,
                    msg: format!("{} expects {} fields", toks[0], n - 1),
                })
            }
        };
        let n = |i: usize| nat(toks[i], line);
        match toks[0] {
            "NS" | "NI" => {
                arity(4)?;
                let id = n(1)?;
                if id != self.names.len() {
                    return Err(Error::Malformed {
                        line,
                        msg: format!("name id {id} out of sequence"),
                    });
                }
                let mut full = self.name(n(2)?, line)?.clone();
                // Strings stay escaped: they are only compared and
                // displayed, and the escaping is canonical (EXPORT.md §2).
                let part = if toks[0] == "NI" {
                    big(toks[3], line)?
                } else {
                    string_token(toks[3], line)?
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
                let l = if toks[0] == "LM" {
                    Lvl::Max(a, b)
                } else {
                    Lvl::IMax(a, b)
                };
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
                if i > 4_294_967_294 {
                    return Err(Error::Malformed {
                        line,
                        msg: "number out of range".into(),
                    });
                }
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
                    return Err(Error::Malformed {
                        line,
                        msg: "trailing fields".into(),
                    });
                }
                let ls = ls
                    .into_iter()
                    .map(|l| self.level(l, line))
                    .collect::<Result<Vec<_>, _>>()?;
                let p = ls.iter().any(|l| self.level_param[*l]);
                self.push_expr(n(1)?, Ex::Const(c, ls), p, line)?;
            }
            "EA" => {
                arity(4)?;
                let (f, a) = (self.expr(n(2)?, line)?, self.expr(n(3)?, line)?);
                self.push_expr(
                    n(1)?,
                    Ex::App(f, a),
                    self.expr_param[f] || self.expr_param[a],
                    line,
                )?;
            }
            "EL" | "EP" => {
                arity(6)?;
                if !matches!(toks[2], "d" | "i" | "s" | "c") {
                    return Err(Error::Malformed {
                        line,
                        msg: "bad binder info".into(),
                    });
                }
                self.name(n(3)?, line)?;
                let (a, b) = (self.expr(n(4)?, line)?, self.expr(n(5)?, line)?);
                let e = if toks[0] == "EL" {
                    Ex::Lam(a, b)
                } else {
                    Ex::Pi(a, b)
                };
                self.push_expr(n(1)?, e, self.expr_param[a] || self.expr_param[b], line)?;
            }
            "EZ" => {
                arity(6)?;
                self.name(n(2)?, line)?;
                let (t, v, b) = (
                    self.expr(n(3)?, line)?,
                    self.expr(n(4)?, line)?,
                    self.expr(n(5)?, line)?,
                );
                let p = self.expr_param[t] || self.expr_param[v] || self.expr_param[b];
                self.push_expr(n(1)?, Ex::Let(t, v, b), p, line)?;
            }
            "EN" => {
                arity(3)?;
                let v = big(toks[2], line)?;
                self.push_expr(n(1)?, Ex::Lit(v), false, line)?;
            }
            "ET" => {
                return Err(Error::Unsupported {
                    line,
                    msg: "string literal".into(),
                });
            }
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

    fn decl_line(&mut self, toks: &[&str], line: usize) -> Result<(), Error> {
        let ctor = match toks[0] {
            "AX" => "ax",
            "DEF" => "defn",
            "THM" => "thm",
            "OPQ" => "opq",
            "IND" => return self.ind_line(toks, line),
            _ => {
                if toks.len() != 1 {
                    return Err(Error::Malformed {
                        line,
                        msg: "QUOT has no fields".into(),
                    });
                }
                self.decls.push(DeclOut::Quot);
                self.decl_lines.push(line);
                return Ok(());
            }
        };
        let name = self.constant(nat(toks.get(1).copied().unwrap_or(""), line)?, line)?;
        let (lps, i) = Self::list(toks, 2, line)?;
        self.lparams(&lps, line)?;
        let want = match ctor {
            "ax" => i + 1,
            "defn" => i + 3,
            _ => i + 2,
        };
        if toks.len() != want {
            return Err(Error::Malformed {
                line,
                msg: format!("{} has the wrong number of fields", toks[0]),
            });
        }
        let ty = self.expr(nat(toks[i], line)?, line)?;
        let val = if ctor == "ax" {
            None
        } else {
            Some(self.expr(nat(toks[i + 1], line)?, line)?)
        };
        if ctor == "defn" && !matches!(toks[i + 2], "R" | "A" | "O") {
            return Err(Error::Malformed {
                line,
                msg: "bad hint".into(),
            });
        }
        self.decls.push(DeclOut::Simple {
            ctor,
            name,
            lparams: lps,
            ty,
            val,
        });
        self.decl_lines.push(line);
        Ok(())
    }
}

impl Reader {
    /// The universe parameters of a declaration; duplicates make it invalid.
    fn lparams(&self, lps: &[usize], line: usize) -> Result<(), Error> {
        let decl = self.decls.len();
        let mut seen = Vec::new();
        for l in lps {
            let n = self.nonanon(*l, line)?;
            if seen.contains(&n) {
                return Err(Error::Invalid {
                    line,
                    decl,
                    msg: "duplicate universe parameter".into(),
                });
            }
            seen.push(n);
        }
        Ok(())
    }

    /// `IND lparams nparams types` (EXPORT.md §3).
    fn ind_line(&mut self, toks: &[&str], line: usize) -> Result<(), Error> {
        let short = || Error::Malformed {
            line,
            msg: "IND has the wrong number of fields".into(),
        };
        let (lps, mut i) = Self::list(toks, 1, line)?;
        let np = big(toks.get(i).ok_or_else(short)?, line)?;
        i += 1;
        let ntypes = nat(toks.get(i).ok_or_else(short)?, line)?;
        i += 1;
        let mut raw = Vec::new();
        for _ in 0..ntypes {
            let name = nat(toks.get(i).ok_or_else(short)?, line)?;
            let ty = nat(toks.get(i + 1).ok_or_else(short)?, line)?;
            let nc = nat(toks.get(i + 2).ok_or_else(short)?, line)?;
            i += 3;
            let mut ctors = Vec::new();
            for _ in 0..nc {
                let cn = nat(toks.get(i).ok_or_else(short)?, line)?;
                let ct = nat(toks.get(i + 1).ok_or_else(short)?, line)?;
                i += 2;
                ctors.push((cn, ct));
            }
            raw.push((name, ty, ctors));
        }
        if i != toks.len() {
            return Err(short());
        }
        self.lparams(&lps, line)?;
        // Lean's names for the auxiliary recursors of a nested block: the
        // first type's recursor name with `_k` appended (DESIGN.md §10).
        let aux_recs = match (self.nested, raw.first()) {
            (true, Some((first, _, _))) => {
                let first = self.nonanon(*first, line)?;
                Some(
                    (1..=AUX_RECS)
                        .map(|k| {
                            let mut n = first.clone();
                            n.push(format!("rec_{k}"));
                            self.number(n)
                        })
                        .collect(),
                )
            }
            _ => None,
        };
        let mut types = Vec::new();
        for (name, ty, ctors) in raw {
            let full = self.nonanon(name, line)?;
            let name = self.number(full.clone());
            let ty = self.expr(ty, line)?;
            let mut cs = Vec::new();
            for (cn, ct) in ctors {
                cs.push((self.constant(cn, line)?, self.expr(ct, line)?));
            }
            let mut rec = full;
            rec.push("rec".into());
            let rec = self.number(rec);
            types.push(IndTypeOut {
                name,
                ty,
                ctors: cs,
                rec,
            });
        }
        self.decls.push(DeclOut::Ind {
            lparams: lps,
            nparams: np,
            types,
            aux_recs,
        });
        self.decl_lines.push(line);
        Ok(())
    }
}

/// Emits definitions for table entries under a parameter list, memoized.
struct Emitter<'a> {
    r: &'a Reader,
    out: String,
    /// Distinct parameter lists (as full names), numbered.
    ctxs: Vec<Vec<Vec<String>>>,
    level_done: HashMap<(usize, usize), (String, Rc<Data>)>,
    expr_done: HashMap<(usize, usize), (String, Rc<Data>)>,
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

    /// The Lean name of level `id` under parameter list `ctx`, and the
    /// level as data.
    fn level(&mut self, id: usize, ctx: usize) -> (String, Rc<Data>) {
        let key = (
            id,
            if self.r.level_param[id] {
                ctx
            } else {
                usize::MAX
            },
        );
        if let Some(s) = self.level_done.get(&key) {
            return s.clone();
        }
        let (body, data) = match self.r.levels[id].clone() {
            Lvl::Zero => (".zero".to_string(), ctor("Selfcheck.Level.zero", vec![])),
            Lvl::Succ(a) => {
                let (a, da) = self.level(a, ctx);
                (format!(".succ {a}"), ctor("Selfcheck.Level.succ", vec![da]))
            }
            Lvl::Max(a, b) => {
                let ((a, da), (b, db)) = (self.level(a, ctx), self.level(b, ctx));
                (format!(".max {a} {b}"), ctor("Selfcheck.Level.max", vec![da, db]))
            }
            Lvl::IMax(a, b) => {
                let ((a, da), (b, db)) = (self.level(a, ctx), self.level(b, ctx));
                (format!(".imax {a} {b}"), ctor("Selfcheck.Level.imax", vec![da, db]))
            }
            Lvl::Param(n) => {
                let ps = &self.ctxs[ctx];
                // An undeclared parameter gets a position past the list, so
                // `Level.wf` rejects it.
                let pos = ps
                    .iter()
                    .position(|p| *p == self.r.names[n])
                    .unwrap_or(ps.len());
                (format!(".param {pos}"), ctor("Selfcheck.Level.param", vec![num(pos)]))
            }
        };
        let name = if key.1 == usize::MAX {
            format!("l{id}")
        } else {
            format!("l{id}_{ctx}")
        };
        let _ = writeln!(self.out, "def {name} : Level := {body}");
        self.level_done.insert(key, (name.clone(), data.clone()));
        (name, data)
    }

    /// The Lean name of expression `id` under parameter list `ctx`, and
    /// the expression as data.
    fn expr(&mut self, id: usize, ctx: usize) -> (String, Rc<Data>) {
        let key = (
            id,
            if self.r.expr_param[id] {
                ctx
            } else {
                usize::MAX
            },
        );
        if let Some(s) = self.expr_done.get(&key) {
            return s.clone();
        }
        let (body, data) = match self.r.exprs[id].clone() {
            Ex::BVar(i) => (format!(".bvar {i}"), ctor("Selfcheck.Expr.bvar", vec![num(i)])),
            Ex::Sort(l) => {
                let (l, dl) = self.level(l, ctx);
                (format!(".sort {l}"), ctor("Selfcheck.Expr.sort", vec![dl]))
            }
            Ex::Const(c, ls) => {
                let (ls, dls): (Vec<String>, Vec<Rc<Data>>) =
                    ls.iter().map(|l| self.level(*l, ctx)).unzip();
                (
                    format!(".const {c} [{}]", ls.join(", ")),
                    ctor("Selfcheck.Expr.const", vec![num(c), list(dls)]),
                )
            }
            Ex::App(f, a) => {
                let ((f, df), (a, da)) = (self.expr(f, ctx), self.expr(a, ctx));
                (format!(".app {f} {a}"), ctor("Selfcheck.Expr.app", vec![df, da]))
            }
            Ex::Lam(a, b) => {
                let ((a, da), (b, db)) = (self.expr(a, ctx), self.expr(b, ctx));
                (format!(".lam {a} {b}"), ctor("Selfcheck.Expr.lam", vec![da, db]))
            }
            Ex::Pi(a, b) => {
                let ((a, da), (b, db)) = (self.expr(a, ctx), self.expr(b, ctx));
                (format!(".pi {a} {b}"), ctor("Selfcheck.Expr.pi", vec![da, db]))
            }
            Ex::Let(t, v, b) => {
                let (t, dt) = self.expr(t, ctx);
                let (v, dv) = self.expr(v, ctx);
                let (b, db) = self.expr(b, ctx);
                (format!(".letE {t} {v} {b}"), ctor("Selfcheck.Expr.letE", vec![dt, dv, db]))
            }
            Ex::Lit(v) => (format!(".lit {v}"), ctor("Selfcheck.Expr.lit", vec![num(&v)])),
            Ex::Proj(s, i, e) => {
                let (e, de) = self.expr(e, ctx);
                (
                    format!(".proj {s} {i} {e}"),
                    ctor("Selfcheck.Expr.proj", vec![num(s), num(&i), de]),
                )
            }
        };
        let name = if key.1 == usize::MAX {
            format!("e{id}")
        } else {
            format!("e{id}_{ctx}")
        };
        let _ = writeln!(self.out, "def {name} : Expr := {body}");
        self.expr_done.insert(key, (name.clone(), data.clone()));
        (name, data)
    }
}

/// Characters that must be written as `\u{h}` (EXPORT.md §2 rule 7).
fn needs_hex(c: char) -> bool {
    matches!(c as u32, 0..=0x1f | 0x7f..=0x9f)
}

/// Check a string token's escaping (EXPORT.md §2 rule 7); returns its
/// contents, still escaped (the escaping is canonical, so equality of
/// escaped strings is equality of strings).
fn string_token(tok: &str, line: usize) -> Result<String, Error> {
    let bad = |msg: &str| Error::Malformed {
        line,
        msg: msg.to_string(),
    };
    let inner = tok
        .strip_prefix('"')
        .and_then(|t| t.strip_suffix('"'))
        .filter(|_| tok.len() >= 2)
        .ok_or(bad("bad string"))?;
    let mut it = inner.chars();
    while let Some(c) = it.next() {
        match c {
            '"' | ' ' => return Err(bad("raw character in string")),
            '\\' => match it.next() {
                Some('\\' | '"' | 's' | 'n' | 't' | 'r') => {}
                Some('u') => {
                    if it.next() != Some('{') {
                        return Err(bad("bad escape"));
                    }
                    let mut hex = String::new();
                    loop {
                        match it.next() {
                            Some('}') => break,
                            Some(h @ ('0'..='9' | 'a'..='f')) if hex.len() < 2 => hex.push(h),
                            _ => return Err(bad("bad escape")),
                        }
                    }
                    if hex.is_empty() || (hex.len() > 1 && hex.starts_with('0')) {
                        return Err(bad("bad escape"));
                    }
                    let ch = u32::from_str_radix(&hex, 16)
                        .ok()
                        .and_then(char::from_u32)
                        .ok_or(bad("bad escape"))?;
                    if !needs_hex(ch) || matches!(ch, '\n' | '\t' | '\r') {
                        return Err(bad("non-canonical escape"));
                    }
                }
                _ => return Err(bad("bad escape")),
            },
            c if needs_hex(c) => return Err(bad("unescaped character in string")),
            _ => {}
        }
    }
    Ok(inner.to_string())
}

/// A line kind: `[A-Z][A-Z0-9-]*` (EXPORT.md Changelog 5).
fn is_kind(tok: &str) -> bool {
    let mut b = tok.bytes();
    b.next().is_some_and(|c| c.is_ascii_uppercase())
        && b.all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == b'-')
}

/// Read the file into `r`, up to the first line that cannot be read.
///
/// The lexical rules of EXPORT.md §2 and the ordering rules of §6 are
/// checked, so that a malformed file is reported at the line `checker2`
/// reports.
fn read_all(text: &str, r: &mut Reader) -> Result<(), Error> {
    if text.starts_with('\u{feff}') {
        return Err(Error::Malformed {
            line: 1,
            msg: "byte-order mark".into(),
        });
    }
    let body = text.strip_suffix('\n');
    let all: Vec<&str> = body.unwrap_or(text).split('\n').collect();
    let header = all[0];
    if header.contains('\r') {
        return Err(Error::Malformed {
            line: 1,
            msg: "CR".into(),
        });
    }
    let h: Vec<&str> = header.split(' ').collect();
    if h.len() != 3 || h[0] != "PROVER-EXPORT" {
        return Err(Error::Malformed {
            line: 1,
            msg: "bad header".into(),
        });
    }
    let (major, _minor) = (nat(h[1], 1)?, nat(h[2], 1)?);
    if major != 1 {
        return Err(Error::Unsupported {
            line: 1,
            msg: format!("major version {major}"),
        });
    }
    #[derive(PartialEq)]
    enum Sec {
        Feat,
        Body,
        Expected,
        End,
    }
    let mut sec = Sec::Feat;
    for (i, l) in all.iter().enumerate().skip(1) {
        let line = i + 1;
        if sec == Sec::End {
            return Err(Error::Malformed {
                line,
                msg: "content after END".into(),
            });
        }
        if l.contains('\r') {
            return Err(Error::Malformed {
                line,
                msg: "CR in line".into(),
            });
        }
        if l.starts_with('#') {
            continue;
        }
        if l.is_empty() {
            return Err(Error::Malformed {
                line,
                msg: "blank line".into(),
            });
        }
        let toks: Vec<&str> = l.split(' ').collect();
        if toks.iter().any(|t| t.is_empty()) {
            return Err(Error::Malformed {
                line,
                msg: "bad spacing".into(),
            });
        }
        for t in &toks {
            if t.starts_with('"') {
                string_token(t, line)?;
            } else if t.chars().any(|c| needs_hex(c) || c == '"' || c == '\\') {
                return Err(Error::Malformed {
                    line,
                    msg: "bad token".into(),
                });
            }
        }
        let kind = toks[0];
        if !is_kind(kind) {
            return Err(Error::Malformed {
                line,
                msg: "bad line kind".into(),
            });
        }
        match kind {
            "FEAT" => {
                if sec != Sec::Feat {
                    return Err(Error::Malformed {
                        line,
                        msg: "FEAT after the body".into(),
                    });
                }
                let word = match toks[..] {
                    [_, w] => w,
                    _ => {
                        return Err(Error::Malformed {
                            line,
                            msg: "FEAT takes one word".into(),
                        });
                    }
                };
                let b = word.as_bytes();
                if !(b[0].is_ascii_lowercase()
                    && b.iter()
                        .all(|x| x.is_ascii_lowercase() || x.is_ascii_digit() || *x == b'-'))
                {
                    return Err(Error::Malformed {
                        line,
                        msg: "bad feature word".into(),
                    });
                }
                if word != "nested-inductive" {
                    return Err(Error::Unsupported {
                        line,
                        msg: format!("feature {word}"),
                    });
                }
                r.nested = true;
                continue;
            }
            "END" => {
                if toks.len() != 1 {
                    return Err(Error::Malformed {
                        line,
                        msg: "extra fields".into(),
                    });
                }
                sec = Sec::End;
                continue;
            }
            "EXPECTED" => {
                if sec == Sec::Expected || toks.len() != 1 {
                    return Err(Error::Malformed {
                        line,
                        msg: "second EXPECTED".into(),
                    });
                }
                sec = Sec::Expected;
                continue;
            }
            _ => {}
        }
        if sec == Sec::Feat {
            sec = Sec::Body;
        }
        if r.table_line(&toks, line)? {
            continue;
        }
        if matches!(kind, "XIND" | "XCTOR" | "XREC" | "XQUOT") {
            if sec != Sec::Expected {
                return Err(Error::Malformed {
                    line,
                    msg: "expected-section line before EXPECTED".into(),
                });
            }
            // The untrusted EXPECTED section is not compared.
            continue;
        }
        if matches!(kind, "AX" | "DEF" | "THM" | "OPQ" | "IND" | "QUOT") {
            if sec == Sec::Expected {
                return Err(Error::Malformed {
                    line,
                    msg: "declaration after EXPECTED".into(),
                });
            }
            r.decl_line(&toks, line)?;
            continue;
        }
        return Err(Error::Unsupported {
            line,
            msg: format!("unknown line kind {kind}"),
        });
    }
    if body.is_none() {
        return Err(Error::Malformed {
            line: all.len(),
            msg: "last line does not end with LF".into(),
        });
    }
    if sec != Sec::End {
        return Err(Error::Malformed {
            line: all.len() + 1,
            msg: "missing END".into(),
        });
    }
    Ok(())
}

/// Convert an export file. `namespace` is the namespace of the output
/// (opened after `import Selfcheck.Decls`). The declarations before the
/// first line that cannot be read are converted; that line's error is
/// [`Converted::stop`].
pub fn convert(text: &str, namespace: &str) -> Converted {
    let mut r = Reader::new();
    let stop = read_all(text, &mut r).err();
    let mut em = Emitter {
        r: &r,
        out: String::new(),
        ctxs: vec![],
        level_done: HashMap::new(),
        expr_done: HashMap::new(),
    };
    let _ = writeln!(
        em.out,
        "import Selfcheck.Decls\n\nnamespace {namespace}\n\nopen Selfcheck\n"
    );
    let _ = writeln!(em.out, "/-! Constants:");
    for (i, n) in r.const_names.iter().enumerate() {
        let _ = writeln!(em.out, "  {i}: {}", n.replace("-/", "-\\/"));
    }
    let _ = writeln!(em.out, "-/\n");
    let mut items = Vec::new();
    let mut data = Vec::new();
    for d in &r.decls {
        let (item, dat) = match d {
            DeclOut::Simple {
                ctor: c,
                name,
                lparams,
                ty,
                val,
            } => {
                let ctx = em.ctx(lparams);
                let (t, dt) = em.expr(*ty, ctx);
                let dc = match *c {
                    "ax" => "Selfcheck.Decl.ax",
                    "defn" => "Selfcheck.Decl.defn",
                    "thm" => "Selfcheck.Decl.thm",
                    "opq" => "Selfcheck.Decl.opq",
                    other => unreachable!("declaration kind {other}"),
                };
                match val.map(|v| em.expr(v, ctx)) {
                    None => (
                        format!(".{c} {name} {} {t}", lparams.len()),
                        ctor(dc, vec![num(name), num(lparams.len()), dt]),
                    ),
                    Some((v, dv)) => (
                        format!(".{c} {name} {} {t} {v}", lparams.len()),
                        ctor(dc, vec![num(name), num(lparams.len()), dt, dv]),
                    ),
                }
            }
            DeclOut::Ind {
                lparams,
                nparams,
                types,
                aux_recs,
            } => {
                let ctx = em.ctx(lparams);
                let (ts, dts): (Vec<String>, Vec<Rc<Data>>) = types
                    .iter()
                    .map(|t| {
                        let (ty, dty) = em.expr(t.ty, ctx);
                        let (cs, dcs): (Vec<String>, Vec<Rc<Data>>) = t
                            .ctors
                            .iter()
                            .map(|(c, ct)| {
                                let (ct, dct) = em.expr(*ct, ctx);
                                (format!("({c}, {ct})"), ctor("Prod.mk", vec![num(c), dct]))
                            })
                            .unzip();
                        (
                            format!("IndType.mk {} {ty} [{}] {}", t.name, cs.join(", "), t.rec),
                            ctor("Selfcheck.IndType.mk", vec![num(t.name), dty, list(dcs), num(t.rec)]),
                        )
                    })
                    .unzip();
                match aux_recs {
                    None => (
                        format!(".ind {} {nparams} [{}]", lparams.len(), ts.join(", ")),
                        ctor("Selfcheck.Decl.ind", vec![num(lparams.len()), num(nparams), list(dts)]),
                    ),
                    Some(rs) => {
                        let drs = list(rs.iter().map(num).collect());
                        let rs: Vec<String> = rs.iter().map(|r| r.to_string()).collect();
                        (
                            format!(
                                ".nind {} {nparams} [{}] [{}]",
                                lparams.len(),
                                ts.join(", "),
                                rs.join(", ")
                            ),
                            ctor(
                                "Selfcheck.Decl.nind",
                                vec![num(lparams.len()), num(nparams), list(dts), drs],
                            ),
                        )
                    }
                }
            }
            DeclOut::Quot => (".quot".to_string(), ctor("Selfcheck.Decl.quot", vec![])),
        };
        items.push(item);
        data.push(dat);
    }
    let _ = writeln!(
        em.out,
        "\ndef decls : List Decl := [\n  {}]\n\nend {namespace}",
        items.join(",\n  ")
    );
    Converted {
        lean: em.out,
        data: list(data),
        decl_lines: r.decl_lines.clone(),
        names: r.const_names.clone(),
        stop,
    }
}
