//! The strict reader (EXPORT.md §2–§6, §9.2).
//!
//! The reader validates syntax, ranges, id density and references, and
//! builds kernel terms. It never type-checks: that is [`crate::replay`]'s
//! job. It never panics and runs in time linear in the input (plus the
//! cost of parsing big Nat literals).

use crate::syntax::{is_feature_word, is_kind_word, parse_big, parse_u32, parse_u64, shorten, unescape};
use kernel::env::{
    ConstantInfo, ConstantVal, ConstructorVal, InductiveVal, QuotKind, RecursorRule, RecursorVal, ReducibilityHint,
};
use kernel::expr::{BinderInfo, Literal};
use kernel::{Constructor, Declaration, Expr, InductiveDecl, InductiveType, Level, Name};
use std::fmt;
use std::sync::Arc;

/// Feature words this reader implements (EXPORT.md §9.3).
pub const IMPLEMENTED_FEATURES: &[&str] = &["nested-inductive"];

/// Deepest name (number of components) the reader accepts.
pub const MAX_NAME_DEPTH: u32 = 1_000;
/// Deepest level term the reader accepts.
pub const MAX_LEVEL_DEPTH: u32 = 1_000;
/// Deepest expression the reader accepts. Deeper terms are a `RESOURCE`
/// failure: the kernel and `Drop` recurse on term structure.
pub const MAX_EXPR_DEPTH: u32 = 10_000;

/// The major version this reader implements.
pub const MAJOR: u64 = 1;
/// The minor version this reader implements.
pub const MINOR: u64 = 0;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReadErrorKind {
    /// The line violates §2–§6.
    Malformed,
    /// A version, feature or line kind this reader does not implement.
    Unsupported,
    /// An implementation limit (depth, table size) was hit.
    Resource,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReadError {
    /// 1-based line number. A missing `END` is reported one past the last line.
    pub line: usize,
    pub kind: ReadErrorKind,
    pub msg: String,
}

impl fmt::Display for ReadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let k = match self.kind {
            ReadErrorKind::Malformed => "malformed",
            ReadErrorKind::Unsupported => "unsupported",
            ReadErrorKind::Resource => "resource limit",
        };
        write!(f, "line {}: {k}: {}", self.line, self.msg)
    }
}

impl std::error::Error for ReadError {}

/// One `X…` line of the `EXPECTED` section, as a kernel constant.
///
/// `XIND` → [`ConstantInfo::Inductive`], `XCTOR` → [`ConstantInfo::Constructor`],
/// `XREC` → [`ConstantInfo::Recursor`], `XQUOT` → [`ConstantInfo::Quot`].
#[derive(Clone, Debug)]
pub struct ExpectedConst {
    pub line: usize,
    pub info: ConstantInfo,
}

/// A parsed export file.
#[derive(Clone, Debug, Default)]
pub struct Export {
    /// The header's minor version (saturated to `u64::MAX`).
    pub minor: u64,
    /// `FEAT` words, in file order. Non-empty only in a partial result: this
    /// reader implements no feature.
    pub features: Vec<String>,
    /// Declarations in file order.
    pub decls: Vec<Declaration>,
    /// 1-based line number of each declaration.
    pub decl_lines: Vec<usize>,
    /// Whether the file has an `EXPECTED` section.
    pub has_expected: bool,
    /// The `EXPECTED` section's constants, in file order.
    pub expected: Vec<ExpectedConst>,
    /// Names of the `AX` lines, in file order.
    pub axioms: Vec<Name>,
}

/// Parse an export file strictly.
pub fn read(text: &str) -> Result<Export, ReadError> {
    match read_partial(text) {
        (e, None) => Ok(e),
        (_, Some(err)) => Err(err),
    }
}

/// Like [`read`], for raw bytes: invalid UTF-8 is a malformed line.
pub fn read_bytes(bytes: &[u8]) -> Result<Export, ReadError> {
    read(check_utf8(bytes)?)
}

pub(crate) fn check_utf8(bytes: &[u8]) -> Result<&str, ReadError> {
    std::str::from_utf8(bytes).map_err(|e| {
        let line = 1 + bytes[..e.valid_up_to()].iter().filter(|b| **b == b'\n').count();
        ReadError { line, kind: ReadErrorKind::Malformed, msg: "invalid UTF-8".into() }
    })
}

/// Parse as far as possible: the declarations before the first offending
/// line, and the error at that line, if any. Replay checks the prefix
/// before reporting the error so that the *first* offending line decides
/// the verdict (§9.1).
pub fn read_partial(text: &str) -> (Export, Option<ReadError>) {
    let mut r = Reader::new();
    let err = r.run(text).err();
    (r.export, err)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    Header,
    Features,
    Body,
    Expected,
    Done,
}

struct Reader {
    names: Vec<(Name, u32)>,
    levels: Vec<(Level, u32)>,
    exprs: Vec<(Expr, u32)>,
    phase: Phase,
    export: Export,
}

type R<T> = Result<T, ReadError>;

/// Token cursor over one line.
struct Line<'a> {
    no: usize,
    toks: Vec<&'a str>,
    pos: usize,
}

impl<'a> Line<'a> {
    fn err(&self, msg: impl Into<String>) -> ReadError {
        ReadError { line: self.no, kind: ReadErrorKind::Malformed, msg: msg.into() }
    }
    fn next(&mut self) -> R<&'a str> {
        let t = self.toks.get(self.pos).copied().ok_or_else(|| self.err("line ends too early"))?;
        self.pos += 1;
        Ok(t)
    }
    fn u32(&mut self) -> R<u32> {
        let t = self.next()?;
        parse_u32(t).map_err(|m| self.err(m))
    }
    fn u64(&mut self) -> R<u64> {
        let t = self.next()?;
        parse_u64(t).map_err(|m| self.err(m))
    }
    fn flag(&mut self) -> R<bool> {
        match self.next()? {
            "0" => Ok(false),
            "1" => Ok(true),
            t => Err(self.err(format!("expected flag 0 or 1, found `{}`", shorten(t)))),
        }
    }
    fn string(&mut self) -> R<String> {
        let t = self.next()?;
        unescape(t).map_err(|m| self.err(m))
    }
    fn finish(&self) -> R<()> {
        if self.pos == self.toks.len() {
            Ok(())
        } else {
            Err(self.err(format!("unexpected extra token `{}`", shorten(self.toks[self.pos]))))
        }
    }
}

const TABLE_KINDS: [&str; 16] =
    ["NS", "NI", "LS", "LM", "LI", "LP", "EV", "ES", "EC", "EA", "EL", "EP", "EZ", "EN", "ET", "EJ"];
const DECL_KINDS: [&str; 6] = ["AX", "DEF", "THM", "OPQ", "IND", "QUOT"];
const X_KINDS: [&str; 4] = ["XIND", "XCTOR", "XREC", "XQUOT"];

impl Reader {
    fn new() -> Reader {
        Reader {
            names: vec![(Name::anon(), 0)],
            levels: vec![(Level::zero(), 1)],
            exprs: Vec::new(),
            phase: Phase::Header,
            export: Export::default(),
        }
    }

    fn run(&mut self, text: &str) -> R<()> {
        let mut no = 0;
        for raw in text.split_inclusive('\n') {
            no += 1;
            let err = |msg: &str| ReadError { line: no, kind: ReadErrorKind::Malformed, msg: msg.into() };
            if self.phase == Phase::Done {
                return Err(err("content after `END`"));
            }
            let Some(line) = raw.strip_suffix('\n') else {
                return Err(err("last line is not terminated by LF"));
            };
            if no == 1 && line.starts_with('\u{feff}') {
                return Err(err("byte-order mark"));
            }
            if line.contains('\r') {
                return Err(err("raw CR"));
            }
            if line.is_empty() {
                return Err(err("blank line"));
            }
            if line.starts_with('#') {
                if self.phase == Phase::Header {
                    return Err(err("the first line must be the header"));
                }
                continue;
            }
            let toks: Vec<&str> = line.split(' ').collect();
            if toks.iter().any(|t| t.is_empty()) {
                return Err(err("tokens must be separated by exactly one space"));
            }
            let mut l = Line { no, toks, pos: 1 };
            self.line(&mut l)?;
        }
        if self.phase == Phase::Done {
            Ok(())
        } else {
            Err(ReadError { line: no + 1, kind: ReadErrorKind::Malformed, msg: "missing `END` (truncated file)".into() })
        }
    }

    fn line(&mut self, l: &mut Line) -> R<()> {
        let kind = l.toks[0];
        if self.phase == Phase::Header {
            if kind != "PROVER-EXPORT" {
                return Err(l.err("bad magic: expected `PROVER-EXPORT`"));
            }
            let major = l.next()?;
            parse_big(major).map_err(|m| l.err(m))?;
            let minor = l.next()?;
            let minor_v = parse_big(minor).map_err(|m| l.err(m))?;
            l.finish()?;
            if major != MAJOR.to_string() {
                return Err(ReadError {
                    line: l.no,
                    kind: ReadErrorKind::Unsupported,
                    msg: format!("major version {} (this reader implements {MAJOR})", shorten(major)),
                });
            }
            self.export.minor = u64::try_from(minor_v).unwrap_or(u64::MAX);
            self.phase = Phase::Features;
            return Ok(());
        }
        if self.phase == Phase::Features {
            if kind == "FEAT" {
                let w = l.next()?;
                if !is_feature_word(w) {
                    return Err(l.err(format!("bad feature word `{}`", shorten(w))));
                }
                l.finish()?;
                self.export.features.push(w.to_string());
                if IMPLEMENTED_FEATURES.contains(&w) {
                    return Ok(());
                }
                return Err(ReadError {
                    line: l.no,
                    kind: ReadErrorKind::Unsupported,
                    msg: format!("feature `{w}` is not implemented"),
                });
            }
            self.phase = Phase::Body;
        }
        let in_body = self.phase == Phase::Body;
        if TABLE_KINDS.contains(&kind) {
            self.table(kind, l)?;
        } else if in_body && DECL_KINDS.contains(&kind) {
            let d = self.decl(kind, l)?;
            if let Declaration::Axiom { name, .. } = &d {
                self.export.axioms.push(name.clone());
            }
            self.export.decls.push(d);
            self.export.decl_lines.push(l.no);
        } else if !in_body && X_KINDS.contains(&kind) {
            let info = self.xline(kind, l)?;
            self.export.expected.push(ExpectedConst { line: l.no, info });
        } else if in_body && kind == "EXPECTED" {
            l.finish()?;
            self.export.has_expected = true;
            self.phase = Phase::Expected;
        } else if kind == "END" {
            l.finish()?;
            self.phase = Phase::Done;
        } else if DECL_KINDS.contains(&kind) || X_KINDS.contains(&kind) || ["EXPECTED", "FEAT", "PROVER-EXPORT"].contains(&kind) {
            return Err(l.err(format!("`{kind}` is not allowed here")));
        } else if is_kind_word(kind) {
            return Err(ReadError {
                line: l.no,
                kind: ReadErrorKind::Unsupported,
                msg: format!("unknown line kind `{}`", shorten(kind)),
            });
        } else {
            return Err(l.err(format!("`{}` is not a line kind", shorten(kind))));
        }
        Ok(())
    }

    // ----- table references -----

    fn nid(&self, l: &mut Line) -> R<Name> {
        let i = l.u32()? as usize;
        self.names.get(i).map(|n| n.0.clone()).ok_or_else(|| l.err(format!("name {i} is not defined yet")))
    }
    fn nid_named(&self, l: &mut Line, what: &str) -> R<Name> {
        let n = self.nid(l)?;
        if n.is_anon() {
            return Err(l.err(format!("{what} must not be anonymous")));
        }
        Ok(n)
    }
    fn nid_list(&self, l: &mut Line, what: &str) -> R<Vec<Name>> {
        let k = l.u32()?;
        let mut v = Vec::new();
        for _ in 0..k {
            v.push(self.nid_named(l, what)?);
        }
        Ok(v)
    }
    fn lid(&self, l: &mut Line) -> R<(Level, u32)> {
        let i = l.u32()? as usize;
        self.levels.get(i).cloned().ok_or_else(|| l.err(format!("level {i} is not defined yet")))
    }
    fn eid(&self, l: &mut Line) -> R<(Expr, u32)> {
        let i = l.u32()? as usize;
        self.exprs.get(i).cloned().ok_or_else(|| l.err(format!("expression {i} is not defined yet")))
    }
    fn expr(&self, l: &mut Line) -> R<Expr> {
        Ok(self.eid(l)?.0)
    }
    fn define(&self, l: &mut Line, next: usize, table: &str) -> R<()> {
        let id = l.u32()?;
        if id as usize != next {
            return Err(l.err(format!("{table} id {id} out of sequence (expected {next})")));
        }
        Ok(())
    }

    fn table(&mut self, kind: &str, l: &mut Line) -> R<()> {
        let resource = |l: &Line, what: &str, max: u32| ReadError {
            line: l.no,
            kind: ReadErrorKind::Resource,
            msg: format!("{what} nested deeper than {max}"),
        };
        match kind {
            "NS" | "NI" => {
                self.define(l, self.names.len(), "name")?;
                let i = l.u32()? as usize;
                let (pre, d) = self.names.get(i).cloned().ok_or_else(|| l.err(format!("name {i} is not defined yet")))?;
                let n = if kind == "NS" {
                    let s = l.string()?;
                    pre.str(&s)
                } else {
                    pre.num(l.u64()?)
                };
                l.finish()?;
                if d + 1 > MAX_NAME_DEPTH {
                    return Err(resource(l, "name", MAX_NAME_DEPTH));
                }
                self.names.push((n, d + 1));
            }
            "LS" | "LM" | "LI" | "LP" => {
                self.define(l, self.levels.len(), "level")?;
                let (lv, d) = match kind {
                    "LS" => {
                        let (a, d) = self.lid(l)?;
                        (a.succ(), d)
                    }
                    "LM" | "LI" => {
                        let (a, da) = self.lid(l)?;
                        let (b, db) = self.lid(l)?;
                        let lv = if kind == "LM" { Level::max_core(&a, &b) } else { Level::imax_core(&a, &b) };
                        (lv, da.max(db))
                    }
                    _ => (Level::param(self.nid_named(l, "level parameter name")?), 0),
                };
                l.finish()?;
                if d + 1 > MAX_LEVEL_DEPTH {
                    return Err(resource(l, "level", MAX_LEVEL_DEPTH));
                }
                self.levels.push((lv, d + 1));
            }
            _ => {
                self.define(l, self.exprs.len(), "expression")?;
                let (e, d) = match kind {
                    "EV" => {
                        let i = l.u32()?;
                        if i == u32::MAX {
                            return Err(l.err("de Bruijn index out of range (max 2^32-2)"));
                        }
                        (Expr::bvar(i), 0)
                    }
                    "ES" => (Expr::sort(self.lid(l)?.0), 0),
                    "EC" => {
                        let n = self.nid_named(l, "constant name")?;
                        let k = l.u32()?;
                        let mut ls = Vec::new();
                        for _ in 0..k {
                            ls.push(self.lid(l)?.0);
                        }
                        (Expr::cnst(n, ls), 0)
                    }
                    "EA" => {
                        let (f, df) = self.eid(l)?;
                        let (a, da) = self.eid(l)?;
                        (Expr::app(f, a), df.max(da))
                    }
                    "EL" | "EP" => {
                        let bi = match l.next()? {
                            "d" => BinderInfo::Default,
                            "i" => BinderInfo::Implicit,
                            "s" => BinderInfo::StrictImplicit,
                            "c" => BinderInfo::InstImplicit,
                            t => return Err(l.err(format!("unknown binder info `{}`", shorten(t)))),
                        };
                        let n = self.nid(l)?;
                        let (t, dt) = self.eid(l)?;
                        let (b, db) = self.eid(l)?;
                        let e = if kind == "EL" { Expr::lam(n, bi, t, b) } else { Expr::pi(n, bi, t, b) };
                        (e, dt.max(db))
                    }
                    "EZ" => {
                        let n = self.nid(l)?;
                        let (t, dt) = self.eid(l)?;
                        let (v, dv) = self.eid(l)?;
                        let (b, db) = self.eid(l)?;
                        (Expr::let_(n, t, v, b), dt.max(dv).max(db))
                    }
                    "EN" => {
                        let t = l.next()?;
                        (Expr::nat_lit(parse_big(t).map_err(|m| l.err(m))?), 0)
                    }
                    "ET" => (Expr::lit(Literal::Str(Arc::from(l.string()?))), 0),
                    "EJ" => {
                        let s = self.nid_named(l, "structure name")?;
                        let i = l.u32()?;
                        let (x, d) = self.eid(l)?;
                        (Expr::proj(s, i, x), d)
                    }
                    _ => unreachable!("not a table kind"),
                };
                l.finish()?;
                if d + 1 > MAX_EXPR_DEPTH {
                    return Err(resource(l, "expression", MAX_EXPR_DEPTH));
                }
                if self.exprs.len() > u32::MAX as usize {
                    return Err(ReadError { line: l.no, kind: ReadErrorKind::Resource, msg: "too many expressions".into() });
                }
                self.exprs.push((e, d + 1));
            }
        }
        Ok(())
    }

    fn decl(&mut self, kind: &str, l: &mut Line) -> R<Declaration> {
        let d = match kind {
            "AX" => {
                let name = self.nid_named(l, "declaration name")?;
                let lparams = self.nid_list(l, "level parameter name")?;
                let ty = self.expr(l)?;
                Declaration::Axiom { name, lparams, ty }
            }
            "DEF" => {
                let name = self.nid_named(l, "declaration name")?;
                let lparams = self.nid_list(l, "level parameter name")?;
                let ty = self.expr(l)?;
                let value = self.expr(l)?;
                let hint = match l.next()? {
                    "R" => None,
                    "A" => Some(ReducibilityHint::Abbrev),
                    "O" => Some(ReducibilityHint::Opaque),
                    t => return Err(l.err(format!("unknown reducibility hint `{}`", shorten(t)))),
                };
                Declaration::Definition { name, lparams, ty, value, hint }
            }
            "THM" | "OPQ" => {
                let name = self.nid_named(l, "declaration name")?;
                let lparams = self.nid_list(l, "level parameter name")?;
                let ty = self.expr(l)?;
                let value = self.expr(l)?;
                if kind == "THM" {
                    Declaration::Theorem { name, lparams, ty, value }
                } else {
                    Declaration::Opaque { name, lparams, ty, value }
                }
            }
            "IND" => {
                let lparams = self.nid_list(l, "level parameter name")?;
                let nparams = l.u32()?;
                let ntypes = l.u32()?;
                let mut types = Vec::new();
                for _ in 0..ntypes {
                    let name = self.nid_named(l, "inductive type name")?;
                    let ty = self.expr(l)?;
                    let nctors = l.u32()?;
                    let mut ctors = Vec::new();
                    for _ in 0..nctors {
                        let name = self.nid_named(l, "constructor name")?;
                        let ty = self.expr(l)?;
                        ctors.push(Constructor { name, ty });
                    }
                    types.push(InductiveType { name, ty, ctors });
                }
                Declaration::Inductive(InductiveDecl { lparams, nparams, types })
            }
            "QUOT" => Declaration::QuotInit,
            _ => unreachable!("not a declaration kind"),
        };
        l.finish()?;
        Ok(d)
    }

    fn header(&self, l: &mut Line) -> R<ConstantVal> {
        let name = self.nid_named(l, "constant name")?;
        let lparams = self.nid_list(l, "level parameter name")?;
        let ty = self.expr(l)?;
        Ok(ConstantVal { name, lparams, ty })
    }

    fn xline(&mut self, kind: &str, l: &mut Line) -> R<ConstantInfo> {
        let cval = self.header(l)?;
        let info = match kind {
            "XIND" => {
                let nparams = l.u32()?;
                let nindices = l.u32()?;
                let all = self.nid_list(l, "inductive type name")?;
                let ctors = self.nid_list(l, "constructor name")?;
                let is_rec = l.flag()?;
                let is_reflexive = l.flag()?;
                let is_prop = l.flag()?;
                ConstantInfo::Inductive(InductiveVal { cval, nparams, nindices, all, ctors, is_rec, is_reflexive, is_prop, nnested: 0 })
            }
            "XCTOR" => {
                let induct = self.nid_named(l, "inductive type name")?;
                let cidx = l.u32()?;
                let nparams = l.u32()?;
                let nfields = l.u32()?;
                ConstantInfo::Constructor(ConstructorVal { cval, induct, cidx, nparams, nfields })
            }
            "XREC" => {
                let all = self.nid_list(l, "inductive type name")?;
                let induct = self.nid_named(l, "inductive type name")?;
                let nparams = l.u32()?;
                let nindices = l.u32()?;
                let nmotives = l.u32()?;
                let nminors = l.u32()?;
                let k = l.flag()?;
                let nrules = l.u32()?;
                let mut rules = Vec::new();
                for _ in 0..nrules {
                    let ctor = self.nid_named(l, "constructor name")?;
                    let nfields = l.u32()?;
                    let rhs = self.expr(l)?;
                    rules.push(RecursorRule { ctor, nfields, rhs });
                }
                ConstantInfo::Recursor(RecursorVal { cval, all, induct, nparams, nindices, nmotives, nminors, rules, k })
            }
            "XQUOT" => {
                let kind = match l.next()? {
                    "type" => QuotKind::Type,
                    "mk" => QuotKind::Mk,
                    "lift" => QuotKind::Lift,
                    "ind" => QuotKind::Ind,
                    t => return Err(l.err(format!("unknown quotient kind `{}`", shorten(t)))),
                };
                ConstantInfo::Quot { cval, kind }
            }
            _ => unreachable!("not an X kind"),
        };
        l.finish()?;
        Ok(info)
    }
}
