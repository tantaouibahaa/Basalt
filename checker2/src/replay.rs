//! The export-format reader and the replay driver: one pass over the lines,
//! each declaration checked as soon as it is read (EXPORT.md §2–§10).

use crate::env::{Const, Env, Hint, Kind as CK, QuotKind};
use crate::expr::*;
use crate::induct::{self, IndType};
use crate::level::{self, Level};
use crate::name::{Name, Part};
use crate::refs;
use crate::tc::{Error, TC};
use crate::{Report, Verdict};
use num_bigint::BigUint;
use std::collections::HashSet;

const MAX_NAME_DEPTH: usize = 1_000;
const MAX_LEVEL_DEPTH: usize = 1_000;
const MAX_EXPR_DEPTH: usize = 10_000;
const U32: u64 = u32::MAX as u64;

/// Why replay stopped (the line is attached by the caller).
enum Stop {
    Reject(Option<String>, String),
    Unsupported(String),
    Resource(String),
}

fn malformed<T>(msg: impl Into<String>) -> Result<T, Stop> {
    Err(Stop::Reject(None, format!("malformed: {}", msg.into())))
}

#[derive(PartialEq, Eq, Clone, Copy)]
enum State {
    Header,
    Feat,
    Body,
    Expected,
    Ended,
}

/// A derived constant as an `X…` line describes it, flattened in field
/// order: the kind word, numbers and flags, names, and terms (type first).
/// Our own constants are flattened the same way and compared field by field.
struct XRec {
    kind: &'static str,
    nums: Vec<u64>,
    names: Vec<Name>,
    terms: Vec<Expr>,
}

fn same_terms(a: &[Expr], b: &[Expr]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| eq(x, y))
}

/// Flatten one of our constants into the layout of its `X…` line.
fn record(c: &Const) -> XRec {
    let n = |x: usize| x as u64;
    let mut r = XRec { kind: "", nums: vec![], names: vec![], terms: vec![c.ty.clone()] };
    match &c.kind {
        CK::Induct { nparams, nindices, all, ctors, is_rec, is_reflexive, is_prop } => {
            r.kind = "XIND";
            r.nums = vec![n(*nparams), n(*nindices), *is_rec as u64, *is_reflexive as u64, *is_prop as u64];
            r.names = all.iter().chain(ctors).cloned().collect();
            r.nums.push(n(all.len()));
        }
        CK::Ctor { induct, cidx, nparams, nfields } => {
            r.kind = "XCTOR";
            r.nums = vec![n(*cidx), n(*nparams), n(*nfields)];
            r.names = vec![induct.clone()];
        }
        CK::Rec { all, induct, nparams, nindices, nmotives, nminors, k, rules } => {
            r.kind = "XREC";
            r.nums = vec![n(*nparams), n(*nindices), n(*nmotives), n(*nminors), *k as u64, n(all.len())];
            r.names = all.iter().chain([induct]).cloned().collect();
            for rule in rules {
                r.names.push(rule.ctor.clone());
                r.nums.push(n(rule.nfields));
                r.terms.push(rule.rhs.clone());
            }
        }
        CK::Quot(k) => {
            r.kind = "XQUOT";
            r.nums = vec![*k as u64];
        }
        _ => {}
    }
    r
}

struct Replay {
    state: State,
    names: Vec<Name>,
    levels: Vec<Level>,
    level_depth: Vec<usize>,
    exprs: Vec<Expr>,
    expr_depth: Vec<usize>,
    env: Env,
    decls: usize,
    nonstandard: Vec<String>,
    expected: Vec<(Name, Vec<Name>, XRec)>,
    /// `FEAT nested-inductive` was declared (EXPORT.md §9.3).
    nested: bool,
}

struct Cur<'a> {
    toks: Vec<&'a str>,
    i: usize,
}

fn nat_syntax(t: &str) -> bool {
    t == "0" || (!t.is_empty() && !t.starts_with('0') && t.bytes().all(|b| b.is_ascii_digit()))
}

fn parse_nat(t: &str) -> Result<u64, Stop> {
    if !nat_syntax(t) {
        return malformed(format!("bad natural number {t:?}"));
    }
    t.parse::<u64>().or_else(|_| malformed("number out of range"))
}

impl<'a> Cur<'a> {
    fn next(&mut self) -> Result<&'a str, Stop> {
        let t = self.toks.get(self.i).copied();
        self.i += 1;
        t.map_or_else(|| malformed("missing field"), Ok)
    }

    fn nat(&mut self, max: u64) -> Result<u64, Stop> {
        let n = parse_nat(self.next()?)?;
        if n > max {
            return malformed("number out of range");
        }
        Ok(n)
    }

    fn big(&mut self) -> Result<BigUint, Stop> {
        let t = self.next()?;
        if !nat_syntax(t) {
            return malformed(format!("bad natural number {t:?}"));
        }
        Ok(BigUint::parse_bytes(t.as_bytes(), 10).expect("digits"))
    }

    fn flag(&mut self) -> Result<bool, Stop> {
        match self.next()? {
            "0" => Ok(false),
            "1" => Ok(true),
            _ => malformed("bad flag"),
        }
    }

    fn done(&self) -> Result<(), Stop> {
        if self.i == self.toks.len() { Ok(()) } else { malformed("extra fields") }
    }
}

/// Decode a canonical string token (§2 rule 7).
fn decode_string(t: &str) -> Result<String, Stop> {
    if t.len() < 2 || !t.starts_with('"') || !t.ends_with('"') {
        return malformed("bad string");
    }
    let mut out = String::new();
    let mut it = t[1..t.len() - 1].chars();
    let raw_bad = |c: char| matches!(c as u32, 0..=0x1f | 0x7f..=0x9f) || c == '"' || c == ' ';
    while let Some(ch) = it.next() {
        if ch != '\\' {
            if raw_bad(ch) {
                return malformed("unescaped character in string");
            }
            out.push(ch);
            continue;
        }
        match it.next() {
            Some('\\') => out.push('\\'),
            Some('"') => out.push('"'),
            Some('s') => out.push(' '),
            Some('n') => out.push('\n'),
            Some('t') => out.push('\t'),
            Some('r') => out.push('\r'),
            Some('u') => {
                if it.next() != Some('{') {
                    return malformed("bad escape");
                }
                let mut hex = String::new();
                loop {
                    match it.next() {
                        Some('}') => break,
                        Some(c @ ('0'..='9' | 'a'..='f')) => hex.push(c),
                        _ => return malformed("bad escape"),
                    }
                }
                if hex.is_empty() || (hex.len() > 1 && hex.starts_with('0')) || hex.len() > 2 {
                    return malformed("bad escape");
                }
                let v = u32::from_str_radix(&hex, 16).expect("hex");
                let ok = matches!(v, 0..=0x1f | 0x7f..=0x9f) && !matches!(v, 0x9 | 0xa | 0xd);
                if !ok {
                    return malformed("non-canonical escape");
                }
                out.push(char::from_u32(v).expect("control character"));
            }
            _ => return malformed("bad escape"),
        }
    }
    Ok(out)
}

fn is_kind_shape(t: &str) -> bool {
    let b = t.as_bytes();
    !b.is_empty()
        && b[0].is_ascii_uppercase()
        && b.iter().all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || *c == b'-')
}

fn tc_err(decl: &Name, e: Error) -> Stop {
    match e {
        Error::Kernel(m) => Stop::Reject(Some(decl.to_string()), m),
        Error::Unsupported(m) => Stop::Unsupported(m),
        Error::Resource(m) => Stop::Resource(m),
    }
}

impl Replay {
    fn new(memory: u64) -> Self {
        Replay {
            state: State::Header,
            names: vec![Name::anon()],
            levels: vec![Level::Zero],
            level_depth: vec![1],
            exprs: vec![],
            expr_depth: vec![],
            env: Env::with_memory(memory),
            decls: 0,
            nonstandard: vec![],
            expected: vec![],
            nested: false,
        }
    }

    // ---- references

    fn name(&self, c: &mut Cur) -> Result<Name, Stop> {
        let i = c.nat(U32)? as usize;
        self.names.get(i).cloned().map_or_else(|| malformed("undefined name id"), Ok)
    }

    fn cname(&self, c: &mut Cur) -> Result<Name, Stop> {
        let n = self.name(c)?;
        if n.is_anon() {
            return malformed("anonymous name where a name is required");
        }
        Ok(n)
    }

    fn cnames(&self, c: &mut Cur) -> Result<Vec<Name>, Stop> {
        let k = c.nat(U32)?;
        (0..k).map(|_| self.cname(c)).collect()
    }

    fn level(&self, c: &mut Cur) -> Result<(Level, usize), Stop> {
        let i = c.nat(U32)? as usize;
        match self.levels.get(i) {
            Some(l) => Ok((l.clone(), self.level_depth[i])),
            None => malformed("undefined level id"),
        }
    }

    fn expr(&self, c: &mut Cur) -> Result<(Expr, usize), Stop> {
        let i = c.nat(U32)? as usize;
        match self.exprs.get(i) {
            Some(e) => Ok((e.clone(), self.expr_depth[i])),
            None => malformed("undefined expression id"),
        }
    }

    fn e(&self, c: &mut Cur) -> Result<Expr, Stop> {
        Ok(self.expr(c)?.0)
    }

    fn def_id(&self, c: &mut Cur, next: usize) -> Result<(), Stop> {
        if c.nat(U32)? as usize != next {
            return malformed("defining id is not the next free id");
        }
        Ok(())
    }

    // ---- lines

    fn line(&mut self, line: &str) -> Result<(), Stop> {
        if line.contains('\r') {
            return malformed("CR in line");
        }
        if self.state == State::Ended {
            return malformed("content after END");
        }
        if self.state == State::Header {
            let toks: Vec<&str> = line.split(' ').collect();
            if toks[0] != "PROVER-EXPORT" {
                return malformed("bad magic");
            }
            if toks.len() != 3 {
                return malformed("bad header");
            }
            if !nat_syntax(toks[1]) || !nat_syntax(toks[2]) {
                return malformed("bad header");
            }
            if toks[1] != "1" {
                return Err(Stop::Unsupported(format!("format major version {}", toks[1])));
            }
            self.state = State::Feat;
            return Ok(());
        }
        if line.starts_with('#') {
            return Ok(());
        }
        if line.is_empty() {
            return malformed("blank line");
        }
        if line.contains('\t') {
            return malformed("TAB in line");
        }
        let toks: Vec<&str> = line.split(' ').collect();
        if toks.iter().any(|t| t.is_empty()) {
            return malformed("bad spacing");
        }
        let kind = toks[0];
        let mut c = Cur { toks, i: 1 };
        match kind {
            "FEAT" => {
                if self.state != State::Feat {
                    return malformed("FEAT after the first body line");
                }
                let w = c.next()?;
                c.done()?;
                let b = w.as_bytes();
                let ok = b[0].is_ascii_lowercase()
                    && b.iter().all(|x| x.is_ascii_lowercase() || x.is_ascii_digit() || *x == b'-');
                if !ok {
                    return malformed("bad feature word");
                }
                if w != "nested-inductive" {
                    return Err(Stop::Unsupported(format!("feature {w}")));
                }
                self.nested = true;
                Ok(())
            }
            "NS" | "NI" | "LS" | "LM" | "LI" | "LP" | "EV" | "ES" | "EC" | "EA" | "EL" | "EP" | "EZ" | "EN" | "ET"
            | "EJ" => {
                if self.state == State::Feat {
                    self.state = State::Body;
                }
                self.table(kind, &mut c)
            }
            "AX" | "DEF" | "THM" | "OPQ" | "IND" | "QUOT" => {
                if self.state == State::Expected {
                    return malformed("declaration after EXPECTED");
                }
                self.state = State::Body;
                self.decl(kind, &mut c)
            }
            "EXPECTED" => {
                if self.state == State::Expected {
                    return malformed("second EXPECTED");
                }
                c.done()?;
                self.state = State::Expected;
                Ok(())
            }
            "END" => {
                c.done()?;
                self.state = State::Ended;
                Ok(())
            }
            "XIND" | "XCTOR" | "XREC" | "XQUOT" => {
                if self.state != State::Expected {
                    return malformed("expected-section line before EXPECTED");
                }
                self.xline(kind, &mut c)
            }
            "PROVER-EXPORT" => malformed("header repeated"),
            k if is_kind_shape(k) => Err(Stop::Unsupported(format!("unknown line kind {k}"))),
            _ => malformed("bad line kind"),
        }
    }

    fn table(&mut self, kind: &str, c: &mut Cur) -> Result<(), Stop> {
        match kind {
            "NS" | "NI" => {
                self.def_id(c, self.names.len())?;
                let p = self.name(c)?;
                let part = if kind == "NS" {
                    Part::Str(decode_string(c.next()?)?.into())
                } else {
                    Part::Num(c.nat(u64::MAX)?)
                };
                c.done()?;
                if p.len() + 1 > MAX_NAME_DEPTH {
                    return Err(Stop::Resource("name too deep".into()));
                }
                self.names.push(p.extend(part));
            }
            "LS" | "LM" | "LI" | "LP" => {
                self.def_id(c, self.levels.len())?;
                let (l, d) = match kind {
                    "LS" => {
                        let (a, d) = self.level(c)?;
                        (level::succ(&a), d + 1)
                    }
                    "LM" | "LI" => {
                        let (a, d1) = self.level(c)?;
                        let (b, d2) = self.level(c)?;
                        let l = if kind == "LM" { level::max(&a, &b) } else { level::imax(&a, &b) };
                        (l, 1 + d1.max(d2))
                    }
                    _ => (Level::Param(self.cname(c)?), 1),
                };
                c.done()?;
                if d > MAX_LEVEL_DEPTH {
                    return Err(Stop::Resource("level too deep".into()));
                }
                self.levels.push(l);
                self.level_depth.push(d);
            }
            _ => {
                self.def_id(c, self.exprs.len())?;
                let (e, d) = match kind {
                    "EV" => (bvar(c.nat(U32 - 1)? as u32), 1),
                    "ES" => (sort(self.level(c)?.0), 1),
                    "EC" => {
                        let n = self.cname(c)?;
                        let k = c.nat(U32)?;
                        let ls = (0..k).map(|_| Ok(self.level(c)?.0)).collect::<Result<Vec<_>, Stop>>()?;
                        (cnst(n, ls), 1)
                    }
                    "EA" => {
                        let (f, d1) = self.expr(c)?;
                        let (a, d2) = self.expr(c)?;
                        (app(f, a), 1 + d1.max(d2))
                    }
                    "EL" | "EP" => {
                        if !matches!(c.next()?, "d" | "i" | "s" | "c") {
                            return malformed("bad binder info");
                        }
                        self.name(c)?;
                        let (t, d1) = self.expr(c)?;
                        let (b, d2) = self.expr(c)?;
                        let e = if kind == "EL" { lam(t, b) } else { pi(t, b) };
                        (e, 1 + d1.max(d2))
                    }
                    "EZ" => {
                        self.name(c)?;
                        let (t, d1) = self.expr(c)?;
                        let (v, d2) = self.expr(c)?;
                        let (b, d3) = self.expr(c)?;
                        (let_(t, v, b), 1 + d1.max(d2).max(d3))
                    }
                    "EN" => (nat(c.big()?), 1),
                    "ET" => (str_lit(&decode_string(c.next()?)?), 1),
                    _ => {
                        let s = self.cname(c)?;
                        let i = c.nat(U32)? as u32;
                        let (x, d) = self.expr(c)?;
                        (proj(s, i, x), d + 1)
                    }
                };
                c.done()?;
                if d > MAX_EXPR_DEPTH {
                    return Err(Stop::Resource("expression too deep".into()));
                }
                self.exprs.push(e);
                self.expr_depth.push(d);
            }
        }
        Ok(())
    }

    fn decl(&mut self, kind: &str, c: &mut Cur) -> Result<(), Stop> {
        self.decls += 1;
        match kind {
            "QUOT" => {
                c.done()?;
                self.quot().map_err(|m| Stop::Reject(Some("Quot".into()), m))
            }
            "IND" => {
                let lps = self.cnames(c)?;
                let np = c.nat(U32)? as usize;
                let nt = c.nat(U32)?;
                let mut types = Vec::new();
                for _ in 0..nt {
                    let name = self.cname(c)?;
                    let ty = self.e(c)?;
                    let nc = c.nat(U32)?;
                    let mut ctors = Vec::new();
                    for _ in 0..nc {
                        let cn = self.cname(c)?;
                        ctors.push((cn, self.e(c)?));
                    }
                    types.push(IndType { name, ty, ctors });
                }
                c.done()?;
                let first = types.first().map(|t| t.name.to_string());
                let rej = |m: String| Stop::Reject(first.clone(), m);
                if types.iter().any(|t| t.ty.has_str || t.ctors.iter().any(|c| c.1.has_str)) {
                    return Err(Stop::Unsupported("string literal".into()));
                }
                distinct(&lps).map_err(rej)?;
                match induct::add_block(&mut self.env, &lps, np, &types, self.nested) {
                    Ok(()) => Ok(()),
                    Err(Error::Kernel(m)) => Err(rej(m)),
                    Err(Error::Unsupported(m)) => Err(Stop::Unsupported(m)),
                    Err(Error::Resource(m)) => Err(Stop::Resource(m)),
                }
            }
            _ => {
                let name = self.cname(c)?;
                let lps = self.cnames(c)?;
                let ty = self.e(c)?;
                let value = if kind == "AX" { None } else { Some(self.e(c)?) };
                let hint = if kind == "DEF" {
                    match c.next()? {
                        "R" => Hint::Regular,
                        "A" => Hint::Abbrev,
                        "O" => Hint::Opaque,
                        _ => return malformed("bad reducibility hint"),
                    }
                } else {
                    Hint::Regular
                };
                c.done()?;
                self.const_decl(kind, name, lps, ty, value, hint)
            }
        }
    }

    fn const_decl(
        &mut self,
        kind: &str,
        name: Name,
        lps: Vec<Name>,
        ty: Expr,
        value: Option<Expr>,
        hint: Hint,
    ) -> Result<(), Stop> {
        let rej = |m: &str| Stop::Reject(Some(name.to_string()), m.to_string());
        if ty.has_str || value.as_ref().is_some_and(|v| v.has_str) {
            return Err(Stop::Unsupported("string literal".into()));
        }
        if self.env.contains(&name) {
            return Err(rej("already declared"));
        }
        distinct(&lps).map_err(|m| rej(&m))?;
        if ty.lbr > 0 || value.as_ref().is_some_and(|v| v.lbr > 0) {
            return Err(rej("loose bound variables"));
        }
        let mut tc = TC::new(&self.env, lps.clone());
        let l = tc.sort_of(&ty, true).map_err(|e| tc_err(&name, e))?;
        if kind == "THM" && !level::is_zero(&l) {
            return Err(rej("the type of a theorem must be a proposition"));
        }
        if let Some(v) = &value {
            let vt = tc.infer(v, true).map_err(|e| tc_err(&name, e))?;
            if !tc.defeq(&vt, &ty).map_err(|e| tc_err(&name, e))? {
                return Err(rej(&format!("value has type {} but {} was declared", show(&vt), show(&ty))));
            }
        }
        drop(tc);
        let kind = match (kind, value) {
            ("AX", _) => {
                if !refs::is_standard_axiom(&self.env, &name, &lps, &ty) {
                    self.nonstandard.push(format!("{name} : {}", show(&ty)));
                }
                CK::Axiom
            }
            ("DEF", Some(value)) => {
                let mut h = 0;
                for_each_const(&value, &mut |n, _| {
                    if let Some(CK::Def { height, .. }) = self.env.get(n).map(|c| &c.kind) {
                        h = h.max(*height);
                    }
                });
                CK::Def { value, height: h + 1, hint }
            }
            ("THM", Some(value)) => CK::Thm { value },
            (_, Some(value)) => CK::Opaque { value },
            _ => unreachable!("value present for non-axioms"),
        };
        self.env.insert(Const { name: name.clone(), lparams: lps, ty, kind });
        crate::nat::maybe_enable(&mut self.env, &name);
        Ok(())
    }

    fn quot(&mut self) -> Result<(), String> {
        if self.env.quot {
            return Err("QUOT appears twice".into());
        }
        if !refs::eq_is_reference(&self.env) {
            return Err("QUOT requires Eq with the reference shape".into());
        }
        let cs = refs::quot_consts();
        for (n, ..) in &cs {
            if self.env.contains(n) {
                return Err(format!("{n} is already declared"));
            }
        }
        // Each constant is added after checking (defense in depth) that its
        // generated type is well formed; later types mention earlier ones.
        self.env.quot = true;
        for (n, lps, ty, k) in cs {
            let mut tc = TC::new(&self.env, lps.clone());
            if let Err(e) = tc.sort_of(&ty, true) {
                return Err(format!("internal: quotient constant {n} is ill typed: {e:?}"));
            }
            drop(tc);
            self.env.insert(Const { name: n, lparams: lps, ty, kind: CK::Quot(k) });
        }
        Ok(())
    }

    fn xline(&mut self, kind: &str, c: &mut Cur) -> Result<(), Stop> {
        let name = self.cname(c)?;
        let lps = self.cnames(c)?;
        let mut r = XRec { kind: "", nums: vec![], names: vec![], terms: vec![self.e(c)?] };
        match kind {
            "XIND" => {
                r.kind = "XIND";
                r.nums = vec![c.nat(U32)?, c.nat(U32)?];
                let all = self.cnames(c)?;
                r.names = all.iter().chain(&self.cnames(c)?).cloned().collect();
                r.nums.extend([c.flag()? as u64, c.flag()? as u64, c.flag()? as u64, all.len() as u64]);
            }
            "XCTOR" => {
                r.kind = "XCTOR";
                r.names = vec![self.cname(c)?];
                r.nums = vec![c.nat(U32)?, c.nat(U32)?, c.nat(U32)?];
            }
            "XREC" => {
                r.kind = "XREC";
                r.names = self.cnames(c)?;
                let nall = r.names.len() as u64;
                r.names.push(self.cname(c)?);
                r.nums = vec![c.nat(U32)?, c.nat(U32)?, c.nat(U32)?, c.nat(U32)?, c.flag()? as u64, nall];
                for _ in 0..c.nat(U32)? {
                    r.names.push(self.cname(c)?);
                    r.nums.push(c.nat(U32)?);
                    r.terms.push(self.e(c)?);
                }
            }
            _ => {
                r.kind = "XQUOT";
                let k = match c.next()? {
                    "type" => QuotKind::Type,
                    "mk" => QuotKind::Mk,
                    "lift" => QuotKind::Lift,
                    "ind" => QuotKind::Ind,
                    _ => return malformed("bad quotient kind"),
                };
                r.nums = vec![k as u64];
            }
        }
        c.done()?;
        self.expected.push((name, lps, r));
        Ok(())
    }

    // ---- EXPECTED comparison

    fn compare(&self) -> Vec<String> {
        let mut out = Vec::new();
        for (name, lps, x) in &self.expected {
            let Some(mine) = self.env.get(name) else {
                out.push(format!("{name}: no such derived constant"));
                continue;
            };
            if mine.lparams.len() != lps.len() {
                out.push(format!("{name}: different number of universe parameters"));
                continue;
            }
            let ls: Vec<Level> = mine.lparams.iter().map(|p| Level::Param(p.clone())).collect();
            let terms: Vec<Expr> = x.terms.iter().map(|e| inst_params(e, lps, &ls)).collect();
            let m = record(mine);
            let diffs: Vec<&str> = [
                ("kind", x.kind == m.kind),
                ("type", same_terms(&terms[..1], &m.terms[..1])),
                ("metadata", x.nums == m.nums),
                ("names", x.names == m.names),
                ("rules", same_terms(&terms[1..], &m.terms[1..])),
            ]
            .into_iter()
            .filter_map(|(what, ok)| (!ok).then_some(what))
            .collect();
            if !diffs.is_empty() {
                out.push(format!("{name}: differs in {}", diffs.join(", ")));
            }
        }
        out
    }
}

fn distinct(lps: &[Name]) -> Result<(), String> {
    let mut seen = HashSet::new();
    for p in lps {
        if !seen.insert(p) {
            return Err(format!("duplicate universe parameter {p}"));
        }
    }
    Ok(())
}

pub fn run(text: &str, memory: u64) -> Report {
    let mut r = Replay::new(memory);
    let ends_lf = text.ends_with('\n');
    let mut pieces: Vec<&str> = text.split('\n').collect();
    if ends_lf {
        pieces.pop();
    }
    let report = |verdict, r: &Replay, mismatches| Report {
        verdict,
        declarations: r.decls,
        nonstandard_axioms: r.nonstandard.clone(),
        expected_mismatches: mismatches,
    };
    for (i, line) in pieces.iter().enumerate() {
        let lineno = i + 1;
        let res = if !ends_lf && i + 1 == pieces.len() {
            malformed("last line does not end with LF")
        } else if i == 0 && line.starts_with('\u{feff}') {
            malformed("byte-order mark")
        } else {
            r.line(line)
        };
        if let Err(stop) = res {
            let v = match stop {
                Stop::Reject(decl_name, reason) => Verdict::Reject { line: lineno, decl_name, reason },
                Stop::Unsupported(msg) => Verdict::Unsupported { line: lineno, msg },
                Stop::Resource(msg) => Verdict::Resource { line: lineno, msg },
            };
            return report(v, &r, vec![]);
        }
    }
    if r.state != State::Ended {
        let v = Verdict::Reject { line: pieces.len() + 1, decl_name: None, reason: "malformed: missing END".into() };
        return report(v, &r, vec![]);
    }
    let mismatches = r.compare();
    report(Verdict::Accept, &r, mismatches)
}
