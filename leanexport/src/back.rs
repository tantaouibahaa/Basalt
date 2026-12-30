//! Read a written file back and compare it with the declarations it came
//! from, so that a verdict on the file is a verdict on them.
//!
//! This shares no code with the writer. It covers what a user declares:
//! kinds, names, universe parameters, types and values, and the types and
//! constructors of inductive blocks. Recursors are not compared: a checker
//! generates them itself and compares.

use kernel::expr::{BinderInfo, ExprKind, Literal};
use kernel::{Declaration, Expr, Level, Name};
use std::collections::HashSet;

/// A JSON value.
#[derive(Debug)]
enum J {
    /// Numbers, `true` and `false`, as written.
    Word(String),
    Str(String),
    Arr(Vec<J>),
    Obj(Vec<(String, J)>),
}

struct Parser<'a> {
    s: &'a [u8],
    i: usize,
}

type R<T> = Result<T, String>;

impl Parser<'_> {
    fn peek(&self) -> R<u8> {
        self.s
            .get(self.i)
            .copied()
            .ok_or_else(|| "unexpected end of line".to_string())
    }
    fn eat(&mut self, c: u8) -> R<()> {
        if self.peek()? != c {
            return Err(format!("expected `{}` at byte {}", c as char, self.i));
        }
        self.i += 1;
        Ok(())
    }
    /// After an item: `true` if another follows, `false` at `end`.
    fn more(&mut self, end: u8) -> R<bool> {
        if self.peek()? == end {
            self.i += 1;
            return Ok(false);
        }
        self.eat(b',')?;
        Ok(true)
    }
    fn string(&mut self) -> R<String> {
        self.eat(b'"')?;
        let mut out = vec![];
        loop {
            let c = self.peek()?;
            self.i += 1;
            match c {
                b'"' => return String::from_utf8(out).map_err(|e| e.to_string()),
                b'\\' => {
                    let e = self.peek()?;
                    self.i += 1;
                    match e {
                        b'"' | b'\\' => out.push(e),
                        b'u' => {
                            let h = self.s.get(self.i..self.i + 4).ok_or("short escape")?;
                            self.i += 4;
                            let h = std::str::from_utf8(h).map_err(|e| e.to_string())?;
                            let n = u32::from_str_radix(h, 16).map_err(|e| e.to_string())?;
                            let c = char::from_u32(n).ok_or("escaped surrogate")?;
                            out.extend(c.to_string().bytes());
                        }
                        _ => return Err("unknown escape".into()),
                    }
                }
                c => out.push(c),
            }
        }
    }
    fn value(&mut self) -> R<J> {
        match self.peek()? {
            b'"' => self.string().map(J::Str),
            b'[' => {
                self.i += 1;
                let mut v = vec![];
                if self.peek()? == b']' {
                    self.i += 1;
                    return Ok(J::Arr(v));
                }
                loop {
                    v.push(self.value()?);
                    if !self.more(b']')? {
                        return Ok(J::Arr(v));
                    }
                }
            }
            b'{' => {
                self.i += 1;
                let mut v = vec![];
                loop {
                    let k = self.string()?;
                    self.eat(b':')?;
                    v.push((k, self.value()?));
                    if !self.more(b'}')? {
                        return Ok(J::Obj(v));
                    }
                }
            }
            _ => {
                let from = self.i;
                while self.i < self.s.len() && self.s[self.i].is_ascii_alphanumeric() {
                    self.i += 1;
                }
                if from == self.i {
                    return Err(format!("unexpected byte at {from}"));
                }
                Ok(J::Word(
                    String::from_utf8_lossy(&self.s[from..self.i]).into_owned(),
                ))
            }
        }
    }
}

impl J {
    fn get(&self, k: &str) -> R<&J> {
        match self {
            J::Obj(v) => v
                .iter()
                .find(|(n, _)| n == k)
                .map(|(_, x)| x)
                .ok_or(format!("no field `{k}`")),
            _ => Err(format!("no field `{k}`: not an object")),
        }
    }
    fn num(&self) -> R<usize> {
        match self {
            J::Word(w) => w.parse().map_err(|_| format!("`{w}` is not a number")),
            _ => Err("not a number".into()),
        }
    }
    fn str(&self) -> R<&str> {
        match self {
            J::Str(s) => Ok(s),
            _ => Err("not a string".into()),
        }
    }
    fn arr(&self) -> R<&[J]> {
        match self {
            J::Arr(v) => Ok(v),
            _ => Err("not an array".into()),
        }
    }
}

#[derive(Default)]
struct Tables {
    names: Vec<Name>,
    levels: Vec<Level>,
    exprs: Vec<Expr>,
}

fn at<T: Clone>(v: &[T], j: &J) -> R<T> {
    let i = j.num()?;
    v.get(i)
        .cloned()
        .ok_or_else(|| format!("index {i} is not defined yet"))
}

/// A constant as written: its kind, name, universe parameters, type and value.
type Const = (String, Name, Vec<Name>, Expr, Option<Expr>);

impl Tables {
    /// A name line, with the renaming of [`crate::RENAMED`] undone.
    fn name(&mut self, line: &J) -> R<()> {
        let n = if let Ok(s) = line.get("str") {
            let (pre, s) = (at(&self.names, s.get("pre")?)?, s.get("str")?.str()?);
            if pre == Name::from("Basalt") {
                if !crate::RENAMED.contains(&s) {
                    return Err(format!("`Basalt.{s}` is not a renamed constant"));
                }
                Name::from(s)
            } else {
                if pre.is_anon() && crate::RENAMED.contains(&s) {
                    return Err(format!("`{s}` is not renamed"));
                }
                pre.str(s)
            }
        } else {
            let s = line.get("num")?;
            at(&self.names, s.get("pre")?)?.num(s.get("i")?.num()? as u64)
        };
        push(&mut self.names, line.get("in")?, n)
    }

    fn level(&mut self, line: &J) -> R<()> {
        let two = |j: &J| -> R<(Level, Level)> {
            match j.arr()? {
                [a, b] => Ok((at(&self.levels, a)?, at(&self.levels, b)?)),
                _ => Err("two levels expected".into()),
            }
        };
        let l = if let Ok(j) = line.get("succ") {
            at(&self.levels, j)?.succ()
        } else if let Ok(j) = line.get("max") {
            let (a, b) = two(j)?;
            Level::max_core(&a, &b)
        } else if let Ok(j) = line.get("imax") {
            let (a, b) = two(j)?;
            Level::imax_core(&a, &b)
        } else {
            Level::param(at(&self.names, line.get("param")?)?)
        };
        push(&mut self.levels, line.get("il")?, l)
    }

    fn expr(&mut self, line: &J) -> R<()> {
        let e = |j: &J| at(&self.exprs, j);
        let binding = |j: &J| -> R<(Name, BinderInfo, Expr, Expr)> {
            let b = match j.get("binderInfo")?.str()? {
                "default" => BinderInfo::Default,
                "implicit" => BinderInfo::Implicit,
                "strictImplicit" => BinderInfo::StrictImplicit,
                "instImplicit" => BinderInfo::InstImplicit,
                b => return Err(format!("binder `{b}`")),
            };
            Ok((
                at(&self.names, j.get("name")?)?,
                b,
                e(j.get("type")?)?,
                e(j.get("body")?)?,
            ))
        };
        let J::Obj(fields) = line else {
            return Err("not an object".into());
        };
        let (k, j) = fields
            .iter()
            .find(|(k, _)| k != "ie")
            .ok_or("an expression with no kind")?;
        let x = match k.as_str() {
            "bvar" => Expr::bvar(u32::try_from(j.num()?).map_err(|e| e.to_string())?),
            "sort" => Expr::sort(at(&self.levels, j)?),
            "const" => {
                let us = j
                    .get("us")?
                    .arr()?
                    .iter()
                    .map(|l| at(&self.levels, l))
                    .collect::<R<Vec<_>>>()?;
                Expr::cnst(at(&self.names, j.get("name")?)?, us)
            }
            "app" => Expr::app(e(j.get("fn")?)?, e(j.get("arg")?)?),
            "lam" => {
                let (n, b, t, d) = binding(j)?;
                Expr::lam(n, b, t, d)
            }
            "forallE" => {
                let (n, b, t, d) = binding(j)?;
                Expr::pi(n, b, t, d)
            }
            "letE" => Expr::let_(
                at(&self.names, j.get("name")?)?,
                e(j.get("type")?)?,
                e(j.get("value")?)?,
                e(j.get("body")?)?,
            ),
            "natVal" => Expr::nat_lit(j.str()?.parse().map_err(|_| "bad numeral".to_string())?),
            "proj" => Expr::proj(
                at(&self.names, j.get("typeName")?)?,
                u32::try_from(j.get("idx")?.num()?).map_err(|e| e.to_string())?,
                e(j.get("struct")?)?,
            ),
            k => return Err(format!("expression kind `{k}`")),
        };
        push(&mut self.exprs, line.get("ie")?, x)
    }

    fn constant(&self, kind: &str, j: &J) -> R<Const> {
        let ps = j
            .get("levelParams")?
            .arr()?
            .iter()
            .map(|n| at(&self.names, n))
            .collect::<R<Vec<_>>>()?;
        let v = j
            .get("value")
            .ok()
            .map(|v| at(&self.exprs, v))
            .transpose()?;
        Ok((
            kind.into(),
            at(&self.names, j.get("name")?)?,
            ps,
            at(&self.exprs, j.get("type")?)?,
            v,
        ))
    }
}

fn push<T>(v: &mut Vec<T>, id: &J, x: T) -> R<()> {
    if id.num()? != v.len() {
        return Err(format!("id {} out of order", id.num()?));
    }
    v.push(x);
    Ok(())
}

/// Structural equality that visits a pair of shared nodes once. A string
/// literal on the left equals its constructor form on the right.
fn same(seen: &mut HashSet<(usize, usize)>, keep: &mut Vec<Expr>, a: &Expr, b: &Expr) -> bool {
    if let ExprKind::Lit(Literal::Str(s)) = a.kind() {
        let x = kernel::string::str_lit_to_ctor(s);
        // `seen` holds addresses, so the new term has to outlive it.
        keep.push(x.clone());
        return same(seen, keep, &x, b);
    }
    if !seen.insert((a.ptr_id(), b.ptr_id())) {
        // Compared before: were they different, the comparison had ended.
        return true;
    }
    use ExprKind::*;
    match (a.kind(), b.kind()) {
        (BVar(i), BVar(j)) => i == j,
        (Sort(l), Sort(m)) => l == m,
        (Const(n, l), Const(m, k)) => n == m && l == k,
        (App(f, x), App(g, y)) => same(seen, keep, f, g) && same(seen, keep, x, y),
        (Lam(n, i, t, x), Lam(m, j, u, y)) | (Pi(n, i, t, x), Pi(m, j, u, y)) => {
            n == m && i == j && same(seen, keep, t, u) && same(seen, keep, x, y)
        }
        (Let(n, t, v, x), Let(m, u, w, y)) => {
            n == m && same(seen, keep, t, u) && same(seen, keep, v, w) && same(seen, keep, x, y)
        }
        (Lit(Literal::Nat(m)), Lit(Literal::Nat(n))) => m == n,
        (Proj(s, i, x), Proj(t, j, y)) => s == t && i == j && same(seen, keep, x, y),
        _ => false,
    }
}

/// Check that `text`, as [`crate::write`] made it, declares exactly `decls`.
///
/// # Errors
/// At the first line that does not parse or declaration that differs.
pub fn check(text: &str, decls: &[Declaration], opts: &crate::Options) -> R<()> {
    let mut t = Tables {
        names: vec![Name::anon()],
        levels: vec![Level::zero()],
        exprs: vec![],
    };
    let mut found: Vec<Const> = vec![];
    for (i, line) in text.lines().enumerate().skip(1) {
        let mut p = Parser {
            s: line.as_bytes(),
            i: 0,
        };
        let mut go = || -> R<()> {
            let j = p.value()?;
            if p.i != p.s.len() {
                return Err("text after the object".into());
            }
            if j.get("in").is_ok() {
                return t.name(&j);
            } else if j.get("il").is_ok() {
                return t.level(&j);
            } else if j.get("ie").is_ok() {
                return t.expr(&j);
            }
            let J::Obj(o) = &j else {
                return Err("not an object".into());
            };
            let [(kind, c)] = &o[..] else {
                return Err("one declaration expected".into());
            };
            if kind == "inductive" {
                for k in ["types", "ctors"] {
                    for c in c.get(k)?.arr()? {
                        found.push(t.constant(k, c)?);
                    }
                }
            } else {
                found.push(t.constant(kind, c)?);
            }
            Ok(())
        };
        go().map_err(|e| format!("line {}: {e}", i + 1))?;
    }
    let mut want: Vec<Const> = vec![];
    for d in decls {
        match d {
            Declaration::Axiom { name, lparams, ty } => {
                want.push((
                    "axiom".into(),
                    name.clone(),
                    lparams.clone(),
                    ty.clone(),
                    None,
                ));
            }
            Declaration::Definition {
                name,
                lparams,
                ty,
                value,
                ..
            } => {
                want.push((
                    "def".into(),
                    name.clone(),
                    lparams.clone(),
                    ty.clone(),
                    Some(value.clone()),
                ));
            }
            Declaration::Theorem {
                name,
                lparams,
                ty,
                value,
            } => {
                let def = opts.all_transparent || opts.transparent.contains(&name.to_string());
                let k = if def { "def" } else { "thm" };
                want.push((
                    k.into(),
                    name.clone(),
                    lparams.clone(),
                    ty.clone(),
                    Some(value.clone()),
                ));
            }
            Declaration::Opaque {
                name,
                lparams,
                ty,
                value,
            } => {
                want.push((
                    "opaque".into(),
                    name.clone(),
                    lparams.clone(),
                    ty.clone(),
                    Some(value.clone()),
                ));
            }
            Declaration::Inductive(b) => {
                for t in &b.types {
                    want.push((
                        "types".into(),
                        t.name.clone(),
                        b.lparams.clone(),
                        t.ty.clone(),
                        None,
                    ));
                }
                for c in b.types.iter().flat_map(|t| &t.ctors) {
                    want.push((
                        "ctors".into(),
                        c.name.clone(),
                        b.lparams.clone(),
                        c.ty.clone(),
                        None,
                    ));
                }
            }
            // The kernel's own constants: the checker pins their types.
            Declaration::QuotInit => {}
        }
    }
    found.retain(|c| c.0 != "quot");
    if found.len() != want.len() {
        return Err(format!(
            "{} constants written, {} read back",
            want.len(),
            found.len()
        ));
    }
    let (mut seen, mut keep) = (HashSet::new(), vec![]);
    for (w, f) in want.iter().zip(&found) {
        let value = match (&w.4, &f.4) {
            (None, None) => true,
            (Some(a), Some(b)) => same(&mut seen, &mut keep, a, b),
            _ => false,
        };
        if !(value
            && (&w.0, &w.1, &w.2) == (&f.0, &f.1, &f.2)
            && same(&mut seen, &mut keep, &w.3, &f.3))
        {
            return Err(format!("`{}` reads back as another declaration", w.1));
        }
    }
    Ok(())
}
