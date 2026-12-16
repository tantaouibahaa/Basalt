//! A tiny test-only writer of the export format, with an s-expression term
//! syntax so that test cases can be written with named binders:
//!
//! * `x` — a bound variable if in scope, else a constant without levels;
//!   `C.{u,v+1,max(u,v)}` — a constant with levels; `42` — a Nat literal;
//!   `Prop`, `Type` — `Sort 0`, `Sort 1`.
//! * `(Sort l)`, `(fun ((x T) (y z U)) b)`, `(pi ((x T)) B)`, `(-> A B C)`,
//!   `(let x T v b)`, `(proj S i e)`, `(str "text")`, `(f a b)`.
//! * `$7` — the expression with id 7, as returned by `term` (for building
//!   shared terms bottom-up; its loose variables are the caller's concern).
//! * Levels: `0`, `3`, `u`, `u+2`, `succ(l)`, `max(a,b)`, `imax(a,b)`.

#![allow(dead_code)]

use std::collections::HashMap;

#[derive(Debug, Clone)]
enum Sx {
    Atom(String),
    Str(String),
    List(Vec<Sx>),
}

fn parse_sx(src: &str) -> Sx {
    let chars: Vec<char> = src.chars().collect();
    let mut i = 0;
    let r = sx(&chars, &mut i);
    skip_ws(&chars, &mut i);
    assert!(i == chars.len(), "trailing input in {src}");
    r
}

fn skip_ws(c: &[char], i: &mut usize) {
    while *i < c.len() && c[*i].is_whitespace() {
        *i += 1;
    }
}

fn sx(c: &[char], i: &mut usize) -> Sx {
    skip_ws(c, i);
    match c[*i] {
        '(' => {
            *i += 1;
            let mut v = Vec::new();
            loop {
                skip_ws(c, i);
                if c[*i] == ')' {
                    *i += 1;
                    return Sx::List(v);
                }
                v.push(sx(c, i));
            }
        }
        '"' => {
            *i += 1;
            let mut s = String::new();
            while c[*i] != '"' {
                s.push(c[*i]);
                *i += 1;
            }
            *i += 1;
            Sx::Str(s)
        }
        _ => {
            // Parentheses directly attached to an atom (`max(u,v)`, `C.{max(u,v)}`)
            // belong to it.
            let mut s = String::new();
            let mut depth = 0;
            while *i < c.len() && !c[*i].is_whitespace() {
                match c[*i] {
                    '(' | '{' if !s.is_empty() => depth += 1,
                    ')' | '}' if depth > 0 => depth -= 1,
                    '(' | ')' => break,
                    _ => {}
                }
                s.push(c[*i]);
                *i += 1;
            }
            Sx::Atom(s)
        }
    }
}

pub fn escape(s: &str) -> String {
    let mut out = String::from("\"");
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            ' ' => out.push_str("\\s"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            c if matches!(c as u32, 0..=0x1f | 0x7f..=0x9f) => out.push_str(&format!("\\u{{{:x}}}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// (type name, type, [(constructor name, constructor type)]).
pub type IndSpec<'a> = (&'a str, &'a str, &'a [(&'a str, &'a str)]);

pub struct Builder {
    lines: Vec<String>,
    ids: HashMap<String, usize>,
    nnames: usize,
    nlevels: usize,
    nexprs: usize,
    /// (declaration name, 1-based line).
    pub decls: Vec<(String, usize)>,
    expected_section: bool,
}

impl Default for Builder {
    fn default() -> Self {
        Self::new()
    }
}

impl Builder {
    pub fn new() -> Self {
        Builder {
            lines: vec!["PROVER-EXPORT 1 0".into(), String::new()],
            ids: HashMap::new(),
            nnames: 1,
            nlevels: 1,
            nexprs: 0,
            decls: vec![],
            expected_section: false,
        }
    }

    pub fn raw(&mut self, line: &str) {
        self.lines.push(line.to_string());
    }

    /// Emit a table entry (hash-consed by its content) and return its id.
    fn entry(&mut self, kind: &str, content: String) -> usize {
        let key = format!("{kind} {content}");
        if let Some(&id) = self.ids.get(&key) {
            return id;
        }
        let ctr = match &kind[..1] {
            "N" => &mut self.nnames,
            "L" => &mut self.nlevels,
            _ => &mut self.nexprs,
        };
        let id = *ctr;
        *ctr += 1;
        self.lines.push(format!("{kind} {id} {content}"));
        self.ids.insert(key, id);
        id
    }

    pub fn name(&mut self, n: &str) -> usize {
        if n.is_empty() {
            return 0;
        }
        let mut id = 0;
        for part in n.split('.') {
            id = self.entry("NS", format!("{id} {}", escape(part)));
        }
        id
    }

    pub fn level(&mut self, l: &str) -> usize {
        let l = l.trim();
        if let Some(inner) = l.strip_prefix("succ(").and_then(|r| r.strip_suffix(')')) {
            let a = self.level(inner);
            return self.entry("LS", format!("{a}"));
        }
        for (pre, kind) in [("max(", "LM"), ("imax(", "LI")] {
            if let Some(inner) = l.strip_prefix(pre).and_then(|r| r.strip_suffix(')')) {
                let (a, b) = split_top_comma(inner);
                let (a, b) = (self.level(&a), self.level(&b));
                return self.entry(kind, format!("{a} {b}"));
            }
        }
        if let Some((base, k)) = l.rsplit_once('+') {
            let mut id = self.level(base);
            for _ in 0..k.parse::<usize>().unwrap() {
                id = self.entry("LS", format!("{id}"));
            }
            return id;
        }
        if let Ok(k) = l.parse::<usize>() {
            let mut id = 0;
            for _ in 0..k {
                id = self.entry("LS", format!("{id}"));
            }
            return id;
        }
        let n = self.name(l);
        self.entry("LP", format!("{n}"))
    }

    /// The bound variable `#i`.
    pub fn bvar(&mut self, i: usize) -> usize {
        self.entry("EV", i.to_string())
    }

    pub fn term(&mut self, src: &str) -> usize {
        let s = parse_sx(src);
        self.sx_term(&s, &mut vec![])
    }

    fn binder(&mut self, kind: &str, bs: &[Sx], body: &Sx, scope: &mut Vec<String>) -> usize {
        // Flatten groups `(x y T)` into single binders.
        let mut flat: Vec<(String, Sx)> = vec![];
        for g in bs {
            let Sx::List(v) = g else { panic!("binder group expected") };
            let ty = v.last().unwrap().clone();
            for n in &v[..v.len() - 1] {
                let Sx::Atom(n) = n else { panic!("binder name expected") };
                flat.push((n.clone(), ty.clone()));
            }
        }
        self.binders(kind, &flat, body, scope)
    }

    fn binders(&mut self, kind: &str, flat: &[(String, Sx)], body: &Sx, scope: &mut Vec<String>) -> usize {
        if flat.is_empty() {
            return self.sx_term(body, scope);
        }
        let (n, ty) = &flat[0];
        let t = self.sx_term(ty, scope);
        scope.push(n.clone());
        let b = self.binders(kind, &flat[1..], body, scope);
        scope.pop();
        let nid = if n.starts_with('_') { 0 } else { self.name(n) };
        self.entry(kind, format!("d {nid} {t} {b}"))
    }

    fn sx_term(&mut self, s: &Sx, scope: &mut Vec<String>) -> usize {
        match s {
            Sx::Atom(a) => {
                if let Some(id) = a.strip_prefix('$') {
                    let id: usize = id.parse().expect("expression id");
                    assert!(id < self.nexprs, "undefined expression ${id}");
                    return id;
                }
                if let Some(pos) = scope.iter().rposition(|x| x == a) {
                    return self.entry("EV", format!("{}", scope.len() - 1 - pos));
                }
                if a.chars().all(|c| c.is_ascii_digit()) {
                    return self.entry("EN", a.clone());
                }
                if a == "Prop" {
                    return self.entry("ES", "0".into());
                }
                if a == "Type" {
                    let l = self.level("1");
                    return self.entry("ES", format!("{l}"));
                }
                let (n, ls) = match a.split_once(".{") {
                    Some((n, rest)) => {
                        let inner = rest.strip_suffix('}').expect("closing brace");
                        (n.to_string(), split_commas(inner))
                    }
                    None => (a.clone(), vec![]),
                };
                let nid = self.name(&n);
                let lids: Vec<String> = ls.iter().map(|l| self.level(l).to_string()).collect();
                let mut content = format!("{nid} {}", lids.len());
                for l in lids {
                    content.push(' ');
                    content.push_str(&l);
                }
                self.entry("EC", content)
            }
            Sx::Str(_) => panic!("string outside (str ...)"),
            Sx::List(v) => {
                let head = match &v[0] {
                    Sx::Atom(a) => a.as_str(),
                    _ => "",
                };
                match head {
                    "fun" | "pi" => {
                        let Sx::List(bs) = &v[1] else { panic!("binders expected") };
                        self.binder(if head == "fun" { "EL" } else { "EP" }, bs, &v[2], scope)
                    }
                    "->" => {
                        let flat: Vec<(String, Sx)> =
                            v[1..v.len() - 1].iter().map(|t| ("_".to_string(), t.clone())).collect();
                        self.binders("EP", &flat, &v[v.len() - 1], scope)
                    }
                    "let" => {
                        let Sx::Atom(n) = &v[1] else { panic!() };
                        let t = self.sx_term(&v[2], scope);
                        let val = self.sx_term(&v[3], scope);
                        scope.push(n.clone());
                        let b = self.sx_term(&v[4], scope);
                        scope.pop();
                        let nid = self.name(n);
                        self.entry("EZ", format!("{nid} {t} {val} {b}"))
                    }
                    "Sort" => {
                        let Sx::Atom(l) = &v[1] else { panic!() };
                        let l = self.level(l);
                        self.entry("ES", format!("{l}"))
                    }
                    "proj" => {
                        let (Sx::Atom(sn), Sx::Atom(i)) = (&v[1], &v[2]) else { panic!() };
                        let e = self.sx_term(&v[3], scope);
                        let nid = self.name(sn);
                        self.entry("EJ", format!("{nid} {i} {e}"))
                    }
                    "str" => {
                        let Sx::Str(t) = &v[1] else { panic!() };
                        self.entry("ET", escape(t))
                    }
                    _ => {
                        let mut f = self.sx_term(&v[0], scope);
                        for a in &v[1..] {
                            let a = self.sx_term(a, scope);
                            f = self.entry("EA", format!("{f} {a}"));
                        }
                        f
                    }
                }
            }
        }
    }

    fn lps(&mut self, lps: &[&str]) -> String {
        let ids: Vec<String> = lps.iter().map(|p| self.name(p).to_string()).collect();
        let mut s = ids.len().to_string();
        for i in ids {
            s.push(' ');
            s.push_str(&i);
        }
        s
    }

    fn decl(&mut self, name: &str, line: String) {
        self.lines.push(line);
        self.decls.push((name.to_string(), self.lines.len()));
    }

    pub fn ax(&mut self, name: &str, lps: &[&str], ty: &str) {
        let n = self.name(name);
        let l = self.lps(lps);
        let t = self.term(ty);
        self.decl(name, format!("AX {n} {l} {t}"));
    }

    fn valued(&mut self, kind: &str, name: &str, lps: &[&str], ty: &str, val: &str) {
        self.valued_hint(kind, name, lps, ty, val, "R")
    }

    fn valued_hint(&mut self, kind: &str, name: &str, lps: &[&str], ty: &str, val: &str, hint: &str) {
        let n = self.name(name);
        let l = self.lps(lps);
        let t = self.term(ty);
        let v = self.term(val);
        let hint = if kind == "DEF" { format!(" {hint}") } else { String::new() };
        self.decl(name, format!("{kind} {n} {l} {t} {v}{hint}"));
    }

    pub fn def(&mut self, name: &str, lps: &[&str], ty: &str, val: &str) {
        self.valued("DEF", name, lps, ty, val)
    }

    /// A definition with reducibility hint `R`, `A` or `O`.
    pub fn def_hint(&mut self, name: &str, lps: &[&str], ty: &str, val: &str, hint: &str) {
        self.valued_hint("DEF", name, lps, ty, val, hint)
    }

    pub fn thm(&mut self, name: &str, lps: &[&str], ty: &str, val: &str) {
        self.valued("THM", name, lps, ty, val)
    }

    pub fn opq(&mut self, name: &str, lps: &[&str], ty: &str, val: &str) {
        self.valued("OPQ", name, lps, ty, val)
    }

    /// `types`: (name, type, [(ctor name, ctor type)]).
    pub fn ind(&mut self, lps: &[&str], nparams: usize, types: &[IndSpec]) {
        let l = self.lps(lps);
        let mut s = format!("IND {l} {nparams} {}", types.len());
        for (n, t, cs) in types {
            let n = self.name(n);
            let t = self.term(t);
            s.push_str(&format!(" {n} {t} {}", cs.len()));
            for (cn, ct) in cs.iter() {
                let cn = self.name(cn);
                let ct = self.term(ct);
                s.push_str(&format!(" {cn} {ct}"));
            }
        }
        self.decl(types[0].0, s);
    }

    pub fn quot(&mut self) {
        self.decl("Quot", "QUOT".into());
    }

    pub fn line_of(&self, decl: &str) -> usize {
        self.decls.iter().rev().find(|d| d.0 == decl).expect("declared").1
    }

    /// Finish with an `# expect: ...` comment on line 2.
    pub fn finish(mut self, expect: &str) -> String {
        self.lines[1] = format!("# expect: {expect}");
        self.lines.push("END".into());
        let mut s = self.lines.join("\n");
        s.push('\n');
        s
    }

    /// An `XREC` line: counts are nparams, nindices, nmotives, nminors.
    #[allow(clippy::too_many_arguments)]
    pub fn xrec(
        &mut self,
        name: &str,
        lps: &[&str],
        ty: &str,
        all: &[&str],
        counts: [usize; 4],
        k: bool,
        rules: &[(&str, usize, &str)],
    ) {
        self.xrec_induct(name, lps, ty, all, &name[..name.len() - 4], counts, k, rules)
    }

    /// An `XREC` line with an explicit `induct` (for an auxiliary recursor
    /// `T.rec_k` of a nested block, the nested type `J`).
    #[allow(clippy::too_many_arguments)]
    pub fn xrec_induct(
        &mut self,
        name: &str,
        lps: &[&str],
        ty: &str,
        all: &[&str],
        induct: &str,
        counts: [usize; 4],
        k: bool,
        rules: &[(&str, usize, &str)],
    ) {
        let n = self.name(name);
        let l = self.lps(lps);
        let t = self.term(ty);
        let a = self.lps(all);
        let induct = self.name(induct);
        let mut s = format!(
            "XREC {n} {l} {t} {a} {induct} {} {} {} {} {}",
            counts[0], counts[1], counts[2], counts[3], k as u8
        );
        s.push_str(&format!(" {}", rules.len()));
        for (c, nf, rhs) in rules {
            let c = self.name(c);
            let r = self.term(rhs);
            s.push_str(&format!(" {c} {nf} {r}"));
        }
        self.lines.push(s);
    }

    /// An `XIND` line: flags are is-rec, is-reflexive, is-prop.
    #[allow(clippy::too_many_arguments)]
    pub fn xind(
        &mut self,
        name: &str,
        lps: &[&str],
        ty: &str,
        nparams: usize,
        nindices: usize,
        all: &[&str],
        ctors: &[&str],
        flags: [bool; 3],
    ) {
        let n = self.name(name);
        let l = self.lps(lps);
        let t = self.term(ty);
        let a = self.lps(all);
        let c = self.lps(ctors);
        let [r, x, p] = flags.map(|f| f as u8);
        self.lines.push(format!("XIND {n} {l} {t} {nparams} {nindices} {a} {c} {r} {x} {p}"));
    }

    pub fn start_expected(&mut self) {
        assert!(!self.expected_section);
        self.expected_section = true;
        self.lines.push("EXPECTED".into());
    }
}

fn split_top_comma(s: &str) -> (String, String) {
    let v = split_commas(s);
    assert_eq!(v.len(), 2, "two levels expected in {s}");
    (v[0].clone(), v[1].clone())
}

fn split_commas(s: &str) -> Vec<String> {
    let mut out = vec![];
    let mut depth = 0;
    let mut cur = String::new();
    for c in s.chars() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            ',' if depth == 0 => {
                out.push(std::mem::take(&mut cur));
                continue;
            }
            _ => {}
        }
        cur.push(c);
    }
    if !cur.is_empty() {
        out.push(cur);
    }
    out
}
