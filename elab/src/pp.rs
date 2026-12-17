//! A pretty printer for diagnostics: locals are shown by their user
//! names, implicit arguments are hidden, and constants that the notation
//! table maps an operator to are printed infix (`a + b`, `a = b`).
//! Never used for checking.

use crate::lctx::LocalContext;
use crate::state::{Expansion, NotationKey, State};
use kernel::{BinderInfo, Environment, Expr, ExprKind, Level, Literal, Name};
use rustc_hash::FxHashMap;

pub struct Printer<'a> {
    env: &'a Environment,
    lctx: &'a LocalContext,
    binops: FxHashMap<Name, String>,
    prefix: FxHashMap<Name, String>,
    names: Vec<String>,
}

const MAX_DEPTH: usize = 200;

impl<'a> Printer<'a> {
    pub fn new(env: &'a Environment, lctx: &'a LocalContext, st: &State) -> Printer<'a> {
        let mut binops = FxHashMap::default();
        let mut prefix = FxHashMap::default();
        // Deterministic preference: shortest operator wins for a constant.
        let mut entries: Vec<(&NotationKey, &Expansion)> = st.notations.iter().collect();
        entries.sort_by_key(|(k, _)| format!("{k:?}"));
        for (k, v) in entries {
            let c = match v {
                Expansion::Const(c) | Expansion::BinOp(c) | Expansion::BinRel(c) | Expansion::RightAct(c) => Some(c),
                _ => None,
            };
            if let Some(c) = c {
                let c = Name::from_dotted(c);
                match k {
                    NotationKey::Binop(op) => {
                        if !binops.contains_key(&c) && op != "<=" && op != "<->" {
                            binops.insert(c, op.clone());
                        }
                    }
                    NotationKey::Prefix(op) => {
                        prefix.entry(c).or_insert_with(|| op.clone());
                    }
                    _ => {}
                }
            }
        }
        Printer { env, lctx, binops, prefix, names: Vec::new() }
    }

    pub fn print(&mut self, e: &Expr) -> String {
        let mut s = String::new();
        self.go(e, 0, 0, &mut s);
        s
    }

    fn fresh(&self, n: &Name) -> String {
        let base = if n.is_anon() { "x".to_string() } else { n.to_string() };
        let mut s = base.clone();
        let mut k = 1;
        while self.names.contains(&s) {
            s = format!("{base}_{k}");
            k += 1;
        }
        s
    }

    /// The leading binders of the `fun` or `∀` `e` that are printed as one
    /// group, as Lean does: consecutive binders of the same kind with the
    /// same binder info and the same type (not mentioning the earlier
    /// binders of the group), e.g. `∀ (p q : Prop), …`; instance binders
    /// are never grouped, nor (in a `∀`) a binder the body does not use,
    /// which is printed as an arrow. Returns the names (pushed on
    /// `self.names`), the binder info, the printed type and the rest.
    fn binder_group(&mut self, e: &Expr, depth: usize) -> (Vec<String>, BinderInfo, String, Expr) {
        let is_pi = e.is_pi();
        let (n, bi, t, b) = e.binding().expect("binder");
        let mut ty = String::new();
        self.go(t, 0, depth + 1, &mut ty);
        let x = self.fresh(n);
        self.names.push(x.clone());
        let mut xs = vec![x];
        let mut cur = b.clone();
        while bi != BinderInfo::InstImplicit && cur.is_pi() == is_pi {
            let Some((n2, bi2, t2, b2)) = cur.binding() else { break };
            let k = xs.len() as u32;
            let same_ty = !(0..k).any(|i| t2.has_loose_bvar(i)) && t2.lower_loose_bvars(k, k) == *t;
            if bi2 != bi || !same_ty || (is_pi && !b2.has_loose_bvar(0)) {
                break;
            }
            let x = self.fresh(n2);
            self.names.push(x.clone());
            xs.push(x);
            cur = b2.clone();
        }
        (xs, bi, ty, cur)
    }

    /// Binder infos of the head's type, for hiding implicit arguments.
    fn head_infos(&self, f: &Expr) -> Vec<BinderInfo> {
        let ty = match f.kind() {
            ExprKind::Const(n, _) => self.env.get(n).map(|c| c.ty().clone()),
            ExprKind::FVar(x) => self.lctx.get(*x).map(|d| d.ty.clone()),
            _ => None,
        };
        let mut out = Vec::new();
        let mut t = ty;
        while let Some(ty) = t {
            match ty.kind() {
                ExprKind::Pi(_, bi, _, b) => {
                    out.push(*bi);
                    t = Some(b.clone());
                }
                _ => break,
            }
        }
        out
    }

    /// `prec`: the least precedence the context accepts (Lean's levels:
    /// 0 top, 25 arrow, 1024 application, 1025 argument, 1100 atom).
    fn go(&mut self, e: &Expr, prec: u32, depth: usize, out: &mut String) {
        if depth > MAX_DEPTH {
            out.push('…');
            return;
        }
        let paren = |out: &mut String, p: bool, open: bool| {
            if p {
                out.push(if open { '(' } else { ')' });
            }
        };
        match e.kind() {
            ExprKind::BVar(i) => {
                let i = *i as usize;
                if i < self.names.len() {
                    out.push_str(&self.names[self.names.len() - 1 - i].clone());
                } else {
                    out.push_str(&format!("#{i}"));
                }
            }
            ExprKind::FVar(x) => match self.lctx.get(*x) {
                Some(d) => out.push_str(&d.name.to_string()),
                None => out.push_str(&format!("_fv{}", x.0)),
            },
            ExprKind::MVar(m) => out.push_str(&format!("?m.{}", m.0)),
            ExprKind::Sort(l) => {
                let s = sort_str(l);
                let p = prec > 1024 && s.contains(' ');
                paren(out, p, true);
                out.push_str(&s);
                paren(out, p, false);
            }
            ExprKind::Const(n, _) => out.push_str(&n.to_string()),
            ExprKind::Lit(Literal::Nat(n)) => out.push_str(&n.to_string()),
            ExprKind::Lit(Literal::Str(s)) => out.push_str(&format!("{s:?}")),
            ExprKind::App(..) => {
                let (f, args) = e.get_app_fn_args();
                let infos = self.head_infos(f);
                let explicit: Vec<Expr> = args
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| infos.get(*i).is_none_or(|b| *b == BinderInfo::Default))
                    .map(|(_, a)| a.clone())
                    .collect();
                if let Some((n, _)) = f.as_const() {
                    // `ite c a b` / `dite c (fun h => a) (fun h => b)`.
                    let ns = n.to_string();
                    if args.len() == 5
                        && (ns == "ite" || (ns == "dite" && args[3].is_lambda() && args[4].is_lambda()))
                    {
                        let p = prec > 0;
                        paren(out, p, true);
                        out.push_str("if ");
                        let branches = if ns == "dite" {
                            match (args[3].kind(), args[4].kind()) {
                                (ExprKind::Lam(h, _, _, t), ExprKind::Lam(_, _, _, f)) => {
                                    let x = self.fresh(h);
                                    out.push_str(&format!("{x} : "));
                                    Some((x, t.clone(), f.clone()))
                                }
                                _ => None,
                            }
                        } else {
                            None
                        };
                        self.go(&args[1], 0, depth + 1, out);
                        out.push_str(" then ");
                        match branches {
                            Some((x, t, f)) => {
                                self.names.push(x);
                                self.go(&t, 0, depth + 1, out);
                                out.push_str(" else ");
                                self.go(&f, 0, depth + 1, out);
                                self.names.pop();
                            }
                            None => {
                                self.go(&args[3], 0, depth + 1, out);
                                out.push_str(" else ");
                                self.go(&args[4], 0, depth + 1, out);
                            }
                        }
                        paren(out, p, false);
                        return;
                    }
                    // `@OfNat.ofNat α n _` is the numeral `n`.
                    if let Some(lit) = char_or_string_lit(e) {
                        out.push_str(&lit);
                        return;
                    }
                    if args.len() == 3
                        && n.to_string() == "OfNat.ofNat"
                        && let ExprKind::Lit(Literal::Nat(k)) = args[1].kind()
                    {
                        out.push_str(&k.to_string());
                        return;
                    }
                    if explicit.len() == 2
                        && infos.len() >= args.len()
                        && let Some(op) = self.binops.get(n).cloned()
                    {
                        {
                            let (q, right) = op_prec(&op);
                            let p = q < prec;
                            paren(out, p, true);
                            self.go(&explicit[0], if right { q + 1 } else { q }, depth + 1, out);
                            out.push_str(&format!(" {op} "));
                            self.go(&explicit[1], if right { q } else { q + 1 }, depth + 1, out);
                            paren(out, p, false);
                            return;
                        }
                    }
                    if explicit.len() == 1
                        && infos.len() >= args.len()
                        && let Some(op) = self.prefix.get(n).cloned()
                    {
                        {
                            let q = if op == "¬" { 40 } else { 1024 };
                            paren(out, q < prec, true);
                            out.push_str(&op);
                            self.go(&explicit[0], q, depth + 1, out);
                            paren(out, q < prec, false);
                            return;
                        }
                    }
                }
                if explicit.is_empty() {
                    self.go(f, prec, depth + 1, out);
                    return;
                }
                let p = prec > 1024;
                paren(out, p, true);
                self.go(f, 1024, depth + 1, out);
                for a in &explicit {
                    out.push(' ');
                    self.go(a, 1025, depth + 1, out);
                }
                paren(out, p, false);
            }
            ExprKind::Lam(..) => {
                let p = prec > 0;
                paren(out, p, true);
                out.push_str("fun");
                let mut cur = e.clone();
                let mut pushed = 0;
                while cur.is_lambda() {
                    let (xs, _, ty, rest) = self.binder_group(&cur, depth);
                    out.push_str(&format!(" ({} : {ty})", xs.join(" ")));
                    pushed += xs.len();
                    cur = rest;
                }
                out.push_str(" => ");
                self.go(&cur, 0, depth + 1, out);
                self.names.truncate(self.names.len() - pushed);
                paren(out, p, false);
            }
            ExprKind::Pi(_, _, t, b) if !b.has_loose_bvar(0) => {
                let p = prec > 25;
                paren(out, p, true);
                self.go(t, 26, depth + 1, out);
                out.push_str(" → ");
                self.names.push(String::new());
                self.go(b, 25, depth + 1, out);
                self.names.pop();
                paren(out, p, false);
            }
            ExprKind::Pi(..) => {
                let p = prec > 0;
                paren(out, p, true);
                out.push('∀');
                let mut cur = e.clone();
                let mut pushed = 0;
                while let ExprKind::Pi(_, _, _, b) = cur.kind() {
                    if !b.has_loose_bvar(0) {
                        break;
                    }
                    let (xs, bi, ty, rest) = self.binder_group(&cur, depth);
                    let (l, r) = match bi {
                        BinderInfo::Implicit => ("{", "}"),
                        BinderInfo::StrictImplicit => ("⦃", "⦄"),
                        BinderInfo::InstImplicit => ("[", "]"),
                        BinderInfo::Default => ("(", ")"),
                    };
                    out.push_str(&format!(" {l}{} : {ty}{r}", xs.join(" ")));
                    pushed += xs.len();
                    cur = rest;
                }
                out.push_str(", ");
                self.go(&cur, 0, depth + 1, out);
                self.names.truncate(self.names.len() - pushed);
                paren(out, p, false);
            }
            ExprKind::Let(n, t, v, b) => {
                let p = prec > 0;
                paren(out, p, true);
                let x = self.fresh(n);
                out.push_str(&format!("let {x} : "));
                self.go(t, 0, depth + 1, out);
                out.push_str(" := ");
                self.go(v, 0, depth + 1, out);
                out.push_str("; ");
                self.names.push(x);
                self.go(b, 0, depth + 1, out);
                self.names.pop();
                paren(out, p, false);
            }
            ExprKind::Proj(_, i, x) => {
                self.go(x, 1100, depth + 1, out);
                out.push_str(&format!(".{}", i + 1));
            }
        }
    }
}

/// Precedence and right-associativity of the default operators.
/// The code point of `Char.mk c (Eq.refl true)` (a character literal as
/// the elaborator writes it).
fn char_lit(e: &Expr) -> Option<char> {
    let (f, args) = e.get_app_fn_args();
    let (n, _) = f.as_const()?;
    if n.to_string() != "Char.mk" || args.len() != 2 {
        return None;
    }
    let ExprKind::Lit(Literal::Nat(c)) = args[0].kind() else { return None };
    let (g, gargs) = args[1].get_app_fn_args();
    let refl = g.as_const().is_some_and(|(r, _)| r.to_string() == "Eq.refl")
        && gargs.len() == 2
        && gargs[1].as_const().is_some_and(|(t, _)| t.to_string() == "Bool.true");
    if !refl {
        return None;
    }
    u32::try_from(&**c).ok().and_then(char::from_u32)
}

/// `'c'` for a character literal, `"s"` for `String.mk` applied to a list
/// literal of character literals.
fn char_or_string_lit(e: &Expr) -> Option<String> {
    if let Some(c) = char_lit(e) {
        return Some(format!("{c:?}"));
    }
    let (f, args) = e.get_app_fn_args();
    if f.as_const()?.0.to_string() != "String.mk" || args.len() != 1 {
        return None;
    }
    let mut s = String::new();
    let mut l = args[0].clone();
    loop {
        let (g, gargs) = l.get_app_fn_args();
        match g.as_const()?.0.to_string().as_str() {
            "List.nil" if gargs.len() == 1 => return Some(format!("{s:?}")),
            "List.cons" if gargs.len() == 3 => {
                s.push(char_lit(&gargs[1])?);
                l = gargs[2].clone();
            }
            _ => return None,
        }
    }
}

fn op_prec(op: &str) -> (u32, bool) {
    match op {
        "∘" => (90, false),
        "^" => (75, true),
        "*" | "/" | "%" => (70, false),
        "<<<" | ">>>" => (75, false),
        "&&&" => (60, false),
        "^^^" => (58, false),
        "|||" => (55, false),
        "::" => (67, true),
        "+" | "-" => (65, false),
        "++" => (65, false),
        "=" | "≠" | "==" | "!=" | "<" | "≤" | "<=" | ">" | "≥" | ">=" | "∣" | "∈" => (50, false),
        "∧" | "×" | "&&" => (35, true),
        "∨" | "||" | "⊕" | "⊕'" => (30, true),
        "↔" => (20, false),
        _ => (65, false),
    }
}

pub fn sort_str(l: &Level) -> String {
    if l.is_explicit_zero() {
        return "Prop".into();
    }
    if let Some(k) = l.to_explicit() {
        return if k == 1 { "Type".into() } else { format!("Type {}", k - 1) };
    }
    if let kernel::level::LevelKind::Succ(a) = l.kind() {
        return format!("Type {}", level_str(a));
    }
    format!("Sort {}", level_str(l))
}

fn level_str(l: &Level) -> String {
    let s = l.to_string();
    if s.contains(' ') && !s.starts_with('(') { format!("({s})") } else { s }
}
