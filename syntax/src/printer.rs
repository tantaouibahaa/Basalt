//! Prints syntax trees back as Lean-like text.
//!
//! The output re-parses to the same tree (modulo spans): parentheses are
//! kept in the tree, and layout-sensitive constructs (tactic blocks, match
//! alternatives, `let` bodies, calc steps, fields) are placed on lines and
//! columns that the parser's column rules read back the same way. The
//! printer tracks `base`, the parser's position column at each point.

use crate::ast::*;
use crate::lexer::{escape, is_keyword, is_plain_ident_part};

pub fn print_module(m: &Module) -> String {
    let mut p = Printer::new();
    for (i, c) in m.commands.iter().enumerate() {
        if i > 0 {
            p.w("\n\n");
        }
        p.command(c);
    }
    p.out.push('\n');
    p.out
}

pub fn print_command(c: &Command) -> String {
    let mut p = Printer::new();
    p.command(c);
    p.out
}

pub fn print_term(t: &Term) -> String {
    let mut p = Printer::new();
    p.base = -1;
    p.term(t);
    p.out
}

pub fn print_name(n: &Name) -> String {
    if n.is_hole() {
        return "_".into();
    }
    let single = n.parts.len() == 1;
    n.parts
        .iter()
        .map(|part| {
            if is_plain_ident_part(part) && !(single && is_keyword(part)) {
                part.clone()
            } else {
                format!("«{part}»")
            }
        })
        .collect::<Vec<_>>()
        .join(".")
}

struct Printer {
    out: String,
    base: i64,
    /// Set right after a layout block (tactic block, calc steps) was
    /// printed: whatever continues the enclosing term on this line would be
    /// absorbed by the block, so a continuation must start a new line.
    dangling: bool,
}

/// Does printing `t` involve layout-sensitive constructs?
fn has_layout(t: &Term) -> bool {
    let s = format!("{t:?}");
    [
        "By(", "Match {", "Calc(", "FunMatch", "Let {", "Have {", "LetRec {", "Do(",
    ]
    .iter()
    .any(|k| s.contains(k))
}

impl Printer {
    fn new() -> Printer {
        Printer {
            out: String::new(),
            base: 0,
            dangling: false,
        }
    }

    fn w(&mut self, s: &str) {
        if self.dangling && s.starts_with(' ') {
            // A separator right after a layout block would be absorbed by it.
            self.dangling = false;
            self.nl(self.base + 1);
            self.out.push_str(s.trim_start());
            return;
        }
        self.dangling = false;
        self.out.push_str(s);
    }

    /// Called before printing a token that continues the enclosing term
    /// (an operator or an argument): breaks the line, at a column left of
    /// any just-closed layout block but right of the position column.
    fn cont(&mut self) {
        if self.dangling {
            self.dangling = false;
            self.nl(self.base + 1);
        }
    }

    fn col(&self) -> i64 {
        let line = match self.out.rfind('\n') {
            Some(i) => &self.out[i + 1..],
            None => &self.out[..],
        };
        line.chars().count() as i64
    }

    fn line_indent(&self) -> i64 {
        let line = match self.out.rfind('\n') {
            Some(i) => &self.out[i + 1..],
            None => &self.out[..],
        };
        line.chars().take_while(|c| *c == ' ').count() as i64
    }

    /// Column for a new indented line (alternatives, steps, fields).
    fn block_col(&self) -> i64 {
        (self.base + 1).max(self.line_indent() + 2)
    }

    fn nl(&mut self, col: i64) {
        while self.out.ends_with(' ') {
            self.out.pop();
        }
        self.out.push('\n');
        for _ in 0..col.max(0) {
            self.out.push(' ');
        }
    }

    fn with_base<R>(&mut self, base: i64, f: impl FnOnce(&mut Self) -> R) -> R {
        let saved = self.base;
        self.base = base;
        let r = f(self);
        self.base = saved;
        r
    }

    fn name(&mut self, n: &Name) {
        let s = print_name(n);
        self.w(&s);
    }

    fn names(&mut self, ns: &[Name]) {
        for (i, n) in ns.iter().enumerate() {
            if i > 0 {
                self.w(" ");
            }
            self.name(n);
        }
    }

    // ------------------------------------------------------------ levels

    fn level(&mut self, l: &Level) {
        match &l.kind {
            LevelKind::Num(n) => self.w(&n.to_string()),
            LevelKind::Param(p) => self.w(p),
            LevelKind::Add(l, n) => {
                self.level(l);
                self.w(&format!(" + {n}"));
            }
            LevelKind::Max(ls) | LevelKind::IMax(ls) => {
                self.w(if matches!(l.kind, LevelKind::Max(_)) {
                    "max"
                } else {
                    "imax"
                });
                for x in ls {
                    self.w(" ");
                    self.level(x);
                }
            }
            LevelKind::Hole => self.w("_"),
            LevelKind::Paren(x) => {
                self.w("(");
                self.level(x);
                self.w(")");
            }
            LevelKind::Missing => self.w("<missing>"),
        }
    }

    fn levels(&mut self, ls: &[Level]) {
        self.w(".{");
        for (i, l) in ls.iter().enumerate() {
            if i > 0 {
                self.w(", ");
            }
            self.level(l);
        }
        self.w("}");
    }

    // ------------------------------------------------------------ terms

    fn terms_sep(&mut self, ts: &[Term], sep: &str) {
        for (i, t) in ts.iter().enumerate() {
            if i > 0 {
                self.w(sep);
            }
            self.term(t);
        }
    }

    fn bracketed(&mut self, open: &str, close: &str, f: impl FnOnce(&mut Self)) {
        self.w(open);
        self.with_base(-1, f);
        self.w(close);
    }

    fn term(&mut self, t: &Term) {
        match &t.kind {
            TermKind::Ident { name, univs } => {
                self.name(name);
                if let Some(ls) = univs {
                    self.levels(ls);
                }
            }
            TermKind::DotIdent(n) => {
                self.w(".");
                self.name(n);
            }
            TermKind::Explicit(e) => {
                self.w("@");
                self.term(e);
            }
            TermKind::Num(n) => self.w(n),
            TermKind::Str(s) => {
                let e = escape(s, '"');
                self.w(&format!("\"{e}\""));
            }
            TermKind::Char(c) => {
                let e = escape(&c.to_string(), '\'');
                self.w(&format!("'{e}'"));
            }
            TermKind::Hole => self.w("_"),
            TermKind::SyntheticHole(n) => {
                self.w("?");
                match n {
                    Some(n) => self.name(n),
                    None => self.w("_"),
                }
            }
            TermKind::Sorry => self.w("sorry"),
            TermKind::Cdot => self.w("·"),
            TermKind::Sort { kind, level, star } => {
                self.w(match kind {
                    SortKind::Sort => "Sort",
                    SortKind::Type => "Type",
                    SortKind::Prop => "Prop",
                });
                if *star {
                    self.w("*");
                }
                if let Some(l) = level {
                    self.w(" ");
                    self.level(l);
                }
            }
            TermKind::App { func, args } => {
                self.term(func);
                for a in args {
                    self.cont();
                    self.w(" ");
                    self.arg(a);
                }
            }
            TermKind::Binop { op, lhs, rhs } => {
                self.term(lhs);
                self.cont();
                self.w(&format!(" {op} "));
                self.term(rhs);
            }
            TermKind::Prefix { op, arg } => {
                self.w(op);
                self.w(" ");
                self.term(arg);
            }
            TermKind::Postfix { op, arg } => {
                self.term(arg);
                self.cont();
                self.w(" ");
                self.w(op);
            }
            TermKind::Mixfix { parts } => {
                for (i, part) in parts.iter().enumerate() {
                    if i > 0 {
                        self.cont();
                        self.w(" ");
                    }
                    match part {
                        MixPart::Atom(a) => self.w(a),
                        MixPart::Arg(x) => self.term(x),
                    }
                }
            }
            TermKind::Arrow { dom, cod } => {
                self.term(dom);
                self.cont();
                self.w(" → ");
                self.term(cod);
            }
            TermKind::Pi {
                binders,
                body,
                style,
            } => match style {
                PiStyle::Arrow => {
                    self.binders(binders);
                    self.w(" → ");
                    self.term(body);
                }
                PiStyle::Forall | PiStyle::Pi => {
                    self.w(if *style == PiStyle::Forall {
                        "∀ "
                    } else {
                        "Π "
                    });
                    self.binders(binders);
                    self.w(", ");
                    self.term(body);
                }
            },
            TermKind::Exists { binders, body } => {
                self.w("∃ ");
                self.binders(binders);
                self.w(", ");
                self.term(body);
            }
            TermKind::Fun { binders, body } => {
                self.w("fun ");
                for (i, b) in binders.iter().enumerate() {
                    if i > 0 {
                        self.w(" ");
                    }
                    match b {
                        FunBinder::Binder(b) => self.binder(b),
                        FunBinder::Pattern(t) => self.term(t),
                    }
                }
                self.w(" => ");
                self.term(body);
            }
            TermKind::FunMatch { alts } => {
                self.w("fun");
                self.match_alts(alts);
            }
            TermKind::Let { decl, body } | TermKind::Have { decl, body } => {
                let c = self.col();
                self.w(if matches!(t.kind, TermKind::Let { .. }) {
                    "let "
                } else {
                    "have "
                });
                self.with_base(c, |p| p.let_decl(decl));
                self.nl(c);
                self.term(body);
            }
            TermKind::Show { ty, from } => {
                self.w("show ");
                self.term(ty);
                match from {
                    ShowFrom::None => {}
                    ShowFrom::From(e) => {
                        self.w(" from ");
                        self.term(e);
                    }
                    ShowFrom::By(seq) => {
                        self.w(" by ");
                        self.tactic_seq(seq);
                    }
                }
            }
            TermKind::If {
                hyp,
                cond,
                then_branch,
                else_branch,
            } => {
                self.w("if ");
                if let Some(h) = hyp {
                    self.name(h);
                    self.w(" : ");
                }
                self.term(cond);
                self.w(" then ");
                self.term(then_branch);
                self.w(" else ");
                self.term(else_branch);
            }
            TermKind::Match {
                motive,
                discrs,
                alts,
            } => {
                self.w("match ");
                self.motive(motive.as_deref());
                self.discrs(discrs);
                self.w(" with");
                self.match_alts(alts);
            }
            TermKind::IfLet {
                pat,
                val,
                then_branch,
                else_branch,
            } => {
                self.w("if let ");
                self.term(pat);
                self.w(" := ");
                self.term(val);
                self.w(" then ");
                self.term(then_branch);
                self.w(" else ");
                self.term(else_branch);
            }
            TermKind::LetRec { decls, body } => {
                let c = self.col();
                self.w("let rec ");
                self.with_base(c, |p| {
                    for (i, d) in decls.iter().enumerate() {
                        if i > 0 {
                            p.w(", ");
                        }
                        p.let_decl(d);
                    }
                });
                self.nl(c);
                self.term(body);
            }
            TermKind::Do(seq) => {
                self.w("do ");
                self.do_seq(seq);
            }
            TermKind::NestedAction(e) => self.bracketed("(← ", ")", |p| p.term(e)),
            TermKind::BoundedQuant {
                quant,
                names,
                pred,
                body,
            } => {
                self.w(match quant {
                    Quantifier::Forall => "∀ ",
                    Quantifier::Exists => "∃ ",
                });
                self.names(names);
                self.binder_pred(pred);
                self.w(", ");
                self.term(body);
            }
            TermKind::SetBuilder {
                var,
                ty,
                pred_bound,
                pred,
            } => self.bracketed("{ ", " }", |p| {
                p.name(var);
                if let Some(ty) = ty {
                    p.w(" : ");
                    p.term(ty);
                }
                if let Some(b) = pred_bound {
                    p.binder_pred(b);
                }
                p.w(" | ");
                p.term(pred);
            }),
            TermKind::Sigma {
                binders,
                body,
                psigma,
                infix,
            } => {
                if *infix {
                    self.binders(binders);
                    self.w(if *psigma { " ×' " } else { " × " });
                } else {
                    self.w(if *psigma { "Σ' " } else { "Σ " });
                    self.binders(binders);
                    self.w(", ");
                }
                self.term(body);
            }
            TermKind::AnonCtor(ts) => self.bracketed("⟨", "⟩", |p| p.terms_sep(ts, ", ")),
            TermKind::Tuple(ts) => self.bracketed("(", ")", |p| p.terms_sep(ts, ", ")),
            TermKind::Unit => self.w("()"),
            TermKind::Paren(e) => self.bracketed("(", ")", |p| p.term(e)),
            TermKind::Ascription { term, ty } => self.bracketed("(", ")", |p| {
                p.term(term);
                p.w(" : ");
                p.term(ty);
            }),
            TermKind::PipeProj { term, field, args } => {
                self.term(term);
                self.cont();
                self.w(" |>.");
                match field.parts.as_slice() {
                    [i] if !i.is_empty() && i.bytes().all(|b| b.is_ascii_digit()) => self.w(i),
                    _ => self.name(field),
                }
                for a in args {
                    self.cont();
                    self.w(" ");
                    self.arg(a);
                }
            }
            TermKind::Proj { term, field } => {
                self.term(term);
                self.w(".");
                match field {
                    ProjField::Index(i) => self.w(&i.to_string()),
                    ProjField::Name(n) => self.name(n),
                }
            }
            TermKind::StructInst { base, fields } => self.struct_inst(base.as_deref(), fields),
            TermKind::Subtype { var, ty, pred } => self.bracketed("{ ", " }", |p| {
                p.name(var);
                if let Some(ty) = ty {
                    p.w(" : ");
                    p.term(ty);
                }
                p.w(" // ");
                p.term(pred);
            }),
            TermKind::ListLit(ts) => self.bracketed("[", "]", |p| p.terms_sep(ts, ", ")),
            TermKind::Assumption(e) => self.bracketed("‹", "›", |p| p.term(e)),
            TermKind::NoImplicitLambda(e) => {
                self.w("no_implicit_lambda% ");
                self.term(e);
            }
            TermKind::By(seq) => {
                self.w("by ");
                self.tactic_seq(seq);
            }
            TermKind::Calc(c) => self.calc(c),
            TermKind::Error => self.w("<error>"),
            TermKind::Missing => self.w("<missing>"),
        }
    }

    fn motive(&mut self, motive: Option<&Term>) {
        if let Some(m) = motive {
            self.bracketed("(motive := ", ")", |p| p.term(m));
            self.w(" ");
        }
    }

    fn binder_pred(&mut self, b: &BinderPred) {
        self.w(&format!(" {} ", b.op));
        self.term(&b.bound);
    }

    // ------------------------------------------------------------ do blocks

    /// Prints a `do` sequence whose first element starts at the current
    /// column; later elements go on new lines at that column.
    fn do_seq(&mut self, seq: &DoSeq) {
        let c = self.col();
        self.with_base(c, |p| {
            for (i, e) in seq.elems.iter().enumerate() {
                if i > 0 {
                    p.nl(c);
                }
                p.do_elem(e);
            }
        });
        self.dangling = !seq.elems.is_empty();
    }

    fn do_elem(&mut self, e: &DoElem) {
        match &e.kind {
            DoElemKind::Let { mutable, decl } => {
                self.w(if *mutable { "let mut " } else { "let " });
                self.let_decl(decl);
            }
            DoElemKind::LetArrow {
                mutable,
                pat,
                ty,
                val,
            } => {
                self.w(if *mutable { "let mut " } else { "let " });
                self.term(pat);
                if let Some(ty) = ty {
                    self.w(" : ");
                    self.term(ty);
                }
                self.w(" ← ");
                self.term(val);
            }
            DoElemKind::LetRec(decls) => {
                self.w("let rec ");
                for (i, d) in decls.iter().enumerate() {
                    if i > 0 {
                        self.w(", ");
                    }
                    self.let_decl(d);
                }
            }
            DoElemKind::Have(d) => {
                self.w("have ");
                self.let_decl(d);
            }
            DoElemKind::Reassign { name, arrow, val } => {
                self.name(name);
                self.w(if *arrow { " ← " } else { " := " });
                self.term(val);
            }
            DoElemKind::Expr(t) => self.term(t),
            DoElemKind::Return(t) => {
                self.w("return");
                if let Some(t) = t {
                    self.w(" ");
                    self.term(t);
                }
            }
            DoElemKind::If { .. } => {
                let c = self.col();
                self.do_if(&e.kind, c);
            }
            DoElemKind::Unless { cond, body } => {
                self.w("unless ");
                self.term(cond);
                self.w(" do ");
                self.do_seq(body);
            }
            DoElemKind::For { pat, coll, body } => {
                self.w("for ");
                self.term(pat);
                self.w(" in ");
                self.term(coll);
                self.w(" do ");
                self.do_seq(body);
            }
            DoElemKind::Match { discrs, alts } => {
                self.w("match ");
                self.discrs(discrs);
                self.w(" with");
                let c = self.block_col();
                for a in alts {
                    self.nl(c);
                    self.alt_pats(&a.pats);
                    self.w(" => ");
                    self.do_seq(&a.body);
                }
            }
            DoElemKind::Break => self.w("break"),
            DoElemKind::Continue => self.w("continue"),
        }
    }

    /// An `if` element whose `else` (and the `else`s of an `else if` chain)
    /// go at column `c`.
    fn do_if(&mut self, k: &DoElemKind, c: i64) {
        let DoElemKind::If {
            hyp,
            let_pat,
            cond,
            then_branch,
            else_branch,
        } = k
        else {
            return;
        };
        self.w("if ");
        if let Some(p) = let_pat {
            self.w("let ");
            self.term(p);
            self.w(" := ");
        } else if let Some(h) = hyp {
            self.name(h);
            self.w(" : ");
        }
        self.term(cond);
        self.w(" then ");
        self.do_seq(then_branch);
        if let Some(els) = else_branch {
            self.nl(c);
            self.w("else ");
            match els.elems.as_slice() {
                [
                    DoElem {
                        kind: inner @ DoElemKind::If { .. },
                        ..
                    },
                ] => self.do_if(inner, c),
                _ => self.do_seq(els),
            }
        }
    }

    fn arg(&mut self, a: &Arg) {
        match a {
            Arg::Pos(x) => self.term(x),
            Arg::Named { name, val, .. } => self.bracketed("(", ")", |p| {
                p.name(name);
                p.w(" := ");
                p.term(val);
            }),
        }
    }

    fn struct_inst(&mut self, base: Option<&Term>, fields: &[FieldVal]) {
        let outer = self.base;
        self.w("{ ");
        if let Some(b) = base {
            self.with_base(-1, |p| p.term(b));
            self.w(" with ");
        }
        let multiline = fields.len() > 1 && fields.iter().any(|f| has_layout(&f.val));
        let c = self.col();
        for (i, f) in fields.iter().enumerate() {
            if i > 0 {
                if multiline {
                    self.nl(c);
                } else {
                    self.w(", ");
                }
            }
            let fc = self.col();
            self.with_base(fc.max(outer), |p| p.field_val(f));
        }
        self.w(if fields.is_empty() { "}" } else { " }" });
    }

    fn field_val(&mut self, f: &FieldVal) {
        self.name(&f.name);
        for b in &f.binders {
            self.w(" ");
            self.binder(b);
        }
        self.w(" := ");
        self.term(&f.val);
    }

    fn discrs(&mut self, ds: &[Discr]) {
        for (i, d) in ds.iter().enumerate() {
            if i > 0 {
                self.w(", ");
            }
            if let Some(h) = &d.hyp {
                self.name(h);
                self.w(" : ");
            }
            self.term(&d.term);
        }
    }

    fn alt_pats(&mut self, pats: &[Vec<Term>]) {
        for (i, group) in pats.iter().enumerate() {
            self.w(if i == 0 { "| " } else { " | " });
            self.terms_sep(group, ", ");
        }
    }

    fn match_alts(&mut self, alts: &[MatchAlt]) {
        let c = self.block_col();
        for a in alts {
            self.nl(c);
            self.alt_pats(&a.pats);
            self.w(" => ");
            self.term(&a.rhs);
        }
    }

    fn calc(&mut self, c: &Calc) {
        self.w("calc");
        let col = self.block_col();
        for s in &c.steps {
            self.nl(col);
            self.with_base(col, |p| {
                p.term(&s.term);
                if let Some(pf) = &s.proof {
                    p.w(" := ");
                    p.term(pf);
                }
            });
        }
        self.dangling = !c.steps.is_empty();
    }

    fn let_decl(&mut self, d: &LetDecl) {
        match &d.lhs {
            LetLhs::Name(n) => self.name(n),
            LetLhs::Pattern(t) => self.term(t),
            LetLhs::Anonymous => {}
        }
        for b in &d.binders {
            self.w(" ");
            self.binder(b);
        }
        if let Some(ty) = &d.ty {
            self.w(
                if matches!(d.lhs, LetLhs::Anonymous) && d.binders.is_empty() {
                    ": "
                } else {
                    " : "
                },
            );
            self.term(ty);
        }
        if let Some(v) = &d.val {
            self.w(" := ");
            self.term(v);
        }
    }

    // ------------------------------------------------------------ binders

    fn binder(&mut self, b: &Binder) {
        if !b.bracketed {
            self.names(&b.names);
            if let Some(ty) = &b.ty {
                self.w(" : ");
                self.term(ty);
            }
            return;
        }
        let (open, close) = match b.kind {
            BinderKind::Explicit => ("(", ")"),
            BinderKind::Implicit => ("{", "}"),
            BinderKind::StrictImplicit => ("⦃", "⦄"),
            BinderKind::Inst => ("[", "]"),
        };
        self.bracketed(open, close, |p| {
            p.names(&b.names);
            if let Some(ty) = &b.ty {
                if !b.names.is_empty() {
                    p.w(" : ");
                }
                p.term(ty);
            }
            if let Some(d) = &b.default {
                p.w(" := ");
                p.term(d);
            }
        });
    }

    fn binders(&mut self, bs: &[Binder]) {
        for (i, b) in bs.iter().enumerate() {
            if i > 0 {
                self.w(" ");
            }
            self.binder(b);
        }
    }

    // ------------------------------------------------------------ tactics

    /// Prints a tactic sequence whose first tactic starts at the current
    /// column; later tactics go on new lines at that column.
    fn tactic_seq(&mut self, seq: &TacticSeq) {
        let c = self.col();
        self.with_base(c, |p| {
            for (i, t) in seq.tactics.iter().enumerate() {
                if i > 0 {
                    p.nl(c);
                }
                p.tactic(t);
            }
        });
        self.dangling = !seq.tactics.is_empty();
    }

    fn location(&mut self, loc: &Option<Location>) {
        let Some(loc) = loc else { return };
        self.w(" at");
        if loc.wildcard {
            self.w(" *");
        }
        for h in &loc.hyps {
            self.w(" ");
            self.name(h);
        }
        if loc.goal {
            self.w(" ⊢");
        }
    }

    /// Prints token trees separated by spaces, except where the source had
    /// adjacent tokens (`?_`, `h.1`), whose meaning depends on adjacency.
    /// `prev_end` is the end of the token printed just before.
    fn token_trees(&mut self, trees: &[TokenTree], mut prev_end: Option<u32>) {
        for x in trees {
            let span = match x {
                TokenTree::Leaf { span, .. } | TokenTree::Group { span, .. } => *span,
            };
            if prev_end.is_some_and(|e| e != span.start) {
                self.w(" ");
            }
            self.token_tree(x);
            prev_end = Some(span.end);
        }
    }

    fn token_tree(&mut self, t: &TokenTree) {
        match t {
            TokenTree::Leaf { text, .. } => self.w(text),
            TokenTree::Group { delim, trees, span } => {
                self.w(delim.open());
                self.token_trees(trees, Some(span.start + delim.open().len() as u32));
                self.w(delim.close());
            }
        }
    }

    fn tactic(&mut self, t: &Tactic) {
        match &t.kind {
            TacticKind::Intro(args) => {
                self.w("intro");
                for a in args {
                    self.w(" ");
                    self.term(a);
                }
            }
            TacticKind::Exact(e) => {
                self.w("exact ");
                self.term(e);
            }
            TacticKind::Apply(e) => {
                self.w("apply ");
                self.term(e);
            }
            TacticKind::Refine(e) => {
                self.w("refine ");
                self.term(e);
            }
            TacticKind::ExactQuestion => self.w("exact?"),
            TacticKind::Show(e) => {
                self.w("show ");
                self.term(e);
            }
            TacticKind::Have(d) => {
                self.w("have ");
                self.let_decl(d);
            }
            TacticKind::Let(d) => {
                self.w("let ");
                self.let_decl(d);
            }
            TacticKind::Obtain { pat, ty, val } => {
                self.w("obtain ");
                self.term(pat);
                if let Some(ty) = ty {
                    self.w(" : ");
                    self.term(ty);
                }
                if let Some(v) = val {
                    self.w(" := ");
                    self.term(v);
                }
            }
            TacticKind::Induction {
                kind,
                targets,
                target_hyps,
                using,
                generalizing,
                alts,
            } => {
                self.w(match kind {
                    InductionKind::Induction => "induction ",
                    InductionKind::Cases => "cases ",
                });
                for (i, t) in targets.iter().enumerate() {
                    if i > 0 {
                        self.w(", ");
                    }
                    if let Some(Some(h)) = target_hyps.get(i) {
                        self.name(h);
                        self.w(" : ");
                    }
                    self.term(t);
                }
                if let Some(u) = using {
                    self.w(" using ");
                    self.term(u);
                }
                if !generalizing.is_empty() {
                    self.w(" generalizing ");
                    self.names(generalizing);
                }
                if !alts.is_empty() {
                    self.w(" with");
                    let c = self.block_col();
                    for a in alts {
                        self.nl(c);
                        self.w("| ");
                        self.name(&a.ctor);
                        for x in &a.args {
                            self.w(" ");
                            self.name(x);
                        }
                        self.w(" => ");
                        self.tactic_seq(&a.body);
                    }
                }
            }
            TacticKind::Rewrite {
                variant,
                rules,
                loc,
            } => {
                self.w(variant);
                self.w(" ");
                self.bracketed("[", "]", |p| {
                    for (i, r) in rules.iter().enumerate() {
                        if i > 0 {
                            p.w(", ");
                        }
                        if r.rev {
                            p.w("← ");
                        }
                        p.term(&r.term);
                    }
                });
                self.location(loc);
            }
            TacticKind::Simp {
                variant,
                only,
                args,
                loc,
                using,
            } => {
                self.w(variant);
                if *only {
                    self.w(" only");
                }
                if !args.is_empty() {
                    self.w(" ");
                    self.bracketed("[", "]", |p| {
                        for (i, a) in args.iter().enumerate() {
                            if i > 0 {
                                p.w(", ");
                            }
                            match a {
                                SimpArg::Star(_) => p.w("*"),
                                SimpArg::Erase(n) => {
                                    p.w("-");
                                    p.name(n);
                                }
                                SimpArg::Lemma { rev, term, .. } => {
                                    if *rev {
                                        p.w("← ");
                                    }
                                    p.term(term);
                                }
                            }
                        }
                    });
                }
                self.location(loc);
                if let Some(u) = using {
                    self.w(" using ");
                    self.term(u);
                }
            }
            TacticKind::Calc(c) => self.calc(c),
            TacticKind::Match {
                motive,
                discrs,
                alts,
            } => {
                self.w("match ");
                self.motive(motive.as_ref());
                self.discrs(discrs);
                self.w(" with");
                let c = self.block_col();
                for a in alts {
                    self.nl(c);
                    self.alt_pats(&a.pats);
                    self.w(" => ");
                    self.tactic_seq(&a.body);
                }
            }
            TacticKind::If {
                hyp,
                cond,
                then_branch,
                else_branch,
            } => {
                let c = self.col();
                self.w("if ");
                if let Some(h) = hyp {
                    self.name(h);
                    self.w(" : ");
                }
                self.term(cond);
                self.w(" then ");
                self.tactic_seq(then_branch);
                self.nl(c);
                self.w("else ");
                self.tactic_seq(else_branch);
            }
            TacticKind::Atomic(n) => self.w(n),
            TacticKind::Bullet(seq) => {
                self.w("· ");
                self.tactic_seq(seq);
            }
            TacticKind::Then(a, b) => {
                self.tactic(a);
                self.w(" <;> ");
                self.tactic(b);
            }
            TacticKind::First(alts) => {
                self.w("first");
                let c = self.block_col();
                for a in alts {
                    self.nl(c);
                    self.w("| ");
                    self.tactic_seq(a);
                }
            }
            TacticKind::Repeat(s)
            | TacticKind::Try(s)
            | TacticKind::AllGoals(s)
            | TacticKind::AnyGoals(s) => {
                self.w(match &t.kind {
                    TacticKind::Repeat(_) => "repeat ",
                    TacticKind::Try(_) => "try ",
                    TacticKind::AllGoals(_) => "all_goals ",
                    _ => "any_goals ",
                });
                self.tactic_seq(s);
            }
            TacticKind::Paren(s) => {
                self.w("(");
                self.tactic_seq(s);
                self.w(")");
            }
            TacticKind::Case { tag, args, body } => {
                self.w("case ");
                self.name(tag);
                for a in args {
                    self.w(" ");
                    self.name(a);
                }
                self.w(" => ");
                self.tactic_seq(body);
            }
            TacticKind::Next { args, body } => {
                self.w("next");
                for a in args {
                    self.w(" ");
                    self.name(a);
                }
                self.w(" => ");
                self.tactic_seq(body);
            }
            TacticKind::Raw { name, args } => {
                self.w(name);
                self.token_trees(args, Some(t.span.start + name.len() as u32));
            }
            TacticKind::Error => self.w("<error>"),
        }
    }

    // ------------------------------------------------------------ commands

    fn attrs(&mut self, open: &str, attrs: &[Attribute]) {
        self.w(open);
        for (i, a) in attrs.iter().enumerate() {
            if i > 0 {
                self.w(", ");
            }
            self.name(&a.name);
            self.token_trees(&a.args, Some(a.name.span.end));
        }
        self.w("]");
    }

    fn decorations(&mut self, doc: &Option<String>, attrs: &[Attribute], mods: &Modifiers) {
        if let Some(d) = doc {
            self.w(&format!("/-- {d} -/"));
            self.nl(0);
        }
        if !attrs.is_empty() {
            self.attrs("@[", attrs);
            self.w(" ");
        }
        let flags = [
            (mods.private, "private "),
            (mods.protected, "protected "),
            (mods.noncomputable, "noncomputable "),
            (mods.partial, "partial "),
            (mods.unsafe_, "unsafe "),
            (mods.local, "local "),
            (mods.scoped, "scoped "),
        ];
        for (on, s) in flags {
            if on {
                self.w(s);
            }
        }
    }

    fn prec(&mut self, p: Prec) {
        match p {
            Prec::Num(n) => self.w(&n.to_string()),
            Prec::Max => self.w("max"),
            Prec::Arg => self.w("arg"),
            Prec::Lead => self.w("lead"),
            Prec::Min => self.w("min"),
        }
    }

    fn command(&mut self, c: &Command) {
        self.base = 0;
        match &c.kind {
            CommandKind::Decl(d) => self.decl(d),
            CommandKind::Import(n) => {
                self.w("import ");
                self.name(n);
            }
            CommandKind::Namespace(n) => {
                self.w("namespace ");
                self.name(n);
            }
            CommandKind::Section {
                name,
                noncomputable,
            } => {
                if *noncomputable {
                    self.w("noncomputable ");
                }
                self.w("section");
                if let Some(n) = name {
                    self.w(" ");
                    self.name(n);
                }
            }
            CommandKind::End(n) => {
                self.w("end");
                if let Some(n) = n {
                    self.w(" ");
                    self.name(n);
                }
            }
            CommandKind::Variable(bs) => {
                self.w("variable ");
                self.binders(bs);
            }
            CommandKind::Include(ns) => {
                self.w("include ");
                self.names(ns);
            }
            CommandKind::Omit(ns) => {
                self.w("omit ");
                self.names(ns);
            }
            CommandKind::Universe(ns) => {
                self.w("universe ");
                self.names(ns);
            }
            CommandKind::Open(ns) => {
                self.w("open ");
                self.names(ns);
            }
            CommandKind::SetOption { name, value } => {
                self.w("set_option ");
                self.name(name);
                self.w(" ");
                match value {
                    OptionValue::Bool(b) => self.w(if *b { "true" } else { "false" }),
                    OptionValue::Num(n) => self.w(n),
                    OptionValue::Str(s) => {
                        let e = escape(s, '"');
                        self.w(&format!("\"{e}\""));
                    }
                    OptionValue::Ident(n) => self.name(n),
                }
            }
            CommandKind::Check(e) | CommandKind::Eval(e) | CommandKind::Reduce(e) => {
                self.w(match &c.kind {
                    CommandKind::Check(_) => "#check ",
                    CommandKind::Eval(_) => "#eval ",
                    _ => "#reduce ",
                });
                self.term(e);
            }
            CommandKind::Print(n) => {
                self.w("#print ");
                self.name(n);
            }
            CommandKind::PrintAxioms(n) => {
                self.w("#print axioms ");
                self.name(n);
            }
            CommandKind::Mutual(cs) => {
                self.w("mutual");
                for c in cs {
                    self.nl(0);
                    self.nl(0);
                    self.command(c);
                }
                self.nl(0);
                self.nl(0);
                self.w("end");
            }
            CommandKind::Notation(n) => self.notation(n),
            CommandKind::Attribute { attrs, names } => {
                self.w("attribute ");
                self.attrs("[", attrs);
                for n in names {
                    self.w(" ");
                    self.name(n);
                }
            }
            CommandKind::OpenDecl(o) => {
                self.w("open ");
                match o {
                    OpenDecl::Only { ns, names } => {
                        self.name(ns);
                        self.w(" (");
                        self.names(names);
                        self.w(")");
                    }
                    OpenDecl::Hiding { ns, names } => {
                        self.name(ns);
                        self.w(" hiding ");
                        self.names(names);
                    }
                    OpenDecl::Renaming { ns, renames } => {
                        self.name(ns);
                        self.w(" renaming ");
                        for (i, (a, b)) in renames.iter().enumerate() {
                            if i > 0 {
                                self.w(", ");
                            }
                            self.name(a);
                            self.w(" → ");
                            self.name(b);
                        }
                    }
                    OpenDecl::Scoped(ns) => {
                        self.w("scoped ");
                        self.names(ns);
                    }
                }
            }
            CommandKind::Export { ns, names } => {
                self.w("export ");
                self.name(ns);
                self.w(" (");
                self.names(names);
                self.w(")");
            }
            CommandKind::In { cmd, body } => {
                self.command(cmd);
                self.w(" in");
                self.nl(0);
                self.command(body);
            }
            CommandKind::Opaque(o) => {
                self.decorations(&o.doc, &o.attrs, &o.mods);
                self.w(&o.keyword);
                self.token_trees(&o.tokens, Some(o.keyword_span.end));
            }
            CommandKind::Error => self.w("-- <error>"),
        }
    }

    fn notation(&mut self, n: &NotationDecl) {
        self.decorations(&n.doc, &n.attrs, &n.mods);
        self.w(n.kind.keyword());
        if let Some(p) = n.prec {
            self.w(":");
            self.prec(p);
        }
        if let Some(name) = &n.name {
            self.w(" (name := ");
            self.name(name);
            self.w(")");
        }
        if let Some(p) = &n.priority {
            self.w(&format!(" (priority := {p})"));
        }
        for item in &n.items {
            self.w(" ");
            match item {
                NotationItem::Atom(a) => {
                    let e = escape(a, '"');
                    self.w(&format!("\"{e}\""));
                }
                NotationItem::Var { name, prec } => {
                    self.name(name);
                    if let Some(p) = prec {
                        self.w(":");
                        self.prec(*p);
                    }
                }
            }
        }
        self.w(" => ");
        self.term(&n.rhs);
    }

    fn decl_value(&mut self, v: &DeclValue) {
        match v {
            DeclValue::None => {}
            DeclValue::Term(t) => {
                if let TermKind::By(seq) = &t.kind {
                    self.w(" := by");
                    let c = self.block_col();
                    self.nl(c);
                    self.tactic_seq(seq);
                } else if has_layout(t) {
                    self.w(" :=");
                    let c = self.block_col();
                    self.nl(c);
                    self.term(t);
                } else {
                    self.w(" := ");
                    self.term(t);
                }
            }
            DeclValue::Equations(alts) => self.match_alts(alts),
            DeclValue::Where(fields) => {
                self.w(" where");
                let c = self.block_col();
                for f in fields {
                    self.nl(c);
                    self.with_base(c, |p| p.field_val(f));
                }
            }
        }
    }

    fn decl(&mut self, d: &Decl) {
        self.decorations(&d.doc, &d.attrs, &d.mods);
        self.w(d.kind.keyword());
        if let DeclKind::Instance { priority: Some(p) } = &d.kind {
            self.w(" ");
            self.bracketed("(", ")", |q| {
                q.w("priority := ");
                q.term(p);
            });
        }
        if let Some(n) = &d.name {
            self.w(" ");
            self.name(n);
            if !d.univ_params.is_empty() {
                self.w(".{");
                for (i, u) in d.univ_params.iter().enumerate() {
                    if i > 0 {
                        self.w(", ");
                    }
                    self.name(u);
                }
                self.w("}");
            }
        }
        for b in &d.binders {
            self.w(" ");
            self.binder(b);
        }
        match &d.kind {
            DeclKind::Structure {
                extends,
                ctor,
                fields,
                ..
            } => {
                if !extends.is_empty() {
                    self.w(" extends ");
                    self.terms_sep(extends, ", ");
                }
                if let Some(ty) = &d.ty {
                    self.w(" : ");
                    self.term(ty);
                }
                if ctor.is_some() || !fields.is_empty() {
                    self.w(" where");
                }
                if let Some(c) = ctor {
                    self.nl(2);
                    self.name(c);
                    self.w(" ::");
                }
                for f in fields {
                    self.nl(2);
                    if let Some(doc) = &f.doc {
                        self.w(&format!("/-- {doc} -/"));
                        self.nl(2);
                    }
                    self.with_base(2, |p| p.struct_field(f));
                }
            }
            DeclKind::Inductive { ctors, .. } => {
                if let Some(ty) = &d.ty {
                    self.w(" : ");
                    self.term(ty);
                }
                self.w(" where");
                for c in ctors {
                    self.nl(2);
                    if let Some(doc) = &c.doc {
                        self.w(&format!("/-- {doc} -/"));
                        self.nl(2);
                    }
                    self.w("| ");
                    self.name(&c.name);
                    for b in &c.binders {
                        self.w(" ");
                        self.binder(b);
                    }
                    if let Some(ty) = &c.ty {
                        self.w(" : ");
                        self.term(ty);
                    }
                }
            }
            _ => {
                if let Some(ty) = &d.ty {
                    self.w(" : ");
                    self.term(ty);
                }
                self.decl_value(&d.value);
            }
        }
        if let Some(t) = &d.termination_by {
            self.nl(2);
            self.w("termination_by ");
            self.with_base(2, |p| match &t.kind {
                TermKind::Fun { binders, body }
                    if matches!(binders.as_slice(), [FunBinder::Binder(b)] if !b.bracketed && b.ty.is_none()) =>
                {
                    if let [FunBinder::Binder(b)] = binders.as_slice() {
                        p.names(&b.names);
                    }
                    p.w(" => ");
                    p.term(body);
                }
                _ => p.term(t),
            });
        }
        if let Some(s) = &d.decreasing_by {
            self.nl(2);
            self.w("decreasing_by ");
            self.tactic_seq(s);
        }
        if !d.where_decls.is_empty() {
            self.nl(0);
            self.w("where");
            for w in &d.where_decls {
                self.nl(2);
                self.with_base(2, |p| {
                    p.name(&w.name);
                    for b in &w.binders {
                        p.w(" ");
                        p.binder(b);
                    }
                    if let Some(ty) = &w.ty {
                        p.w(" : ");
                        p.term(ty);
                    }
                    p.decl_value(&w.value);
                });
            }
        }
        if !d.deriving.is_empty() {
            self.nl(2);
            self.w("deriving ");
            for (i, n) in d.deriving.iter().enumerate() {
                if i > 0 {
                    self.w(", ");
                }
                self.name(n);
            }
        }
    }

    fn struct_field(&mut self, f: &StructField) {
        if f.bracketed {
            let b = Binder {
                kind: f.kind,
                names: f.names.clone(),
                ty: f.ty.clone(),
                default: f.default.clone(),
                bracketed: true,
                span: f.span,
            };
            self.binder(&b);
            return;
        }
        self.names(&f.names);
        for b in &f.binders {
            self.w(" ");
            self.binder(b);
        }
        if let Some(ty) = &f.ty {
            self.w(" : ");
            self.term(ty);
        }
        if let Some(d) = &f.default {
            self.w(" := ");
            self.term(d);
        }
    }
}
