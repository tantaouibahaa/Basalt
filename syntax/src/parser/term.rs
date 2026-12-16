//! Terms: a Pratt loop over leading and trailing parsers.

use super::{ARG_PREC, LEAD_PREC, MAX_PREC, MIN_PREC, Parser, RuleItem, STok};
use crate::ast::*;
use crate::lexer::{TokenKind, numeral_value, unescape_char, unescape_string};
use crate::span::Span;

/// Keywords that start a term.
const TERM_KEYWORDS: &[&str] = &[
    "fun", "let", "have", "show", "if", "match", "by", "calc", "Type", "Sort", "Prop", "sorry",
    "forall", "do",
];

impl<'s> Parser<'s> {
    pub(crate) fn parse_term(&mut self) -> Term {
        self.parse_term_prec(0)
    }

    pub(crate) fn parse_term_prec(&mut self, min: u32) -> Term {
        if !self.enter() {
            let start = self.peek().span.start;
            if !self.at_eof() {
                self.skip_token_tree();
            }
            return Term::new(TermKind::Error, self.span_from(start));
        }
        let t = self.parse_term_inner(min);
        self.leave();
        t
    }

    fn parse_term_inner(&mut self, min: u32) -> Term {
        let (mut lhs, mut level) = self.parse_leading(min);
        // Left-associative chains nest without recursion in the parser, but
        // consumers recurse over the tree: bound their length.
        let mut chain = 0u32;
        loop {
            chain += 1;
            if chain > super::MAX_CHAIN {
                let t = self.peek();
                self.error(t.span, "expression too long");
                break;
            }
            let t = self.peek();
            if self.is_stopped(t) {
                break;
            }
            // `e.1` / `e.f` directly after any max-level term (Lean's `proj`
            // trailing parser): `[1, 2].length`, `(f x).1`, `"s".length`.
            if level >= MAX_PREC {
                let before = self.pos;
                lhs = self.parse_projections(lhs);
                if self.pos != before {
                    continue;
                }
            }
            if level >= MAX_PREC && min <= LEAD_PREC && self.starts_arg(t) {
                let mut args = Vec::new();
                loop {
                    let t = self.peek();
                    if self.is_stopped(t) || !self.starts_arg(t) {
                        break;
                    }
                    args.push(self.parse_arg());
                }
                let span = lhs.span.to(self.span_from(lhs.span.start));
                lhs = Term::new(
                    TermKind::App {
                        func: Box::new(lhs),
                        args,
                    },
                    span,
                );
                level = LEAD_PREC;
                continue;
            }
            if self.tok_is(t, "|>.") {
                if min > MIN_PREC {
                    break;
                }
                self.bump();
                let n = self.peek();
                let field = if n.kind == TokenKind::Number
                    && !n.eof
                    && self.text(n).bytes().all(|b| b.is_ascii_digit())
                {
                    // `e |>.1`: a numeric field, kept as the name `1`.
                    self.bump();
                    Name {
                        parts: vec![self.text(n).to_string()],
                        span: n.span,
                    }
                } else {
                    match self.expect_ident("field name after '|>.'") {
                        Some(f) => f,
                        None => Name::new("_", Span::point(self.peek().span.start)),
                    }
                };
                let mut args = Vec::new();
                loop {
                    let t = self.peek();
                    if self.is_stopped(t) || !self.starts_arg(t) {
                        break;
                    }
                    args.push(self.parse_arg());
                }
                let span = self.span_from(lhs.span.start);
                lhs = Term::new(
                    TermKind::PipeProj {
                        term: Box::new(lhs),
                        field,
                        args,
                    },
                    span,
                );
                level = MIN_PREC;
                continue;
            }
            if !self.is_op_token(t) {
                break;
            }
            let Some(rule) = self.ops().trailing.get(self.text(t)).cloned() else {
                break;
            };
            let lhs_prec = match rule.items.first() {
                Some(RuleItem::Arg(p)) => *p,
                _ => 0,
            };
            if rule.prec < min || lhs_prec > level {
                break;
            }
            self.bump();
            let mut parts = vec![MixPart::Arg(lhs), MixPart::Atom(self.text(t).to_string())];
            self.parse_rule_rest(&rule.items[2..], &mut parts);
            let lstart = match &parts[0] {
                MixPart::Arg(l) => l.span.start,
                MixPart::Atom(_) => t.span.start,
            };
            lhs = self.build_notation(parts, rule.arrow, lstart);
            level = rule.prec;
        }
        lhs
    }

    fn is_op_token(&self, t: STok) -> bool {
        !t.eof
            && matches!(
                t.kind,
                TokenKind::Symbol | TokenKind::Ident | TokenKind::Keyword
            )
    }

    fn parse_rule_rest(&mut self, items: &[RuleItem], parts: &mut Vec<MixPart>) {
        for item in items {
            match item {
                RuleItem::Atom(a) => {
                    self.expect(a);
                    parts.push(MixPart::Atom(a.clone()));
                }
                RuleItem::Arg(p) => parts.push(MixPart::Arg(self.parse_term_prec(*p))),
            }
        }
    }

    /// Turns notation parts into the most specific node shape.
    fn build_notation(&mut self, parts: Vec<MixPart>, arrow: bool, start: u32) -> Term {
        let span = self.span_from(start);
        let shape: Vec<bool> = parts
            .iter()
            .map(|p| matches!(p, MixPart::Atom(_)))
            .collect();
        let mut it = parts.into_iter();
        let kind = match shape.as_slice() {
            [false, true, false] => {
                let (Some(MixPart::Arg(l)), Some(MixPart::Atom(op)), Some(MixPart::Arg(r))) =
                    (it.next(), it.next(), it.next())
                else {
                    unreachable!()
                };
                if arrow {
                    TermKind::Arrow {
                        dom: Box::new(l),
                        cod: Box::new(r),
                    }
                } else {
                    TermKind::Binop {
                        op,
                        lhs: Box::new(l),
                        rhs: Box::new(r),
                    }
                }
            }
            [true, false] => {
                let (Some(MixPart::Atom(op)), Some(MixPart::Arg(a))) = (it.next(), it.next())
                else {
                    unreachable!()
                };
                TermKind::Prefix {
                    op,
                    arg: Box::new(a),
                }
            }
            [false, true] => {
                let (Some(MixPart::Arg(a)), Some(MixPart::Atom(op))) = (it.next(), it.next())
                else {
                    unreachable!()
                };
                TermKind::Postfix {
                    op,
                    arg: Box::new(a),
                }
            }
            _ => TermKind::Mixfix {
                parts: it.collect(),
            },
        };
        Term::new(kind, span)
    }

    /// Can token `t` begin an application argument?
    pub(crate) fn starts_arg(&mut self, t: STok) -> bool {
        if t.eof {
            return false;
        }
        let text = self.text(t);
        match t.kind {
            TokenKind::Number | TokenKind::Str | TokenKind::Char => true,
            TokenKind::Ident => {
                if self.ops().trailing.contains_key(text)
                    || self.ops().inner_atoms.contains(text)
                    || self.stop_words.contains(&text)
                {
                    return false;
                }
                match self.ops().leading.get(text) {
                    Some(r) => r.prec >= ARG_PREC,
                    None => true,
                }
            }
            TokenKind::Keyword => match text {
                "fun" | "Type" | "Sort" | "Prop" | "sorry" | "no_implicit_lambda%" => true,
                // `Id.run do …` (Lean's `do` is a leading parser at `arg`).
                "do" => !self.forbid_do,
                _ => false,
            },
            TokenKind::Symbol => {
                if self.ops().trailing.contains_key(text) || self.ops().inner_atoms.contains(text) {
                    return false;
                }
                if let Some(r) = self.ops().leading.get(text) {
                    return r.prec >= ARG_PREC;
                }
                match text {
                    "(" | "[" | "{" | "⟨" | "‹" | "_" | "?" | "@" | "·" | "λ" => true,
                    "." => {
                        let n = self.nth(1);
                        n.span.start == t.span.end && n.kind == TokenKind::Ident
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }

    /// Can token `t` begin a term?
    pub(crate) fn starts_term(&mut self, t: STok) -> bool {
        if t.eof {
            return false;
        }
        if self.starts_arg(t) {
            return true;
        }
        let text = self.text(t);
        match t.kind {
            TokenKind::Keyword => TERM_KEYWORDS.contains(&text),
            TokenKind::Symbol | TokenKind::Ident => {
                matches!(text, "∀" | "∃" | "Π" | "Σ" | "Σ'" | "⦃")
                    || self.ops().leading.contains_key(text)
            }
            _ => false,
        }
    }

    fn parse_arg(&mut self) -> Arg {
        if self.at("(") && self.nth(1).kind == TokenKind::Ident && self.nth_is(2, ":=") {
            let open = self.bump();
            let name_tok = self.bump();
            let name = self.name_of(name_tok);
            self.bump();
            let val = self.with_pos_col(-1, |p| p.parse_term());
            self.expect_closer(")", open.span);
            return Arg::Named {
                name,
                val,
                span: self.span_from(open.span.start),
            };
        }
        Arg::Pos(self.parse_term_prec(ARG_PREC))
    }

    fn expected_term(&mut self) -> Term {
        let t = self.peek();
        let found = if t.eof {
            "end of input".to_string()
        } else {
            format!("'{}'", self.text(t))
        };
        self.error_expected(t.span, &format!("expected term, found {found}"), &["term"]);
        Term::missing(t.span.start)
    }

    /// Parses a leading term; returns it with its precedence level.
    fn parse_leading(&mut self, min: u32) -> (Term, u32) {
        let t = self.peek();
        if t.eof {
            return (self.expected_term(), MAX_PREC);
        }
        let text = self.text(t);
        let start = t.span.start;
        // User notations and prefix operators (including identifier-like atoms).
        if matches!(t.kind, TokenKind::Symbol | TokenKind::Ident)
            && let Some(rule) = self.ops().leading.get(text).cloned()
        {
            self.bump();
            let mut parts = vec![MixPart::Atom(text.to_string())];
            self.parse_rule_rest(&rule.items[1..], &mut parts);
            let term = self.build_notation(parts, false, start);
            return (term, rule.prec);
        }
        match t.kind {
            TokenKind::Ident => (self.parse_ident_term(), MAX_PREC),
            TokenKind::Number => {
                self.bump();
                (Term::new(TermKind::Num(text.to_string()), t.span), MAX_PREC)
            }
            TokenKind::Str => {
                self.bump();
                let term = Term::new(TermKind::Str(unescape_string(text)), t.span);
                (term, MAX_PREC)
            }
            TokenKind::Char => {
                self.bump();
                (
                    Term::new(TermKind::Char(unescape_char(text)), t.span),
                    MAX_PREC,
                )
            }
            TokenKind::Keyword => self.parse_keyword_term(t, min),
            TokenKind::Symbol => self.parse_symbol_term(t, min),
            _ => (self.expected_term(), MAX_PREC),
        }
    }

    fn parse_ident_term(&mut self) -> Term {
        let t = self.bump();
        let name = self.name_of(t);
        let mut univs = None;
        let dot = self.peek();
        if self.tok_is(dot, ".") && dot.span.start == t.span.end {
            let brace = self.nth(1);
            if self.tok_is(brace, "{") && brace.span.start == dot.span.end {
                self.bump();
                univs = Some(self.parse_univ_list());
            }
        }
        Term::new(
            TermKind::Ident { name, univs },
            self.span_from(t.span.start),
        )
    }

    /// Parses `{u, v}` (the opening brace is next).
    pub(crate) fn parse_univ_list(&mut self) -> Vec<Level> {
        let open = self.bump();
        let mut out = Vec::new();
        self.with_pos_col(-1, |p| {
            loop {
                out.push(p.parse_level(false));
                if !p.eat(",") {
                    break;
                }
            }
        });
        self.expect_closer("}", open.span);
        out
    }

    /// Parses `.1` / `.foo` projections that immediately follow a term.
    fn parse_projections(&mut self, mut term: Term) -> Term {
        loop {
            let dot = self.peek();
            if !(self.tok_is(dot, ".") && dot.span.start == self.last_end()) {
                return term;
            }
            let f = self.nth(1);
            if f.span.start != dot.span.end {
                return term;
            }
            let field = match f.kind {
                TokenKind::Number => match self.text(f).parse::<u32>() {
                    Ok(n) => ProjField::Index(n),
                    Err(_) => return term,
                },
                TokenKind::Ident => ProjField::Name(self.name_of(f)),
                _ => return term,
            };
            self.bump();
            self.bump();
            let span = self.span_from(term.span.start);
            term = Term::new(
                TermKind::Proj {
                    term: Box::new(term),
                    field,
                },
                span,
            );
        }
    }

    // ------------------------------------------------------------ levels

    fn starts_level(&mut self, t: STok) -> bool {
        if t.eof {
            return false;
        }
        match t.kind {
            TokenKind::Number => true,
            TokenKind::Ident => !self.ops().trailing.contains_key(self.text(t)),
            TokenKind::Symbol => matches!(self.text(t), "_" | "("),
            _ => false,
        }
    }

    pub(crate) fn parse_level(&mut self, max_only: bool) -> Level {
        let t = self.peek();
        let start = t.span.start;
        let mut lvl = if !self.starts_level(t) {
            let found = if t.eof {
                "end of input".to_string()
            } else {
                format!("'{}'", self.text(t))
            };
            self.error_expected(
                t.span,
                &format!("expected universe level, found {found}"),
                &["level"],
            );
            Level {
                kind: LevelKind::Missing,
                span: Span::point(start),
            }
        } else {
            let text = self.text(t);
            match t.kind {
                TokenKind::Number => {
                    self.bump();
                    let n = numeral_value(text).unwrap_or_else(|| {
                        self.error(t.span, "universe level is too large");
                        0
                    });
                    Level {
                        kind: LevelKind::Num(n),
                        span: t.span,
                    }
                }
                TokenKind::Ident if !max_only && (text == "max" || text == "imax") => {
                    self.bump();
                    let mut args = Vec::new();
                    loop {
                        let n = self.peek();
                        if self.is_stopped(n) || !self.starts_level(n) {
                            break;
                        }
                        args.push(self.parse_level(true));
                    }
                    if args.len() < 2 {
                        self.error(
                            self.span_from(start),
                            format!("'{text}' expects at least two levels"),
                        );
                    }
                    let kind = if text == "max" {
                        LevelKind::Max(args)
                    } else {
                        LevelKind::IMax(args)
                    };
                    Level {
                        kind,
                        span: self.span_from(start),
                    }
                }
                TokenKind::Ident => {
                    self.bump();
                    Level {
                        kind: LevelKind::Param(text.to_string()),
                        span: t.span,
                    }
                }
                _ if text == "_" => {
                    self.bump();
                    Level {
                        kind: LevelKind::Hole,
                        span: t.span,
                    }
                }
                _ => {
                    let open = self.bump();
                    let inner = self.with_pos_col(-1, |p| p.parse_level(false));
                    self.expect_closer(")", open.span);
                    Level {
                        kind: LevelKind::Paren(Box::new(inner)),
                        span: self.span_from(start),
                    }
                }
            }
        };
        if !max_only {
            while self.at("+") && self.nth(1).kind == TokenKind::Number && !self.peek_stopped() {
                self.bump();
                let n = self.bump();
                let k = numeral_value(self.text(n)).unwrap_or(0);
                lvl = Level {
                    kind: LevelKind::Add(Box::new(lvl), k),
                    span: self.span_from(start),
                };
            }
        }
        lvl
    }

    // ------------------------------------------------------------ keywords

    fn parse_keyword_term(&mut self, t: STok, min: u32) -> (Term, u32) {
        let start = t.span.start;
        match self.text(t) {
            "fun" => (self.parse_fun(), MAX_PREC),
            "forall" => (self.parse_forall(PiStyle::Forall), LEAD_PREC),
            "let" | "have" => (self.parse_let_term(), LEAD_PREC),
            "show" => {
                self.bump();
                let ty = self.parse_term();
                let from = if self.eat("from") {
                    ShowFrom::From(Box::new(self.parse_term()))
                } else if self.at("by") {
                    self.bump();
                    ShowFrom::By(self.parse_tactic_block())
                } else {
                    ShowFrom::None
                };
                let span = self.span_from(start);
                (
                    Term::new(
                        TermKind::Show {
                            ty: Box::new(ty),
                            from,
                        },
                        span,
                    ),
                    LEAD_PREC,
                )
            }
            "if" if self.nth_is(1, "let") => {
                self.bump();
                self.bump();
                let pat = self.parse_term();
                self.expect(":=");
                let val = self.parse_term();
                self.expect("then");
                let then_branch = self.parse_term();
                self.expect("else");
                let else_branch = self.parse_term();
                let kind = TermKind::IfLet {
                    pat: Box::new(pat),
                    val: Box::new(val),
                    then_branch: Box::new(then_branch),
                    else_branch: Box::new(else_branch),
                };
                (Term::new(kind, self.span_from(start)), LEAD_PREC)
            }
            "if" => {
                self.bump();
                let mut hyp = None;
                if self.at_ident() && self.nth_is(1, ":") {
                    let h = self.bump();
                    hyp = Some(self.name_of(h));
                    self.bump();
                }
                let cond = self.parse_term();
                self.expect("then");
                let then_branch = self.parse_term();
                self.expect("else");
                let else_branch = self.parse_term();
                let span = self.span_from(start);
                let kind = TermKind::If {
                    hyp,
                    cond: Box::new(cond),
                    then_branch: Box::new(then_branch),
                    else_branch: Box::new(else_branch),
                };
                (Term::new(kind, span), LEAD_PREC)
            }
            "match" => {
                self.bump();
                let motive = self.parse_match_motive().map(Box::new);
                let discrs = self.parse_discrs();
                self.expect("with");
                let alts = self.parse_match_alts();
                if alts.is_empty() {
                    let sp = self.peek().span;
                    self.error_expected(sp, "expected match alternative", &["|"]);
                }
                let span = self.span_from(start);
                let kind = TermKind::Match {
                    motive,
                    discrs,
                    alts,
                };
                (Term::new(kind, span), LEAD_PREC)
            }
            "do" => {
                self.bump();
                let seq = self.parse_do_seq();
                let span = self.span_from(start);
                (Term::new(TermKind::Do(seq), span), LEAD_PREC)
            }
            "by" => {
                self.bump();
                let saved = self.by_comma_stop;
                self.by_comma_stop = self.comma_item_depth.filter(|d| *d == self.bracket_depth);
                let seq = self.parse_tactic_block();
                self.by_comma_stop = saved;
                let span = self.span_from(start);
                (Term::new(TermKind::By(seq), span), LEAD_PREC)
            }
            "calc" => {
                let c = self.parse_calc();
                let span = c.span;
                (Term::new(TermKind::Calc(c), span), LEAD_PREC)
            }
            "Prop" => {
                self.bump();
                let kind = TermKind::Sort {
                    kind: SortKind::Prop,
                    level: None,
                    star: false,
                };
                (Term::new(kind, t.span), MAX_PREC)
            }
            "Type" | "Sort" => {
                self.bump();
                let kind = if self.text(t) == "Type" {
                    SortKind::Type
                } else {
                    SortKind::Sort
                };
                let n = self.peek();
                let mut star = false;
                let mut level = None;
                if self.tok_is(n, "*") && n.span.start == t.span.end {
                    self.bump();
                    star = true;
                } else if !self.is_stopped(n) && self.starts_level(n) && min <= LEAD_PREC {
                    level = Some(self.parse_level(true));
                }
                let span = self.span_from(start);
                (
                    Term::new(TermKind::Sort { kind, level, star }, span),
                    MAX_PREC,
                )
            }
            "sorry" => {
                self.bump();
                (Term::new(TermKind::Sorry, t.span), MAX_PREC)
            }
            "no_implicit_lambda%" => {
                self.bump();
                let inner = self.parse_term_prec(MAX_PREC);
                (Term::new(TermKind::NoImplicitLambda(Box::new(inner)), self.span_from(start)), MAX_PREC)
            }
            _ => (self.expected_term(), MAX_PREC),
        }
    }

    /// `(motive := T)` after `match`.
    pub(crate) fn parse_match_motive(&mut self) -> Option<Term> {
        if !(self.at("(") && self.nth_is(1, "motive") && self.nth_is(2, ":=")) {
            return None;
        }
        let open = self.bump();
        self.bump();
        self.bump();
        let t = self.with_pos_col(-1, |p| p.parse_term());
        self.expect_closer(")", open.span);
        Some(t)
    }

    pub(crate) fn parse_discrs(&mut self) -> Vec<Discr> {
        let mut discrs = Vec::new();
        loop {
            let mut hyp = None;
            if self.at_ident() && self.nth_is(1, ":") {
                let h = self.bump();
                hyp = Some(self.name_of(h));
                self.bump();
            }
            let term = self.parse_term();
            discrs.push(Discr { hyp, term });
            if !self.eat(",") {
                break;
            }
        }
        discrs
    }

    /// May a `|` alternative start at token `t`?
    pub(crate) fn alt_bar_ok(&self, t: STok) -> bool {
        self.tok_is(t, "|") && !(t.first_on_line && (t.col as i64) < self.pos_col)
    }

    /// Parses `| p, q => rhs` alternatives (possibly none).
    pub(crate) fn parse_match_alts(&mut self) -> Vec<MatchAlt> {
        let mut alts = Vec::new();
        loop {
            let t = self.peek();
            if !self.alt_bar_ok(t) {
                break;
            }
            let pats = self.parse_alt_patterns();
            self.expect("=>");
            let rhs = self.parse_term();
            alts.push(MatchAlt {
                pats,
                rhs,
                span: self.span_from(t.span.start),
            });
        }
        alts
    }

    /// Parses `| p, q | r, s` up to (not including) `=>`.
    pub(crate) fn parse_alt_patterns(&mut self) -> Vec<Vec<Term>> {
        let mut pats = Vec::new();
        while self.eat("|") {
            let mut group = Vec::new();
            loop {
                group.push(self.parse_term());
                if !self.eat(",") {
                    break;
                }
            }
            pats.push(group);
            if !self.at("|") {
                break;
            }
        }
        pats
    }

    pub(crate) fn parse_calc(&mut self) -> Calc {
        let start = self.bump().span.start;
        let mut steps = Vec::new();
        let first = self.peek();
        if self.is_stopped(first) || !self.starts_term(first) {
            self.error_expected(first.span, "expected calc step", &["term"]);
            return Calc {
                steps,
                span: self.span_from(start),
            };
        }
        steps.push(self.with_pos_col(first.col as i64, |p| p.parse_calc_step()));
        loop {
            let t = self.peek();
            if !t.first_on_line || self.is_stopped(t) || !self.starts_term(t) {
                break;
            }
            let before = self.diag_count();
            let pos_before = self.checkpoint();
            let step = self.with_pos_col(t.col as i64, |p| p.parse_calc_step());
            if step.proof.is_none() && self.diag_count() > before {
                // Not a calc step after all; leave it to the enclosing construct.
                self.restore(pos_before);
                break;
            }
            steps.push(step);
        }
        Calc {
            steps,
            span: self.span_from(start),
        }
    }

    fn parse_calc_step(&mut self) -> CalcStep {
        let start = self.peek().span.start;
        let term = self.parse_term();
        let proof = if self.eat(":=") {
            Some(self.parse_term())
        } else {
            None
        };
        if proof.is_none() && !self.peek().first_on_line {
            let t = self.peek();
            self.error_expected(t.span, "expected ':=' in calc step", &[":="]);
        }
        CalcStep {
            term,
            proof,
            span: self.span_from(start),
        }
    }

    // ------------------------------------------------------------ binders

    /// Does the bracket at the current position look like `(x y : A ...`?
    pub(crate) fn looks_like_binder(&mut self, allow_no_type: bool) -> bool {
        let mut i = 1;
        loop {
            let t = self.nth(i);
            if t.kind == TokenKind::Ident && !t.eof && !self.text(t).contains('.')
                || self.tok_is(t, "_")
            {
                i += 1;
            } else {
                break;
            }
        }
        if i == 1 {
            return false;
        }
        let t = self.nth(i);
        self.tok_is(t, ":") || (allow_no_type && (self.tok_is(t, "}") || self.tok_is(t, "⦄")))
    }

    fn binder_name(&mut self) -> Option<Name> {
        let t = self.peek();
        if (t.kind == TokenKind::Ident && !t.eof) || self.tok_is(t, "_") {
            self.bump();
            Some(self.name_of(t))
        } else {
            None
        }
    }

    pub(crate) fn at_binder_name(&mut self) -> bool {
        let t = self.peek();
        ((t.kind == TokenKind::Ident && !t.eof) && !self.ops().trailing.contains_key(self.text(t)))
            || self.tok_is(t, "_")
    }

    /// Parses a bracketed binder group at `(`, `{`, `⦃` or `[`.
    pub(crate) fn parse_binder_group(&mut self) -> Binder {
        let open = self.bump();
        let start = open.span.start;
        let (kind, close) = match self.text(open) {
            "(" => (BinderKind::Explicit, ")"),
            "{" => (BinderKind::Implicit, "}"),
            "⦃" => (BinderKind::StrictImplicit, "⦄"),
            _ => (BinderKind::Inst, "]"),
        };
        let mut names = Vec::new();
        let mut ty = None;
        let mut default = None;
        self.with_pos_col(-1, |p| {
            if kind == BinderKind::Inst {
                if p.at_ident() && p.nth_is(1, ":") {
                    names.extend(p.binder_name());
                    p.bump();
                }
                ty = Some(p.parse_term());
                return;
            }
            while let Some(n) = p.binder_name() {
                names.push(n);
            }
            if names.is_empty() {
                let t = p.peek();
                p.error_expected(t.span, "expected binder name", &["identifier"]);
            }
            if p.eat(":") {
                ty = Some(p.parse_term());
            } else if kind == BinderKind::Explicit && !p.at(close) {
                let t = p.peek();
                p.error_expected(t.span, "expected ':' in binder", &[":"]);
            }
            if p.eat(":=") {
                default = Some(p.parse_term());
            }
        });
        self.expect_closer(close, open.span);
        Binder {
            kind,
            names,
            ty,
            default,
            bracketed: true,
            span: self.span_from(start),
        }
    }

    pub(crate) fn at_binder_open(&mut self) -> bool {
        self.at("(") || self.at("{") || self.at("⦃") || self.at("[")
    }

    /// Binders of `∀`/`∃`: bracketed groups, or bare names with an optional
    /// `: T`, terminated by `,`.
    fn parse_quant_binders(&mut self) -> Vec<Binder> {
        let mut binders = Vec::new();
        while !self.peek_stopped() {
            if self.at_binder_open() {
                binders.push(self.parse_binder_group());
                continue;
            }
            if self.at_binder_name() {
                let start = self.peek().span.start;
                let mut names = Vec::new();
                while self.at_binder_name() && !self.peek_stopped() {
                    names.extend(self.binder_name());
                }
                let ty = if self.eat(":") {
                    Some(self.parse_term())
                } else {
                    None
                };
                binders.push(Binder {
                    kind: BinderKind::Explicit,
                    names,
                    ty,
                    default: None,
                    bracketed: false,
                    span: self.span_from(start),
                });
                continue;
            }
            break;
        }
        if binders.is_empty() {
            let t = self.peek();
            self.error_expected(t.span, "expected binder", &["identifier", "("]);
        }
        binders
    }

    /// After `∀`/`∃`: is this `x y op t, …` with a binder-predicate `op`?
    fn at_binder_pred(&mut self) -> bool {
        let mut i = 0;
        loop {
            let t = self.nth(i);
            if (t.kind == TokenKind::Ident && !t.eof && !self.text(t).contains('.'))
                || self.tok_is(t, "_")
            {
                i += 1;
            } else {
                break;
            }
        }
        let op = self.nth(i);
        i > 0 && op.kind == TokenKind::Symbol && BINDER_PRED_OPS.contains(&self.text(op))
    }

    /// `x y op t, body` (after the quantifier).
    fn parse_bounded_quant(&mut self, quant: Quantifier, start: u32) -> Term {
        let mut names = Vec::new();
        while let Some(n) = self.binder_name() {
            names.push(n);
        }
        let op = self.bump();
        let op = self.text(op).to_string();
        let bound = self.parse_term();
        self.expect(",");
        let body = self.parse_term();
        Term::new(
            TermKind::BoundedQuant {
                quant,
                names,
                pred: BinderPred {
                    op,
                    bound: Box::new(bound),
                },
                body: Box::new(body),
            },
            self.span_from(start),
        )
    }

    /// `Σ x, B` / `Σ' (x : A), B`
    fn parse_sigma(&mut self) -> Term {
        let kw = self.bump();
        let psigma = self.text(kw) == "Σ'";
        let binders = self.parse_quant_binders();
        self.expect(",");
        let body = self.parse_term();
        Term::new(
            TermKind::Sigma {
                binders,
                body: Box::new(body),
                psigma,
                infix: false,
            },
            self.span_from(kw.span.start),
        )
    }

    fn parse_forall(&mut self, style: PiStyle) -> Term {
        let start = self.bump().span.start;
        if style == PiStyle::Forall && self.at_binder_pred() {
            return self.parse_bounded_quant(Quantifier::Forall, start);
        }
        let binders = self.parse_quant_binders();
        self.expect(",");
        let body = self.parse_term();
        Term::new(
            TermKind::Pi {
                binders,
                body: Box::new(body),
                style,
            },
            self.span_from(start),
        )
    }

    fn parse_exists(&mut self) -> Term {
        let start = self.bump().span.start;
        if self.at_binder_pred() {
            return self.parse_bounded_quant(Quantifier::Exists, start);
        }
        let binders = self.parse_quant_binders();
        self.expect(",");
        let body = self.parse_term();
        Term::new(
            TermKind::Exists {
                binders,
                body: Box::new(body),
            },
            self.span_from(start),
        )
    }

    fn parse_fun(&mut self) -> Term {
        let start = self.bump().span.start;
        if self.at("|") {
            let alts = self.parse_match_alts();
            if alts.is_empty() {
                // The `|` is left of the layout column.
                let sp = self.peek().span;
                self.error_expected(sp, "expected match alternative", &["|"]);
            }
            return Term::new(TermKind::FunMatch { alts }, self.span_from(start));
        }
        let mut binders = Vec::new();
        while !self.peek_stopped() {
            if self.at("=>") || self.at("↦") {
                break;
            }
            if self.at_binder_name() {
                let bstart = self.peek().span.start;
                let mut names = Vec::new();
                while self.at_binder_name() && !self.peek_stopped() {
                    names.extend(self.binder_name());
                }
                let ty = if self.eat(":") {
                    Some(self.parse_term())
                } else {
                    None
                };
                binders.push(FunBinder::Binder(Binder {
                    kind: BinderKind::Explicit,
                    names,
                    ty,
                    default: None,
                    bracketed: false,
                    span: self.span_from(bstart),
                }));
                continue;
            }
            if (self.at("(") && self.looks_like_binder(false))
                || ((self.at("{") || self.at("⦃")) && self.looks_like_binder(true))
                || (self.at("[") && self.at_inst_binder())
            {
                binders.push(FunBinder::Binder(self.parse_binder_group()));
                continue;
            }
            let t = self.peek();
            if !self.is_stopped(t) && self.starts_arg(t) {
                binders.push(FunBinder::Pattern(self.parse_term_prec(ARG_PREC)));
                continue;
            }
            break;
        }
        if binders.is_empty() {
            let t = self.peek();
            self.error_expected(t.span, "expected binder after 'fun'", &["identifier", "("]);
        }
        if !self.eat("=>") && !self.eat("↦") {
            let t = self.peek();
            self.error_expected(t.span, "expected '=>'", &["=>"]);
        }
        let body = self.parse_term();
        Term::new(
            TermKind::Fun {
                binders,
                body: Box::new(body),
            },
            self.span_from(start),
        )
    }

    /// In `fun`, `[` starts an instance binder only in the form `[x : C]`.
    fn at_inst_binder(&mut self) -> bool {
        self.nth(1).kind == TokenKind::Ident && self.nth_is(2, ":")
    }

    /// `let`/`have` declaration after the keyword. `require_val` is false
    /// for tactic `have h : p`.
    pub(crate) fn parse_let_decl(&mut self, is_have: bool, require_val: bool) -> LetDecl {
        let start = self.peek().span.start;
        let stopped = self.peek_stopped();
        let lhs = if !stopped && (self.at_ident() || self.at("_")) {
            let t = self.bump();
            LetLhs::Name(self.name_of(t))
        } else if !stopped && (self.at("⟨") || (self.at("(") && !self.looks_like_binder(false))) {
            LetLhs::Pattern(Box::new(self.parse_term_prec(ARG_PREC)))
        } else if is_have {
            LetLhs::Anonymous
        } else {
            let t = self.peek();
            self.error_expected(
                t.span,
                "expected name or pattern after 'let'",
                &["identifier"],
            );
            LetLhs::Anonymous
        };
        let mut binders = Vec::new();
        if matches!(lhs, LetLhs::Name(_) | LetLhs::Anonymous) {
            while !self.peek_stopped() {
                if self.at_binder_open() && !self.at("[") || self.at("[") && self.at_inst_binder() {
                    binders.push(self.parse_binder_group());
                } else if self.at_binder_name() && matches!(lhs, LetLhs::Name(_)) {
                    let t = self.bump();
                    binders.push(Binder {
                        kind: BinderKind::Explicit,
                        names: vec![self.name_of(t)],
                        ty: None,
                        default: None,
                        bracketed: false,
                        span: t.span,
                    });
                } else {
                    break;
                }
            }
        }
        let ty = if !self.peek_stopped() && self.eat(":") {
            Some(Box::new(self.parse_term()))
        } else {
            None
        };
        let bar = self.peek();
        let val = if !self.peek_stopped() && self.eat(":=") {
            Some(Box::new(self.parse_term()))
        } else if matches!(lhs, LetLhs::Name(_)) && self.alt_bar_ok(bar) {
            // `let f : T | p => e ...` is `let f : T := fun | p => e ...`.
            let alts = self.parse_match_alts();
            Some(Box::new(Term::new(
                TermKind::FunMatch { alts },
                self.span_from(bar.span.start),
            )))
        } else if require_val {
            let t = self.peek();
            self.error_expected(t.span, "expected ':='", &[":="]);
            Some(Box::new(Term::missing(t.span.start)))
        } else {
            None
        };
        LetDecl {
            lhs,
            binders,
            ty,
            val,
            span: self.span_from(start),
        }
    }

    /// `rec` after `let`, as in `let rec f := …`.
    pub(crate) fn at_let_rec(&mut self) -> bool {
        self.at("rec") && {
            let n = self.nth(1);
            !n.eof && n.kind == TokenKind::Ident
        }
    }

    /// Declarations after `let rec`, separated by `,`.
    pub(crate) fn parse_let_rec_decls(&mut self, col: i64) -> Vec<LetDecl> {
        self.bump();
        let mut decls = Vec::new();
        loop {
            decls.push(self.with_pos_col(col, |p| p.parse_let_decl(false, true)));
            if !self.eat(",") {
                break;
            }
        }
        decls
    }

    fn parse_let_term(&mut self) -> Term {
        let kw = self.bump();
        if self.text(kw) == "let" && self.at_let_rec() {
            let decls = self.parse_let_rec_decls(kw.col as i64);
            self.eat(";");
            let body = self.parse_term();
            let span = self.span_from(kw.span.start);
            return Term::new(
                TermKind::LetRec {
                    decls,
                    body: Box::new(body),
                },
                span,
            );
        }
        let is_have = self.text(kw) == "have";
        let decl = self.with_pos_col(kw.col as i64, |p| p.parse_let_decl(is_have, true));
        self.eat(";");
        let body = self.parse_term();
        let span = self.span_from(kw.span.start);
        let kind = if is_have {
            TermKind::Have {
                decl,
                body: Box::new(body),
            }
        } else {
            TermKind::Let {
                decl,
                body: Box::new(body),
            }
        };
        Term::new(kind, span)
    }

    // ------------------------------------------------------------ symbols

    fn parse_symbol_term(&mut self, t: STok, min: u32) -> (Term, u32) {
        let start = t.span.start;
        match self.text(t) {
            "(" => self.parse_paren(min),
            "⟨" => {
                let open = self.bump();
                let items = self.parse_comma_list("⟩");
                self.expect_closer("⟩", open.span);
                let term = Term::new(TermKind::AnonCtor(items), self.span_from(start));
                (term, MAX_PREC)
            }
            "[" => self.parse_bracket(min),
            "{" => self.parse_brace(min),
            "⦃" => {
                let b = self.parse_binder_group();
                self.finish_dep_arrow(b)
            }
            "‹" => {
                let open = self.bump();
                let inner = self.with_pos_col(-1, |p| p.parse_term());
                self.expect_closer("›", open.span);
                (
                    Term::new(TermKind::Assumption(Box::new(inner)), self.span_from(start)),
                    MAX_PREC,
                )
            }
            "_" => {
                self.bump();
                (Term::new(TermKind::Hole, t.span), MAX_PREC)
            }
            "?" => {
                self.bump();
                let n = self.peek();
                let name = if n.span.start == t.span.end && n.kind == TokenKind::Ident {
                    self.bump();
                    Some(self.name_of(n))
                } else if n.span.start == t.span.end && self.tok_is(n, "_") {
                    self.bump();
                    None
                } else {
                    self.error_expected(
                        n.span,
                        "expected identifier or '_' after '?'",
                        &["identifier"],
                    );
                    None
                };
                (
                    Term::new(TermKind::SyntheticHole(name), self.span_from(start)),
                    MAX_PREC,
                )
            }
            "@" => {
                self.bump();
                let inner = if self.at_ident() {
                    self.parse_ident_term()
                } else if self.at("fun") {
                    // `@fun x => e`: a `fun` without implicit lambdas.
                    self.parse_fun()
                } else {
                    self.expected_term()
                };
                let term = Term::new(TermKind::Explicit(Box::new(inner)), self.span_from(start));
                (term, MAX_PREC)
            }
            "·" => {
                self.bump();
                (Term::new(TermKind::Cdot, t.span), MAX_PREC)
            }
            "." => {
                let n = self.nth(1);
                if n.kind == TokenKind::Ident && n.span.start == t.span.end {
                    self.bump();
                    self.bump();
                    let name = self.name_of(n);
                    (
                        Term::new(TermKind::DotIdent(name), self.span_from(start)),
                        MAX_PREC,
                    )
                } else {
                    (self.expected_term(), MAX_PREC)
                }
            }
            "λ" => (self.parse_fun(), MAX_PREC),
            "∀" => (self.parse_forall(PiStyle::Forall), LEAD_PREC),
            "Π" => (self.parse_forall(PiStyle::Pi), LEAD_PREC),
            "∃" => (self.parse_exists(), LEAD_PREC),
            "Σ" | "Σ'" => (self.parse_sigma(), LEAD_PREC),
            _ => (self.expected_term(), MAX_PREC),
        }
    }

    /// Comma-separated terms up to (not including) `close`.
    fn parse_comma_list(&mut self, close: &str) -> Vec<Term> {
        let mut items = Vec::new();
        self.with_pos_col(-1, |p| {
            if p.at(close) {
                return;
            }
            let saved = p.comma_item_depth;
            p.comma_item_depth = Some(p.bracket_depth);
            loop {
                items.push(p.parse_term());
                if !p.eat(",") {
                    break;
                }
            }
            p.comma_item_depth = saved;
        });
        items
    }

    /// After a bracketed binder in term position: `× B` / `×' B`.
    fn finish_sigma(&mut self, b: Binder) -> (Term, u32) {
        let start = b.span.start;
        let op = self.bump();
        let psigma = self.text(op) == "×'";
        let body = self.parse_term_prec(35);
        (
            Term::new(
                TermKind::Sigma {
                    binders: vec![b],
                    body: Box::new(body),
                    psigma,
                    infix: true,
                },
                self.span_from(start),
            ),
            35,
        )
    }

    fn at_sigma_infix(&mut self) -> bool {
        let t = self.peek();
        !self.is_stopped(t) && (self.tok_is(t, "×") || self.tok_is(t, "×'"))
    }

    /// After a bracketed binder in term position: `→ B`.
    fn finish_dep_arrow(&mut self, b: Binder) -> (Term, u32) {
        let start = b.span.start;
        if !self.eat("→") && !self.eat("->") {
            let t = self.peek();
            self.error_expected(t.span, "expected '→' after binder", &["→"]);
        }
        let body = self.parse_term_prec(25);
        (
            Term::new(
                TermKind::Pi {
                    binders: vec![b],
                    body: Box::new(body),
                    style: PiStyle::Arrow,
                },
                self.span_from(start),
            ),
            25,
        )
    }

    fn at_arrow(&mut self) -> bool {
        let t = self.peek();
        !self.is_stopped(t) && (self.tok_is(t, "→") || self.tok_is(t, "->"))
    }

    fn parse_paren(&mut self, min: u32) -> (Term, u32) {
        let open = self.bump();
        let start = open.span.start;
        if self.eat(")") {
            return (Term::new(TermKind::Unit, self.span_from(start)), MAX_PREC);
        }
        if self.at("←") || self.at("<-") {
            self.bump();
            let inner = self.with_pos_col(-1, |p| p.parse_term());
            self.expect_closer(")", open.span);
            let term = Term::new(
                TermKind::NestedAction(Box::new(inner)),
                self.span_from(start),
            );
            return (term, MAX_PREC);
        }
        let mut binder_names: Option<Vec<Name>> = None;
        if self.looks_like_binder(false) {
            let cp = self.checkpoint();
            let mut names = Vec::new();
            while let Some(n) = self.binder_name() {
                names.push(n);
            }
            if names.len() > 1 {
                binder_names = Some(names);
            } else {
                // A single name parses fine as an ordinary term.
                self.restore(cp);
            }
        }
        let (inner, ty, tuple, default) = self.with_pos_col(-1, |p| {
            let inner = match &binder_names {
                Some(names) => {
                    // `(x y : A)`: represent the names as an application.
                    let func = Term::new(
                        TermKind::Ident {
                            name: names[0].clone(),
                            univs: None,
                        },
                        names[0].span,
                    );
                    let args = names[1..]
                        .iter()
                        .map(|n| {
                            Arg::Pos(Term::new(
                                if n.is_hole() {
                                    TermKind::Hole
                                } else {
                                    TermKind::Ident {
                                        name: n.clone(),
                                        univs: None,
                                    }
                                },
                                n.span,
                            ))
                        })
                        .collect();
                    let span = names[0].span.to(names[names.len() - 1].span);
                    Term::new(
                        TermKind::App {
                            func: Box::new(func),
                            args,
                        },
                        span,
                    )
                }
                None => p.parse_term(),
            };
            let mut ty = None;
            let mut tuple = Vec::new();
            let mut default = None;
            if p.eat(":") {
                ty = Some(p.parse_term());
                if p.eat(":=") {
                    default = Some(p.parse_term());
                }
            } else if p.at(",") {
                while p.eat(",") {
                    tuple.push(p.parse_term());
                }
            }
            (inner, ty, tuple, default)
        });
        self.expect_closer(")", open.span);
        let span = self.span_from(start);
        if let Some(ty) = ty {
            if min <= 35
                && default.is_none()
                && self.at_sigma_infix()
                && let Some(names) = binder_like_names(&inner)
            {
                let b = Binder {
                    kind: BinderKind::Explicit,
                    names,
                    ty: Some(ty),
                    default: None,
                    bracketed: true,
                    span,
                };
                return self.finish_sigma(b);
            }
            if min <= 25
                && self.at_arrow()
                && let Some(names) = binder_like_names(&inner)
            {
                let b = Binder {
                    kind: BinderKind::Explicit,
                    names,
                    ty: Some(ty),
                    default,
                    bracketed: true,
                    span,
                };
                return self.finish_dep_arrow(b);
            }
            if default.is_some() {
                self.error(span, "default value is only allowed in a binder");
            }
            let term = Term::new(
                TermKind::Ascription {
                    term: Box::new(inner),
                    ty: Box::new(ty),
                },
                span,
            );
            return (term, MAX_PREC);
        }
        let term = if tuple.is_empty() {
            Term::new(TermKind::Paren(Box::new(inner)), span)
        } else {
            let mut items = vec![inner];
            items.extend(tuple);
            Term::new(TermKind::Tuple(items), span)
        };
        (term, MAX_PREC)
    }

    /// After `[`: a `:` at the top level of the brackets, and the closing
    /// `]` not followed by an arrow, makes a range `[a:b]` (else it is a
    /// binder `[x : C] → …` or a list).
    fn at_range_bracket(&mut self) -> bool {
        let mut depth = 0usize;
        let mut colon = false;
        let mut k = 1;
        loop {
            let t = self.nth(k);
            if t.eof {
                return false;
            }
            if ["(", "[", "{", "⟨", "⦃"].iter().any(|o| self.tok_is(t, o)) {
                depth += 1;
            } else if [")", "]", "}", "⟩", "⦄"].iter().any(|c| self.tok_is(t, c)) {
                if depth == 0 {
                    break;
                }
                depth -= 1;
            } else if depth == 0 && self.tok_is(t, ":") {
                colon = true;
            } else if depth == 0 && self.tok_is(t, ",") {
                return false;
            }
            k += 1;
        }
        colon && !(self.nth_is(k + 1, "→") || self.nth_is(k + 1, "->"))
    }

    /// `[a:b]`, `[:b]`, `[a:b:s]`: Lean's `Std.Legacy.Range`, as the
    /// structure instance `({ start := a, stop := b, step := s } :
    /// Std.Legacy.Range)`.
    fn parse_range(&mut self) -> (Term, u32) {
        let start = self.peek().span.start;
        let open = self.bump();
        let mut fields = Vec::new();
        self.with_pos_col(-1, |p| {
            let mut field = |p: &mut Self, name: &str| {
                let val = p.parse_term();
                let span = val.span;
                fields.push(FieldVal { name: Name::new(name, span), binders: Vec::new(), val, span });
            };
            if !p.at(":") {
                field(p, "start");
            }
            p.expect(":");
            field(p, "stop");
            if p.eat(":") {
                field(p, "step");
            }
        });
        self.expect_closer("]", open.span);
        let span = self.span_from(start);
        let inst = Term::new(TermKind::StructInst { base: None, fields }, span);
        let ty = Term::new(TermKind::Ident { name: Name::new("Std.Legacy.Range", span), univs: None }, span);
        (Term::new(TermKind::Ascription { term: Box::new(inst), ty: Box::new(ty) }, span), MAX_PREC)
    }

    fn parse_bracket(&mut self, min: u32) -> (Term, u32) {
        let t = self.peek();
        let start = t.span.start;
        if self.at_range_bracket() {
            return self.parse_range();
        }
        if self.at_inst_binder() {
            let b = self.parse_binder_group();
            return self.finish_dep_arrow(b);
        }
        let open = self.bump();
        let items = self.parse_comma_list("]");
        self.expect_closer("]", open.span);
        let span = self.span_from(start);
        if items.len() == 1 && min <= 25 && self.at_arrow() {
            let ty = items.into_iter().next();
            let b = Binder {
                kind: BinderKind::Inst,
                names: Vec::new(),
                ty,
                default: None,
                bracketed: true,
                span,
            };
            return self.finish_dep_arrow(b);
        }
        (Term::new(TermKind::ListLit(items), span), MAX_PREC)
    }

    fn parse_brace(&mut self, _min: u32) -> (Term, u32) {
        let start = self.peek().span.start;
        // `{x y : A} → B` or `{x : A // p}`
        if self.looks_like_binder(true) {
            let cp = self.checkpoint();
            let open = self.bump();
            let mut names = Vec::new();
            while let Some(n) = self.binder_name() {
                names.push(n);
            }
            if names.len() == 1 && self.at(":") {
                // Could be a subtype `{x : A // p}` or a set `{x : A | p}`.
                self.bump();
                let ty = self.with_pos_col(-1, |p| p.parse_term());
                if self.eat("|") {
                    let pred = self.with_pos_col(-1, |p| p.parse_term());
                    self.expect_closer("}", open.span);
                    let kind = TermKind::SetBuilder {
                        var: names.pop().unwrap(),
                        ty: Some(Box::new(ty)),
                        pred_bound: None,
                        pred: Box::new(pred),
                    };
                    return (Term::new(kind, self.span_from(start)), MAX_PREC);
                }
                if self.eat("//") {
                    let pred = self.with_pos_col(-1, |p| p.parse_term());
                    self.expect_closer("}", open.span);
                    let var = names.pop().unwrap();
                    let kind = TermKind::Subtype {
                        var,
                        ty: Some(Box::new(ty)),
                        pred: Box::new(pred),
                    };
                    return (Term::new(kind, self.span_from(start)), MAX_PREC);
                }
            }
            self.restore(cp);
            let b = self.parse_binder_group();
            return self.finish_dep_arrow(b);
        }
        let open = self.bump();
        if self.at_ident() && self.nth_is(1, "//") {
            let v = self.bump();
            let var = self.name_of(v);
            self.bump();
            let pred = self.with_pos_col(-1, |p| p.parse_term());
            self.expect_closer("}", open.span);
            let kind = TermKind::Subtype {
                var,
                ty: None,
                pred: Box::new(pred),
            };
            return (Term::new(kind, self.span_from(start)), MAX_PREC);
        }
        if self.at_ident() && self.nth_is(1, "|") {
            let v = self.bump();
            let var = self.name_of(v);
            self.bump();
            let pred = self.with_pos_col(-1, |p| p.parse_term());
            self.expect_closer("}", open.span);
            let kind = TermKind::SetBuilder {
                var,
                ty: None,
                pred_bound: None,
                pred: Box::new(pred),
            };
            return (Term::new(kind, self.span_from(start)), MAX_PREC);
        }
        if self.at_ident()
            && let op = self.nth(1)
            && op.kind == TokenKind::Symbol
            && BINDER_PRED_OPS.contains(&self.text(op))
        {
            // `{x ∈ s | p}`; otherwise (no `|`) fall through.
            let cp = self.checkpoint();
            let v = self.bump();
            let var = self.name_of(v);
            let op = self.bump();
            let op = self.text(op).to_string();
            let bound = self.with_pos_col(-1, |p| p.parse_term());
            if self.eat("|") {
                let pred = self.with_pos_col(-1, |p| p.parse_term());
                self.expect_closer("}", open.span);
                let kind = TermKind::SetBuilder {
                    var,
                    ty: None,
                    pred_bound: Some(BinderPred {
                        op,
                        bound: Box::new(bound),
                    }),
                    pred: Box::new(pred),
                };
                return (Term::new(kind, self.span_from(start)), MAX_PREC);
            }
            self.restore(cp);
        }
        let mut base = None;
        let is_field_start = |p: &mut Self| p.at("}") || (p.at_ident() && p.nth_is(1, ":="));
        if !is_field_start(self) {
            let b = self.with_pos_col(-1, |p| p.parse_term());
            base = Some(Box::new(b));
            self.expect("with");
        }
        let fields = self.parse_field_vals(Some("}"));
        self.expect_closer("}", open.span);
        let term = Term::new(TermKind::StructInst { base, fields }, self.span_from(start));
        (term, MAX_PREC)
    }

    /// Fields `x := e` separated by commas or newlines. With `close`, stops
    /// at that token; otherwise stops at layout boundaries (`where` blocks).
    pub(crate) fn parse_field_vals(&mut self, close: Option<&str>) -> Vec<FieldVal> {
        let mut fields = Vec::new();
        let saved = self.pos_col;
        loop {
            let t = self.peek();
            if let Some(c) = close {
                if self.tok_is(t, c) || t.eof {
                    break;
                }
            } else if self.is_stopped(t) {
                break;
            }
            if t.kind != TokenKind::Ident {
                break;
            }
            let name_tok = self.bump();
            let name = self.name_of(name_tok);
            let col = name_tok.col as i64;
            let field = self.with_pos_col(col.max(saved), |p| {
                let mut binders = Vec::new();
                loop {
                    if p.at_binder_open() {
                        binders.push(p.parse_binder_group());
                    } else if p.at_binder_name() {
                        let b = p.bump();
                        binders.push(Binder {
                            kind: BinderKind::Explicit,
                            names: vec![p.name_of(b)],
                            ty: None,
                            default: None,
                            bracketed: false,
                            span: b.span,
                        });
                    } else {
                        break;
                    }
                }
                p.expect(":=");
                let val = p.parse_term();
                FieldVal {
                    name,
                    binders,
                    val,
                    span: p.span_from(name_tok.span.start),
                }
            });
            fields.push(field);
            if self.eat(",") {
                continue;
            }
            let n = self.peek();
            if n.first_on_line && n.kind == TokenKind::Ident && !self.is_stopped(n) {
                continue;
            }
            break;
        }
        fields
    }
}

/// If `t` is `x`, `_` or `x y z`, returns the names (for `(x y : A) → B`).
fn binder_like_names(t: &Term) -> Option<Vec<Name>> {
    fn single(t: &Term) -> Option<Name> {
        match &t.kind {
            TermKind::Ident { name, univs: None } if name.parts.len() == 1 => Some(name.clone()),
            TermKind::Hole => Some(Name {
                parts: vec!["_".into()],
                span: t.span,
            }),
            _ => None,
        }
    }
    match &t.kind {
        TermKind::App { func, args } => {
            let mut out = vec![single(func)?];
            for a in args {
                match a {
                    Arg::Pos(x) => out.push(single(x)?),
                    Arg::Named { .. } => return None,
                }
            }
            Some(out)
        }
        _ => single(t).map(|n| vec![n]),
    }
}
