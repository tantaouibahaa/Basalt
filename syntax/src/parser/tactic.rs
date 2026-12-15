//! Tactic blocks: layout-based sequences of tactics. Core tactics get
//! structured nodes; everything else is kept as a raw token tree.

use super::{ARG_PREC, Parser, STok};
use crate::ast::*;
use crate::lexer::TokenKind;
use crate::span::Span;

/// Argument-free tactics that get an `Atomic` node.
const ATOMIC: &[&str] = &[
    "rfl",
    "omega",
    "constructor",
    "decide",
    "trivial",
    "assumption",
    "contradiction",
    "exfalso",
    "linarith",
    "ring",
    "norm_num",
    "simp_arith",
    "aesop",
    "positivity",
    "left",
    "right",
    "rfl'",
    "skip",
    "done",
    "sorry",
    "infer_instance",
    "funext",
    "ext",
    "congr",
    "split",
    "subst_vars",
];

const SIMP_LIKE: &[&str] = &[
    "simp",
    "simp?",
    "simp_all",
    "simp_all?",
    "dsimp",
    "dsimp?",
    "simpa",
    "simpa?",
    "norm_num",
    "field_simp",
    "simp_arith",
];

const REWRITE_LIKE: &[&str] = &["rw", "rewrite", "rwa", "erw", "rw_mod_cast", "nth_rewrite"];

impl<'s> Parser<'s> {
    fn starts_tactic(&mut self, t: STok) -> bool {
        if t.eof {
            return false;
        }
        match t.kind {
            TokenKind::Ident => true,
            TokenKind::Keyword => matches!(
                self.text(t),
                "have" | "show" | "calc" | "let" | "match" | "if" | "sorry"
            ),
            TokenKind::Symbol => matches!(self.text(t), "·" | "." | "("),
            _ => false,
        }
    }

    /// Tokens that end a tactic block without being an error: the enclosing
    /// construct consumes them.
    fn is_tactic_terminator(&self, t: STok) -> bool {
        if t.eof || self.is_closer(t) || self.is_command_start(t) {
            return true;
        }
        // `(by tac : T)`: inside brackets a `:` ends the tactic block.
        if self.bracket_depth > 0 && t.kind == TokenKind::Symbol && self.text(t) == ":" {
            return true;
        }
        matches!(t.kind, TokenKind::Symbol | TokenKind::Keyword)
            && matches!(
                self.text(t),
                "," | "then"
                    | "else"
                    | "|"
                    | ":="
                    | "with"
                    | "from"
                    | "=>"
                    | "where"
                    | "termination_by"
                    | "decreasing_by"
                    | "deriving"
            )
    }

    /// At a `,` that ends the enclosing `by` block (`⟨by cases e, x⟩`: the
    /// `,` separates the anonymous constructor's arguments).
    pub(crate) fn at_by_comma_stop(&mut self) -> bool {
        self.by_comma_stop == Some(self.bracket_depth) && self.at(",")
    }

    fn tactic_ended(&mut self) -> bool {
        let t = self.peek();
        self.is_stopped(t)
            || self.tok_is(t, ";")
            || self.tok_is(t, "<;>")
            || self.is_tactic_terminator(t)
    }

    /// Parses a tactic block after `by` (or after `=>`, `·`, `try`, ...).
    pub(crate) fn parse_tactic_block(&mut self) -> TacticSeq {
        self.parse_tactic_seq()
    }

    pub(crate) fn parse_tactic_seq(&mut self) -> TacticSeq {
        let first = self.peek();
        if self.is_stopped(first) || !self.starts_tactic(first) {
            let found = if first.eof {
                "end of input".to_string()
            } else {
                format!("'{}'", self.text(first))
            };
            self.error_expected(
                first.span,
                &format!("expected tactic, found {found}"),
                &["tactic"],
            );
            return TacticSeq {
                tactics: Vec::new(),
                span: Span::point(self.last_end()),
            };
        }
        let col = first.col as i64;
        let tactics = self.with_pos_col(col, |p| {
            let mut v = Vec::new();
            'outer: loop {
                v.push(p.parse_tactic_chain());
                loop {
                    let n = p.peek();
                    if p.tok_is(n, ";") {
                        p.bump();
                        let m = p.peek();
                        if p.starts_tactic(m) && !(m.first_on_line && (m.col as i64) < col) {
                            continue 'outer;
                        }
                        break 'outer;
                    }
                    if n.eof {
                        break 'outer;
                    }
                    if n.first_on_line && (n.col as i64) <= col {
                        if (n.col as i64) == col && p.starts_tactic(n) {
                            continue 'outer;
                        }
                        break 'outer;
                    }
                    // A closer only ends the block if an enclosing bracket is open.
                    let stray_closer = p.is_closer(n) && p.bracket_depth == 0;
                    if !n.first_on_line && p.is_tactic_terminator(n) && !stray_closer {
                        break 'outer;
                    }
                    if p.is_sync_point(n) {
                        break 'outer;
                    }
                    p.unexpected("in tactic block");
                    p.skip_tactic_junk();
                }
            }
            v
        });
        let span = self.span_from(first.span.start);
        TacticSeq { tactics, span }
    }

    /// Skips at least one token tree, then up to the next tactic boundary.
    fn skip_tactic_junk(&mut self) {
        self.skip_token_tree();
        loop {
            let t = self.peek();
            let enclosing_closer = self.is_closer(t) && self.bracket_depth > 0;
            if self.is_stopped(t)
                || self.is_sync_point(t)
                || enclosing_closer
                || self.tok_is(t, ";")
            {
                return;
            }
            self.skip_token_tree();
        }
    }

    fn parse_tactic_chain(&mut self) -> Tactic {
        let mut t = self.parse_tactic();
        while self.at("<;>") && !self.peek_stopped() {
            self.bump();
            let rhs = self.parse_tactic();
            let span = t.span.to(rhs.span);
            t = Tactic {
                kind: TacticKind::Then(Box::new(t), Box::new(rhs)),
                span,
            };
        }
        t
    }

    pub(crate) fn parse_tactic(&mut self) -> Tactic {
        let t = self.peek();
        let start = t.span.start;
        if !self.enter() {
            self.skip_tactic_junk();
            return Tactic {
                kind: TacticKind::Error,
                span: self.span_from(start),
            };
        }
        let kind = self.parse_tactic_kind(t);
        self.leave();
        Tactic {
            kind,
            span: self.span_from(start),
        }
    }

    fn parse_tactic_kind(&mut self, t: STok) -> TacticKind {
        let name = self.text(t);
        match t.kind {
            TokenKind::Symbol if name == "·" || name == "." => {
                self.bump();
                return TacticKind::Bullet(self.parse_tactic_seq());
            }
            TokenKind::Symbol if name == "(" => {
                let open = self.bump();
                self.bracket_depth += 1;
                let seq = self.parse_tactic_seq();
                self.bracket_depth -= 1;
                self.expect_closer(")", open.span);
                return TacticKind::Paren(seq);
            }
            TokenKind::Keyword if name == "calc" => return TacticKind::Calc(self.parse_calc()),
            _ => {}
        }
        let cp = self.checkpoint();
        let diags = self.diag_count();
        // Fall back to a raw token tree only when the structured parse stopped
        // in the middle of a line (unsupported syntax). Leftovers on a later
        // line are layout errors, reported by the enclosing sequence.
        if let Some(k) = self.parse_structured_tactic(t, name)
            && (self.diag_count() > diags || self.tactic_ended() || self.peek().first_on_line)
        {
            return k;
        }
        self.restore(cp);
        self.parse_raw_tactic()
    }

    fn parse_structured_tactic(&mut self, t: STok, name: &str) -> Option<TacticKind> {
        if t.kind == TokenKind::Keyword {
            return match name {
                "have" => {
                    self.bump();
                    Some(TacticKind::Have(self.parse_let_decl(true, false)))
                }
                "let" => {
                    self.bump();
                    Some(TacticKind::Let(self.parse_let_decl(false, true)))
                }
                "show" => {
                    self.bump();
                    Some(TacticKind::Show(self.parse_term()))
                }
                "match" => {
                    self.bump();
                    let motive = self.parse_match_motive();
                    let discrs = self.parse_discrs();
                    self.expect("with");
                    let mut alts = Vec::new();
                    loop {
                        let b = self.peek();
                        if !self.alt_bar_ok(b) {
                            break;
                        }
                        let pats = self.parse_alt_patterns();
                        self.expect("=>");
                        let body = self.parse_tactic_seq();
                        alts.push(TacticAlt {
                            pats,
                            body,
                            span: self.span_from(b.span.start),
                        });
                    }
                    Some(TacticKind::Match {
                        motive,
                        discrs,
                        alts,
                    })
                }
                "sorry" => {
                    self.bump();
                    Some(TacticKind::Atomic("sorry".into()))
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
                    let then_branch = self.parse_tactic_seq();
                    self.expect("else");
                    let else_branch = self.parse_tactic_seq();
                    Some(TacticKind::If {
                        hyp,
                        cond,
                        then_branch,
                        else_branch,
                    })
                }
                _ => None,
            };
        }
        if t.kind != TokenKind::Ident {
            return None;
        }
        match name {
            "intro" => {
                self.bump();
                let mut args = Vec::new();
                loop {
                    let n = self.peek();
                    if self.is_stopped(n) || !self.starts_arg(n) {
                        break;
                    }
                    args.push(self.parse_term_prec(ARG_PREC));
                }
                Some(TacticKind::Intro(args))
            }
            "exact" => {
                self.bump();
                Some(TacticKind::Exact(self.parse_term()))
            }
            "apply" => {
                self.bump();
                Some(TacticKind::Apply(self.parse_term()))
            }
            "refine" => {
                self.bump();
                Some(TacticKind::Refine(self.parse_term()))
            }
            "exact?" => {
                self.bump();
                Some(TacticKind::ExactQuestion)
            }
            "obtain" => {
                self.bump();
                // Patterns that are not terms (`⟨h | h, x⟩`, `⟨-, x⟩`) go
                // to the raw form, which parses `rcases` patterns.
                let d = self.diag_count();
                let pat = self.parse_term();
                if self.diag_count() > d {
                    return None;
                }
                let ty = if self.eat(":") {
                    Some(self.parse_term())
                } else {
                    None
                };
                let val = if self.eat(":=") {
                    Some(self.parse_term())
                } else {
                    None
                };
                Some(TacticKind::Obtain { pat, ty, val })
            }
            "induction" | "cases" => self.parse_induction(name),
            "first" => {
                self.bump();
                let mut alts = Vec::new();
                loop {
                    let b = self.peek();
                    if !self.alt_bar_ok(b) {
                        break;
                    }
                    self.bump();
                    alts.push(self.parse_tactic_seq());
                }
                if alts.is_empty() {
                    None
                } else {
                    Some(TacticKind::First(alts))
                }
            }
            "repeat" | "try" | "all_goals" | "any_goals" => {
                self.bump();
                let seq = self.parse_tactic_seq();
                Some(match name {
                    "repeat" => TacticKind::Repeat(seq),
                    "try" => TacticKind::Try(seq),
                    "all_goals" => TacticKind::AllGoals(seq),
                    _ => TacticKind::AnyGoals(seq),
                })
            }
            "case" | "next" => {
                self.bump();
                let tag = if name == "case" {
                    let n = self.peek();
                    if n.kind == TokenKind::Ident || self.tok_is(n, "_") {
                        self.bump();
                        Some(self.name_of(n))
                    } else {
                        return None;
                    }
                } else {
                    None
                };
                let mut args = Vec::new();
                while self.at_binder_name() && !self.peek_stopped() {
                    let a = self.bump();
                    args.push(self.name_of(a));
                }
                if !self.eat("=>") {
                    return None;
                }
                let body = self.parse_tactic_seq();
                Some(match tag {
                    Some(tag) => TacticKind::Case { tag, args, body },
                    None => TacticKind::Next { args, body },
                })
            }
            _ if REWRITE_LIKE.contains(&name) => {
                self.bump();
                if !self.at("[") {
                    return None;
                }
                let open = self.bump();
                let mut rules = Vec::new();
                self.with_pos_col(-1, |p| {
                    if p.at("]") {
                        return;
                    }
                    loop {
                        let start = p.peek().span.start;
                        let rev = p.eat("←") || p.eat("<-");
                        let term = p.parse_term();
                        rules.push(RwRule {
                            rev,
                            term,
                            span: p.span_from(start),
                        });
                        if !p.eat(",") {
                            break;
                        }
                    }
                });
                self.expect_closer("]", open.span);
                let loc = self.parse_location();
                Some(TacticKind::Rewrite {
                    variant: name.to_string(),
                    rules,
                    loc,
                })
            }
            _ if SIMP_LIKE.contains(&name) => self.parse_simp(name),
            _ if ATOMIC.contains(&name) => {
                self.bump();
                Some(TacticKind::Atomic(name.to_string()))
            }
            _ => None,
        }
    }

    fn parse_induction(&mut self, name: &str) -> Option<TacticKind> {
        self.bump();
        let kind = if name == "induction" {
            InductionKind::Induction
        } else {
            InductionKind::Cases
        };
        let saved = self.stop_words;
        self.stop_words = &["using", "generalizing"];
        let mut targets = Vec::new();
        let mut target_hyps = Vec::new();
        loop {
            // `cases h : e`
            let mut hyp = None;
            if self.at_ident() && self.nth_is(1, ":") {
                let h = self.bump();
                hyp = Some(self.name_of(h));
                self.bump();
            }
            target_hyps.push(hyp);
            targets.push(self.parse_term());
            if self.at_by_comma_stop() || !self.eat(",") {
                break;
            }
        }
        self.stop_words = saved;
        let mut using = None;
        if self.at("using") {
            self.bump();
            let saved = self.stop_words;
            self.stop_words = &["generalizing"];
            using = Some(self.parse_term());
            self.stop_words = saved;
        }
        let mut generalizing = Vec::new();
        if self.at("generalizing") {
            self.bump();
            while self.at_ident() && !self.peek_stopped() {
                let g = self.bump();
                generalizing.push(self.name_of(g));
            }
        }
        let mut alts = Vec::new();
        if self.eat("with") {
            // As Lean's `withPosition (colGe inductionAlt)+`: the first `|`
            // may sit left of the enclosing tactic block (`| c x => cases x
            // with` then `| …` one level deeper), and fixes the column of
            // the others.
            let saved_pos = self.pos_col;
            let first = self.peek();
            if self.tok_is(first, "|") && first.first_on_line {
                self.pos_col = first.col as i64;
            }
            loop {
                let b = self.peek();
                if !self.alt_bar_ok(b) {
                    break;
                }
                self.bump();
                self.eat("@");
                let ctor = match self.peek() {
                    c if c.kind == TokenKind::Ident || self.tok_is(c, "_") => {
                        self.bump();
                        self.name_of(c)
                    }
                    c => {
                        self.error_expected(c.span, "expected constructor name", &["identifier"]);
                        Name::new("_", Span::point(c.span.start))
                    }
                };
                let mut args = Vec::new();
                while self.at_binder_name() && !self.peek_stopped() {
                    let a = self.bump();
                    args.push(self.name_of(a));
                }
                self.expect("=>");
                let body = self.parse_tactic_seq();
                alts.push(InductionAlt {
                    ctor,
                    args,
                    body,
                    span: self.span_from(b.span.start),
                });
            }
            self.pos_col = saved_pos;
            if alts.is_empty() {
                let t = self.peek();
                self.error_expected(t.span, "expected '|' alternative after 'with'", &["|"]);
            }
        }
        Some(TacticKind::Induction {
            kind,
            targets,
            target_hyps,
            using,
            generalizing,
            alts,
        })
    }

    fn parse_simp(&mut self, name: &str) -> Option<TacticKind> {
        self.bump();
        let only = self.at("only") && !self.peek_stopped() && {
            self.bump();
            true
        };
        if self.at("(") && !self.peek_stopped() {
            return None;
        }
        let mut args = Vec::new();
        if self.at("[") && !self.peek_stopped() {
            let open = self.bump();
            self.with_pos_col(-1, |p| {
                if p.at("]") {
                    return;
                }
                loop {
                    let start = p.peek().span.start;
                    if p.at("*") {
                        let s = p.bump();
                        args.push(SimpArg::Star(s.span));
                    } else if p.at("-") && p.nth(1).kind == TokenKind::Ident {
                        p.bump();
                        let n = p.bump();
                        args.push(SimpArg::Erase(p.name_of(n)));
                    } else {
                        let rev = p.eat("←") || p.eat("<-");
                        let term = p.parse_term();
                        args.push(SimpArg::Lemma {
                            rev,
                            term,
                            span: p.span_from(start),
                        });
                    }
                    if !p.eat(",") {
                        break;
                    }
                }
            });
            self.expect_closer("]", open.span);
        }
        let loc = self.parse_location();
        let mut using = None;
        if self.at("using") && !self.peek_stopped() {
            self.bump();
            using = Some(self.parse_term());
        }
        Some(TacticKind::Simp {
            variant: name.to_string(),
            only,
            args,
            loc,
            using,
        })
    }

    fn parse_location(&mut self) -> Option<Location> {
        if !self.at("at") || self.peek_stopped() {
            return None;
        }
        let start = self.bump().span.start;
        let mut loc = Location {
            hyps: Vec::new(),
            goal: false,
            wildcard: false,
            span: Span::point(start),
        };
        if self.eat("*") {
            loc.wildcard = true;
        } else {
            loop {
                let t = self.peek();
                if self.is_stopped(t) {
                    break;
                }
                if t.kind == TokenKind::Ident {
                    self.bump();
                    loc.hyps.push(self.name_of(t));
                } else if self.tok_is(t, "⊢") {
                    self.bump();
                    loc.goal = true;
                } else {
                    break;
                }
            }
            if loc.hyps.is_empty() && !loc.goal {
                let t = self.peek();
                self.error_expected(
                    t.span,
                    "expected hypothesis or '⊢' after 'at'",
                    &["identifier", "⊢"],
                );
            }
        }
        loc.span = self.span_from(start);
        Some(loc)
    }

    // ------------------------------------------------------------ raw tactics

    fn parse_raw_tactic(&mut self) -> TacticKind {
        let t = self.bump();
        let name = self.text(t).to_string();
        let mut args = Vec::new();
        loop {
            let n = self.peek();
            if self.is_stopped(n)
                || self.is_sync_point(n)
                || self.is_closer(n)
                || self.tok_is(n, ";")
                || self.tok_is(n, "<;>")
                || self.tok_is(n, "then")
                || self.tok_is(n, "else")
                || self.at_by_comma_stop()
            {
                break;
            }
            args.push(self.parse_token_tree());
        }
        TacticKind::Raw { name, args }
    }

    fn delim_of(&self, t: STok) -> Option<Delim> {
        if t.kind != TokenKind::Symbol {
            return None;
        }
        match self.text(t) {
            "(" => Some(Delim::Paren),
            "[" => Some(Delim::Bracket),
            "{" => Some(Delim::Brace),
            "⟨" => Some(Delim::Angle),
            _ => None,
        }
    }

    /// One token, or a bracketed group (layout is ignored inside groups).
    pub(crate) fn parse_token_tree(&mut self) -> TokenTree {
        let t = self.bump();
        let Some(delim) = self.delim_of(t) else {
            return TokenTree::Leaf {
                kind: t.kind,
                text: self.text(t).to_string(),
                span: t.span,
            };
        };
        let mut trees = Vec::new();
        loop {
            let n = self.peek();
            if self.tok_is(n, delim.close()) {
                self.bump();
                break;
            }
            if n.eof
                || self.is_sync_point(n)
                || (self.is_closer(n) && self.delim_of_closer(n) != Some(delim))
            {
                let found = if n.eof {
                    "end of input".to_string()
                } else {
                    format!("'{}'", self.text(n))
                };
                self.error_expected(
                    n.span,
                    &format!(
                        "expected '{}' to close '{}', found {found}",
                        delim.close(),
                        delim.open()
                    ),
                    &[delim.close()],
                );
                break;
            }
            trees.push(self.parse_token_tree());
        }
        TokenTree::Group {
            delim,
            trees,
            span: self.span_from(t.span.start),
        }
    }

    fn delim_of_closer(&self, t: STok) -> Option<Delim> {
        match self.text(t) {
            ")" => Some(Delim::Paren),
            "]" => Some(Delim::Bracket),
            "}" => Some(Delim::Brace),
            "⟩" => Some(Delim::Angle),
            _ => None,
        }
    }
}
