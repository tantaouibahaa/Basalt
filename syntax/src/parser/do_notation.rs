//! `do` blocks: layout-based sequences of `do` elements (`let x ← e`,
//! `let x := e`, `x := e`, `return e`, `if`/`unless`/`for`/`match` with
//! nested blocks, and plain terms).

use super::{Parser, STok};
use crate::ast::*;
use crate::lexer::TokenKind;
use crate::span::Span;

impl<'s> Parser<'s> {
    fn starts_do_elem(&mut self, t: STok) -> bool {
        !t.eof && (self.starts_term(t) || self.tok_is(t, "let") || self.tok_is(t, "have"))
    }

    /// Parses a `do` sequence whose first element starts at the next token.
    pub(crate) fn parse_do_seq(&mut self) -> DoSeq {
        let first = self.peek();
        // Like Lean, a block may start on the next line at any column right
        // of the line that introduces it (`| _ => do` / `then do` / `for … do`
        // followed by an indented block), even left of the current position
        // column.
        let intro_indent = self.line_indent_at(self.last_end().saturating_sub(1));
        let limit = self.pos_col.min(intro_indent);
        let stopped = first.eof || (first.first_on_line && (first.col as i64) <= limit);
        if stopped || !self.starts_do_elem(first) || self.is_sync_point(first) {
            let found = if first.eof {
                "end of input".to_string()
            } else {
                format!("'{}'", self.text(first))
            };
            self.error_expected(
                first.span,
                &format!("expected 'do' element, found {found}"),
                &["term"],
            );
            return DoSeq {
                elems: Vec::new(),
                span: Span::point(self.last_end()),
            };
        }
        let col = first.col as i64;
        let saved_forbid = std::mem::replace(&mut self.forbid_do, false);
        let elems = self.with_pos_col(col, |p| {
            let mut v = Vec::new();
            loop {
                let before = p.pos;
                v.push(p.parse_do_elem());
                let n = p.peek();
                if p.tok_is(n, ";") {
                    p.bump();
                    let m = p.peek();
                    if p.starts_do_elem(m) && !(m.first_on_line && (m.col as i64) < col) {
                        continue;
                    }
                    break;
                }
                if n.eof || !n.first_on_line {
                    // Mid-line tokens (`)`, `else`, ...) belong to the enclosing construct.
                    break;
                }
                if (n.col as i64) < col {
                    break;
                }
                if (n.col as i64) == col {
                    if p.starts_do_elem(n) && !p.is_sync_point(n) {
                        if p.pos == before {
                            p.bump();
                        }
                        continue;
                    }
                    break;
                }
                // A deeper line that the element did not absorb.
                if p.is_sync_point(n) {
                    break;
                }
                p.unexpected("in 'do' block");
                p.bump();
                loop {
                    let t = p.peek();
                    if t.eof || p.is_sync_point(t) || (t.first_on_line && (t.col as i64) <= col) {
                        break;
                    }
                    p.skip_token_tree();
                }
                let t = p.peek();
                if t.eof || (t.col as i64) != col || !p.starts_do_elem(t) || p.is_sync_point(t) {
                    break;
                }
            }
            v
        });
        self.forbid_do = saved_forbid;
        let span = self.span_from(first.span.start);
        DoSeq { elems, span }
    }

    fn parse_do_elem(&mut self) -> DoElem {
        let t = self.peek();
        let start = t.span.start;
        if !self.enter() {
            self.skip_token_tree();
            return DoElem {
                kind: DoElemKind::Expr(Term::new(TermKind::Error, self.span_from(start))),
                span: self.span_from(start),
            };
        }
        let kind = self.parse_do_elem_kind(t);
        self.leave();
        DoElem {
            kind,
            span: self.span_from(start),
        }
    }

    fn parse_do_elem_kind(&mut self, t: STok) -> DoElemKind {
        let text = self.text(t);
        let next_stops = |p: &mut Self| {
            let n = p.nth(1);
            n.eof || p.tok_is(n, ";") || n.first_on_line || p.is_closer(n)
        };
        match (t.kind, text) {
            (TokenKind::Keyword, "let") => {
                self.bump();
                if self.at_let_rec() {
                    return DoElemKind::LetRec(self.parse_let_rec_decls(self.pos_col));
                }
                let mutable = self.at("mut") && {
                    let n = self.nth(1);
                    !n.first_on_line && (n.kind == TokenKind::Ident || self.is_opener(n))
                };
                if mutable {
                    self.bump();
                }
                let decl = self.parse_let_decl(false, false);
                if decl.val.is_none()
                    && decl.binders.is_empty()
                    && !matches!(decl.lhs, LetLhs::Anonymous)
                    && (self.at("←") || self.at("<-"))
                    && !self.peek_stopped()
                {
                    self.bump();
                    let val = self.parse_term();
                    let pat = match decl.lhs {
                        LetLhs::Name(n) => {
                            let span = n.span;
                            Term::new(
                                if n.is_hole() {
                                    TermKind::Hole
                                } else {
                                    TermKind::Ident {
                                        name: n,
                                        univs: None,
                                    }
                                },
                                span,
                            )
                        }
                        LetLhs::Pattern(p) => *p,
                        LetLhs::Anonymous => unreachable!(),
                    };
                    return DoElemKind::LetArrow {
                        mutable,
                        pat,
                        ty: decl.ty.map(|t| *t),
                        val,
                    };
                }
                let mut decl = decl;
                if decl.val.is_none() {
                    let n = self.peek();
                    self.error_expected(n.span, "expected ':=' or '←'", &[":=", "←"]);
                    decl.val = Some(Box::new(Term::missing(n.span.start)));
                }
                DoElemKind::Let { mutable, decl }
            }
            (TokenKind::Keyword, "have") => {
                self.bump();
                DoElemKind::Have(self.parse_let_decl(true, true))
            }
            (TokenKind::Keyword, "if") => self.parse_do_if(),
            (TokenKind::Keyword, "match") => {
                self.bump();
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
                    let body = self.parse_do_seq();
                    alts.push(DoAlt {
                        pats,
                        body,
                        span: self.span_from(b.span.start),
                    });
                }
                if alts.is_empty() {
                    let sp = self.peek().span;
                    self.error_expected(sp, "expected match alternative", &["|"]);
                }
                DoElemKind::Match { discrs, alts }
            }
            (TokenKind::Ident, "return") => {
                self.bump();
                let n = self.peek();
                if self.is_stopped(n) || !self.starts_term(n) {
                    DoElemKind::Return(None)
                } else {
                    DoElemKind::Return(Some(self.parse_term()))
                }
            }
            (TokenKind::Ident, "break") if next_stops(self) => {
                self.bump();
                DoElemKind::Break
            }
            (TokenKind::Ident, "continue") if next_stops(self) => {
                self.bump();
                DoElemKind::Continue
            }
            (TokenKind::Ident, "unless") => {
                self.bump();
                let cond = self.parse_term_forbidding_do();
                self.expect("do");
                let body = self.parse_do_seq();
                DoElemKind::Unless { cond, body }
            }
            (TokenKind::Ident, "for") => {
                self.bump();
                let pat = self.parse_term();
                self.expect("in");
                let coll = self.parse_term_forbidding_do();
                self.expect("do");
                let body = self.parse_do_seq();
                DoElemKind::For { pat, coll, body }
            }
            (TokenKind::Ident, _)
                if (self.nth_is(1, ":=") || self.nth_is(1, "←") || self.nth_is(1, "<-"))
                    && !self.nth(1).first_on_line =>
            {
                self.bump();
                let name = self.name_of(t);
                let arrow = !self.at(":=");
                self.bump();
                let val = self.parse_term();
                DoElemKind::Reassign { name, arrow, val }
            }
            _ => DoElemKind::Expr(self.parse_term()),
        }
    }

    fn parse_term_forbidding_do(&mut self) -> Term {
        let saved = std::mem::replace(&mut self.forbid_do, true);
        let t = self.parse_term();
        self.forbid_do = saved;
        t
    }

    /// `if …` element. Its `else` may sit at the element's own column, and
    /// `else if` continues the chain at that column.
    fn parse_do_if(&mut self) -> DoElemKind {
        self.bump();
        let mut hyp = None;
        let mut let_pat = None;
        if self.eat("let") {
            let_pat = Some(self.parse_term());
            self.expect(":=");
        } else if self.at_ident() && self.nth_is(1, ":") {
            let h = self.bump();
            hyp = Some(self.name_of(h));
            self.bump();
        }
        let cond = self.parse_term();
        self.expect("then");
        let then_branch = self.parse_do_seq();
        let e = self.peek();
        let else_ok = self.tok_is(e, "else") && !(e.first_on_line && (e.col as i64) < self.pos_col);
        let else_branch = if else_ok {
            self.bump();
            if self.at("if") && !self.peek().first_on_line {
                let start = self.peek().span.start;
                let inner = if self.enter() {
                    let k = self.parse_do_if();
                    self.leave();
                    k
                } else {
                    DoElemKind::Expr(Term::new(TermKind::Error, self.span_from(start)))
                };
                let span = self.span_from(start);
                Some(DoSeq {
                    elems: vec![DoElem { kind: inner, span }],
                    span,
                })
            } else {
                Some(self.parse_do_seq())
            }
        } else {
            None
        };
        DoElemKind::If {
            hyp,
            let_pat,
            cond,
            then_branch,
            else_branch,
        }
    }
}
