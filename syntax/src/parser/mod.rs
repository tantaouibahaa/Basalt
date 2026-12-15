//! Hand-written recursive-descent parser with a Pratt loop for terms.
//!
//! # Layout
//!
//! Like Lean, the parser is column-sensitive. It keeps a *position column*
//! (`pos_col`): a token that is the first on its line and sits at a column
//! `<= pos_col` cannot continue the current term (as an application argument
//! or the right of an operator). Commands set `pos_col = 0`; tactic blocks set
//! it to the block column; `let`/`have` set it to the keyword's column; calc
//! steps and structure fields set it to their own column. `|` alternatives are
//! accepted at any column `>= pos_col`.
//!
//! # Precedence table
//!
//! Precedences follow Lean 4 (`max = 1024`, `arg = 1023`, `lead = 1022`,
//! `min = 10`). For `infixl:p` the node is `p`, lhs `p`, rhs `p+1`; for
//! `infixr:p` lhs `p+1`, rhs `p`; for `infix:p` both sides `p+1`.
//!
//! | prec | operators | assoc |
//! |------|-----------|-------|
//! | max  | application `f x` (function and arguments at max), `.1`/`.f` projections (tighter still) | left |
//! | max  | prefix `¬` (arg 40), `!` (arg 40), `↑` (arg max); postfix `⁻¹` | prefix/postfix |
//! | 100  | `<$>` | right |
//! | 100  | prefix `~~~` (arg 100) | prefix |
//! | 90   | `∘` | right |
//! | 80   | `^` | right |
//! | 75   | prefix `-` (arg 75, so `f -x` is subtraction) | prefix |
//! | 75   | `▸` | right |
//! | 75   | `<<<` `>>>` | left |
//! | 73   | `•` | right |
//! | 70   | `*` `/` `%` `∩` | left |
//! | 70   | `\` | none |
//! | 67   | `::` | right |
//! | 65   | `+` `-` `++` `∪` | left |
//! | 60   | `>>` `<*>` `<*` `*>` `&&&` | left |
//! | 58   | `^^^` | left |
//! | 55   | `>>=` `\|\|\|` | left |
//! | 50   | `=` `≠` `==` `!=` `<` `>` `≤` `≥` `<=` `>=` `⊆` `⊂` `⊇` `⊃` `∣` `≍` | none |
//! | 50   | `∈` `∉` (both sides at 50, as in Lean) | |
//! | 35   | `∧` `/\`, `×` `×'` | right |
//! | 35   | `&&` | left |
//! | 30   | `∨` `\/` `⊕` `⊕'` | right |
//! | 30   | `\|\|` | left |
//! | 25   | `→` `->` (also dependent `(x : A) → B`) | right |
//! | 20   | `↔` `<->` | none |
//! | 20   | `<\|>` | right |
//! | 10   | `<\|` `$` | right |
//! | 10   | `\|>` | left |
//! | 10   | `e \|>.f args` (pipe-projection) | left |
//! | lead | `fun`, `∀`, `∃`, `let`, `have`, `show`, `if`, `match`, `by`, `calc` (extend as far as possible) | |
//!
//! `infixl`/`infixr`/`infix`/`prefix`/`postfix`/`notation` commands add rules
//! to this table (and their atoms to the lexer's symbol table) as they are parsed.
//!
//! # Error recovery
//!
//! The parser never aborts. Missing pieces become `Missing` nodes and
//! unparseable ones `Error` nodes, each with a diagnostic. Unbalanced brackets
//! are resolved by skipping to the matching closer at the same nesting level;
//! junk in a tactic block is skipped up to the next line at or left of the
//! block column; junk at command level is skipped up to the next command
//! keyword that starts a line (normally at column 0).

mod command;
mod do_notation;
mod tactic;
mod term;

use std::collections::HashMap;

use crate::ast::{Module, Name, Term, TermKind};
use crate::lexer::{COMMAND_KEYWORDS, Lexer, SymbolTable, Token, TokenKind};
use crate::span::{Diagnostic, Span};

pub const MAX_PREC: u32 = 1024;
pub const ARG_PREC: u32 = 1023;
pub const LEAD_PREC: u32 = 1022;
pub const MIN_PREC: u32 = 10;

/// Maximum syntactic nesting before the parser gives up on a subtree.
const MAX_DEPTH: u32 = 200;

/// Maximum number of operator applications in one left-associative chain.
const MAX_CHAIN: u32 = 2000;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RuleItem {
    Atom(String),
    Arg(u32),
}

/// A notation rule. Leading rules start with an atom; trailing rules start
/// with an argument (the left operand) followed by an atom.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rule {
    pub prec: u32,
    pub items: Vec<RuleItem>,
    /// Builds an `Arrow` node instead of a `Binop`.
    pub arrow: bool,
}

/// The operator table, keyed by the first atom of each rule.
#[derive(Clone, Debug, Default)]
pub struct OpTable {
    pub leading: HashMap<String, Rule>,
    pub trailing: HashMap<String, Rule>,
    /// Atoms that occur after the first atom of some rule (such as the
    /// closing `‖` of `‖x‖`); they never start an argument.
    pub inner_atoms: std::collections::HashSet<String>,
}

impl OpTable {
    /// Installs a rule under its key atom.
    pub fn insert(&mut self, rule: Rule) {
        let leading = matches!(rule.items.first(), Some(RuleItem::Atom(_)));
        let mut atoms = rule.items.iter().filter_map(|i| match i {
            RuleItem::Atom(a) => Some(a.clone()),
            RuleItem::Arg(_) => None,
        });
        let Some(key) = atoms.next() else { return };
        self.inner_atoms.extend(atoms);
        if leading {
            self.leading.insert(key, rule);
        } else {
            self.trailing.insert(key, rule);
        }
    }

    fn add_trailing(&mut self, tok: &str, prec: u32, lhs: u32, rhs: u32) {
        self.trailing.insert(
            tok.to_string(),
            Rule {
                prec,
                items: vec![
                    RuleItem::Arg(lhs),
                    RuleItem::Atom(tok.to_string()),
                    RuleItem::Arg(rhs),
                ],
                arrow: false,
            },
        );
    }

    pub fn infixl(&mut self, tok: &str, p: u32) {
        self.add_trailing(tok, p, p, p + 1);
    }

    pub fn infixr(&mut self, tok: &str, p: u32) {
        self.add_trailing(tok, p, p + 1, p);
    }

    pub fn infix(&mut self, tok: &str, p: u32) {
        self.add_trailing(tok, p, p + 1, p + 1);
    }

    pub fn prefix(&mut self, tok: &str, prec: u32, arg: u32) {
        self.leading.insert(
            tok.to_string(),
            Rule {
                prec,
                items: vec![RuleItem::Atom(tok.to_string()), RuleItem::Arg(arg)],
                arrow: false,
            },
        );
    }

    pub fn postfix(&mut self, tok: &str, p: u32) {
        self.trailing.insert(
            tok.to_string(),
            Rule {
                prec: p,
                items: vec![RuleItem::Arg(p), RuleItem::Atom(tok.to_string())],
                arrow: false,
            },
        );
    }

    /// Lean's standard operators (see the module documentation).
    pub fn standard() -> OpTable {
        let mut t = OpTable::default();
        for a in ["→", "->"] {
            t.infixr(a, 25);
            t.trailing.get_mut(a).unwrap().arrow = true;
        }
        t.infixr("<|", 10);
        t.infixr("$", 10);
        t.infixl("|>", 10);
        t.infix("↔", 20);
        t.infix("<->", 20);
        // `syntax:20 term:21 " <|> " term:20`
        t.infixr("<|>", 20);
        t.infixr("∨", 30);
        // `infixr:30 " ⊕ " => Sum`, `infixr:30 " ⊕' " => PSum`
        t.infixr("⊕", 30);
        t.infixr("⊕'", 30);
        t.infixr("\\/", 30);
        t.infixl("||", 30);
        t.infixr("∧", 35);
        t.infixr("/\\", 35);
        t.infixr("×", 35);
        t.infixr("×'", 35);
        t.infixl("&&", 35);
        for op in [
            "=", "≠", "==", "!=", "<", ">", "≤", "≥", "<=", ">=", "⊆", "⊂", "⊇", "⊃", "∣", "≍",
        ] {
            t.infix(op, 50);
        }
        // `notation:50 a:50 " ∈ " b:50`
        for op in ["∈", "∉"] {
            t.add_trailing(op, 50, 50, 50);
        }
        t.infixl(">>=", 55);
        t.infixl("|||", 55);
        t.infixl("^^^", 58);
        t.infixl("&&&", 60);
        for op in [">>", "<*>", "<*", "*>"] {
            t.infixl(op, 60);
        }
        for op in ["+", "-", "++", "∪"] {
            t.infixl(op, 65);
        }
        t.infixr("::", 67);
        for op in ["*", "/", "%", "∩"] {
            t.infixl(op, 70);
        }
        t.infix("\\", 70);
        t.infixr("•", 73);
        t.infixl("<<<", 75);
        t.infixl(">>>", 75);
        t.infixr("▸", 75);
        t.infixr("^", 80);
        t.infixr("∘", 90);
        t.infixr("<$>", 100);
        // `notation:max "¬" p:40`, `notation:max "!" b:40`, `prefix:75 "-"`
        // (node and argument at 75), `prefix:100 "~~~"`, `↑` at max.
        t.prefix("¬", MAX_PREC, 40);
        t.prefix("!", MAX_PREC, 40);
        t.prefix("-", 75, 75);
        t.prefix("~~~", 100, 100);
        t.prefix("↑", MAX_PREC, MAX_PREC);
        t.postfix("⁻¹", MAX_PREC);
        // `notation "∅" => EmptyCollection.emptyCollection`
        t.insert(Rule {
            prec: MAX_PREC,
            items: vec![RuleItem::Atom("∅".to_string())],
            arrow: false,
        });
        t
    }
}

/// A significant (non-trivia) token with layout information.
#[derive(Clone, Copy, Debug)]
pub(crate) struct STok {
    pub kind: TokenKind,
    pub span: Span,
    /// 0-based column in characters.
    pub col: u32,
    pub first_on_line: bool,
    pub eof: bool,
}

#[derive(Clone, Copy)]
pub(crate) struct Checkpoint {
    pos: usize,
    diags: usize,
}

pub(crate) struct Parser<'s> {
    src: &'s str,
    syms: SymbolTable,
    ops: OpTable,
    /// Lossless token stream lexed so far.
    tokens: Vec<Token>,
    /// Significant tokens lexed so far, with the index of each in `tokens`.
    sig: Vec<(STok, usize)>,
    lex_pos: usize,
    lex_col: u32,
    newline_pending: bool,
    pos: usize,
    last_end: u32,
    diags: Vec<Diagnostic>,
    lex_diags: Vec<Diagnostic>,
    pub(crate) pos_col: i64,
    depth: u32,
    /// Identifiers that may not start an application argument (contextual
    /// keywords such as `using` while parsing `induction` targets).
    pub(crate) stop_words: &'static [&'static str],
    /// Number of enclosing brackets whose contents are being parsed.
    pub(crate) bracket_depth: u32,
    /// `do` may not start an application argument (Lean's
    /// `withForbidden "do"`, as in `for x in xs do` / `unless c do`).
    pub(crate) forbid_do: bool,
    /// Bracket depth of the innermost `⟨…⟩` / `[…]` item list being parsed.
    pub(crate) comma_item_depth: Option<u32>,
    /// Inside a `by` block that is (the tail of) an item of such a list, at
    /// that list's depth: a `,` there ends the block, as a `⟩` does, rather
    /// than continuing a tactic's comma-separated arguments.
    pub(crate) by_comma_stop: Option<u32>,
}

const OPENERS: &[&str] = &["(", "[", "{", "⟨", "⦃", "‹", "@["];
const CLOSERS: &[&str] = &[")", "]", "}", "⟩", "⦄", "›"];

impl<'s> Parser<'s> {
    pub fn new(src: &'s str) -> Parser<'s> {
        Parser {
            src,
            syms: SymbolTable::standard(),
            ops: OpTable::standard(),
            tokens: Vec::new(),
            sig: Vec::new(),
            lex_pos: 0,
            lex_col: 0,
            newline_pending: true,
            pos: 0,
            last_end: 0,
            diags: Vec::new(),
            lex_diags: Vec::new(),
            pos_col: 0,
            depth: 0,
            stop_words: &[],
            bracket_depth: 0,
            forbid_do: false,
            comma_item_depth: None,
            by_comma_stop: None,
        }
    }

    // ------------------------------------------------------------ tokens

    /// Lexes one more significant token; returns false at end of input.
    fn lex_one(&mut self) -> bool {
        loop {
            let mut lx = Lexer::at(self.src, self.lex_pos);
            let Some(tok) = lx.next_token(&self.syms, &mut self.lex_diags) else {
                return false;
            };
            self.lex_pos = lx.pos();
            let text = tok.span.text(self.src);
            let col = self.lex_col;
            match text.rfind('\n') {
                Some(i) => self.lex_col = text[i + 1..].chars().count() as u32,
                None => self.lex_col += text.chars().count() as u32,
            }
            self.tokens.push(tok);
            if tok.kind.is_trivia() || tok.kind == TokenKind::Error {
                if text.contains('\n') {
                    self.newline_pending = true;
                }
                continue;
            }
            let st = STok {
                kind: tok.kind,
                span: tok.span,
                col,
                first_on_line: self.newline_pending,
                eof: false,
            };
            self.newline_pending = text.contains('\n');
            self.sig.push((st, self.tokens.len() - 1));
            return true;
        }
    }

    fn eof_tok(&self) -> STok {
        STok {
            kind: TokenKind::Whitespace,
            span: Span::point(self.src.len() as u32),
            col: 0,
            first_on_line: true,
            eof: true,
        }
    }

    pub(crate) fn nth(&mut self, n: usize) -> STok {
        while self.sig.len() <= self.pos + n {
            if !self.lex_one() {
                return self.eof_tok();
            }
        }
        self.sig[self.pos + n].0
    }

    pub(crate) fn peek(&mut self) -> STok {
        self.nth(0)
    }

    pub(crate) fn text(&self, t: STok) -> &'s str {
        if t.eof { "" } else { t.span.text(self.src) }
    }

    /// Does token `t` spell `s` (as a symbol, keyword or identifier-like atom)?
    pub(crate) fn tok_is(&self, t: STok, s: &str) -> bool {
        !t.eof
            && matches!(
                t.kind,
                TokenKind::Symbol | TokenKind::Keyword | TokenKind::Ident | TokenKind::HashCommand
            )
            && self.text(t) == s
    }

    pub(crate) fn at(&mut self, s: &str) -> bool {
        let t = self.peek();
        self.tok_is(t, s)
    }

    pub(crate) fn nth_is(&mut self, n: usize, s: &str) -> bool {
        let t = self.nth(n);
        self.tok_is(t, s)
    }

    pub(crate) fn at_eof(&mut self) -> bool {
        self.peek().eof
    }

    pub(crate) fn bump(&mut self) -> STok {
        let t = self.peek();
        if !t.eof {
            self.pos += 1;
            self.last_end = t.span.end;
        }
        t
    }

    pub(crate) fn eat(&mut self, s: &str) -> bool {
        if self.at(s) {
            self.bump();
            true
        } else {
            false
        }
    }

    /// Consumes `s` or reports that it was expected.
    pub(crate) fn expect(&mut self, s: &str) -> bool {
        if self.eat(s) {
            return true;
        }
        let t = self.peek();
        let found = if t.eof {
            "end of input".to_string()
        } else {
            format!("'{}'", self.text(t))
        };
        self.error_expected(t.span, &format!("expected '{s}', found {found}"), &[s]);
        false
    }

    pub(crate) fn last_end(&self) -> u32 {
        self.last_end
    }

    /// Span from `start` to the end of the last consumed token.
    pub(crate) fn span_from(&self, start: u32) -> Span {
        Span::new(start, self.last_end.max(start))
    }

    pub(crate) fn is_stopped(&self, t: STok) -> bool {
        t.eof || (t.first_on_line && (t.col as i64) <= self.pos_col)
    }

    /// Indentation (in characters) of the line containing byte `offset`.
    pub(crate) fn line_indent_at(&self, offset: u32) -> i64 {
        let off = (offset as usize).min(self.src.len());
        let mut start = off;
        while start > 0 && !self.src.is_char_boundary(start) {
            start -= 1;
        }
        let line_start = self.src[..start].rfind('\n').map_or(0, |i| i + 1);
        self.src[line_start..]
            .chars()
            .take_while(|c| *c == ' ' || *c == '\t')
            .count() as i64
    }

    pub(crate) fn peek_stopped(&mut self) -> bool {
        let t = self.peek();
        self.is_stopped(t)
    }

    /// Runs `f` with the position column set to `col`.
    /// A negative column means "inside brackets": layout is ignored, and the
    /// bracket nesting depth is tracked for tactic-block recovery.
    pub(crate) fn with_pos_col<R>(&mut self, col: i64, f: impl FnOnce(&mut Self) -> R) -> R {
        let saved = self.pos_col;
        let saved_forbid = self.forbid_do;
        self.pos_col = col;
        if col < 0 {
            self.bracket_depth += 1;
            self.forbid_do = false;
        }
        let r = f(self);
        if col < 0 {
            self.bracket_depth -= 1;
        }
        self.pos_col = saved;
        self.forbid_do = saved_forbid;
        r
    }

    pub(crate) fn checkpoint(&self) -> Checkpoint {
        Checkpoint {
            pos: self.pos,
            diags: self.diags.len(),
        }
    }

    pub(crate) fn restore(&mut self, cp: Checkpoint) {
        self.pos = cp.pos;
        self.diags.truncate(cp.diags);
        self.last_end = if self.pos == 0 {
            0
        } else {
            self.sig[self.pos - 1].0.span.end
        };
    }

    pub(crate) fn diag_count(&self) -> usize {
        self.diags.len()
    }

    /// Discards lookahead and re-lexes after the symbol table changed.
    pub(crate) fn relex(&mut self) {
        self.sig.truncate(self.pos);
        let (keep_tokens, new_pos) = match self.sig.last() {
            Some(&(st, idx)) => (idx + 1, st.span.end as usize),
            None => (0, 0),
        };
        self.tokens.truncate(keep_tokens);
        self.lex_pos = new_pos;
        self.lex_diags.retain(|d| (d.span.start as usize) < new_pos);
        let line_start = self.src[..new_pos].rfind('\n').map_or(0, |i| i + 1);
        self.lex_col = self.src[line_start..new_pos].chars().count() as u32;
        self.newline_pending = match self.tokens.last() {
            Some(t) => t.span.text(self.src).contains('\n'),
            None => true,
        };
    }

    pub(crate) fn syms_contains(&self, s: &str) -> bool {
        self.syms.contains(s)
    }

    pub(crate) fn add_symbol(&mut self, s: &str) {
        self.syms.insert(s);
    }

    pub(crate) fn ops(&self) -> &OpTable {
        &self.ops
    }

    pub(crate) fn ops_mut(&mut self) -> &mut OpTable {
        &mut self.ops
    }

    // ------------------------------------------------------------ diagnostics

    pub(crate) fn error(&mut self, span: Span, msg: impl Into<String>) {
        self.push_diag(Diagnostic::error(span, msg));
    }

    pub(crate) fn error_expected(&mut self, span: Span, msg: &str, expected: &[&str]) {
        self.push_diag(Diagnostic::error(span, msg).with_expected(expected));
    }

    fn push_diag(&mut self, d: Diagnostic) {
        // One diagnostic per position is enough; cascades add only noise.
        if self
            .diags
            .last()
            .is_some_and(|l| l.span.start == d.span.start)
        {
            return;
        }
        self.diags.push(d);
    }

    pub(crate) fn last_diag_start(&self) -> Option<u32> {
        self.diags.last().map(|d| d.span.start)
    }

    /// Reports an unexpected token at the current position.
    pub(crate) fn unexpected(&mut self, context: &str) {
        let t = self.peek();
        let msg = if t.eof {
            format!("unexpected end of input {context}")
        } else {
            format!("unexpected token '{}' {context}", self.text(t))
        };
        self.error(t.span, msg);
    }

    // ------------------------------------------------------------ recovery

    pub(crate) fn is_command_start(&self, t: STok) -> bool {
        if t.eof {
            return false;
        }
        match t.kind {
            TokenKind::Keyword => COMMAND_KEYWORDS.contains(&self.text(t)),
            TokenKind::HashCommand | TokenKind::DocComment => true,
            TokenKind::Symbol => self.text(t) == "@[",
            _ => false,
        }
    }

    /// Is `t` a synchronization point for command-level recovery?
    pub(crate) fn is_sync_point(&self, t: STok) -> bool {
        t.eof || (t.first_on_line && self.is_command_start(t))
    }

    /// Skips tokens up to the next command that starts a line.
    pub(crate) fn skip_to_command(&mut self) {
        loop {
            let t = self.peek();
            if self.is_sync_point(t) {
                return;
            }
            self.bump();
        }
    }

    pub(crate) fn is_opener(&self, t: STok) -> bool {
        t.kind == TokenKind::Symbol && OPENERS.contains(&self.text(t))
    }

    pub(crate) fn is_closer(&self, t: STok) -> bool {
        t.kind == TokenKind::Symbol && CLOSERS.contains(&self.text(t))
    }

    /// Consumes a balanced token run starting at an opener (or a single token).
    pub(crate) fn skip_token_tree(&mut self) {
        let t = self.bump();
        if !self.is_opener(t) {
            return;
        }
        let mut depth = 1usize;
        while depth > 0 {
            let t = self.peek();
            if self.is_sync_point(t) {
                return;
            }
            self.bump();
            if self.is_opener(t) {
                depth += 1;
            } else if self.is_closer(t) {
                depth -= 1;
            }
        }
    }

    /// Expects closer `close`; on failure skips (balanced) to it, giving up at
    /// a command boundary or at an unmatched closer of an enclosing bracket.
    pub(crate) fn expect_closer(&mut self, close: &str, open_span: Span) -> bool {
        if self.eat(close) {
            return true;
        }
        let t = self.peek();
        let found = if t.eof {
            "end of input".to_string()
        } else {
            format!("'{}'", self.text(t))
        };
        let open_text = open_span.text(self.src).to_string();
        self.error_expected(
            t.span,
            &format!("expected '{close}' to close '{open_text}', found {found}"),
            &[close],
        );
        loop {
            let t = self.peek();
            if self.is_sync_point(t) {
                return false;
            }
            if self.tok_is(t, close) {
                self.bump();
                return true;
            }
            if self.is_closer(t) {
                return false;
            }
            self.skip_token_tree();
        }
    }

    pub(crate) fn enter(&mut self) -> bool {
        if self.depth >= MAX_DEPTH {
            let t = self.peek();
            self.error(t.span, "expression nested too deeply");
            return false;
        }
        self.depth += 1;
        true
    }

    pub(crate) fn leave(&mut self) {
        self.depth -= 1;
    }

    // ------------------------------------------------------------ names

    /// Splits identifier text into components, removing `«»` quotes.
    pub(crate) fn name_of(&self, t: STok) -> Name {
        let text = self.text(t);
        if text == "_" {
            return Name {
                parts: vec!["_".to_string()],
                span: t.span,
            };
        }
        let mut parts = Vec::new();
        let mut cur = String::new();
        let mut quoted = false;
        for c in text.chars() {
            match c {
                '«' if !quoted => quoted = true,
                '»' if quoted => quoted = false,
                '.' if !quoted => parts.push(std::mem::take(&mut cur)),
                c => cur.push(c),
            }
        }
        parts.push(cur);
        Name {
            parts,
            span: t.span,
        }
    }

    /// Parses an identifier, reporting an error if absent.
    pub(crate) fn expect_ident(&mut self, what: &str) -> Option<Name> {
        let t = self.peek();
        if t.kind == TokenKind::Ident && !t.eof {
            self.bump();
            return Some(self.name_of(t));
        }
        let found = if t.eof {
            "end of input".to_string()
        } else {
            format!("'{}'", self.text(t))
        };
        self.error_expected(
            t.span,
            &format!("expected {what}, found {found}"),
            &["identifier"],
        );
        None
    }

    pub(crate) fn at_ident(&mut self) -> bool {
        let t = self.peek();
        !t.eof && t.kind == TokenKind::Ident
    }

    pub(crate) fn finish(mut self) -> (Vec<Token>, Vec<Diagnostic>) {
        while self.lex_one() {}
        let mut diags = self.diags;
        diags.extend(self.lex_diags);
        diags.sort_by_key(|d| (d.span.start, d.span.end));
        (self.tokens, diags)
    }
}

/// Parses a whole file.
pub fn parse_file(src: &str) -> (Module, Vec<Diagnostic>) {
    let (m, _, d) = parse_file_with_tokens(src);
    (m, d)
}

/// Parses a whole file and also returns the lossless token stream (lexed with
/// the operator symbols in effect at each point of the file).
pub fn parse_file_with_tokens(src: &str) -> (Module, Vec<Token>, Vec<Diagnostic>) {
    let mut p = Parser::new(src);
    let commands = p.parse_commands_until_eof();
    let module = Module {
        commands,
        span: Span::new(0, src.len() as u32),
    };
    let (tokens, diags) = p.finish();
    (module, tokens, diags)
}

/// Parses a single term (no layout restrictions at top level).
pub fn parse_term(src: &str) -> (Term, Vec<Diagnostic>) {
    let mut p = Parser::new(src);
    p.pos_col = -1;
    let mut t = p.parse_term();
    if !p.at_eof() {
        p.unexpected("after term");
        let start = p.peek().span.start;
        while !p.at_eof() {
            p.bump();
        }
        if t.kind == TermKind::Missing {
            t = Term::new(TermKind::Error, p.span_from(start));
        }
    }
    let (_, diags) = p.finish();
    (t, diags)
}
