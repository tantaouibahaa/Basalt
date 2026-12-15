//! A lossless lexer: every byte of the input belongs to exactly one token,
//! including whitespace and comments ("trivia").
//!
//! Symbols are matched longest-first against a [`SymbolTable`] that the parser
//! extends at parse time when it meets `infixl`/`notation`/... commands.

use std::collections::HashSet;

use crate::span::{Diagnostic, Span};

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum TokenKind {
    /// Spaces, tabs and newlines.
    Whitespace,
    /// `-- ...` up to (not including) the newline.
    LineComment,
    /// `/- ... -/` (nested) and `/-! ... -/`.
    BlockComment,
    /// `/-- ... -/`; significant to the parser (attached to declarations).
    DocComment,
    /// Possibly dotted identifier, e.g. `Nat.succ`, `«weird name».x`, `h₁'`.
    Ident,
    /// A reserved word such as `def`, `fun`, `Type`.
    Keyword,
    /// Punctuation or operator from the symbol table.
    Symbol,
    /// Decimal, `0x`, `0b` or `0o` natural number literal, possibly with `_`
    /// digit separators (kept in the token text).
    Number,
    /// String literal including its quotes.
    Str,
    /// Character literal including its quotes.
    Char,
    /// `#check`, `#eval`, ...
    HashCommand,
    /// A character that starts no token, or a malformed literal.
    Error,
}

impl TokenKind {
    pub fn is_trivia(self) -> bool {
        matches!(
            self,
            TokenKind::Whitespace | TokenKind::LineComment | TokenKind::BlockComment
        )
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

/// Reserved words. Tactic names (`intro`, `exact`, `simp`, ...) and
/// contextual words (`at`, `only`, `using`, `generalizing`) are plain identifiers.
pub const KEYWORDS: &[&str] = &[
    "def",
    "theorem",
    "lemma",
    "axiom",
    "abbrev",
    "opaque",
    "example",
    "inductive",
    "structure",
    "class",
    "instance",
    "namespace",
    "section",
    "end",
    "variable",
    "include",
    "omit",
    "universe",
    "open",
    "set_option",
    "import",
    "mutual",
    "notation",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
    "attribute",
    "private",
    "protected",
    "noncomputable",
    "partial",
    "unsafe",
    "local",
    "scoped",
    "fun",
    "let",
    "have",
    "show",
    "from",
    "if",
    "then",
    "else",
    "match",
    "with",
    "by",
    "calc",
    "do",
    "where",
    "extends",
    "deriving",
    "termination_by",
    "decreasing_by",
    "Type",
    "Sort",
    "Prop",
    "sorry",
    "forall",
    "in",
    "export",
    "macro",
    "macro_rules",
    "syntax",
    "elab",
    "elab_rules",
    "declare_syntax_cat",
];

/// Keywords that begin a command.
pub const COMMAND_KEYWORDS: &[&str] = &[
    "def",
    "theorem",
    "lemma",
    "axiom",
    "abbrev",
    "opaque",
    "example",
    "inductive",
    "structure",
    "class",
    "instance",
    "namespace",
    "section",
    "end",
    "variable",
    "include",
    "omit",
    "universe",
    "open",
    "set_option",
    "import",
    "mutual",
    "notation",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
    "attribute",
    "private",
    "protected",
    "noncomputable",
    "partial",
    "unsafe",
    "local",
    "scoped",
    "export",
    "macro",
    "macro_rules",
    "syntax",
    "elab",
    "elab_rules",
    "declare_syntax_cat",
];

/// Does `rest` (the text right after a newline) start a new command?
/// Used to cut off string literals that were obviously left unterminated.
fn starts_command_line(rest: &str) -> bool {
    if rest.starts_with("/--") || rest.starts_with("@[") {
        return true;
    }
    if let Some(r) = rest.strip_prefix('#') {
        return r.starts_with(|c: char| c.is_ascii_alphabetic());
    }
    let word: String = rest.chars().take_while(|c| is_id_rest(*c)).collect();
    COMMAND_KEYWORDS.contains(&word.as_str()) && rest[word.len()..].starts_with([' ', '\n'])
}

pub fn is_keyword(s: &str) -> bool {
    KEYWORDS.contains(&s)
}

/// Fixed punctuation plus Lean's standard operator tokens.
pub const STANDARD_SYMBOLS: &[&str] = &[
    "(", ")", "[", "]", "{", "}", "⟨", "⟩", "⦃", "⦄", "‹", "›", ",", ";", ":", ":=", "::", "=>",
    "↦", "->", "→", "<-", "←", "|", ".", "@", "@[", "#", "?", "·", "!", "⊢", "*", "^", "+", "-",
    "/", "%", "=", "==", "!=", "≠", "<", ">", "<=", ">=", "≤", "≥", "∧", "∨", "¬", "↔", "<->", "∘",
    "++", "<|>", ">>=", ">>", "<$>", "<*>", "$", "<|", "|>", "|>.", "<;>", "▸", "×", "∣", "∈", "∉",
    "⊆", "∪", "∩", "\\", "&&", "||", "↑", "∀", "∃", "Π", "Σ", "λ", "//", "_", "⁻¹", "`", "Σ'",
    "\\/", "/\\", "×'", "⊂", "⊇", "⊃", "≍", "|||", "^^^", "&&&", "<*", "*>", "•", "<<<", ">>>",
    "~~~", "∅", "⊕", "⊕'",
];

/// The set of symbol tokens, matched longest-first.
#[derive(Clone, Debug)]
pub struct SymbolTable {
    syms: HashSet<String>,
    max_chars: usize,
}

impl SymbolTable {
    pub fn standard() -> SymbolTable {
        let mut t = SymbolTable {
            syms: HashSet::new(),
            max_chars: 1,
        };
        for s in STANDARD_SYMBOLS {
            t.insert(s);
        }
        t
    }

    /// Adds a symbol. Empty strings and strings containing whitespace are ignored.
    pub fn insert(&mut self, s: &str) {
        if s.is_empty() || s.chars().any(char::is_whitespace) {
            return;
        }
        self.max_chars = self.max_chars.max(s.chars().count());
        self.syms.insert(s.to_string());
    }

    pub fn contains(&self, s: &str) -> bool {
        self.syms.contains(s)
    }
}

impl Default for SymbolTable {
    fn default() -> Self {
        SymbolTable::standard()
    }
}

pub fn is_id_start(c: char) -> bool {
    (c.is_alphabetic() || c == '_') && !matches!(c, 'λ' | 'Π' | 'Σ')
}

pub fn is_id_rest(c: char) -> bool {
    (c.is_alphanumeric() || matches!(c, '_' | '\'' | '!' | '?')) && !matches!(c, 'λ' | 'Π' | 'Σ')
}

/// Is `s` an identifier that can be printed without `«»` quotes?
pub fn is_plain_ident_part(s: &str) -> bool {
    let mut cs = s.chars();
    match cs.next() {
        Some(c) if is_id_start(c) => {}
        _ => return false,
    }
    if s == "_" {
        return false;
    }
    cs.all(is_id_rest)
}

/// Incremental lexer over a source string.
pub struct Lexer<'a> {
    src: &'a str,
    pos: usize,
}

impl<'a> Lexer<'a> {
    pub fn new(src: &'a str) -> Lexer<'a> {
        Lexer { src, pos: 0 }
    }

    /// A lexer positioned at byte offset `pos` (must be a char boundary).
    pub fn at(src: &'a str, pos: usize) -> Lexer<'a> {
        Lexer { src, pos }
    }

    pub fn pos(&self) -> usize {
        self.pos
    }

    fn rest(&self) -> &'a str {
        &self.src[self.pos..]
    }

    fn peek_char(&self) -> Option<char> {
        self.rest().chars().next()
    }

    fn peek_nth(&self, n: usize) -> Option<char> {
        self.rest().chars().nth(n)
    }

    fn bump(&mut self) -> Option<char> {
        let c = self.peek_char()?;
        self.pos += c.len_utf8();
        Some(c)
    }

    fn tok(&self, kind: TokenKind, start: usize) -> Token {
        Token {
            kind,
            span: Span::new(start as u32, self.pos as u32),
        }
    }

    /// Lexes the next token, or `None` at end of input.
    pub fn next_token(&mut self, syms: &SymbolTable, diags: &mut Vec<Diagnostic>) -> Option<Token> {
        let start = self.pos;
        let c = self.peek_char()?;
        if c.is_whitespace() {
            while matches!(self.peek_char(), Some(c) if c.is_whitespace()) {
                self.bump();
            }
            return Some(self.tok(TokenKind::Whitespace, start));
        }
        let rest = self.rest();
        if rest.starts_with("--") {
            while matches!(self.peek_char(), Some(c) if c != '\n') {
                self.bump();
            }
            return Some(self.tok(TokenKind::LineComment, start));
        }
        if rest.starts_with("/-") {
            let doc = rest.starts_with("/--") && !rest.starts_with("/--/");
            self.pos += 2;
            let mut depth = 1usize;
            loop {
                let r = self.rest();
                if r.is_empty() {
                    diags.push(Diagnostic::error(
                        Span::new(start as u32, start as u32 + 2),
                        "unterminated comment",
                    ));
                    break;
                }
                if r.starts_with("-/") {
                    self.pos += 2;
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                } else if r.starts_with("/-") {
                    self.pos += 2;
                    depth += 1;
                } else {
                    self.bump();
                }
            }
            let kind = if doc {
                TokenKind::DocComment
            } else {
                TokenKind::BlockComment
            };
            return Some(self.tok(kind, start));
        }
        if c == '"' {
            return Some(self.lex_string(start, diags));
        }
        if c == '\'' {
            return Some(self.lex_char(start, diags));
        }
        if c.is_ascii_digit() {
            return Some(self.lex_number(start, diags));
        }
        if c == '#' && matches!(self.peek_nth(1), Some(d) if d.is_ascii_alphabetic()) {
            self.bump();
            while matches!(self.peek_char(), Some(c) if is_id_rest(c)) {
                self.bump();
            }
            return Some(self.tok(TokenKind::HashCommand, start));
        }
        let starts_ident = c == '«'
            || (is_id_start(c)
                && (c != '_' || matches!(self.peek_nth(1), Some(d) if is_id_rest(d))));
        if starts_ident {
            return Some(self.lex_ident(start, diags));
        }
        // Symbols: longest match.
        let mut ends = Vec::with_capacity(syms.max_chars);
        for (i, ch) in rest.char_indices().take(syms.max_chars) {
            ends.push(i + ch.len_utf8());
        }
        for &e in ends.iter().rev() {
            if syms.contains(&rest[..e]) {
                self.pos += e;
                return Some(self.tok(TokenKind::Symbol, start));
            }
        }
        self.bump();
        let t = self.tok(TokenKind::Error, start);
        diags.push(Diagnostic::error(
            t.span,
            format!("unexpected character '{c}'"),
        ));
        Some(t)
    }

    fn lex_ident(&mut self, start: usize, diags: &mut Vec<Diagnostic>) -> Token {
        loop {
            // One component.
            if self.peek_char() == Some('«') {
                let part_start = self.pos;
                self.bump();
                loop {
                    match self.peek_char() {
                        Some('»') => {
                            self.bump();
                            break;
                        }
                        Some('\n') | None => {
                            diags.push(Diagnostic::error(
                                Span::new(part_start as u32, self.pos as u32),
                                "unterminated quoted identifier",
                            ));
                            break;
                        }
                        Some(_) => {
                            self.bump();
                        }
                    }
                }
            } else {
                self.bump();
                while matches!(self.peek_char(), Some(c) if is_id_rest(c)) {
                    self.bump();
                }
            }
            // A dot continues the name only if an identifier part follows immediately.
            if self.peek_char() == Some('.') {
                match self.peek_nth(1) {
                    Some('«') => {
                        self.bump();
                        continue;
                    }
                    Some(c) if is_id_start(c) => {
                        if c == '_' && !matches!(self.peek_nth(2), Some(d) if is_id_rest(d)) {
                            break;
                        }
                        self.bump();
                        continue;
                    }
                    _ => {}
                }
            }
            break;
        }
        // Lean's `no_implicit_lambda% t`.
        if &self.src[start..self.pos] == "no_implicit_lambda" && self.peek_char() == Some('%') {
            self.bump();
            return self.tok(TokenKind::Keyword, start);
        }
        let text = &self.src[start..self.pos];
        let kind = if is_keyword(text) {
            TokenKind::Keyword
        } else {
            TokenKind::Ident
        };
        self.tok(kind, start)
    }

    fn lex_number(&mut self, start: usize, diags: &mut Vec<Diagnostic>) -> Token {
        let rest = self.rest();
        let radix_prefix = ["0x", "0X", "0b", "0B", "0o", "0O"]
            .iter()
            .find(|p| rest.starts_with(**p));
        if let Some(p) = radix_prefix {
            self.pos += 2;
            let radix = match p.as_bytes()[1].to_ascii_lowercase() {
                b'x' => 16,
                b'b' => 2,
                _ => 8,
            };
            let digits_start = self.pos;
            self.lex_digits(radix);
            if self.pos == digits_start {
                diags.push(Diagnostic::error(
                    Span::new(start as u32, self.pos as u32),
                    "missing digits after numeric prefix",
                ));
                return self.tok(TokenKind::Error, start);
            }
        } else {
            self.lex_digits(10);
        }
        self.tok(TokenKind::Number, start)
    }

    /// Digits of `radix`, with single `_` separators between digits
    /// (`1_000_000`, `0xff_ff`). A `_` not followed by a digit ends the numeral.
    fn lex_digits(&mut self, radix: u32) {
        let mut seen_digit = false;
        loop {
            match self.peek_char() {
                Some(c) if c.is_digit(radix) => {
                    seen_digit = true;
                    self.bump();
                }
                Some('_')
                    if seen_digit && matches!(self.peek_nth(1), Some(d) if d.is_digit(radix)) =>
                {
                    self.bump();
                }
                _ => return,
            }
        }
    }

    /// Lexes an escape sequence after the backslash has been consumed.
    fn lex_escape(&mut self, esc_start: usize, diags: &mut Vec<Diagnostic>) {
        match self.bump() {
            Some('\\' | '"' | '\'' | 'n' | 't' | 'r' | '0') => {}
            Some('x') => self.lex_hex_digits(2, esc_start, diags),
            Some('u') => self.lex_hex_digits(4, esc_start, diags),
            Some('\n') => {
                while matches!(self.peek_char(), Some(c) if c.is_whitespace()) {
                    self.bump();
                }
            }
            Some(c) => diags.push(Diagnostic::error(
                Span::new(esc_start as u32, self.pos as u32),
                format!("invalid escape sequence '\\{c}'"),
            )),
            None => {}
        }
    }

    fn lex_hex_digits(&mut self, n: usize, esc_start: usize, diags: &mut Vec<Diagnostic>) {
        for _ in 0..n {
            match self.peek_char() {
                Some(c) if c.is_ascii_hexdigit() => {
                    self.bump();
                }
                _ => {
                    diags.push(Diagnostic::error(
                        Span::new(esc_start as u32, self.pos as u32),
                        "invalid hexadecimal escape sequence",
                    ));
                    return;
                }
            }
        }
    }

    fn lex_string(&mut self, start: usize, diags: &mut Vec<Diagnostic>) -> Token {
        self.bump();
        loop {
            match self.peek_char() {
                Some('\n') if starts_command_line(&self.src[self.pos + 1..]) => {
                    // A command keyword at the start of a line inside a string:
                    // the string was almost certainly left unterminated.
                    diags.push(Diagnostic::error(
                        Span::new(start as u32, start as u32 + 1),
                        "unterminated string literal",
                    ));
                    diags.retain(|d| (d.span.start as usize) < self.pos);
                    return self.tok(TokenKind::Error, start);
                }
                None => {
                    // Unterminated: report it, and end the token at the end of the
                    // opening line so that the rest of the file still parses.
                    diags.push(Diagnostic::error(
                        Span::new(start as u32, start as u32 + 1),
                        "unterminated string literal",
                    ));
                    let line_end = self.src[start..]
                        .find('\n')
                        .map_or(self.src.len(), |i| start + i);
                    self.pos = line_end;
                    // Drop diagnostics for escapes beyond the truncation point.
                    diags.retain(|d| (d.span.start as usize) < line_end);
                    return self.tok(TokenKind::Error, start);
                }
                Some('"') => {
                    self.bump();
                    return self.tok(TokenKind::Str, start);
                }
                Some('\\') => {
                    let esc_start = self.pos;
                    self.bump();
                    self.lex_escape(esc_start, diags);
                }
                Some(_) => {
                    self.bump();
                }
            }
        }
    }

    fn lex_char(&mut self, start: usize, diags: &mut Vec<Diagnostic>) -> Token {
        self.bump();
        match self.peek_char() {
            Some('\\') => {
                let esc_start = self.pos;
                self.bump();
                self.lex_escape(esc_start, diags);
            }
            Some(c) if c != '\n' && c != '\'' => {
                self.bump();
            }
            _ => {
                diags.push(Diagnostic::error(
                    Span::new(start as u32, self.pos as u32),
                    "malformed character literal",
                ));
                return self.tok(TokenKind::Error, start);
            }
        }
        if self.peek_char() == Some('\'') {
            self.bump();
            self.tok(TokenKind::Char, start)
        } else {
            diags.push(Diagnostic::error(
                Span::new(start as u32, self.pos as u32),
                "unterminated character literal",
            ));
            self.tok(TokenKind::Error, start)
        }
    }
}

/// Lexes the whole input with the standard symbol table. The spans of the
/// returned tokens tile the input exactly.
pub fn lex(src: &str) -> (Vec<Token>, Vec<Diagnostic>) {
    let syms = SymbolTable::standard();
    let mut diags = Vec::new();
    let mut lx = Lexer::new(src);
    let mut out = Vec::new();
    while let Some(t) = lx.next_token(&syms, &mut diags) {
        out.push(t);
    }
    (out, diags)
}

/// Decodes the contents of a string literal token (with quotes). Invalid
/// escapes are dropped (the lexer has already reported them).
pub fn unescape_string(text: &str) -> String {
    let inner = text.strip_prefix('"').unwrap_or(text);
    let inner = inner.strip_suffix('"').unwrap_or(inner);
    unescape(inner)
}

/// Decodes a character literal token (with quotes).
pub fn unescape_char(text: &str) -> char {
    let inner = text.strip_prefix('\'').unwrap_or(text);
    let inner = inner.strip_suffix('\'').unwrap_or(inner);
    unescape(inner).chars().next().unwrap_or('\0')
}

fn unescape(s: &str) -> String {
    let mut out = String::new();
    let mut cs = s.chars().peekable();
    while let Some(c) = cs.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match cs.next() {
            Some('n') => out.push('\n'),
            Some('t') => out.push('\t'),
            Some('r') => out.push('\r'),
            Some('0') => out.push('\0'),
            Some(c @ ('\\' | '"' | '\'')) => out.push(c),
            Some(k @ ('x' | 'u')) => {
                let n = if k == 'x' { 2 } else { 4 };
                let mut v = 0u32;
                for _ in 0..n {
                    match cs.peek().and_then(|c| c.to_digit(16)) {
                        Some(d) => {
                            v = v * 16 + d;
                            cs.next();
                        }
                        None => break,
                    }
                }
                if let Some(ch) = char::from_u32(v) {
                    out.push(ch);
                }
            }
            Some('\n') => {
                while matches!(cs.peek(), Some(c) if c.is_whitespace()) {
                    cs.next();
                }
            }
            _ => {}
        }
    }
    out
}

/// Escapes a string for printing as a literal (without quotes).
pub fn escape(s: &str, quote: char) -> String {
    let mut out = String::new();
    for c in s.chars() {
        match c {
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            '\0' => out.push_str("\\0"),
            '\\' => out.push_str("\\\\"),
            c if c == quote => {
                out.push('\\');
                out.push(c);
            }
            c if c.is_control() => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

/// The value of a numeral token (`42`, `1_000`, `0xff`, `0b101`, `0o17`),
/// or `None` if it is malformed or does not fit in a `u64`.
pub fn numeral_value(text: &str) -> Option<u64> {
    let digits: String = text.chars().filter(|c| *c != '_').collect();
    let (body, radix) = match digits.get(..2) {
        Some("0x" | "0X") => (&digits[2..], 16),
        Some("0b" | "0B") => (&digits[2..], 2),
        Some("0o" | "0O") => (&digits[2..], 8),
        _ => (&digits[..], 10),
    };
    if body.is_empty() {
        return None;
    }
    u64::from_str_radix(body, radix).ok()
}
