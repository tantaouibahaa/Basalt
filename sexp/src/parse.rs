//! Concrete syntax: characters to s-expressions, with source positions.
//!
//! Lexical rules:
//! - `;` starts a comment running to the end of the line.
//! - `(` and `)` delimit lists.
//! - `"..."` is a string literal (escapes: `\"`, `\\`, `\n`, `\t`).
//! - A token made only of ASCII digits is a number.
//! - Any other run of characters other than whitespace, `(`, `)`, `"`, `;`,
//!   `{`, `}` and `,` is a symbol. A symbol may end in `.{l, ...}`: universe
//!   arguments, each an s-expression (commas and whitespace separate them).

use num_bigint::BigUint;
use std::fmt;

/// A 1-based line:column position (columns count characters).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Pos {
    pub line: u32,
    pub col: u32,
}

impl fmt::Display for Pos {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.line, self.col)
    }
}

/// An error found while reading a file: either a syntax error or a
/// malformed command / expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReaderError {
    pub pos: Pos,
    pub msg: String,
}

impl ReaderError {
    pub fn new(pos: Pos, msg: impl Into<String>) -> ReaderError {
        ReaderError {
            pos,
            msg: msg.into(),
        }
    }
}

impl fmt::Display for ReaderError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.pos, self.msg)
    }
}

impl std::error::Error for ReaderError {}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SexpKind {
    /// A symbol, with universe arguments if written `NAME.{...}`.
    Sym(String, Option<Vec<Sexp>>),
    Num(BigUint),
    Str(String),
    List(Vec<Sexp>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sexp {
    pub kind: SexpKind,
    pub pos: Pos,
}

impl Sexp {
    /// The symbol's text, if this is a symbol without universe arguments.
    pub fn as_plain_sym(&self) -> Option<&str> {
        match &self.kind {
            SexpKind::Sym(s, None) => Some(s),
            _ => None,
        }
    }

    pub fn as_list(&self) -> Option<&[Sexp]> {
        match &self.kind {
            SexpKind::List(v) => Some(v),
            _ => None,
        }
    }
}

/// Parse a whole file into its top-level s-expressions.
pub fn parse(src: &str) -> Result<Vec<Sexp>, ReaderError> {
    let mut p = Parser {
        chars: src.chars().collect(),
        i: 0,
        line: 1,
        col: 1,
    };
    let mut out = Vec::new();
    loop {
        p.skip_ws();
        if p.peek().is_none() {
            return Ok(out);
        }
        out.push(p.sexp()?);
    }
}

struct Parser {
    chars: Vec<char>,
    i: usize,
    line: u32,
    col: u32,
}

fn is_delim(c: char) -> bool {
    c.is_whitespace() || matches!(c, '(' | ')' | '"' | ';' | '{' | '}' | ',')
}

impl Parser {
    fn pos(&self) -> Pos {
        Pos {
            line: self.line,
            col: self.col,
        }
    }

    fn peek(&self) -> Option<char> {
        self.chars.get(self.i).copied()
    }

    fn bump(&mut self) -> Option<char> {
        let c = self.peek()?;
        self.i += 1;
        if c == '\n' {
            self.line += 1;
            self.col = 1;
        } else {
            self.col += 1;
        }
        Some(c)
    }

    /// Skip whitespace and comments (and commas when `commas`).
    fn skip_ws_commas(&mut self, commas: bool) {
        while let Some(c) = self.peek() {
            if c.is_whitespace() || (commas && c == ',') {
                self.bump();
            } else if c == ';' {
                while let Some(c) = self.bump() {
                    if c == '\n' {
                        break;
                    }
                }
            } else {
                break;
            }
        }
    }

    fn skip_ws(&mut self) {
        self.skip_ws_commas(false)
    }

    fn sexp(&mut self) -> Result<Sexp, ReaderError> {
        let pos = self.pos();
        match self.peek() {
            None => Err(ReaderError::new(pos, "unexpected end of input")),
            Some('(') => {
                self.bump();
                let mut items = Vec::new();
                loop {
                    self.skip_ws();
                    match self.peek() {
                        None => return Err(ReaderError::new(pos, "unclosed `(`")),
                        Some(')') => {
                            self.bump();
                            return Ok(Sexp {
                                kind: SexpKind::List(items),
                                pos,
                            });
                        }
                        Some(_) => items.push(self.sexp()?),
                    }
                }
            }
            Some(')') => Err(ReaderError::new(pos, "unexpected `)`")),
            Some('"') => self.string(),
            Some(c) if matches!(c, '{' | '}' | ',') => {
                Err(ReaderError::new(pos, format!("unexpected `{c}`")))
            }
            Some(_) => self.atom(),
        }
    }

    fn string(&mut self) -> Result<Sexp, ReaderError> {
        let pos = self.pos();
        self.bump();
        let mut s = String::new();
        loop {
            let epos = self.pos();
            match self.bump() {
                None => return Err(ReaderError::new(pos, "unterminated string literal")),
                Some('"') => {
                    return Ok(Sexp {
                        kind: SexpKind::Str(s),
                        pos,
                    });
                }
                Some('\\') => match self.bump() {
                    Some('"') => s.push('"'),
                    Some('\\') => s.push('\\'),
                    Some('n') => s.push('\n'),
                    Some('t') => s.push('\t'),
                    Some(c) => {
                        return Err(ReaderError::new(epos, format!("unknown escape `\\{c}`")));
                    }
                    None => return Err(ReaderError::new(pos, "unterminated string literal")),
                },
                Some(c) => s.push(c),
            }
        }
    }

    fn atom(&mut self) -> Result<Sexp, ReaderError> {
        let pos = self.pos();
        let mut s = String::new();
        while let Some(c) = self.peek() {
            if is_delim(c) {
                break;
            }
            s.push(c);
            self.bump();
        }
        if self.peek() == Some('{') {
            let Some(name) = s.strip_suffix('.') else {
                return Err(ReaderError::new(
                    self.pos(),
                    "universe arguments must be written `NAME.{...}`",
                ));
            };
            if name.is_empty() {
                return Err(ReaderError::new(pos, "missing name before `.{`"));
            }
            let name = name.to_string();
            let open = self.pos();
            self.bump();
            let mut levels = Vec::new();
            loop {
                self.skip_ws_commas(true);
                match self.peek() {
                    None => return Err(ReaderError::new(open, "unclosed `{`")),
                    Some('}') => {
                        self.bump();
                        break;
                    }
                    Some(_) => levels.push(self.sexp()?),
                }
            }
            if self.peek().is_some_and(|c| !is_delim(c)) {
                return Err(ReaderError::new(
                    self.pos(),
                    "unexpected characters after universe arguments",
                ));
            }
            return Ok(Sexp {
                kind: SexpKind::Sym(name, Some(levels)),
                pos,
            });
        }
        if s.bytes().all(|b| b.is_ascii_digit()) {
            let n = s
                .parse::<BigUint>()
                .map_err(|e| ReaderError::new(pos, format!("bad number: {e}")))?;
            return Ok(Sexp {
                kind: SexpKind::Num(n),
                pos,
            });
        }
        Ok(Sexp {
            kind: SexpKind::Sym(s, None),
            pos,
        })
    }
}
