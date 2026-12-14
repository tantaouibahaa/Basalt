//! Tactics the parser keeps as raw token trees (`intros`, `exists`,
//! `rcases`, `specialize`, …): helpers to split them and to parse the term
//! parts with the term parser.
//!
//! Terms are re-parsed from the token texts placed at their original byte
//! offsets (everything else becomes spaces), so spans in error messages
//! point into the original file. Comments are dropped and user notations
//! declared in the file are not known to this parser (only the standard
//! operator table).

use crate::tacm::err;
use elab::EResult;
use syntax::{Delim, Span, Term, TokenKind, TokenTree};

pub fn tt_span(t: &TokenTree) -> Span {
    match t {
        TokenTree::Leaf { span, .. } | TokenTree::Group { span, .. } => *span,
    }
}

pub fn trees_span(ts: &[TokenTree]) -> Span {
    match (ts.first(), ts.last()) {
        (Some(a), Some(b)) => tt_span(a).to(tt_span(b)),
        _ => Span::default(),
    }
}

/// The leaf's text, if `t` is a leaf.
pub fn leaf(t: &TokenTree) -> Option<&str> {
    match t {
        TokenTree::Leaf { text, .. } => Some(text),
        _ => None,
    }
}

pub fn is_ident(t: &TokenTree) -> bool {
    matches!(t, TokenTree::Leaf { kind: TokenKind::Ident, .. })
}

pub fn is_leaf(t: &TokenTree, s: &str) -> bool {
    leaf(t) == Some(s)
}

fn write_tree(buf: &mut Vec<u8>, t: &TokenTree) {
    match t {
        TokenTree::Leaf { text, span, .. } => put(buf, span.start as usize, text),
        TokenTree::Group { delim, trees, span } => {
            put(buf, span.start as usize, delim.open());
            for t in trees {
                write_tree(buf, t);
            }
            let close = delim.close();
            let end = span.end as usize;
            if end >= close.len() {
                put(buf, end - close.len(), close);
            }
        }
    }
}

fn put(buf: &mut Vec<u8>, at: usize, s: &str) {
    if buf.len() < at + s.len() {
        buf.resize(at + s.len(), b' ');
    }
    buf[at..at + s.len()].copy_from_slice(s.as_bytes());
}

/// Source text of `ts`, with every token at its original offset.
pub fn trees_text(ts: &[TokenTree]) -> String {
    let mut buf = Vec::new();
    for t in ts {
        write_tree(&mut buf, t);
    }
    // Delimiters/tokens are valid UTF-8 slices placed at their own offsets;
    // a malformed group (missing closer) could overlap, so be lenient.
    String::from_utf8_lossy(&buf).into_owned()
}

/// Parse `ts` as one term.
pub fn parse_term(ts: &[TokenTree]) -> EResult<Term> {
    if ts.is_empty() {
        return err(Span::default(), "expected a term");
    }
    let text = trees_text(ts);
    let (t, diags) = syntax::parse_term(&text);
    if let Some(d) = diags.iter().find(|d| d.severity == syntax::Severity::Error) {
        return err(d.span, d.message.clone());
    }
    Ok(t)
}

/// Split at top-level leaves equal to `sep`.
pub fn split<'t>(ts: &'t [TokenTree], sep: &str) -> Vec<&'t [TokenTree]> {
    let mut out = Vec::new();
    let mut start = 0;
    for (i, t) in ts.iter().enumerate() {
        if is_leaf(t, sep) {
            out.push(&ts[start..i]);
            start = i + 1;
        }
    }
    out.push(&ts[start..]);
    out
}

/// Position of the first top-level leaf equal to `kw`.
pub fn find(ts: &[TokenTree], kw: &str) -> Option<usize> {
    ts.iter().position(|t| is_leaf(t, kw))
}

/// Parse a list of binder names (`x`, `_`).
pub fn names(ts: &[TokenTree]) -> EResult<Vec<Option<String>>> {
    let mut out = Vec::new();
    for t in ts {
        match leaf(t) {
            Some("_") => out.push(None),
            Some(s) if is_ident(t) => out.push(Some(s.to_string())),
            _ => return err(tt_span(t), "expected a name"),
        }
    }
    Ok(out)
}

/// `rcases` patterns.
#[derive(Clone, Debug)]
pub enum RPat {
    /// A name (`None` for `_`: an inaccessible name).
    Name(Option<String>, Span),
    /// `-`: clear.
    Clear(Span),
    /// `rfl`: substitute.
    Rfl(Span),
    /// `⟨p₁, …, pₙ⟩`
    Tuple(Vec<RPat>, Span),
    /// `p₁ | … | pₙ`
    Alts(Vec<RPat>, Span),
}

impl RPat {
    pub fn span(&self) -> Span {
        match self {
            RPat::Name(_, s) | RPat::Clear(s) | RPat::Rfl(s) | RPat::Tuple(_, s) | RPat::Alts(_, s) => *s,
        }
    }
}

/// Parse an `rcases` pattern from token trees.
pub fn parse_rpat(ts: &[TokenTree]) -> EResult<RPat> {
    let alts = split(ts, "|");
    if alts.len() > 1 {
        let mut v = Vec::new();
        for a in alts {
            v.push(parse_rpat1(a)?);
        }
        return Ok(RPat::Alts(v, trees_span(ts)));
    }
    parse_rpat1(ts)
}

fn parse_rpat1(ts: &[TokenTree]) -> EResult<RPat> {
    // `pat : ty` annotations are ignored (the type is not checked).
    let ts = match find(ts, ":") {
        Some(i) => &ts[..i],
        None => ts,
    };
    if ts.len() != 1 {
        return err(trees_span(ts), "expected an rcases pattern");
    }
    let t = &ts[0];
    let sp = tt_span(t);
    match t {
        TokenTree::Group { delim: Delim::Angle, trees, .. } => {
            let mut v = Vec::new();
            if !trees.is_empty() {
                for p in split(trees, ",") {
                    v.push(parse_rpat(p)?);
                }
            }
            Ok(RPat::Tuple(v, sp))
        }
        TokenTree::Group { delim: Delim::Paren, trees, .. } => parse_rpat(trees),
        TokenTree::Leaf { text, .. } if text == "_" => Ok(RPat::Name(None, sp)),
        TokenTree::Leaf { text, .. } if text == "-" => Ok(RPat::Clear(sp)),
        TokenTree::Leaf { text, .. } if text == "rfl" => Ok(RPat::Rfl(sp)),
        TokenTree::Leaf { kind: TokenKind::Ident, text, .. } => Ok(RPat::Name(Some(text.clone()), sp)),
        _ => err(sp, "expected an rcases pattern"),
    }
}

/// Convert a term (from `obtain pat := …`, `intro ⟨a, b⟩`) to a pattern.
pub fn term_to_rpat(t: &Term) -> EResult<RPat> {
    use syntax::TermKind;
    match &t.kind {
        TermKind::Ident { name, univs: None } if name.parts.len() == 1 => {
            if name.parts[0] == "rfl" {
                Ok(RPat::Rfl(t.span))
            } else {
                Ok(RPat::Name(Some(name.parts[0].clone()), t.span))
            }
        }
        TermKind::Hole => Ok(RPat::Name(None, t.span)),
        TermKind::AnonCtor(xs) => Ok(RPat::Tuple(xs.iter().map(term_to_rpat).collect::<EResult<Vec<_>>>()?, t.span)),
        TermKind::Paren(x) => term_to_rpat(x),
        TermKind::Ascription { term, .. } => term_to_rpat(term),
        TermKind::Prefix { op, .. } if op == "-" => Ok(RPat::Clear(t.span)),
        _ => err(t.span, "unsupported pattern"),
    }
}
