//! Front-end diagnostics: errors and informational messages with source
//! spans.

use std::fmt;
use syntax::{LineIndex, Span};

/// An elaboration error at a source span.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ElabError {
    pub span: Span,
    pub msg: String,
}

impl ElabError {
    pub fn new(span: Span, msg: impl Into<String>) -> ElabError {
        ElabError { span, msg: msg.into() }
    }
}

impl fmt::Display for ElabError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.msg)
    }
}

pub type EResult<T> = Result<T, ElabError>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Severity {
    Error,
    Info,
}

/// A message produced while processing a file (errors, and the output of
/// `#check` / `#reduce`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Message {
    pub severity: Severity,
    pub span: Span,
    pub text: String,
}

impl Message {
    pub fn error(span: Span, text: impl Into<String>) -> Message {
        Message { severity: Severity::Error, span, text: text.into() }
    }
    pub fn info(span: Span, text: impl Into<String>) -> Message {
        Message { severity: Severity::Info, span, text: text.into() }
    }
    pub fn is_error(&self) -> bool {
        self.severity == Severity::Error
    }
    /// `line:col: message` (errors) or `line:col: info: message`.
    pub fn render(&self, index: &LineIndex) -> String {
        let lc = index.line_col(self.span.start);
        match self.severity {
            Severity::Error => format!("{lc}: {}", self.text),
            Severity::Info => format!("{lc}: info: {}", self.text),
        }
    }
}
