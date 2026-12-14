//! Lean 4-like surface syntax: lexer and parser with source spans and error recovery.
//!
//! Entry points: [`parse_file`] and [`parse_term`]. Both always return a tree
//! (with `Error`/`Missing` nodes where the input is broken) together with the
//! diagnostics. [`printer`] prints trees back as Lean-like text that parses
//! to the same tree.
//!
//! # Supported subset
//!
//! * Commands: `def`, `theorem`, `lemma`, `axiom`, `abbrev`, `opaque`,
//!   `example`, `instance`, `inductive`, `class inductive`, `structure`,
//!   `class`, `namespace`/`section`/`end`, `variable`, `universe`, `open`,
//!   `import`, `set_option`, `attribute`, `#check`/`#eval`/`#reduce`/`#print`,
//!   `mutual … end`, and `notation`/`infix`/`infixl`/`infixr`/`prefix`/`postfix`
//!   (which extend the operator table while parsing). Doc comments, `@[…]`
//!   attributes and `private`/`protected`/`noncomputable`/`partial`/`unsafe`/
//!   `local`/`scoped` modifiers are recorded on declarations.
//! * Signatures: `(x y : A)`, `{x : A}`, `⦃x : A⦄`, `[inst : C α]`, `[C α]`,
//!   bare names, defaults `(x : A := v)`, universe parameters `.{u, v}`; bodies
//!   `:= e`, `| pat => e` equations, `where` fields, trailing `where`
//!   declarations, `termination_by`, `decreasing_by`, `deriving`.
//! * Terms: see [`ast::TermKind`]; operators follow the precedence table in
//!   [`parser`].
//! * Tactics: `by` blocks (layout or `;`), with structured nodes for core
//!   tactics and raw token trees for the rest; see [`ast::TacticKind`].

#![forbid(unsafe_code)]

pub mod ast;
pub mod lexer;
pub mod parser;
pub mod printer;
pub mod span;

pub use ast::*;
pub use lexer::{Token, TokenKind, lex};
pub use parser::{parse_file, parse_file_with_tokens, parse_term};
pub use span::{Diagnostic, LineCol, LineIndex, Severity, Span};
