//! Temporary s-expression input format for feeding declarations to the
//! kernel, and a driver that checks files of such declarations.
//!
//! ```text
//! command := (axiom NAME (UPARAM*) TYPE)
//!          | (def NAME (UPARAM*) TYPE VALUE [:abbrev | :opaque])
//!          | (theorem NAME (UPARAM*) TYPE VALUE)
//!          | (opaque NAME (UPARAM*) TYPE VALUE)
//!          | (inductive (UPARAM*) NPARAMS (TYNAME TYPE (CTORNAME CTORTYPE)*)+)
//!          | (import "relative/path.sexp")
//!          | (expect-error CODE command)
//! expr    := SYMBOL | NAME.{L, ...} | (@ NAME L*)
//!          | Prop | Type | (Type L) | (Sort L)
//!          | (fun (x T) ... BODY) | (Pi (x T) ... BODY) | (-> A B ... Z)
//!          | (let (x T V) ... BODY) | (proj STRUCT IDX E)
//!          | NUMBER | "string" | (F A B ...)
//! L       := NUMBER | PARAM | (succ L) | (max L L) | (imax L L) | (+ L NUMBER)
//! ```
//!
//! The `(UPARAM*)` list of axiom/def/theorem/opaque may be omitted when
//! empty. `;` starts a comment. A symbol bound by an enclosing binder is a de
//! Bruijn variable; any other symbol is a constant without universe
//! arguments. `fun`/`λ`, `Pi`/`Π`/`∀`/`forall` and `->`/`→` are synonyms.
//! `_` may name a binder but cannot be referenced. Imports are relative to
//! the importing file and each file is imported at most once.
//! `(expect-error CODE command)` passes iff the command is rejected with
//! `KernelError::code() == CODE` (or `CODE = ReaderError` and the command
//! is malformed); the environment is unchanged either way.

#![forbid(unsafe_code)]

pub mod driver;
pub mod elab;
pub mod parse;

pub use driver::{Driver, ExpectedRejection, Outcome, OutcomeKind, READER_ERROR, Report};
pub use elab::{Command, command, declaration, expr, level};
pub use parse::{Pos, ReaderError, Sexp, SexpKind, parse};

/// Parse and elaborate a single closed expression (for tests and tools).
pub fn read_expr(src: &str) -> Result<kernel::Expr, ReaderError> {
    let s = parse::parse(src)?;
    match s.as_slice() {
        [e] => elab::expr(e),
        _ => Err(ReaderError::new(
            s.get(1).map_or(Pos { line: 1, col: 1 }, |e| e.pos),
            "expected exactly one expression",
        )),
    }
}

/// Parse and elaborate every command of a source text.
pub fn read_commands(src: &str) -> Result<Vec<Command>, ReaderError> {
    parse::parse(src)?.iter().map(elab::command).collect()
}

/// Run `f` on a thread with a 256 MiB stack: the kernel and the reader
/// recurse on the structure of terms.
pub fn with_big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(f)
        .expect("failed to spawn checker thread")
        .join()
        .unwrap_or_else(|p| std::panic::resume_unwind(p))
}

#[cfg(test)]
mod tests;
