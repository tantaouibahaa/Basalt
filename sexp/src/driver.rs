//! Running files of commands against one kernel environment.

use crate::elab::{self, Command};
use crate::parse::{self, Pos, ReaderError};
use kernel::{Declaration, Environment};
use std::collections::HashSet;
use std::fmt;
use std::path::{Path, PathBuf};

/// The `expect-error` code that matches a reader (elaboration) error.
pub const READER_ERROR: &str = "ReaderError";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OutcomeKind {
    /// The declaration was accepted.
    Ok,
    /// An `expect-error` command was rejected with the expected code.
    ExpectedError { code: String },
    /// A command that should have been accepted was rejected (or could
    /// not be read). `code` is the kernel error code or `ReaderError`.
    UnexpectedError { code: String, msg: String },
    /// An `expect-error` command was accepted.
    UnexpectedSuccess { expected: String },
    /// An `expect-error` command was rejected with a different code.
    WrongError {
        expected: String,
        code: String,
        msg: String,
    },
    /// The file could not be read, parsed or imported.
    FileError { msg: String },
}

#[derive(Clone, Debug)]
pub struct Outcome {
    pub file: PathBuf,
    pub pos: Pos,
    /// The declaration's name (for an inductive, its first type).
    pub name: String,
    pub kind: OutcomeKind,
}

impl Outcome {
    pub fn is_expected(&self) -> bool {
        matches!(
            self.kind,
            OutcomeKind::Ok | OutcomeKind::ExpectedError { .. }
        )
    }
}

impl fmt::Display for Outcome {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let loc = format!("{}:{}", self.file.display(), self.pos);
        match &self.kind {
            OutcomeKind::Ok => write!(f, "ok {}", self.name),
            OutcomeKind::ExpectedError { code } => {
                write!(f, "rejected-as-expected {} {code}", self.name)
            }
            OutcomeKind::UnexpectedError { msg, .. } => {
                write!(f, "error {loc}: `{}` rejected: {msg}", self.name)
            }
            OutcomeKind::UnexpectedSuccess { expected } => {
                write!(
                    f,
                    "error {loc}: `{}` accepted, but expected error {expected}",
                    self.name
                )
            }
            OutcomeKind::WrongError { expected, msg, .. } => {
                write!(
                    f,
                    "error {loc}: `{}` expected error {expected}, got {msg}",
                    self.name
                )
            }
            OutcomeKind::FileError { msg } => write!(f, "error {loc}: {msg}"),
        }
    }
}

/// Per-command outcomes of a run, in execution order (imported files'
/// commands appear where the import is).
#[derive(Clone, Debug, Default)]
pub struct Report {
    pub outcomes: Vec<Outcome>,
}

impl Report {
    /// Every command behaved as expected.
    pub fn is_success(&self) -> bool {
        self.outcomes.iter().all(Outcome::is_expected)
    }

    pub fn failures(&self) -> impl Iterator<Item = &Outcome> {
        self.outcomes.iter().filter(|o| !o.is_expected())
    }

    /// Number of `expect-error` commands in `file` (whatever their outcome).
    pub fn expect_error_count(&self, file: &Path) -> usize {
        self.outcomes
            .iter()
            .filter(|o| {
                o.file == file
                    && matches!(
                        o.kind,
                        OutcomeKind::ExpectedError { .. }
                            | OutcomeKind::UnexpectedSuccess { .. }
                            | OutcomeKind::WrongError { .. }
                    )
            })
            .count()
    }
}

/// Executes command files in order against one environment.
#[derive(Default)]
pub struct Driver {
    env: Environment,
    /// Canonical paths of files already run or imported.
    seen: HashSet<PathBuf>,
    /// Declarations accepted so far, in order (for export).
    accepted: Vec<kernel::Declaration>,
    /// Declarations that were rejected as expected, with the number of
    /// accepted declarations preceding them and the expected error code
    /// (for differential testing of other checkers).
    rejections: Vec<ExpectedRejection>,
}

/// A declaration rejected as expected by an `expect-error` command.
#[derive(Clone, Debug)]
pub struct ExpectedRejection {
    /// `accepted()[..prefix]` was the environment it was checked against.
    pub prefix: usize,
    pub decl: kernel::Declaration,
    pub code: String,
}

impl Driver {
    pub fn new() -> Driver {
        Driver::default()
    }

    pub fn env(&self) -> &Environment {
        &self.env
    }

    /// Declarations accepted so far, in the order they were added.
    pub fn accepted(&self) -> &[kernel::Declaration] {
        &self.accepted
    }

    /// Declarations rejected as expected (only kernel rejections, not
    /// reader errors).
    pub fn rejections(&self) -> &[ExpectedRejection] {
        &self.rejections
    }

    /// Run a file. Its imports are resolved relative to it; a file already
    /// run or imported by this driver is not imported again.
    pub fn run_file(&mut self, path: impl AsRef<Path>) -> Report {
        let mut report = Report::default();
        let path = path.as_ref();
        if let Ok(c) = path.canonicalize() {
            self.seen.insert(c);
        }
        self.run_file_into(path, &mut report);
        report
    }

    /// Run source text; `base` is the file name used in reports and the
    /// directory imports are resolved against is its parent.
    pub fn run_source(&mut self, src: &str, base: impl AsRef<Path>) -> Report {
        let mut report = Report::default();
        self.run_source_into(src, base.as_ref(), &mut report);
        report
    }

    fn run_file_into(&mut self, path: &Path, report: &mut Report) {
        match std::fs::read_to_string(path) {
            Ok(src) => self.run_source_into(&src, path, report),
            Err(e) => report.outcomes.push(Outcome {
                file: path.to_path_buf(),
                pos: Pos::default(),
                name: path.display().to_string(),
                kind: OutcomeKind::FileError {
                    msg: format!("cannot read file: {e}"),
                },
            }),
        }
    }

    fn run_source_into(&mut self, src: &str, file: &Path, report: &mut Report) {
        let sexps = match parse::parse(src) {
            Ok(s) => s,
            Err(e) => {
                report.outcomes.push(Outcome {
                    file: file.to_path_buf(),
                    pos: e.pos,
                    name: file.display().to_string(),
                    kind: OutcomeKind::FileError {
                        msg: format!("syntax error: {}", e.msg),
                    },
                });
                return;
            }
        };
        for s in &sexps {
            let mk = |name: String, kind: OutcomeKind| Outcome {
                file: file.to_path_buf(),
                pos: s.pos,
                name,
                kind,
            };
            let cmd = match elab::command(s) {
                Ok(c) => c,
                Err(e) => {
                    report
                        .outcomes
                        .push(mk(elab::guess_name(s), reader_error(&e)));
                    continue;
                }
            };
            match cmd {
                Command::Import(rel) => self.import(file, &rel, s.pos, report),
                Command::Decl(d) => {
                    let name = d.name().to_string();
                    let kind = match self.env.add(d.clone()) {
                        Ok(()) => {
                            self.accepted.push(d);
                            OutcomeKind::Ok
                        }
                        Err(e) => OutcomeKind::UnexpectedError {
                            code: e.code().to_string(),
                            msg: e.to_string(),
                        },
                    };
                    report.outcomes.push(mk(name, kind));
                }
                Command::ExpectError { code, name, inner } => {
                    let (name, res) = match inner {
                        Err(e) => (
                            name,
                            Err((READER_ERROR.to_string(), format!("{READER_ERROR}: {e}"))),
                        ),
                        Ok(d) => {
                            let r = self.try_add(d.clone());
                            if let Err((got, _)) = &r
                                && *got == code
                            {
                                self.rejections.push(ExpectedRejection {
                                    prefix: self.accepted.len(),
                                    decl: d.clone(),
                                    code: code.clone(),
                                });
                            }
                            (d.name().to_string(), r)
                        }
                    };
                    let kind = match res {
                        Ok(()) => OutcomeKind::UnexpectedSuccess { expected: code },
                        Err((got, _)) if got == code => OutcomeKind::ExpectedError { code },
                        Err((got, msg)) => OutcomeKind::WrongError {
                            expected: code,
                            code: got,
                            msg,
                        },
                    };
                    report.outcomes.push(mk(name, kind));
                }
            }
        }
    }

    /// Check a declaration without changing the environment.
    fn try_add(&self, d: Declaration) -> Result<(), (String, String)> {
        let mut scratch = self.env.clone();
        scratch
            .add(d)
            .map_err(|e| (e.code().to_string(), e.to_string()))
    }

    fn import(&mut self, from: &Path, rel: &str, pos: Pos, report: &mut Report) {
        let target = from.parent().unwrap_or(Path::new("")).join(rel);
        let canon = match target.canonicalize() {
            Ok(c) => c,
            Err(e) => {
                report.outcomes.push(Outcome {
                    file: from.to_path_buf(),
                    pos,
                    name: rel.to_string(),
                    kind: OutcomeKind::FileError {
                        msg: format!("cannot import `{}`: {e}", target.display()),
                    },
                });
                return;
            }
        };
        if self.seen.insert(canon) {
            self.run_file_into(&target, report);
        }
    }
}

fn reader_error(e: &ReaderError) -> OutcomeKind {
    OutcomeKind::UnexpectedError {
        code: READER_ERROR.to_string(),
        msg: format!("{READER_ERROR}: {e}"),
    }
}
