//! An independently written minimal checker that reads the export format
//! (EXPORT.md). It must reach the same verdict as `kernel` on every input.
//!
//! Design (deliberately unlike the main kernel): terms are pure de Bruijn
//! with an explicit typing context instead of free variables; binder names
//! and infos are dropped at parse time; types, weak head normal forms and
//! the pairs found definitionally equal (no union-find, no failures) are
//! cached per scope: those of closed terms in every context, the others
//! only in the context they were computed in (`tc`, DESIGN.md §7a);
//! constructions of recursors use de Bruijn-level remapping instead of
//! abstraction over locals; universe
//! levels use a zero-set/monotonicity decision procedure. Lazy delta unfolds
//! by the exported reducibility hints (abbreviations first, then regular
//! definitions by computed height, opaque-hinted ones last, as in Lean);
//! hints only order unfolding, never decide it. When the same-head shortcut
//! of lazy delta runs out of depth or of its share of the work budget, it
//! counts as failed and both sides are unfolded (DESIGN.md §8). Nat operations
//! are evaluated on literals (`nat`) only where DESIGN.md §9a allows it:
//! their definitions must be the reference bodies.
//!
//! Nested inductive types (`FEAT nested-inductive`, EXPORT.md §9.3) are
//! checked as DESIGN.md §10 specifies (`nested`): elimination into an
//! auxiliary mutual block, admission of that block by the ordinary checks,
//! translation back, and a re-check of the translated recursors and iota
//! rules in the final environment.

#![forbid(unsafe_code)]

pub mod env;
pub mod expr;
pub mod induct;
pub mod level;
pub mod name;
pub mod nat;
pub mod nested;
pub mod refs;
pub mod replay;
pub mod tc;

use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    Accept,
    Reject { line: usize, decl_name: Option<String>, reason: String },
    Unsupported { line: usize, msg: String },
    Resource { line: usize, msg: String },
}

#[derive(Debug, Clone)]
pub struct Report {
    pub verdict: Verdict,
    /// Declaration lines read (including a failing one).
    pub declarations: usize,
    /// `name : statement` of every non-standard axiom.
    pub nonstandard_axioms: Vec<String>,
    /// Disagreements with the untrusted EXPECTED section (only after ACCEPT).
    pub expected_mismatches: Vec<String>,
}

impl fmt::Display for Verdict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Verdict::Accept => write!(f, "ACCEPT"),
            Verdict::Reject { line, decl_name, reason } => {
                write!(f, "REJECT line {line}")?;
                if let Some(d) = decl_name {
                    write!(f, " ({d})")?;
                }
                write!(f, ": {reason}")
            }
            Verdict::Unsupported { line, msg } => write!(f, "UNSUPPORTED line {line}: {msg}"),
            Verdict::Resource { line, msg } => write!(f, "RESOURCE line {line}: {msg}"),
        }
    }
}

/// Stack for the checking thread: the checker recurses on term structure.
const STACK: usize = 1 << 30;

/// Replay an export file and return the verdict with its summary.
pub fn check_export_report(text: &str) -> Report {
    let owned = text.to_owned();
    let handle = std::thread::Builder::new().stack_size(STACK).spawn(move || replay::run(&owned));
    match handle.map(|h| h.join()) {
        Ok(Ok(r)) => r,
        _ => Report {
            verdict: Verdict::Resource { line: 0, msg: "checker thread failed".into() },
            declarations: 0,
            nonstandard_axioms: vec![],
            expected_mismatches: vec![],
        },
    }
}

/// Replay raw bytes: invalid UTF-8 is malformed at the line that contains it,
/// unless an earlier line already decides the verdict.
pub fn check_export_bytes(bytes: &[u8]) -> Report {
    match std::str::from_utf8(bytes) {
        Ok(text) => check_export_report(text),
        Err(e) => {
            let good = &bytes[..e.valid_up_to()];
            let line = good.iter().filter(|b| **b == b'\n').count() + 1;
            let cut = good.iter().rposition(|b| *b == b'\n').map_or(0, |i| i + 1);
            let prefix = std::str::from_utf8(&bytes[..cut]).expect("valid prefix");
            let mut r = check_export_report(prefix);
            if matches!(r.verdict, Verdict::Reject { line: l, .. } if l == line) || r.verdict == Verdict::Accept {
                r.verdict = Verdict::Reject { line, decl_name: None, reason: "malformed: invalid UTF-8".into() };
                r.expected_mismatches.clear();
            }
            r
        }
    }
}

/// Replay an export file and return its verdict.
pub fn check_export(text: &str) -> Verdict {
    check_export_report(text).verdict
}
