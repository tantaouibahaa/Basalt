//! Helpers for the front-end tests: a Frontend with `stdlib/Prelude.lean`
//! loaded, run on a big stack.
#![allow(dead_code)]

use elab::Frontend;
use std::path::PathBuf;

pub fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).parent().expect("workspace root").to_path_buf()
}

pub fn prelude_src() -> String {
    std::fs::read_to_string(root().join("stdlib/Prelude.lean")).expect("stdlib/Prelude.lean")
}

/// Run `f` on a thread with a large stack (deep terms recurse deeply).
pub fn big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new().stack_size(256 << 20).spawn(f).expect("spawn").join().expect("test thread panicked")
}

/// A frontend with the Prelude loaded (asserting it has no errors).
pub fn with_prelude() -> Frontend {
    let mut fe = Frontend::new();
    let src = prelude_src();
    let msgs = fe.process_source(&src);
    let errs = render_errors(&src, &msgs);
    assert!(errs.is_empty(), "Prelude errors:\n{}", errs.join("\n"));
    fe
}

pub fn render_errors(src: &str, msgs: &[elab::Message]) -> Vec<String> {
    let idx = syntax::LineIndex::new(src);
    msgs.iter().filter(|m| m.is_error()).map(|m| m.render(&idx)).collect()
}

pub fn render_all(src: &str, msgs: &[elab::Message]) -> Vec<String> {
    let idx = syntax::LineIndex::new(src);
    msgs.iter().map(|m| m.render(&idx)).collect()
}

/// Elaborate `src` after the Prelude; the rendered error messages.
pub fn errors(src: &str) -> Vec<String> {
    let src = src.to_string();
    big_stack(move || {
        let mut fe = with_prelude();
        let msgs = fe.process_source(&src);
        render_errors(&src, &msgs)
    })
}

/// Elaborate `src` after the Prelude; all rendered messages.
pub fn messages(src: &str) -> Vec<String> {
    let src = src.to_string();
    big_stack(move || {
        let mut fe = with_prelude();
        let msgs = fe.process_source(&src);
        render_all(&src, &msgs)
    })
}

#[track_caller]
pub fn accepts(src: &str) {
    let errs = errors(src);
    assert!(errs.is_empty(), "unexpected errors:\n{}\nin:\n{src}", errs.join("\n"));
}

#[track_caller]
pub fn rejects(src: &str, needle: &str) {
    let errs = errors(src);
    assert!(
        errs.iter().any(|e| e.contains(needle)),
        "expected an error containing {needle:?}, got:\n{}\nin:\n{src}",
        errs.join("\n")
    );
}
