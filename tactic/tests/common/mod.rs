//! Helpers: a tactic-enabled frontend with `stdlib/Prelude.lean` loaded,
//! run on a big stack.
#![allow(dead_code)]

use elab::Frontend;
use std::path::PathBuf;
use std::sync::OnceLock;

pub fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).parent().expect("workspace root").to_path_buf()
}

pub fn prelude_src() -> &'static str {
    static SRC: OnceLock<String> = OnceLock::new();
    SRC.get_or_init(|| std::fs::read_to_string(root().join("stdlib/Prelude.lean")).expect("stdlib/Prelude.lean"))
}

/// Run `f` on a thread with a large stack (deep terms recurse deeply).
pub fn big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new().stack_size(256 << 20).spawn(f).expect("spawn").join().expect("test thread panicked")
}

pub fn render_errors(src: &str, msgs: &[elab::Message]) -> Vec<String> {
    let idx = syntax::LineIndex::new(src);
    msgs.iter().filter(|m| m.is_error()).map(|m| m.render(&idx)).collect()
}

/// A tactic frontend with the Prelude loaded (asserting it has no errors).
pub fn with_prelude() -> Frontend {
    let mut fe = tactic::frontend();
    let src = prelude_src();
    let msgs = fe.process_source(src);
    let errs = render_errors(src, &msgs);
    assert!(errs.is_empty(), "Prelude errors:\n{}", errs.join("\n"));
    fe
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

/// Round trip through the export format: `export::replay` and `checker2`
/// must both accept, with only standard axioms.
pub fn round_trip(fe: &Frontend, what: &str) {
    let text = export::write(&fe.decls, Some(&fe.env));
    let v = export::replay(&text);
    assert!(v.is_accept(), "{what}: export::replay: {v:?}");
    let r = checker2::check_export_report(&text);
    assert!(matches!(r.verdict, checker2::Verdict::Accept), "{what}: checker2: {:?}", r.verdict);
    assert!(r.nonstandard_axioms.is_empty(), "{what}: {:?}", r.nonstandard_axioms);
    assert_eq!(r.declarations, fe.decls.len(), "{what}");
}

/// A tactic frontend with the Prelude loaded and `import` resolving
/// against `stdlib/`.
pub fn with_stdlib() -> Frontend {
    let mut fe = with_prelude();
    fe.search_path = vec![root().join("stdlib")];
    fe.mark_loaded(&root().join("stdlib/Prelude.lean"));
    fe
}
