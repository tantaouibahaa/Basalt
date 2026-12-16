//! Loading the ARM64 model: the Prelude, `stdlib/` and `arm64/model/`,
//! elaborated and kernel-checked by a tactic-enabled frontend.

use elab::Frontend;
use std::path::PathBuf;

/// The repository root.
pub fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().expect("repository root")
}

fn errors(src: &str, msgs: &[elab::Message]) -> Vec<String> {
    let idx = syntax::LineIndex::new(src);
    msgs.iter().filter(|m| m.is_error()).map(|m| m.render(&idx)).collect()
}

/// Elaborate `src` in `fe`; an error lists the messages.
pub fn process(fe: &mut Frontend, src: &str) -> Result<(), String> {
    let msgs = fe.process_source(src);
    let errs = errors(src, &msgs);
    if errs.is_empty() { Ok(()) } else { Err(errs.join("\n")) }
}

/// A frontend with the Prelude, `stdlib/` and the model's evaluators
/// (`Arm64.Vector`, `Arm64.FpVector`) loaded. Every declaration went
/// through the kernel. Run it on a big stack (elaboration recurses deeply).
pub fn load() -> Result<Frontend, String> {
    let root = root();
    let mut fe = tactic::frontend();
    let prelude = std::fs::read_to_string(root.join("stdlib/Prelude.lean")).map_err(|e| e.to_string())?;
    process(&mut fe, &prelude)?;
    fe.search_path = vec![root.join("stdlib"), root.join("arm64/model")];
    fe.mark_loaded(&root.join("stdlib/Prelude.lean"));
    process(&mut fe, "import Arm64.Vector\nimport Arm64.FpVector\n")?;
    Ok(fe)
}

/// Run `f` on a thread with a 1 GiB stack.
pub fn big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new().stack_size(1 << 30).spawn(f).expect("spawn").join().expect("thread panicked")
}
