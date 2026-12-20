//! The extractor: the checked-in `refcheck/src/extracted.rs` is exactly what
//! it generates from the elaborated reference checker, and it refuses what
//! is outside the subset it translates.

use std::path::PathBuf;

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("workspace root")
        .to_path_buf()
}

fn big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(f)
        .expect("spawn")
        .join()
        .expect("test thread panicked")
}

#[test]
fn extracted_code_is_up_to_date() {
    big_stack(|| {
        let code = extract::extract_refcheck(&root()).expect("extraction");
        let path = root().join("refcheck/src/extracted.rs");
        let old = std::fs::read_to_string(&path).expect("refcheck/src/extracted.rs");
        assert!(
            old == code,
            "refcheck/src/extracted.rs is out of date: regenerate it with \
             `cargo run --release -p basalt-extract`"
        );
    });
}

/// Elaborate `src` after the Prelude, then extract `name`.
fn extract_from(src: &'static str, name: &'static str) -> Result<String, extract::Refusal> {
    big_stack(move || {
        let mut fe = tactic::frontend();
        let prelude = std::fs::read_to_string(root().join("stdlib/Prelude.lean")).expect("Prelude");
        let msgs = fe.process_source(&prelude);
        assert!(!msgs.iter().any(elab::Message::is_error), "Prelude");
        fe.mark_loaded(&root().join("stdlib/Prelude.lean"));
        let msgs = fe.process_source(src);
        let idx = syntax::LineIndex::new(src);
        let errs: Vec<String> = msgs.iter().filter(|m| m.is_error()).map(|m| m.render(&idx)).collect();
        assert!(errs.is_empty(), "{errs:?}");
        extract::extract(&fe.env, &[name], &[])
    })
}

fn refused(src: &'static str, name: &'static str, needle: &str) {
    match extract_from(src, name) {
        Ok(code) => panic!("`{name}` was extracted, expected a refusal mentioning {needle:?}:\n{code}"),
        Err(r) => assert!(r.to_string().contains(needle), "{r}"),
    }
}

#[test]
fn translates_the_subset() {
    // Structural recursion (a recursor), a match, accelerated `Nat`
    // operations, a structure projection, a proof argument (erased).
    let code = extract_from(
        "def sumTo : Nat → Nat\n  | 0 => 0\n  | n + 1 => (n + 1) * 2 + sumTo n\n\
         def fstOf (p : Prod Nat Bool) : Nat := p.1\n\
         def safeDiv (a b : Nat) (_h : b ≠ 0) : Nat := a / b\n\
         def use (n : Nat) : Nat := sumTo n + fstOf (n, true) + safeDiv n 1 (by decide)\n",
        "use",
    )
    .expect("extraction");
    assert!(code.contains("// sumTo") && code.contains("// Nat.rec"), "{code}");
    assert!(code.contains("rt::nat_op_fn(3)"), "Nat.mul is accelerated: {code}");
    assert!(code.contains("rt::proj("), "{code}");
}

#[test]
fn refuses_outside_the_subset() {
    refused(
        "axiom k : Nat\ndef f : Nat := k + 1\n",
        "f",
        "axiom `k` is not a proposition",
    );
    refused(
        "opaque k : Nat := 3\ndef f : Nat := k + 1\n",
        "f",
        "opaque constant `k`",
    );
    refused(
        "def f (n : Nat) : Quot (fun (a b : Nat) => True) := Quot.mk _ n\n",
        "f",
        "quotients are not supported",
    );
    // String literals, free variables and metavariables do not survive
    // elaboration; their refusals are tested in `extract/src/lib.rs`.
    refused("theorem t : True := True.intro\n", "t", "a root must be a definition");
}
