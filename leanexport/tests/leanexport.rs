//! The writer against its read-back check, and the certificates against the
//! kernel. con-leche itself runs in `tools/con-leche.sh`.

use elab::Frontend;
use std::path::PathBuf;

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("workspace root")
        .to_path_buf()
}

/// The declarations and environment of `src` after the Prelude, given to `f`.
fn with(src: &str, f: impl FnOnce(&Frontend) + Send + 'static) {
    let src = src.to_string();
    std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn(move || {
            let mut fe = tactic::frontend();
            let path = root().join("stdlib/Prelude.lean");
            let prelude = std::fs::read_to_string(&path).expect("stdlib/Prelude.lean");
            fe.search_path = vec![root().join("stdlib")];
            for text in [&prelude, &src] {
                let idx = syntax::LineIndex::new(text);
                let errs: Vec<String> = fe
                    .process_source(text)
                    .iter()
                    .filter(|m| m.is_error())
                    .map(|m| m.render(&idx))
                    .collect();
                assert!(errs.is_empty(), "{}", errs.join("\n"));
                fe.mark_loaded(&path);
            }
            f(&fe);
        })
        .expect("spawn")
        .join()
        .expect("test thread panicked");
}

const SRC: &str = "
theorem lits : (\"a \\\"b\\\" é\", 2 ^ 70) = (\"a \\\"b\\\" é\", 2 ^ 70) := rfl
theorem alpha (α : Type) (x : α) : x = x := rfl
mutual
inductive Tree where
  | node (l : List Forest) : Tree
inductive Forest where
  | nil : Forest
  | cons (t : Tree) (f : Forest) : Forest
end
";

#[test]
fn reads_back() {
    with(SRC, |fe| {
        let opts = leanexport::Options::default();
        let text = leanexport::write(&fe.decls, &fe.env, &opts).expect("write");
        leanexport::check_back(&text, &fe.decls, &opts).expect("reads back");
        assert!(
            !text.contains("strVal"),
            "a string literal was written as Lean's"
        );
        // The nested block has its auxiliary recursor.
        assert!(text.contains("\"rec_1\""));

        let all = leanexport::Options {
            all_transparent: true,
            ..Default::default()
        };
        let text = leanexport::write(&fe.decls, &fe.env, &all).expect("write");
        assert!(!text.contains("{\"thm\""));
        leanexport::check_back(&text, &fe.decls, &all).expect("reads back");
        assert!(
            leanexport::check_back(&text, &fe.decls, &opts).is_err(),
            "definitions passed for theorems"
        );
    });
}

/// A changed file does not read back.
#[test]
fn changes_are_found() {
    with(SRC, |fe| {
        let opts = leanexport::Options::default();
        let text = leanexport::write(&fe.decls, &fe.env, &opts).expect("write");
        let n = "1114112"; // in `Nat.isValidChar`
        assert_eq!(text.matches(n).count(), 1);
        let last = text.trim_end().rfind('\n').expect("lines") + 1;
        for (what, bad) in [
            ("a numeral", text.replace(n, "1114111")),
            (
                "a name",
                text.replacen("\"str\":\"lits\"", "\"str\":\"list\"", 1),
            ),
            (
                "a binder",
                text.replacen(
                    "\"binderInfo\":\"implicit\"",
                    "\"binderInfo\":\"default\"",
                    1,
                ),
            ),
            ("a missing declaration", text[..last].to_string()),
            (
                "a name left as Lean's",
                text.replacen("\"str\":\"Basalt\"", "\"str\":\"Basalt2\"", 1),
            ),
            ("a kind", text.replacen("{\"thm\":", "{\"opaque\":", 1)),
        ] {
            assert_ne!(bad, text, "{what}: nothing changed");
            assert!(
                leanexport::check_back(&bad, &fe.decls, &opts).is_err(),
                "{what} was not noticed"
            );
        }
    });
}

#[test]
fn the_namespace_is_reserved() {
    with("def Basalt.String : Nat := 0", |fe| {
        let e = leanexport::write(&fe.decls, &fe.env, &leanexport::Options::default())
            .expect_err("a clash");
        assert!(e.contains("Basalt.String"), "{e}");
    });
}

/// The certificates check, and use nothing declared after their operation.
#[test]
fn certificates() {
    let src = std::fs::read_to_string(root().join("leanexport/Certs.lean")).expect("Certs.lean");
    with(&src, |fe| {
        let pins = leanexport::pins(&fe.decls, &fe.env).expect("pins");
        assert_eq!(pins.matches("\"pinName\"").count(), 11);
        assert!(
            !pins.contains("LeanExport"),
            "a certificate mentions another one"
        );
    });
}
