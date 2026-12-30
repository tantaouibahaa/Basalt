//! `refcheck::axioms`: the listing, and what counts as standard. The
//! reference checker accepts any well-typed axiom, so this is what tells a
//! proof from an assumption.

use std::path::PathBuf;
use std::process::Command;

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("workspace root")
        .to_path_buf()
}

/// Elaborate `src`, after the Prelude or without it, and export it.
fn export_of(src: &str, prelude: bool) -> String {
    let src = src.to_string();
    refcheck::with_stack(move || {
        let mut fe = tactic::frontend();
        let path = root().join("stdlib/Prelude.lean");
        fe.search_path = vec![root().join("stdlib")];
        let mut texts = vec![];
        if prelude {
            texts.push(std::fs::read_to_string(&path).expect("Prelude"));
        }
        texts.push(src);
        for t in texts {
            let idx = syntax::LineIndex::new(&t);
            let errs: Vec<String> = fe
                .process_source(&t)
                .iter()
                .filter(|m| m.is_error())
                .map(|m| m.render(&idx))
                .collect();
            assert!(errs.is_empty(), "{}", errs.join("\n"));
            if prelude {
                fe.mark_loaded(&path);
            }
        }
        export::write(&fe.decls, None)
    })
}

fn listed(text: &str) -> Vec<(String, bool)> {
    let ours = refcheck::axioms(text).expect("parses");
    // `basalt-replay` reports the same axioms and verdicts.
    let (v, _) = export::replay_with(text, &export::Options::default());
    let theirs: Vec<_> = v.axioms.iter().map(|a| (a.name.to_string(), a.standard)).collect();
    let ours: Vec<_> = ours.into_iter().map(|a| (a.name, a.standard)).collect();
    assert_eq!(ours, theirs);
    ours
}

#[test]
fn the_three_standard_axioms() {
    let want: Vec<_> = ["propext", "Quot.sound", "Classical.choice"]
        .iter()
        .map(|s| (s.to_string(), true))
        .collect();
    assert_eq!(listed(&export_of("import Classical", true)), want);
}

#[test]
fn an_added_axiom() {
    let l = listed(&export_of("axiom cheat : False", true));
    assert_eq!(l.last(), Some(&("cheat".to_string(), false)));
}

/// A standard name is not enough: the statement, and the shapes of the
/// constants it uses, have to be the standard ones.
#[test]
fn standard_names_with_other_meanings() {
    for src in [
        "inductive False : Prop\naxiom propext : False",
        "inductive Eq : {α : Sort u} → α → α → Prop where\n  | refl (a : α) : Eq a a\n\
         inductive Iff (a b : Prop) : Prop where\n  | intro : Iff a b\n\
         axiom propext (a b : Prop) (h : Iff a b) : @Eq Prop a b",
        "inductive Nonempty (α : Sort u) : Prop where\n  | intro : Nonempty α\n\
         axiom Classical.choice {α : Sort u} (h : Nonempty α) : α",
    ] {
        let l = listed(&export_of(src, false));
        assert_eq!(l.len(), 1, "{src}");
        assert!(!l[0].1, "accepted as standard:\n{src}");
    }
}

/// The command: a well-typed `axiom cheat : False` is accepted and listed,
/// and `--strict` rejects it.
#[test]
fn the_command() {
    let dir = std::env::temp_dir().join(format!("basalt-refcheck-axioms-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let file = dir.join("cheat.export");
    std::fs::write(&file, export_of("inductive False : Prop\naxiom cheat : False", false)).expect("write");
    let run = |strict: bool| {
        let mut c = Command::new(env!("CARGO_BIN_EXE_basalt-refcheck"));
        if strict {
            c.arg("--strict");
        }
        let o = c.arg(&file).output().expect("run");
        (o.status.code(), String::from_utf8_lossy(&o.stdout).into_owned())
    };
    let (plain, strict) = (run(false), run(true));
    std::fs::remove_dir_all(&dir).expect("clean up");
    assert_eq!(plain.0, Some(0));
    assert_eq!(plain.1, "ACCEPT\naxioms: 1 (1 non-standard)\n  NON-STANDARD axiom: cheat : False\n");
    assert_eq!(strict.0, Some(1));
    assert!(strict.1.starts_with("REJECT (non-standard axioms, strict mode)\n"), "{}", strict.1);
}
