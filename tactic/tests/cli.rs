//! The `basalt` binary: diagnostics format, exit status and `--export`.

use std::process::Command;

fn basalt() -> Command {
    Command::new(env!("CARGO_BIN_EXE_basalt"))
}

fn root() -> std::path::PathBuf {
    std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).parent().expect("root").to_path_buf()
}

fn scratch(name: &str, content: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("basalt-cli-test-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("tmp dir");
    let p = dir.join(name);
    std::fs::write(&p, content).expect("write");
    p
}

#[test]
fn reports_errors_with_positions() {
    let f = scratch("bad.lean", "def a : Nat := 0\n\ndef b : Nat :=\n  nope\n");
    let out = basalt().arg(root().join("stdlib/Prelude.lean")).arg(&f).output().expect("run");
    assert_eq!(out.status.code(), Some(1));
    let err = String::from_utf8_lossy(&out.stderr);
    let expected = format!("{}:4:3: unknown identifier `nope`", f.display());
    assert!(err.contains(&expected), "{err}");
}

#[test]
fn accepts_and_exports() {
    let f = scratch("good.lean", "theorem t (n : Nat) : n + 0 = n := rfl\n#check t\n");
    let out_path = f.with_extension("export");
    let out =
        basalt().arg(root().join("stdlib/Prelude.lean")).arg(&f).arg("--export").arg(&out_path).output().expect("run");
    assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("info: t : ∀ (n : Nat), n + 0 = n"), "{stdout}");
    let text = std::fs::read_to_string(&out_path).expect("export written");
    assert!(export::replay(&text).is_accept());
}

#[test]
fn usage_errors() {
    let out = basalt().output().expect("run");
    assert_eq!(out.status.code(), Some(2));
}

#[test]
fn imports_resolve_next_to_the_prelude() {
    let f = scratch("imports.lean", "import BitVec\nexample : (0xff : BitVec 8) + 1 = 0 := by decide\n");
    let out = basalt().arg(root().join("stdlib/Prelude.lean")).arg(&f).output().expect("run");
    assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
    let g = scratch("bad_import.lean", "import NoSuchModule\n");
    let out = basalt().arg(root().join("stdlib/Prelude.lean")).arg(&g).output().expect("run");
    assert_eq!(out.status.code(), Some(1));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("unknown module `NoSuchModule`"), "{err}");
}
