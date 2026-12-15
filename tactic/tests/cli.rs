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

/// A directory outside the repository, with `name` containing `content`.
fn outside(name: &str, content: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("basalt-cli-outside-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("tmp dir");
    std::fs::write(dir.join(name), content).expect("write");
    dir
}

const USES_STDLIB: &str = "import BitVec\n\ntheorem t (a b : Nat) : a + b = b + a := by omega\n\nexample : (0xff : BitVec 8) + 1 = 0 := by decide\n";

#[test]
fn the_builtin_stdlib_works_from_any_directory() {
    let dir = outside("anywhere.lean", USES_STDLIB);
    let out = basalt().current_dir(&dir).env_remove("BASALT_STDLIB").arg("anywhere.lean").output().expect("run");
    assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
    // The export includes the Prelude, and both checkers accept it.
    let out = basalt()
        .current_dir(&dir)
        .env_remove("BASALT_STDLIB")
        .args(["anywhere.lean", "--export", "anywhere.export"])
        .output()
        .expect("run");
    assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
    let text = std::fs::read_to_string(dir.join("anywhere.export")).expect("export written");
    assert!(export::replay(&text).is_accept());
    // Unknown modules are still reported.
    let dir = outside("bad_import.lean", "import NoSuchModule\n");
    let out = basalt().current_dir(&dir).env_remove("BASALT_STDLIB").arg("bad_import.lean").output().expect("run");
    assert_eq!(out.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&out.stderr).contains("unknown module `NoSuchModule`"));
}

#[test]
fn the_stdlib_can_come_from_a_directory() {
    let dir = outside("from_dir.lean", USES_STDLIB);
    let stdlib = root().join("stdlib");
    let out = basalt().current_dir(&dir).arg("--stdlib").arg(&stdlib).arg("from_dir.lean").output().expect("run");
    assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
    let out = basalt().current_dir(&dir).env("BASALT_STDLIB", &stdlib).arg("from_dir.lean").output().expect("run");
    assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
    // A directory without a Prelude is a usage error.
    let out = basalt().current_dir(&dir).args(["--stdlib", "no-such-dir", "from_dir.lean"]).output().expect("run");
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains("Prelude.lean not found"));
}

#[test]
fn no_stdlib_loads_no_prelude() {
    let dir = outside("bare.lean", "inductive N where\n  | z : N\n\ndef x : Nat := 0\n");
    let out = basalt().current_dir(&dir).args(["--no-stdlib", "bare.lean"]).output().expect("run");
    assert_eq!(out.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&out.stderr).contains("bare.lean:4:9: unknown identifier `Nat`"), "{}", String::from_utf8_lossy(&out.stderr));
}
