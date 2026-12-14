//! The `prover-replay` binary.

mod common;
use std::process::Command;

fn run(args: &[&str]) -> (i32, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_prover-replay")).args(args).output().unwrap();
    (out.status.code().unwrap_or(-1), String::from_utf8_lossy(&out.stdout).into_owned())
}

#[test]
fn cli_verdicts() {
    let golden = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/golden/worked_example.export");
    let (code, out) = run(&[golden]);
    assert_eq!(code, 0, "{out}");
    assert!(out.starts_with("ACCEPT\ndeclarations: 4\naxioms: 0 (0 non-standard)\n"), "{out}");

    let dir = std::path::PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    let g = common::golden();
    let cheat = dir.join("cheat.export");
    std::fs::write(&cheat, format!("{}NS 18 0 \"cheat\"\nAX 18 0 20\nEND\n", &g[..g.find("EXPECTED\n").unwrap()])).unwrap();
    let (code, out) = run(&[cheat.to_str().unwrap()]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("NON-STANDARD axiom: cheat : Prop"), "{out}");
    let (code, out) = run(&["--strict", cheat.to_str().unwrap()]);
    assert_eq!(code, 1, "{out}");
    assert!(out.starts_with("REJECT line 72 `cheat` NonStandardAxiom"), "{out}");

    let bad = dir.join("bad.export");
    std::fs::write(&bad, g.replace("EN 37 4\n", "EN 37 5\n")).unwrap();
    let (code, out) = run(&[bad.to_str().unwrap()]);
    assert_eq!(code, 1, "{out}");
    assert!(out.starts_with("REJECT line 70 `two_add_two` DeclTypeMismatch"), "{out}");

    let unsup = dir.join("unsup.export");
    std::fs::write(&unsup, g.replace("END\n", "XNEW 1\nEND\n")).unwrap();
    let (code, out) = run(&[unsup.to_str().unwrap()]);
    assert_eq!(code, 1, "{out}");
    assert!(out.starts_with("UNSUPPORTED line 110"), "{out}");

    let mismatch = dir.join("mismatch.export");
    std::fs::write(&mismatch, g.replace("XCTOR 3 0 2 1 1 0 1\n", "XCTOR 3 0 2 1 1 0 2\n")).unwrap();
    let (code, out) = run(&[mismatch.to_str().unwrap()]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("expected-mismatch line 75: `Nat.succ`: nfields: expected 2, kernel has 1"), "{out}");

    assert_eq!(run(&[]).0, 2);
    assert_eq!(run(&["/nonexistent/file"]).0, 2);
}
