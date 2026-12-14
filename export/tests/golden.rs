//! The worked example of EXPORT.md §11, as a golden file.

mod common;
use common::*;
use export::{Outcome, expected_constants, read, replay, write, write_parts};

#[test]
fn golden_replays_accept() {
    let v = replay(&golden());
    assert_eq!(v.outcome, Outcome::Accept, "{v}");
    assert_eq!(v.decls_checked, 4);
    assert!(v.axioms.is_empty());
    assert!(v.mismatches.is_empty(), "{v}");
}

#[test]
fn golden_reads_as_the_worked_example() {
    let e = read(&golden()).unwrap();
    assert!(decls_identical(&e.decls, &worked_example()));
    assert_eq!(e.decl_lines, vec![11, 35, 55, 70]);
    assert!(e.has_expected);
    assert_eq!(e.expected.len(), 4);
    assert!(e.axioms.is_empty());
}

/// The example is in canonical order (§10): the writer reproduces it byte
/// for byte, comments aside.
#[test]
fn golden_is_canonical() {
    let decls = worked_example();
    let golden = strip_comments(&golden());
    let body_end = golden.find("EXPECTED\n").unwrap();
    assert_eq!(write(&decls, None), format!("{}END\n", &golden[..body_end]));

    // The kernel's Nat constants, written as the EXPECTED section, are
    // exactly the example's (which omits Eq's).
    let env = kernel_env(&decls);
    let nat_only: Vec<_> = expected_constants(&decls, &env).into_iter().take(4).collect();
    assert_eq!(write_parts(&decls, Some(&nat_only)).unwrap(), golden);
}

#[test]
fn golden_with_cheat_axiom_lists_it() {
    // Names 18-21 are defined in the EXPECTED section, so the next free
    // name id before it is 18 (see the EXPORT.md changelog).
    let g = golden();
    let text = format!("{}NS 18 0 \"cheat\"\nAX 18 0 20\nEND\n", &g[..g.find("EXPECTED\n").unwrap()]);
    let v = replay(&text);
    assert!(v.is_accept(), "{v}");
    assert_eq!(v.decls_checked, 5);
    let ns: Vec<_> = v.nonstandard_axioms().collect();
    assert_eq!(ns.len(), 1);
    assert_eq!(ns[0].name, n("cheat"));
    assert_eq!(ns[0].ty.to_string(), "Prop");
    assert!(v.to_string().contains("non-standard axiom: cheat : Prop"), "{v}");
}

/// The golden file is the example printed in EXPORT.md §11, verbatim.
#[test]
fn golden_matches_the_spec() {
    let spec = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../EXPORT.md")).unwrap();
    let sec = &spec[spec.find("## 11. Worked example").unwrap()..];
    let start = sec.find("```text\n").unwrap() + "```text\n".len();
    let len = sec[start..].find("```\n").unwrap();
    assert_eq!(&sec[start..start + len], golden());
}
