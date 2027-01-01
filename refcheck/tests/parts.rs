//! Checking an export in parts (`--part=K/M`): the whole is accepted exactly
//! when every part is, and a false theorem is rejected by its own part.

use refcheck::{FUEL, Verdict, check, check_part, with_stack};

fn export(src: &str) -> String {
    let mut fe = tactic::frontend();
    let idx = syntax::LineIndex::new(src);
    let errs: Vec<String> = fe
        .process_source(src)
        .iter()
        .filter(|m| m.is_error())
        .map(|m| m.render(&idx))
        .collect();
    assert!(errs.is_empty(), "{}", errs.join("\n"));
    export::write(&fe.decls, None)
}

const GOOD: &str = "inductive N where\n  | z : N\n  | s : N → N\n\
    def one : N := N.s N.z\n\
    theorem a (p : Prop) (h : p) : p := h\n\
    theorem b (p q : Prop) (h : p) (_ : q) : p := h\n\
    def two : N := N.s one\n";

#[test]
fn parts_agree_with_the_whole() {
    let text = export(GOOD);
    with_stack(move || {
        assert_eq!(check(&text, FUEL), Verdict::Accept);
        for m in 1..=5 {
            for k in 0..m {
                assert_eq!(check_part(&text, FUEL, Some((k, m))), Verdict::Accept, "part {k}/{m}");
            }
        }
    });
}

#[test]
fn a_false_theorem_is_rejected_by_its_part() {
    let text = export(GOOD);
    // Theorem `a` with the value of `b`.
    let thm: Vec<&str> = text.lines().filter(|l| l.starts_with("THM ")).collect();
    assert_eq!(thm.len(), 2, "{text}");
    let value = |l: &str| l.rsplit(' ').next().expect("value").to_owned();
    let head = thm[0].rsplit_once(' ').expect("fields").0;
    // `b`'s terms come after `a`'s line: declare the bad theorem where `b` is.
    let bad = text
        .replace(&format!("{}\n", thm[0]), "")
        .replace(thm[1], &format!("{head} {}", value(thm[1])));
    assert!(bad != text);
    with_stack(move || {
        let Verdict::Reject { line, by_converter: false } = check(&bad, FUEL) else {
            panic!("the whole file is accepted");
        };
        for m in 1..=5 {
            let v: Vec<Verdict> = (0..m).map(|k| check_part(&bad, FUEL, Some((k, m)))).collect();
            let rejected = v.iter().filter(|v| **v != Verdict::Accept).collect::<Vec<_>>();
            assert_eq!(rejected, [&Verdict::Reject { line, by_converter: false }], "{m} parts");
        }
    });
}
