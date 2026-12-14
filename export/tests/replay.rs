//! Replay of a small library, tampering, and verdict classification.

mod common;
use common::*;
use export::{Options, Outcome, ReadErrorKind, read, replay, replay_with, write, write_parts};
use kernel::env::ConstantInfo;
use kernel::{Declaration, Expr, Level};

fn library_text() -> String {
    let lib = library();
    let env = kernel_env(&lib);
    write(&lib, Some(&env))
}

/// Re-write `text` after changing its EXPECTED section with `f`.
fn tamper_expected(text: &str, f: impl FnOnce(&mut Vec<ConstantInfo>)) -> String {
    let e = read(text).unwrap();
    let mut infos: Vec<_> = e.expected.iter().map(|x| x.info.clone()).collect();
    f(&mut infos);
    write_parts(&e.decls, Some(&infos)).unwrap()
}

fn line_of(text: &str, pred: impl Fn(&str) -> bool) -> usize {
    1 + text.lines().position(pred).expect("line not found")
}

#[test]
fn library_replays_accept_with_expected() {
    let text = library_text();
    let v = replay(&text);
    assert_eq!(v.outcome, Outcome::Accept, "{v}");
    assert_eq!(v.decls_checked, library().len());
    assert!(v.mismatches.is_empty(), "{v}");
    // Nat: 1+2+1, Eq: 1+1+1, Even/Odd: 2+3+2, Quot: 4, Iff: 3, Nonempty: 3, Prod: 3.
    let e = read(&text).unwrap();
    assert_eq!(e.expected.len(), 4 + 3 + 7 + 4 + 3 + 3 + 3);
    let names: Vec<String> = v.axioms.iter().map(|a| a.name.to_string()).collect();
    assert_eq!(names, ["Quot.sound", "propext", "Classical.choice"]);
    assert!(v.axioms.iter().all(|a| a.standard), "{v}");
    assert_eq!(e.axioms.len(), 3);
    // Strict mode accepts too: every axiom is standard.
    let (v, env) = replay_with(&text, &Options { strict_axioms: true, ..Options::default() });
    assert!(v.is_accept(), "{v}");
    assert!(env.contains(&n("Odd.rec")) && env.contains(&n("Quot.lift")));
}

#[test]
fn tampered_recursor_rule_is_a_mismatch() {
    let text = tamper_expected(&library_text(), |xs| {
        for x in xs.iter_mut() {
            if let ConstantInfo::Recursor(r) = x
                && r.cval.name == n("Nat.rec")
            {
                // Swap the rules' right-hand sides.
                let a = r.rules[0].rhs.clone();
                r.rules[0].rhs = r.rules[1].rhs.clone();
                r.rules[1].rhs = a;
            }
        }
    });
    let v = replay(&text);
    assert!(v.is_accept(), "a mismatch is not a verdict: {v}");
    assert_eq!(v.mismatches.len(), 2, "{v}");
    assert!(v.mismatches.iter().all(|m| m.name == n("Nat.rec") && m.msg.contains("rhs")), "{v}");
    assert_eq!(v.mismatches[0].line, line_of(&text, |l| l.starts_with("XREC ")));
}

#[test]
fn tampered_recursor_numbers_are_mismatches() {
    let text = tamper_expected(&library_text(), |xs| {
        for x in xs.iter_mut() {
            if let ConstantInfo::Recursor(r) = x
                && r.cval.name == n("Even.rec")
            {
                r.nminors += 1;
                r.k = !r.k;
                r.rules[1].nfields = 9;
            }
        }
    });
    let v = replay(&text);
    let msgs: Vec<&str> = v.mismatches.iter().map(|m| m.msg.as_str()).collect();
    assert_eq!(msgs.len(), 3, "{v}");
    assert!(msgs[0].starts_with("nminors") && msgs[1].starts_with("k:") && msgs[2].starts_with("rule 1 nfields"), "{v}");
}

#[test]
fn tampered_type_is_a_mismatch() {
    let text = tamper_expected(&library_text(), |xs| {
        for x in xs.iter_mut() {
            if let ConstantInfo::Constructor(cv) = x
                && cv.cval.name == n("Nat.succ")
            {
                cv.cval.ty = pi("n", D, nat(), pi("m", D, nat(), nat()));
            }
        }
    });
    let v = replay(&text);
    assert!(v.is_accept());
    assert_eq!(v.mismatches.len(), 1, "{v}");
    assert_eq!(v.mismatches[0].name, n("Nat.succ"));
    assert!(v.mismatches[0].msg.starts_with("type differs"), "{v}");
}

#[test]
fn expected_compares_up_to_level_renaming_and_binder_names() {
    let text = tamper_expected(&library_text(), |xs| {
        for x in xs.iter_mut() {
            if let ConstantInfo::Recursor(r) = x
                && r.cval.name == n("Prod.rec")
            {
                // Rename the level parameters u_1 u v → a b c, and the binders.
                let from = r.cval.lparams.clone();
                let to: Vec<Level> = ["a", "b", "c"].iter().map(|s| lp(s)).collect();
                r.cval.lparams = vec![n("a"), n("b"), n("c")];
                r.cval.ty = r.cval.ty.instantiate_lparams(&from, &to);
                for rule in &mut r.rules {
                    rule.rhs = rule.rhs.instantiate_lparams(&from, &to);
                }
            }
            if let ConstantInfo::Inductive(iv) = x
                && iv.cval.name == n("Nat")
            {
                iv.cval.lparams.clear();
            }
        }
    });
    assert!(text.contains("NS ") && text.contains(" \"c\"\n"));
    let v = replay(&text);
    assert!(v.is_accept() && v.mismatches.is_empty(), "{v}");

    // A different number of level parameters, a missing constant and a
    // constant of another kind are mismatches.
    let text = tamper_expected(&library_text(), |xs| {
        for x in xs.iter_mut() {
            if let ConstantInfo::Quot { cval, .. } = x
                && cval.name == n("Quot.lift")
            {
                cval.lparams.pop();
            }
            if let ConstantInfo::Constructor(cv) = x
                && cv.cval.name == n("Iff.intro")
            {
                cv.cval.name = n("Iff.intro2");
            }
            if let ConstantInfo::Constructor(cv) = x
                && cv.cval.name == n("Prod.mk")
            {
                cv.cval.name = n("Prod.fst");
            }
        }
    });
    let v = replay(&text);
    let msgs: Vec<String> = v.mismatches.iter().map(|m| format!("{}: {}", m.name, m.msg)).collect();
    assert_eq!(msgs.len(), 4, "{v}");
    assert!(msgs[0].starts_with("Quot.lift: 1 level parameters"), "{msgs:?}");
    assert!(msgs[1].starts_with("Iff.intro2: no such constant"), "{msgs:?}");
    assert!(msgs[2].starts_with("Prod.fst: type differs"), "{msgs:?}");
    assert!(msgs[3].contains("kind of constant: expected constructor, kernel has definition"), "{msgs:?}");
}

#[test]
fn wrong_proof_is_rejected() {
    let mut lib = library();
    let i = lib.iter().position(|d| d.name() == n("two_add_two")).unwrap();
    lib[i] = two_add_two(5);
    let text = write(&lib, None);
    let v = replay(&text);
    let line = line_of(&text, |l| l.starts_with("THM "));
    match &v.outcome {
        Outcome::Reject { line: l, decl, code, .. } => {
            assert_eq!(*l, line);
            assert_eq!(decl.as_ref(), Some(&n("two_add_two")));
            assert_eq!(code, "DeclTypeMismatch");
        }
        o => panic!("expected REJECT, got {o}"),
    }
    assert_eq!(v.decls_checked, i);
    assert!(v.mismatches.is_empty());
}

#[test]
fn unknown_line_kind_is_unsupported() {
    let text = library_text();
    for (pos, inserted) in [("EXPECTED\n", "FROB 1 2\nEXPECTED\n"), ("END\n", "XFUTURE 1\nEND\n")] {
        let t = text.replacen(pos, inserted, 1);
        let line = line_of(&t, |l| l == inserted.lines().next().unwrap());
        let v = replay(&t);
        assert_eq!(v.outcome, Outcome::Unsupported { line, msg: format!("unknown line kind `{}`", inserted.split(' ').next().unwrap()) });
        // Every declaration before it was still checked.
        assert_eq!(v.decls_checked, library().len());
    }
    // Lower-case or symbol "kinds" are not kinds at all: malformed.
    let t = text.replacen("EXPECTED\n", "frob 1\nEXPECTED\n", 1);
    assert!(matches!(replay(&t).outcome, Outcome::Reject { ref code, .. } if code == "Malformed"));
}

#[test]
fn reference_to_future_id_is_a_read_error() {
    let text = write(&worked_example(), None);
    // Expression 5 is `Nat.rec.{1}`; make expression 7 reference expression 8.
    assert!(text.contains("EA 7 5 6\n"));
    let t = text.replace("EA 7 5 6\n", "EA 7 5 8\n");
    let err = read(&t).unwrap_err();
    assert_eq!(err.kind, ReadErrorKind::Malformed);
    assert_eq!(err.line, line_of(&t, |l| l == "EA 7 5 8"));
    assert!(err.msg.contains("not defined yet"), "{err}");
    // Self reference.
    let t = text.replace("EA 7 5 6\n", "EA 7 7 6\n");
    assert!(read(&t).unwrap_err().msg.contains("not defined yet"));
    // Replay reports it as a REJECT at that line, after checking `Nat`.
    let v = replay(&t);
    assert!(matches!(v.outcome, Outcome::Reject { decl: None, ref code, .. } if code == "Malformed"));
    assert_eq!(v.decls_checked, 1);
}

#[test]
fn first_offending_line_decides() {
    // An invalid declaration before a malformed line: REJECT at the declaration.
    let mut decls = worked_example();
    decls[3] = two_add_two(5);
    let text = write(&decls, None).replace("END\n", "BOGUS-KIND\nEND\n");
    let v = replay(&text);
    assert!(matches!(v.outcome, Outcome::Reject { ref code, .. } if code == "DeclTypeMismatch"), "{v}");
    // A malformed line before an invalid declaration: REJECT at the malformed line.
    let text = write(&decls, None).replace("NS 17 0 \"two_add_two\"\n", "NS 17 0 \"two_add_two\"\nLS 9 9\n");
    let v = replay(&text);
    assert!(matches!(v.outcome, Outcome::Reject { ref code, decl: None, .. } if code == "Malformed"), "{v}");
}

#[test]
fn header_and_features() {
    let body = write(&worked_example(), None);
    let rest = body.strip_prefix("PROVER-EXPORT 1 0\n").unwrap();
    let v = replay(&format!("PROVER-EXPORT 2 0\n{rest}"));
    assert!(matches!(v.outcome, Outcome::Unsupported { line: 1, .. }), "{v}");
    let v = replay(&format!("PROVER-EXPORT 1 7\n{rest}"));
    assert!(v.is_accept(), "a newer minor version is allowed: {v}");
    assert_eq!(read(&format!("PROVER-EXPORT 1 7\n{rest}")).unwrap().minor, 7);
    let v = replay(&format!("PROVER-EXPRT 1 0\n{rest}"));
    assert!(matches!(v.outcome, Outcome::Reject { line: 1, .. }), "{v}");
    // nested-inductive is implemented (EXPORT.md Changelog 7); other words are not.
    let v = replay(&format!("PROVER-EXPORT 1 0\n# hi\nFEAT nested-inductive\n{rest}"));
    assert!(v.is_accept(), "{v}");
    let v = replay(&format!("PROVER-EXPORT 1 0\n# hi\nFEAT quantum-types\n{rest}"));
    assert!(matches!(v.outcome, Outcome::Unsupported { line: 3, .. }), "{v}");
    assert_eq!(v.decls_checked, 0);
    let v = replay(&format!("PROVER-EXPORT 1 0\nFEAT Nested\n{rest}"));
    assert!(matches!(v.outcome, Outcome::Reject { line: 2, .. }), "{v}");
    // FEAT after the body has started is out of place.
    let v = replay(&format!("PROVER-EXPORT 1 0\nNS 1 0 \"x\"\nFEAT nested-inductive\n{}", &rest[13..]));
    assert!(matches!(v.outcome, Outcome::Reject { line: 3, .. }), "{v}");
}

#[test]
fn lexical_errors() {
    let good = write(&worked_example(), None);
    // Replace `from` by `to`; the error is expected on the line where `to` starts.
    let sub = |from: &str, to: &str| {
        let t = good.replacen(from, to, 1);
        assert_ne!(t, good, "`{from}` not found");
        let line = 1 + t[..t.find(to).unwrap()].matches('\n').count();
        (t, line)
    };
    let nlines = good.lines().count();
    let cases: Vec<(String, usize)> = vec![
        (format!("\u{feff}{good}"), 1),
        sub("NS 1 0 \"Nat\"", "NS 1 0 \"Nat\" "),
        sub("NS 1 0 \"Nat\"", "NS  1 0 \"Nat\""),
        sub("NS 1 0 \"Nat\"", " NS 1 0 \"Nat\""),
        sub("NS 1 0 \"Nat\"", "NS\t1 0 \"Nat\""),
        sub("NS 1 0 \"Nat\"\n", "NS 1 0 \"Nat\"\r\n"),
        (good.replacen("NS 1 0 \"Nat\"\n", "NS 1 0 \"Nat\"\n\n", 1), 3),
        sub("NS 1 0 \"Nat\"\n", "# a comment\r\nNS 1 0 \"Nat\"\n"),
        sub("NS 1 0 \"Nat\"", "NS 01 0 \"Nat\""),
        sub("NS 1 0 \"Nat\"", "NS 2 0 \"Nat\""),
        sub("NS 1 0 \"Nat\"", "NS 1 0 \"N\\at\""),
        sub("NS 1 0 \"Nat\"", "NS 1 0 Nat"),
        sub("ES 0 1", "ES 0 1 1"),
        sub("LS 1 0", "LS 1"),
        sub("EP 2 d", "EP 2 x"),
        sub("IND 0 0 1 1 0 2 2 1 3 2", "IND 0 0 1 1 0 2 2 1 3 2 0"),
        sub("IND 0 0 1 1 0 2 2 1 3 2", "IND 0 0 1 1 0 3 2 1 3 2"),
        sub("IND 0 0 1 1 0", "IND 0 0 1 0 0"), // anonymous type name
        sub("DEF 5 0 4 18 R", "DEF 5 0 4 18 X"),
        sub("EV 8 1", "EV 8 4294967295"),
        sub("EC 1 1 0", "EC 1 0 0"),   // anonymous constant
        sub("LP 2 11", "LP 2 0"),      // anonymous level parameter
        sub("EN 33 2", "EN 33 -2"),
        sub("EN 33 2", "EN 33 02"),
        sub("THM 17 0 38 41", "THM 17 0 38 42"),
        (good.replacen("END\n", "END", 1), nlines),          // no final LF
        (good.replacen("END\n", "END\nEND\n", 1), nlines + 1), // content after END
        (good.replacen("END\n", "", 1), nlines),             // truncated
        (sub("END\n", "EXPECTED\nAX 1 0 0\nEND\n").0, nlines + 1),
        sub("END\n", "XIND 1 0 0 0 0 1 1 2 2 3 1 0 0\nEND\n"),
        (sub("END\n", "EXPECTED\nEXPECTED\nEND\n").0, nlines + 1),
        (sub("END\n", "EXPECTED\nXIND 1 0 0 0 0 1 1 2 2 3 2 0 0\nEND\n").0, nlines + 1),
        (sub("END\n", "EXPECTED\nXQUOT 1 0 0 quot\nEND\n").0, nlines + 1),
    ];
    for (i, (text, line)) in cases.iter().enumerate() {
        let err = read(text).expect_err(&format!("case {i} should fail"));
        assert_eq!(err.kind, ReadErrorKind::Malformed, "case {i}: {err}");
        assert_eq!(err.line, *line, "case {i}: {err}");
    }
    // Invalid UTF-8 is a malformed line too.
    let mut bytes = good.clone().into_bytes();
    bytes[good.find("Nat").unwrap()] = 0xff;
    let err = export::read_bytes(&bytes).unwrap_err();
    assert_eq!((err.kind, err.line), (ReadErrorKind::Malformed, 2));
    // Comments and the other escapes are fine.
    let ok = good.replacen("NS 1 0 \"Nat\"\n", "# α comment \t with \"anything\"\nNS 1 0 \"Nat\"\n", 1);
    assert!(read(&ok).is_ok());
}

#[test]
fn string_literals_are_unsupported() {
    let mut decls = worked_example();
    decls.push(def("s", &[], nat(), Expr::str_lit("hi")));
    let text = write(&decls, None);
    let v = replay(&text);
    assert_eq!(v.outcome, Outcome::Unsupported { line: line_of(&text, |l| l.starts_with("DEF 18 ")), msg: "string literals are not implemented".into() });
}

#[test]
fn axiom_classification() {
    let lib = library();
    let upto = |name: &str| lib.iter().position(|d| d.name() == n(name)).unwrap() + 1;
    // A `propext` with a different statement is non-standard.
    let mut decls = lib[..upto("Iff")].to_vec();
    decls.push(axiom("propext", &[], pi("a", D, Expr::prop(), b(0))));
    let v = replay(&write(&decls, None));
    assert!(v.is_accept());
    let a = v.axioms.last().unwrap();
    assert!(a.name == n("propext") && !a.standard);
    // Strict mode turns it into a REJECT.
    let (v, _) = replay_with(&write(&decls, None), &Options { strict_axioms: true, ..Options::default() });
    assert!(matches!(v.outcome, Outcome::Reject { ref code, .. } if code == "NonStandardAxiom"), "{v}");

    // The right statement over a non-reference `Iff` (no constructor) is non-standard.
    let mut decls = lib[..upto("Quot.sound")].to_vec();
    decls.push(ind(&[], 2, vec![("Iff", Expr::arrow(Expr::prop(), Expr::arrow(Expr::prop(), Expr::prop())), vec![])]));
    decls.push(propext());
    let v = replay(&write(&decls, None));
    assert!(v.is_accept(), "{v}");
    assert!(!v.axioms.last().unwrap().standard);

    // `Quot.sound` stated with Lean's `@Eq.{u}` does not even type-check here,
    // because this kernel's `Quot` lives in `Sort (max 1 u)`.
    let mut decls = lib[..upto("Quot.sound")].to_vec();
    let Declaration::Axiom { ty, .. } = decls.pop().unwrap() else { panic!() };
    let lean_ty = ty.replace(&mut |e, _| match e.as_const() {
        Some((c, _)) if *c == n("Eq") => Some(cl("Eq", &[lp("u")])),
        _ => None,
    });
    decls.push(axiom("Quot.sound", &["u"], lean_ty));
    let v = replay(&write(&decls, None));
    assert!(matches!(v.outcome, Outcome::Reject { .. }), "{v}");
}
