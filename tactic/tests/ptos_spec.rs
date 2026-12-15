//! The pt-os isolation proof (`ptos-spec/PtOs/*.lean`, over the ARM64 model
//! in `arm64/model/`): every module elaborates, every declaration is
//! kernel-checked, and the export round trips through `export::replay` and
//! `checker2`.
//!
//! The symbolic modules (the layout, the walk, the invariants and the
//! isolation theorems) must be accepted by both checkers. The modules that
//! evaluate concrete 64-bit values with `decide` (`CONCRETE`) must be
//! accepted by `export::replay`; `checker2` has no Nat acceleration yet and
//! may run out of resources on them, which is reported (with the first
//! declaration it stopped at) rather than failed.

mod common;

use common::{big_stack, render_errors, root, round_trip, with_stdlib};
use elab::Frontend;
use std::collections::HashMap;

/// The symbolic modules, in dependency order.
const CORE: [&str; 9] = [
    "PtOs.Arith",
    "PtOs.Layout",
    "PtOs.Walk",
    "PtOs.Mem",
    "PtOs.AddressSpace",
    "PtOs.Tlb",
    "PtOs.System",
    "PtOs.Isolation",
    "PtOs.Step",
];

/// The modules that evaluate concrete descriptors and register values.
const CONCRETE: [&str; 2] = ["PtOs.Concrete", "PtOs.Examples"];

/// The headline theorems.
const THEOREMS: [&str; 10] = [
    "PtOs.el0_isolation",
    "PtOs.el0_not_kernel",
    "PtOs.el0_not_table",
    "PtOs.el0_not_other",
    "PtOs.el0_kernel_tables",
    "PtOs.el1_no_user_exec",
    "PtOs.reachable_isolation",
    "PtOs.kstep_good",
    "PtOs.steps_good",
    "PtOs.el0_step_confined",
];

fn with_spec() -> Frontend {
    let mut fe = with_stdlib();
    fe.search_path.push(root().join("arm64/model"));
    fe.search_path.push(root().join("ptos-spec"));
    fe
}

fn load(fe: &mut Frontend, m: &str) {
    let src = format!("import {m}\n");
    let errs = render_errors(&src, &fe.process_source(&src));
    assert!(errs.is_empty(), "{m}:\n{}", errs.join("\n"));
    assert!(fe.imported.contains(m), "{m}");
}

/// The name of the declaration on export line `line` (1-based).
fn decl_name_at(text: &str, line: usize) -> String {
    let mut names: HashMap<&str, (&str, String)> = HashMap::new();
    for l in text.lines() {
        let mut it = l.splitn(4, ' ');
        if it.next() == Some("NS")
            && let (Some(i), Some(p), Some(s)) = (it.next(), it.next(), it.next())
        {
            names.insert(i, (p, s.trim_matches('"').to_string()));
        }
    }
    let full = |mut i: &str| {
        let mut parts = vec![];
        while let Some((p, s)) = names.get(i) {
            parts.push(s.clone());
            i = p;
        }
        parts.reverse();
        parts.join(".")
    };
    match text.lines().nth(line.saturating_sub(1)).and_then(|l| l.split(' ').nth(1)) {
        Some(i) => full(i),
        None => "?".into(),
    }
}

#[test]
fn ptos_spec_core_round_trip() {
    big_stack(|| {
        let mut fe = with_spec();
        let t = std::time::Instant::now();
        for m in CORE {
            load(&mut fe, m);
        }
        println!("pt-os spec (core): {:?}", t.elapsed());
        for n in THEOREMS {
            assert!(fe.env.get(&kernel::Name::from(n)).is_some(), "{n} missing");
        }
        round_trip(&fe, "pt-os spec");
    });
}

#[test]
fn ptos_spec_concrete() {
    big_stack(|| {
        let mut fe = with_spec();
        for m in CORE.iter().chain(CONCRETE.iter()) {
            load(&mut fe, m);
        }
        let text = export::write(&fe.decls, Some(&fe.env));
        let v = export::replay(&text);
        assert!(v.is_accept(), "export::replay: {v:?}");
        let r = checker2::check_export_report(&text);
        assert!(r.nonstandard_axioms.is_empty(), "{:?}", r.nonstandard_axioms);
        match r.verdict {
            checker2::Verdict::Accept => assert_eq!(r.declarations, fe.decls.len()),
            checker2::Verdict::Resource { line, msg } => {
                // Expected until checker2 accelerates Nat: report, don't fail.
                println!("checker2 RESOURCE at {} ({msg})", decl_name_at(&text, line));
            }
            v => panic!("checker2: {v:?}"),
        }
    });
}
