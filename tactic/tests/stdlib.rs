//! The machine-integer library (`stdlib/NatLemmas.lean`, `Int.lean`,
//! `Fin.lean`, `BitVec.lean`, `UInt.lean`) and its corpus
//! `tests/lean/stdlib/*.lean`: every file elaborates without errors, every
//! declaration is kernel-checked, and the export round trips through
//! `export::replay` and `checker2` with no axioms beyond the standard ones.
//! `tests/lean/stdlib/reject/*.lean` must fail with the expected errors.

mod common;

use common::{big_stack, render_errors, root, round_trip, with_stdlib};
use std::path::PathBuf;

fn lean_files(dir: &str) -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = std::fs::read_dir(root().join(dir))
        .expect("corpus dir")
        .map(|e| e.expect("entry").path())
        .filter(|p| p.extension().is_some_and(|x| x == "lean"))
        .collect();
    v.sort();
    v
}

/// All library modules, through one `import` each, then the export.
#[test]
fn library_modules_round_trip() {
    big_stack(|| {
        for m in ["NatLemmas", "Int", "Fin", "BitVec", "UInt", "Classical"] {
            let src = format!("import {m}\n");
            let mut fe = with_stdlib();
            let msgs = fe.process_source(&src);
            let errs = render_errors(&src, &msgs);
            assert!(errs.is_empty(), "{m}:\n{}", errs.join("\n"));
            assert!(fe.imported.contains(m));
            round_trip(&fe, m);
        }
    });
}

#[test]
fn accept_corpus_and_export_round_trip() {
    let files = lean_files("tests/lean/stdlib");
    assert!(files.len() >= 5);
    big_stack(move || {
        let mut failures = Vec::new();
        for f in &files {
            let src = std::fs::read_to_string(f).expect("read");
            let mut fe = with_stdlib();
            let msgs = fe.process_source(&src);
            let errs = render_errors(&src, &msgs);
            if !errs.is_empty() {
                failures.push(format!("{}:\n  {}", f.display(), errs.join("\n  ")));
                continue;
            }
            round_trip(&fe, &f.display().to_string());
        }
        assert!(failures.is_empty(), "stdlib corpus failures:\n{}", failures.join("\n"));
    });
}

#[test]
fn reject_corpus() {
    let files = lean_files("tests/lean/stdlib/reject");
    assert!(files.len() >= 3);
    big_stack(move || {
        let mut failures = Vec::new();
        for f in files {
            let src = std::fs::read_to_string(&f).expect("read");
            let needles: Vec<&str> =
                src.lines().filter_map(|l| l.trim().strip_prefix("-- expect-error:")).map(str::trim).collect();
            assert!(!needles.is_empty(), "{}: no `-- expect-error:` line", f.display());
            // Load the imports first, so that only the file's own
            // declarations are counted.
            let mut fe = with_stdlib();
            let imports: String = src.lines().filter(|l| l.starts_with("import ")).map(|l| format!("{l}\n")).collect();
            let errs = render_errors(&imports, &fe.process_source(&imports));
            assert!(errs.is_empty(), "{}: imports: {errs:?}", f.display());
            let n0 = fe.decls.len();
            let msgs = fe.process_source(&src);
            let errs = render_errors(&src, &msgs);
            for n in needles {
                if !errs.iter().any(|e| e.contains(n)) {
                    failures.push(format!(
                        "{}: expected error containing {n:?}, got:\n  {}",
                        f.display(),
                        errs.join("\n  ")
                    ));
                }
            }
            assert_eq!(fe.decls.len(), n0, "{}: a rejected declaration was added", f.display());
        }
        assert!(failures.is_empty(), "reject corpus failures:\n{}", failures.join("\n"));
    });
}

/// The axioms of an export depend on its imports: `Classical.choice`
/// appears (as a standard axiom) exactly when `Classical` is imported, and
/// `#print axioms` lists it for the theorems that use it.
#[test]
fn classical_axiom_only_when_imported() {
    big_stack(|| {
        let axioms = |src: &str| {
            let mut fe = with_stdlib();
            let msgs = fe.process_source(src);
            let errs = render_errors(src, &msgs);
            assert!(errs.is_empty(), "{errs:?}");
            let text = export::write(&fe.decls, Some(&fe.env));
            let v = export::replay(&text);
            assert!(v.is_accept(), "{v:?}");
            assert!(v.axioms.iter().all(|a| a.standard));
            let idx = syntax::LineIndex::new(src);
            let infos: Vec<String> = msgs.iter().filter(|m| !m.is_error()).map(|m| m.render(&idx)).collect();
            let mut names: Vec<String> = v.axioms.iter().map(|a| a.name.to_string()).collect();
            names.sort();
            (names, infos)
        };
        let (names, _) = axioms("import BitVec\ntheorem t (a b : Nat) : a + b = b + a := by omega\n");
        assert_eq!(names, ["Quot.sound", "propext"]);
        let (names, infos) = axioms(
            "import Classical\ntheorem t (p : Prop) : p ∨ ¬p := Classical.em p\n#print axioms t\n\
             theorem u : 2 = 2 := rfl\n#print axioms u\n",
        );
        assert_eq!(names, ["Classical.choice", "Quot.sound", "propext"]);
        assert!(infos.iter().any(|m| m.contains("'t' depends on axioms: [propext, Classical.choice, Quot.sound]")), "{infos:?}");
        assert!(infos.iter().any(|m| m.contains("'u' does not depend on any axioms")), "{infos:?}");
    });
}

/// `import` errors: unknown modules are reported, and a module is
/// elaborated once however often it is imported.
#[test]
fn import_resolution() {
    big_stack(|| {
        let mut fe = with_stdlib();
        let src = "import NoSuchModule\n";
        let errs = render_errors(src, &fe.process_source(src));
        assert!(errs.iter().any(|e| e.contains("unknown module `NoSuchModule`")), "{errs:?}");
        let src = "import Fin\nimport NatLemmas\nimport Fin\n";
        let errs = render_errors(src, &fe.process_source(src));
        assert!(errs.is_empty(), "{errs:?}");
        let n = fe.decls.len();
        let src = "import Fin\n";
        let errs = render_errors(src, &fe.process_source(src));
        assert!(errs.is_empty(), "{errs:?}");
        assert_eq!(fe.decls.len(), n);
    });
}

/// 1000 concrete 64-bit facts (`+`, `*`, `rotateRight`, `signExtend`, the
/// `adc` flags), each checked by `decide` (elaborator evaluation, then the
/// kernel). Run with `cargo test --release -p basalt-tactic --test stdlib
/// -- --ignored --nocapture`.
#[test]
#[ignore]
fn timing_1000_bitvec_facts() {
    const M: u128 = 1 << 64;
    let mut seed: u64 = 0x9e3779b97f4a7c15;
    let mut next = move || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let sint = |v: u64| v as i64 as i128;
    let b = |t: bool| if t { "true" } else { "false" };
    let mut src = String::from("import BitVec\nopen BitVec\n");
    for i in 0..1000 {
        let (x, y) = (next(), next());
        let line = match i % 5 {
            0 => format!("example : (0x{x:x} : BitVec 64) + 0x{y:x} = 0x{:x} := by decide\n", x.wrapping_add(y)),
            1 => format!("example : (0x{x:x} : BitVec 64) * 0x{y:x} = 0x{:x} := by decide\n", x.wrapping_mul(y)),
            2 => {
                let r = (y % 64) as u32;
                format!("example : rotateRight (0x{x:x} : BitVec 64) {r} = 0x{:x} := by decide\n", x.rotate_right(r))
            }
            3 => {
                let v = x as u8;
                format!("example : signExtend 64 (0x{v:x} : BitVec 8) = 0x{:x} := by decide\n", v as i8 as i64 as u64)
            }
            _ => {
                // cmp x, y = AddWithCarry(x, NOT y, 1)
                let ny = !y;
                let usum = x as u128 + ny as u128 + 1;
                let r = (usum % M) as u64;
                let (n, z, c) = (r >> 63 == 1, r == 0, r as u128 != usum);
                let v = sint(r) != sint(x) + sint(ny) + 1;
                format!(
                    "example : (adc (0x{x:x} : BitVec 64) (~~~0x{y:x}) true).2 = ⟨{}, {}, {}, {}⟩ := by decide\n",
                    b(n),
                    b(z),
                    b(c),
                    b(v)
                )
            }
        };
        src.push_str(&line);
    }
    big_stack(move || {
        let mut fe = with_stdlib();
        let imports = "import BitVec\n";
        assert!(render_errors(imports, &fe.process_source(imports)).is_empty());
        let t = std::time::Instant::now();
        let msgs = fe.process_source(&src);
        let dt = t.elapsed();
        let errs = render_errors(&src, &msgs);
        assert!(errs.is_empty(), "{}", errs.join("\n"));
        println!("1000 BitVec 64 facts by decide: {dt:?} ({:?} per fact)", dt / 1000);
        assert!(dt.as_secs_f64() < 60.0);
    });
}
