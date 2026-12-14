//! The ARM64 model (`arm64/model/Arm64/*.lean`): every module elaborates,
//! every declaration is kernel-checked and the export round trips through
//! `export::replay` and `checker2`; no model definition is compiled by
//! well-founded recursion (which would not compute in the kernel); and a
//! deterministic sample of the recorded test vectors (`arm64/vectors/*.vec`,
//! format `arm64/VECTORS.md`) is turned into
//! `example : runVector ⟨…⟩ = true := by decide` and checked.
//!
//! `ARM64_VECTORS=all` runs every vector instead of the sample (use a
//! release build: `cargo test --release -p prover-tactic --test arm64_model
//! -- vectors --nocapture`); `ARM64_VECTORS=<n>` samples `n` per class.
//! `ARM64_VECTOR_DUMP=<dir>` writes the generated `.lean` files there, for
//! `prover -I arm64/model stdlib/Prelude.lean <file>`.

mod common;

use common::{big_stack, render_errors, root, round_trip, with_stdlib};
use elab::Frontend;
use kernel::env::Declaration;
use prover_arm64::vectors::{Item, VecFile, Vector};
use std::fmt::Write as _;

const MODULES: [&str; 8] = [
    "Arm64.Bits",
    "Arm64.State",
    "Arm64.Decode",
    "Arm64.MMU",
    "Arm64.Exec",
    "Arm64.Vector",
    "Arm64.Examples",
    "Arm64.Proofs",
];

/// A frontend with the Prelude, `stdlib/` and `arm64/model/` on the path.
fn with_model() -> Frontend {
    let mut fe = with_stdlib();
    fe.search_path.push(root().join("arm64/model"));
    fe
}

fn load(fe: &mut Frontend, src: &str) {
    let errs = render_errors(src, &fe.process_source(src));
    assert!(errs.is_empty(), "{src}:\n{}", errs.join("\n"));
}

#[test]
fn model_modules_round_trip() {
    big_stack(|| {
        let mut fe = with_model();
        let t = std::time::Instant::now();
        for m in MODULES {
            load(&mut fe, &format!("import {m}\n"));
            assert!(fe.imported.contains(m), "{m}");
        }
        println!("model, examples and proofs: {:?}", t.elapsed());
        // Everything that must compute is structural.
        let wf = kernel::Name::from("WellFounded.fix");
        for d in &fe.decls {
            if let Declaration::Definition { name, value, .. } = d
                && name.to_string().starts_with("Arm64.")
            {
                let mut uses_wf = false;
                value.for_each(&mut |e, _| {
                    if e.is_const_named(&wf) {
                        uses_wf = true;
                    }
                    !uses_wf
                });
                assert!(!uses_wf, "{name} is compiled by well-founded recursion");
            }
        }
        round_trip(&fe, "arm64 model");
    });
}

/// `example : runVector ⟨…⟩ = true := by decide` for one vector.
fn lean_vector(v: &Vector, reserved: &[String], class: &str) -> String {
    let hex = |x: u64| format!("0x{x:x}");
    let item = |i: &Item| match i {
        Item::X(n, x) => format!(".X {n} {}", hex(*x)),
        Item::Nzcv(f) => format!(".NZCV {f}"),
        Item::Daif(f) => format!(".DAIF {f}"),
        Item::El(e) => format!(".EL {e}"),
        Item::SpSel(s) => format!(".SPSEL {s}"),
        Item::Pc(x) => format!(".PC {}", hex(*x)),
        Item::Sys(r, x) => format!(".SYS .{r} {}", hex(*x)),
        Item::Mem(a, bytes) => {
            let bs: Vec<String> = bytes.iter().map(|b| b.to_string()).collect();
            format!(".MEM {} [{}]", hex(*a), bs.join(", "))
        }
    };
    let name = |n: &str| -> String {
        if let Some(r) = n.strip_prefix("SYS ") {
            format!(".SYS .{r}")
        } else if let Some(k) = n.strip_prefix('X') {
            format!(".X {k}")
        } else {
            format!(".{n}")
        }
    };
    let insns: Vec<String> = v.insns.iter().map(|(w, _)| format!("0x{w:08x}")).collect();
    let res: Vec<String> = reserved.iter().filter_map(|r| r.strip_prefix('X').map(str::to_string)).collect();
    let pre: Vec<String> = v.pre.iter().map(item).collect();
    let post: Vec<String> = v.post.iter().map(item).collect();
    let unchecked: Vec<String> = v.unchecked.iter().map(|(n, _)| name(n)).collect();
    let text: Vec<&str> = v.insns.iter().map(|(_, t)| t.as_str()).collect();
    let mut s = String::new();
    let _ = writeln!(s, "-- {class} {}: {}", v.index, text.join("; "));
    let _ = writeln!(
        s,
        "example : runVector {{ insns := [{}], reserved := [{}], pre := [{}], post := [{}], unchecked := [{}] }} = true := by decide",
        insns.join(", "),
        res.join(", "),
        pre.join(", "),
        post.join(", "),
        unchecked.join(", ")
    );
    s
}

fn vector_files() -> Vec<std::path::PathBuf> {
    let mut v: Vec<_> = std::fs::read_dir(root().join("arm64/vectors"))
        .expect("arm64/vectors")
        .map(|e| e.expect("entry").path())
        .filter(|p| p.extension().is_some_and(|x| x == "vec"))
        .collect();
    v.sort();
    v
}

/// A deterministic sample: `n` vectors evenly spaced through the file.
fn sample(len: usize, n: usize) -> Vec<usize> {
    if n >= len {
        return (0..len).collect();
    }
    (0..n).map(|k| k * len / n).collect()
}

#[test]
fn vectors() {
    let per_class = match std::env::var("ARM64_VECTORS").as_deref() {
        Ok("all") => usize::MAX,
        Ok(n) => n.parse().expect("ARM64_VECTORS: a number or `all`"),
        Err(_) => 50,
    };
    let dump = std::env::var("ARM64_VECTOR_DUMP").ok();
    big_stack(move || {
        let mut fe = with_model();
        load(&mut fe, "import Arm64.Vector\nopen Arm64\n");
        let mut failures = Vec::new();
        let mut total = 0;
        let t = std::time::Instant::now();
        for path in vector_files() {
            let text = std::fs::read_to_string(&path).expect("read");
            let f = VecFile::parse(&text).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            let mut src = String::from("import Arm64.Vector\nopen Arm64\n\n");
            let tc = std::time::Instant::now();
            let picked = sample(f.vectors.len(), per_class);
            for &i in &picked {
                let one = lean_vector(&f.vectors[i], &f.reserved, &f.class);
                src.push_str(&one);
                let errs = render_errors(&one, &fe.process_source(&one));
                if !errs.is_empty() {
                    let first = errs[0].lines().next().unwrap_or("").to_string();
                    failures.push(format!("{} vector {i}: {}\n    {first}", f.class, one.lines().next().unwrap_or("")));
                }
            }
            total += picked.len();
            println!("{}: {} vectors in {:?}", f.class, picked.len(), tc.elapsed());
            if let Some(d) = &dump {
                std::fs::create_dir_all(d).expect("dump dir");
                std::fs::write(std::path::Path::new(d).join(format!("{}.lean", f.class)), src).expect("dump");
            }
        }
        println!("{total} vectors in {:?}", t.elapsed());
        assert!(failures.is_empty(), "{} of {total} vectors disagree:\n{}", failures.len(), failures.join("\n"));
    });
}
