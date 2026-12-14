//! `arm64-oracle`: generate ARM64 test vectors on real hardware or QEMU and
//! check vector files.
//!
//! ```text
//! arm64-oracle gen --class CLASS --seed N --count N --out FILE [--qemu]
//! arm64-oracle check (--refsim | --native | --qemu) FILE...
//! arm64-oracle classes
//! ```

use prover_arm64::oracle::{self, Runner};
use prover_arm64::vectors::VecFile;
use prover_arm64::{cases, sys};
use std::process::ExitCode;

fn usage() -> ExitCode {
    eprintln!(
        "usage:\n  arm64-oracle gen --class CLASS --seed N --count N --out FILE [--qemu]\n  \
         arm64-oracle check (--refsim | --native | --qemu) FILE...\n  arm64-oracle classes"
    );
    ExitCode::from(2)
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("gen") => cmd_gen(&args[1..]),
        Some("check") => check(&args[1..]),
        Some("classes") => {
            println!("integer (native or --qemu): {}", cases::INT_CLASSES.join(" "));
            println!("system (--qemu only): {}", sys::CLASSES.join(" "));
            ExitCode::SUCCESS
        }
        _ => usage(),
    }
}

fn cmd_gen(args: &[String]) -> ExitCode {
    let (mut class, mut seed, mut count, mut out, mut runner) = (None, 1u64, 1000usize, None, Runner::Native);
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--class" => class = it.next().cloned(),
            "--seed" => seed = it.next().and_then(|s| s.parse().ok()).unwrap_or(seed),
            "--count" => count = it.next().and_then(|s| s.parse().ok()).unwrap_or(count),
            "--out" => out = it.next().cloned(),
            "--qemu" => runner = Runner::Qemu,
            "--native" => runner = Runner::Native,
            _ => return usage(),
        }
    }
    let Some(class) = class else { return usage() };
    match oracle::generate(&class, seed, count, runner) {
        Ok(f) => {
            let text = f.write();
            match out {
                Some(p) => {
                    if let Err(e) = std::fs::write(&p, &text) {
                        eprintln!("writing {p}: {e}");
                        return ExitCode::FAILURE;
                    }
                    eprintln!("wrote {} vectors ({} bytes) to {p}", f.vectors.len(), text.len());
                }
                None => print!("{text}"),
            }
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::FAILURE
        }
    }
}

fn check(args: &[String]) -> ExitCode {
    let mut mode = None;
    let mut files = vec![];
    for a in args {
        match a.as_str() {
            "--refsim" => mode = Some(None),
            "--native" => mode = Some(Some(Runner::Native)),
            "--qemu" => mode = Some(Some(Runner::Qemu)),
            _ if a.starts_with("--") => return usage(),
            _ => files.push(a.clone()),
        }
    }
    let Some(mode) = mode else { return usage() };
    if files.is_empty() {
        return usage();
    }
    let mut ok = true;
    for p in files {
        let f = match std::fs::read_to_string(&p).map_err(|e| e.to_string()).and_then(|t| VecFile::parse(&t)) {
            Ok(f) => f,
            Err(e) => {
                eprintln!("{p}: {e}");
                ok = false;
                continue;
            }
        };
        let rep = match mode {
            None => oracle::check_refsim(&f, false),
            Some(r) => match oracle::check_replay(&f, r) {
                Ok(rep) => rep,
                Err(e) => {
                    eprintln!("{p}: {e}");
                    ok = false;
                    continue;
                }
            },
        };
        for m in rep.failures.iter().take(50) {
            eprintln!("{p}: MISMATCH {m}");
        }
        println!(
            "{p}: {} checked, {} skipped, {} mismatches",
            rep.checked,
            rep.skipped,
            rep.failures.len()
        );
        ok &= rep.ok();
    }
    if ok { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}
