//! `arm64-validate`: check the ARM64 model against vectors at scale
//! (VECTORS.md §10).
//!
//! ```text
//! arm64-validate full [--seed N] [--per-opcode N] [--threads N] [--class C]... [--out DIR] [--resume]
//! arm64-validate check [--kernel] FILE...
//! arm64-validate inventory
//! ```
//!
//! `full` draws `--per-opcode` vectors (default 100000) for every opcode of
//! the inventory, records them under QEMU, checks them against the model
//! and writes `report.md` and the mismatching vectors to `--out`. It also
//! keeps `report.partial.md` (rewritten every few minutes) and
//! `checkpoint.txt` (after every class) there; `--resume` continues an
//! interrupted run from the checkpoint. `check` checks vector files (fast
//! path, or `--kernel`).

use arm64_validate::{check, full, model};
use basalt_arm64::opcodes;
use basalt_arm64::vectors::VecFile;
use std::path::PathBuf;
use std::process::ExitCode;

fn usage() -> ExitCode {
    eprintln!(
        "usage:\n  arm64-validate full [--seed N] [--per-opcode N] [--threads N] [--class C]... [--out DIR] [--resume]\n  \
         arm64-validate check [--kernel] FILE...\n  arm64-validate inventory"
    );
    ExitCode::from(2)
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("inventory") => {
            for o in opcodes::ALL {
                println!("{}\t{}", o.name, o.ctor);
            }
            ExitCode::SUCCESS
        }
        Some("full") => model::big_stack(move || cmd_full(&args[1..])),
        Some("check") => model::big_stack(move || cmd_check(&args[1..])),
        _ => usage(),
    }
}

fn load() -> Option<elab::Frontend> {
    let t = std::time::Instant::now();
    match model::load() {
        Ok(fe) => {
            eprintln!("model loaded in {:.1?}", t.elapsed());
            Some(fe)
        }
        Err(e) => {
            eprintln!("loading the model: {e}");
            None
        }
    }
}

fn cmd_full(args: &[String]) -> ExitCode {
    let mut cfg = full::Config::default();
    let mut out = PathBuf::from("arm64-validation");
    let mut it = args.iter();
    while let Some(a) = it.next() {
        let mut num = || it.next().and_then(|s| s.parse::<u64>().ok());
        match a.as_str() {
            "--seed" => cfg.seed = num().unwrap_or(cfg.seed),
            "--per-opcode" => cfg.per_opcode = num().unwrap_or(cfg.per_opcode as u64) as usize,
            "--threads" => cfg.threads = num().unwrap_or(cfg.threads as u64).max(1) as usize,
            "--class" => match it.next() {
                Some(c) => cfg.classes.push(c.clone()),
                None => return usage(),
            },
            "--resume" => cfg.resume = true,
            "--out" => match it.next() {
                Some(d) => out = PathBuf::from(d),
                None => return usage(),
            },
            _ => return usage(),
        }
    }
    if !basalt_arm64::qemu::available() {
        eprintln!("QEMU (qemu-system-aarch64) and llvm-mc/llvm-objcopy are needed");
        return ExitCode::FAILURE;
    }
    let Some(fe) = load() else { return ExitCode::FAILURE };
    if let Err(e) = std::fs::create_dir_all(&out) {
        eprintln!("creating {}: {e}", out.display());
        return ExitCode::FAILURE;
    }
    cfg.snapshot = Some(out.join("report.partial.md"));
    cfg.checkpoint = Some(out.join("checkpoint.txt"));
    // Progress lines must not abort the run if stderr cannot be written
    // (`eprintln!` panics then).
    let progress = |line: String| {
        use std::io::Write as _;
        let _ = writeln!(std::io::stderr(), "{line}");
    };
    let r = match full::run(&fe.env, &cfg, &progress) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::FAILURE;
        }
    };
    let text = full::render(&r, &cfg);
    let _ = std::fs::write(out.join("report.md"), &text);
    for mut f in full::mismatch_files(&r) {
        for (i, v) in f.vectors.iter_mut().enumerate() {
            v.index = i;
        }
        let _ = std::fs::write(out.join(format!("mismatches-{}.vec", f.class)), f.write());
    }
    print!("{text}");
    eprintln!("wrote {}", out.join("report.md").display());
    if r.ok() { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}

fn cmd_check(args: &[String]) -> ExitCode {
    let kernel = args.iter().any(|a| a == "--kernel");
    let files: Vec<&String> = args.iter().filter(|a| !a.starts_with("--")).collect();
    if files.is_empty() {
        return usage();
    }
    let Some(fe) = load() else { return ExitCode::FAILURE };
    let ev = eval::Evaluator::new(&fe.env).expect("evaluator");
    let mut ok = true;
    for p in files {
        let f = match std::fs::read_to_string(p).map_err(|e| e.to_string()).and_then(|t| VecFile::parse(&t)) {
            Ok(f) => f,
            Err(e) => {
                eprintln!("{p}: {e}");
                ok = false;
                continue;
            }
        };
        let t = std::time::Instant::now();
        let mut bad = 0;
        for v in &f.vectors {
            let r = if kernel { check::kernel_verdict(&fe.env, v, &f.reserved) } else { check::fast_verdict(&ev, v, &f.reserved) };
            if r != check::Verdict::Agree {
                bad += 1;
                if bad <= 10 {
                    let d = check::diffs(&ev, v, &f.reserved).unwrap_or_default();
                    let insns: Vec<&str> = v.insns.iter().map(|i| i.1.as_str()).collect();
                    eprintln!("{p} vector {} ({}): {r:?} {}", v.index, insns.join("; "), d.join(", "));
                }
            }
        }
        println!("{p}: {} vectors, {bad} not agreeing, {:.1?}", f.vectors.len(), t.elapsed());
        ok &= bad == 0;
    }
    if ok { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}
