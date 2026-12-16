//! `arm64-oracle`: generate ARM64 test vectors on real hardware or QEMU and
//! check vector files.
//!
//! ```text
//! arm64-oracle gen --class CLASS --seed N --count N --out FILE [--qemu]
//! arm64-oracle check (--refsim | --native | --qemu) FILE...
//! arm64-oracle classes
//! arm64-oracle subset ISA_SUBSET_OUTPUT [--source TEXT] [--out FILE]
//! arm64-oracle extract [--data] --elf PATH --symbol NAME [--namespace NS] [--name BASE] [--out FILE]
//! arm64-oracle closure --elf PATH (--symbol NAME)... [--sink SUBSTR]... [--extern NAME]... [--namespace NS] --out-dir DIR --cfg FILE
//! ```

use basalt_arm64::oracle::{self, Runner};
use basalt_arm64::vectors::VecFile;
use basalt_arm64::{cases, fppair, sys};
use std::process::ExitCode;

fn usage() -> ExitCode {
    eprintln!(
        "usage:\n  arm64-oracle gen --class CLASS --seed N --count N --out FILE [--qemu]\n  \
         arm64-oracle check (--refsim | --native | --qemu) FILE...\n  arm64-oracle classes\n  \
         arm64-oracle subset ISA_SUBSET_OUTPUT [--source TEXT] [--out FILE]\n  \
         arm64-oracle extract [--data] --elf PATH --symbol NAME [--namespace NS] [--name BASE] [--out FILE]\n  \
         arm64-oracle closure --elf PATH (--symbol NAME)... [--sink SUBSTR]... [--extern NAME]... [--namespace NS] --out-dir DIR --cfg FILE"
    );
    ExitCode::from(2)
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("gen") => cmd_gen(&args[1..]),
        Some("check") => check(&args[1..]),
        Some("subset") => cmd_subset(&args[1..]),
        Some("extract") => cmd_extract(&args[1..]),
        Some("closure") => cmd_closure(&args[1..]),
        Some("classes") => {
            println!("integer (native or --qemu): {}", cases::INT_CLASSES.join(" "));
            println!("system (--qemu only): {}", sys::all_classes().join(" "));
            println!("SIMD&FP pairs (--qemu only): {}", fppair::CLASS);
            println!("SIMD&FP loads, stores and moves (--qemu only): {}", basalt_arm64::simd::CLASSES.join(" "));
            println!("probes (--qemu only): {}", basalt_arm64::probe::CLASSES.join(" "));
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

/// Annotate `tools/isa-subset.sh` output with oracle coverage.
fn cmd_subset(args: &[String]) -> ExitCode {
    let (mut input, mut source, mut out) = (None, String::from("(unknown ELF)"), None);
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--source" => source = it.next().cloned().unwrap_or_default(),
            "--out" => out = it.next().cloned(),
            _ if input.is_none() => input = Some(a.clone()),
            _ => return usage(),
        }
    }
    let Some(input) = input else { return usage() };
    let text = match std::fs::read_to_string(&input) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("{input}: {e}");
            return ExitCode::FAILURE;
        }
    };
    let subset = match basalt_arm64::isa::parse_script_output(&text) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("{input}: {e}");
            return ExitCode::FAILURE;
        }
    };
    let rendered = basalt_arm64::isa::render(&subset, &source);
    match out {
        Some(p) => {
            if let Err(e) = std::fs::write(&p, rendered) {
                eprintln!("{p}: {e}");
                return ExitCode::FAILURE;
            }
        }
        None => print!("{rendered}"),
    }
    ExitCode::SUCCESS
}

/// Extract a function's instruction words from an ELF image as a `.lean`
/// file (`def <BASE>Code`, `def <BASE>Addr`, `def <BASE>Len`), or with
/// `--data` a data object's initial 64-bit entries (`def <BASE>Data`).
fn cmd_extract(args: &[String]) -> ExitCode {
    let (mut elf, mut symbol, mut ns, mut name, mut out) = (None, None, String::from("PtOs"), None, None);
    let mut is_data = false;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--data" => is_data = true,
            "--elf" => elf = it.next().cloned(),
            "--symbol" => symbol = it.next().cloned(),
            "--namespace" => ns = it.next().cloned().unwrap_or(ns),
            "--name" => name = it.next().cloned(),
            "--out" => out = it.next().cloned(),
            _ => return usage(),
        }
    }
    let (Some(elf), Some(symbol)) = (elf, symbol) else { return usage() };
    let data = match std::fs::read(&elf) {
        Ok(d) => d,
        Err(e) => {
            eprintln!("{elf}: {e}");
            return ExitCode::FAILURE;
        }
    };
    if is_data {
        let x = match basalt_arm64::extract::extract_data(&data, &symbol) {
            Ok(x) => x,
            Err(e) => {
                eprintln!("{elf}: {e}");
                return ExitCode::FAILURE;
            }
        };
        let base = name.unwrap_or_else(|| basalt_arm64::extract::lean_base_name(&symbol));
        let text = basalt_arm64::extract::render_lean_data(&x, &elf, &ns, &base);
        return write_out(out, &text, &format!("{} entries of `{symbol}` at {:#x}", x.quads.len(), x.start));
    }
    let x = match basalt_arm64::extract::extract(&data, &symbol) {
        Ok(x) => x,
        Err(e) => {
            eprintln!("{elf}: {e}");
            return ExitCode::FAILURE;
        }
    };
    let base = name.unwrap_or_else(|| basalt_arm64::extract::lean_base_name(&symbol));
    let text = basalt_arm64::extract::render_lean(&x, &elf, &ns, &base);
    write_out(out, &text, &format!("{} words of `{symbol}` at {:#x}", x.words.len(), x.start))
}

/// Extract a function and its call closure: one `.lean` file per function
/// in `--out-dir`, and the basic blocks of each in `--cfg`.
fn cmd_closure(args: &[String]) -> ExitCode {
    let (mut elf, mut ns, mut dir, mut cfg) = (None, String::from("PtOs.Bin"), None, None);
    let (mut symbols, mut sinks, mut externs) = (Vec::new(), Vec::new(), Vec::new());
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--elf" => elf = it.next().cloned(),
            "--symbol" => symbols.extend(it.next().cloned()),
            "--namespace" => ns = it.next().cloned().unwrap_or(ns),
            "--sink" => sinks.extend(it.next().cloned()),
            "--extern" => externs.extend(it.next().cloned()),
            "--out-dir" => dir = it.next().cloned(),
            "--cfg" => cfg = it.next().cloned(),
            _ => return usage(),
        }
    }
    let (Some(elf), Some(dir), Some(cfg)) = (elf, dir, cfg) else { return usage() };
    if symbols.is_empty() {
        return usage();
    }
    let data = match std::fs::read(&elf) {
        Ok(d) => d,
        Err(e) => {
            eprintln!("{elf}: {e}");
            return ExitCode::FAILURE;
        }
    };
    let (c, files, text) = match basalt_arm64::cfg::closure_files(&data, &elf, &symbols, &ns, &sinks, &externs) {
        Ok(x) => x,
        Err(e) => {
            eprintln!("{elf}: {e}");
            return ExitCode::FAILURE;
        }
    };
    for (name, t) in &files {
        let p = std::path::Path::new(&dir).join(name);
        if let Err(e) = std::fs::write(&p, t) {
            eprintln!("{}: {e}", p.display());
            return ExitCode::FAILURE;
        }
    }
    let words: usize = c.funcs.iter().map(|f| f.words.len()).sum();
    write_out(Some(cfg), &text, &format!("{} functions ({words} words), {} sinks, {} externs", c.funcs.len(), c.sinks.len(), c.externs.len()))
}

fn write_out(out: Option<String>, text: &str, what: &str) -> ExitCode {
    match out {
        Some(p) => {
            if let Err(e) = std::fs::write(&p, text) {
                eprintln!("{p}: {e}");
                return ExitCode::FAILURE;
            }
            eprintln!("wrote {what} to {p}");
        }
        None => print!("{text}"),
    }
    ExitCode::SUCCESS
}
