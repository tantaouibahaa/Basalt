//! `basalt-rust UNIT --root DIR [--out FILE | --check]`: translate a unit
//! of Rust source (see `rust/README.md`) into a Basalt file.
//!
//! Without `--out` the output goes to stdout. With `--check` the output is
//! compared with the unit's checked-in file instead (exit status 1 if they
//! differ).

use basalt_rust::translate::translate_unit;
use basalt_rust::units::UNITS;
use std::path::PathBuf;
use std::process::ExitCode;

fn usage() -> ExitCode {
    eprintln!("usage: basalt-rust UNIT --root DIR [--out FILE | --check]");
    eprintln!("units: {}", UNITS.iter().map(|u| u.name).collect::<Vec<_>>().join(", "));
    ExitCode::from(2)
}

fn main() -> ExitCode {
    let mut args = std::env::args().skip(1);
    let Some(name) = args.next() else { return usage() };
    let Some(unit) = UNITS.iter().find(|u| u.name == name) else { return usage() };
    let (mut root, mut out, mut check) = (None, None, false);
    while let Some(a) = args.next() {
        match a.as_str() {
            "--root" => root = args.next().map(PathBuf::from),
            "--out" => out = args.next().map(PathBuf::from),
            "--check" => check = true,
            _ => return usage(),
        }
    }
    let Some(root) = root else { return usage() };
    let text = match translate_unit(unit, &root) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::FAILURE;
        }
    };
    if check {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..").join(unit.output);
        let old = std::fs::read_to_string(&path).unwrap_or_default();
        if old == text {
            println!("{}: up to date", unit.output);
            return ExitCode::SUCCESS;
        }
        eprintln!("{}: differs from the translation of {}", unit.output, root.display());
        return ExitCode::FAILURE;
    }
    match out {
        Some(p) => {
            if let Err(e) = std::fs::write(&p, text) {
                eprintln!("{}: {e}", p.display());
                return ExitCode::FAILURE;
            }
        }
        None => print!("{text}"),
    }
    ExitCode::SUCCESS
}
