//! `selfcheck-convert FILE.pexp [NAMESPACE]`: print the export as Basalt
//! source in the formal syntax of `selfcheck/Selfcheck/Typing.lean`.

use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some(path) = args.first() else {
        eprintln!("usage: selfcheck-convert FILE.pexp [NAMESPACE]");
        return ExitCode::from(2);
    };
    let ns = args.get(1).map_or("Corpus", String::as_str);
    let text = match std::fs::read_to_string(path) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("selfcheck-convert: cannot read {path}: {e}");
            return ExitCode::from(2);
        }
    };
    match selfcheck::convert(&text, ns) {
        Ok(c) => {
            print!("{}", c.lean);
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("selfcheck-convert: {e}");
            ExitCode::FAILURE
        }
    }
}
