//! `prover-lsp`: the language server, speaking LSP on stdin/stdout.

#![forbid(unsafe_code)]

use std::process::ExitCode;

fn main() -> ExitCode {
    if std::env::args().skip(1).any(|a| a == "-h" || a == "--help") {
        println!("usage: prover-lsp\n\nSpeaks the Language Server Protocol on stdin/stdout. See lsp/README.md.");
        return ExitCode::SUCCESS;
    }
    let code = prover_lsp::server::run(std::io::stdin(), std::io::stdout().lock());
    ExitCode::from(code as u8)
}
