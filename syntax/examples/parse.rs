//! Parses a file and prints its diagnostics and the pretty-printed tree.
//!
//! Usage: `cargo run -p basalt-syntax --example parse -- FILE [--ast|--names]`

use syntax::{LineIndex, parse_file, printer};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let Some(path) = args.get(1) else {
        eprintln!("usage: parse FILE [--ast|--names]");
        std::process::exit(2);
    };
    let src = std::fs::read_to_string(path).expect("cannot read file");
    let (module, diags) = parse_file(&src);
    let index = LineIndex::new(&src);
    for d in &diags {
        println!("{path}:{}", d.render(&index));
    }
    if args.iter().any(|a| a == "--names") {
        println!("{}", module.decl_names().join(" "));
    } else if args.iter().any(|a| a == "--ast") {
        println!("{module:#?}");
    } else {
        print!("{}", printer::print_module(&module));
    }
}
