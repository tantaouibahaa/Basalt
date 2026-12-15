//! Parses a file, prints it, re-parses the output and reports the first
//! command whose tree changed.
//!
//! Usage: `cargo run -p basalt-syntax --example roundtrip -- FILE`

use syntax::{parse_file, printer};

fn key<T: std::fmt::Debug>(x: &T) -> String {
    let s = format!("{x:#?}");
    let mut out = String::new();
    let mut it = s.chars().peekable();
    while let Some(c) = it.next() {
        if c == '@' && it.peek().is_some_and(|d| d.is_ascii_digit()) {
            while it.peek().is_some_and(|d| d.is_ascii_digit() || *d == '.') {
                it.next();
            }
        }
        out.push(c);
    }
    out
}

fn main() {
    let path = std::env::args().nth(1).expect("usage: roundtrip FILE");
    let src = std::fs::read_to_string(&path).expect("cannot read file");
    let (m1, d1) = parse_file(&src);
    println!("original diagnostics: {}", d1.len());
    let printed = printer::print_module(&m1);
    let (m2, d2) = parse_file(&printed);
    for d in &d2 {
        println!("reparse diagnostic: {d:?}");
    }
    for (i, (a, b)) in m1.commands.iter().zip(&m2.commands).enumerate() {
        if key(a) != key(b) {
            println!(
                "command {i} differs:\n--- source:\n{}\n--- printed:\n{}",
                a.span.text(&src),
                printer::print_command(a)
            );
            println!("--- reparsed:\n{}", printer::print_command(b));
            return;
        }
    }
    if m1.commands.len() != m2.commands.len() {
        println!(
            "command count differs: {} vs {}",
            m1.commands.len(),
            m2.commands.len()
        );
    } else if d2.is_empty() {
        println!("round trip ok");
    }
}
