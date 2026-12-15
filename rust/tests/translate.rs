//! The translator on small programs: what it produces for the supported
//! subset, and that it refuses what is outside it.

use basalt_rust::translate::{Unit, translate_source};

const T: Unit = Unit {
    name: "test",
    file: "src/t.rs",
    namespace: "T",
    output: "T.lean",
    extern_consts: &[],
    extern_fns: &[],
    boards: &[],
    lock_type: "crate::sync::IrqSpinLock",
    revision: "test",
    copies: "",
};

fn ok(src: &str) -> String {
    translate_source(&T, src, &[]).unwrap_or_else(|e| panic!("{e}\n{src}"))
}

fn refused(src: &str, msg: &str) {
    match translate_source(&T, src, &[]) {
        Ok(t) => panic!("translated:\n{t}"),
        Err(e) => assert!(e.contains(msg), "{e}"),
    }
}

#[test]
fn arithmetic_is_checked() {
    let t = ok("pub fn f(a: usize, b: usize) -> usize { a + b - 1 }");
    assert!(t.contains("Rust.add c.ov a b"), "{t}");
    assert!(t.contains("Rust.sub c.ov"), "{t}");
    let t = ok("pub fn f(a: usize, b: usize) -> usize { a / b }");
    assert!(t.contains("Rust.div a b"), "{t}");
    let t = ok("pub fn f(a: u64) -> u64 { a << 3 }");
    assert!(t.contains("<<<"), "{t}");
}

#[test]
fn arrays_are_bounds_checked() {
    let t = ok("pub fn f(a: [u64; 4], i: usize) -> u64 { a[i] }");
    assert!(t.contains("Rust.index"), "{t}");
}

#[test]
fn panics_are_outcomes() {
    let t = ok("pub fn f(a: usize) -> usize { assert!(a != 0); a }");
    assert!(t.contains(".panic"), "{t}");
    let t = ok("pub fn f(a: usize) -> usize { if a == 0 { panic!(\"zero\") } a }");
    assert!(t.contains(".panic"), "{t}");
}

#[test]
fn structs_and_mut_self() {
    let t = ok("pub struct P { pub x: usize }\nimpl P { fn bump(&mut self) { self.x += 1; } }");
    assert!(t.contains("structure P where"), "{t}");
    assert!(t.contains("def P.bump"), "{t}");
    assert!(t.contains("Rust.add c.ov"), "{t}");
}

#[test]
fn outside_the_subset() {
    refused("pub fn f(a: usize) -> usize { let mut x = a; while x > 0 { x -= 1; } x }", "unsupported");
    refused("pub fn f(a: usize) -> usize { a.wrapping_add(1) }", "unsupported");
    refused("#[inline] pub fn f() {}", "unsupported attribute");
    refused("pub fn f(a: f64) -> f64 { a }", "unsupported type");
    refused("pub static mut X: usize = 0;", "static mut");
    refused("pub fn f() { g() }", "unknown");
    refused("use crate::foo::bar;", "not a configured import");
}

#[test]
fn matches_and_early_return() {
    let t = ok("pub fn f(a: Option<usize>) -> usize { match a { Some(x) => x, None => 0 } }");
    assert!(t.contains("match"), "{t}");
    let t = ok("pub fn f(a: usize) -> Option<usize> { if a == 0 { return None; } Some(a) }");
    assert!(t.contains("Option.none") && t.contains("Option.some"), "{t}");
}
