//! The translator on small programs: what it produces for the supported
//! subset, and that it refuses what is outside it.

use basalt_rust::translate::{Dep, LoopHint, SysReg, Unit, translate_source};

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
    module: "T",
    test: "t.rs",
    deps: &[],
    ignored_imports: &[],
    skip: &[],
    loop_hints: &[],
    sys_regs: &[],
};

/// `T` with a measure for the `loop` of `f`.
const HINTED: Unit = Unit { loop_hints: &[LoopHint { func: "f", measure: "n - i" }], ..T };

/// `T` with a measure for the `while` loop of `f`.
const WHILE: Unit = Unit { loop_hints: &[LoopHint { func: "f", measure: "n - i.min(n)" }], ..T };

/// `T` with the system register `CTR_EL0`.
const CTR: Unit = Unit { sys_regs: &[SysReg { reg: "ctr_el0", field: "CTR_EL0" }], ..T };

/// A unit `T` depends on.
const D: Unit = Unit { name: "dep", file: "src/d.rs", namespace: "D", module: "D", ..T };
const WITH_DEP: Unit = Unit { deps: &[Dep { path: "crate::d", unit: &D, field: "d" }], ..T };

fn ok(src: &str) -> String {
    translate_source(&T, src, &[], &[]).unwrap_or_else(|e| panic!("{e}\n{src}"))
}

fn refused(src: &str, msg: &str) {
    refused_in(&T, src, msg)
}

fn refused_in(u: &Unit, src: &str, msg: &str) {
    match translate_source(u, src, &[], &[]) {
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
    refused("pub fn f(a: usize) -> usize { let mut x = a; while x > 0 { x -= 1; } x }", "without a measure");
    refused("pub fn f(a: usize) -> usize { a.wrapping_add(1) }", "unsupported");
    refused("#[cold] pub fn f() {}", "unsupported attribute");
    refused("#[no_mangle] pub fn f() {}", "unsupported attribute");
    refused("pub fn f(a: f64) -> f64 { a }", "unsupported type");
    refused("pub static mut X: usize = 0;\npub fn f() -> usize { unsafe { X } }", "static mut");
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

#[test]
fn for_loops() {
    let t = ok("pub fn f(n: usize) -> usize { let mut s: usize = 0; for i in 0..n { s += i; } s }");
    assert!(t.contains("@Rust.forRange UInt64 UInt64 (0 : UInt64) n"), "{t}");
    assert!(t.contains("Rust.loopThen"), "{t}");
    let t = ok("pub fn f(n: usize) -> usize { for i in 0..n { if i == 3 { return i; } if i == 4 { break; } continue; } 0 }");
    assert!(t.contains("Rust.Ctl.ret") && t.contains("Rust.Ctl.brk") && t.contains("Rust.Ctl.next"), "{t}");
    refused("pub fn f(n: usize) { for i in 0..=n {} }", "lo..hi");
    refused("pub fn f(a: [u64; 4]) { for x in a {} }", "lo..hi");
    refused("pub fn f(n: usize) { 'a: for i in 0..n { break 'a; } }", "labelled");
}

#[test]
fn loops_need_a_measure() {
    let src = "pub fn f(n: usize) -> usize { let mut i: usize = 0; loop { if i >= n { break; } i += 1; } i }";
    refused(src, "without a measure");
    let t = translate_source(&HINTED, src, &[], &[]).unwrap_or_else(|e| panic!("{e}"));
    assert!(t.contains("@Rust.loopDec UInt64 UInt64") && t.contains("Rust.measureOf"), "{t}");
    refused_in(&HINTED, "pub fn f(n: usize) -> usize { let i: usize = 0; loop { break 3; } }", "a label or a value");
    refused("pub fn f(a: usize) -> usize { let mut x = a; while x > 0 { x -= 1; } x }", "without a measure");
}

#[test]
fn while_loops() {
    let src = "pub fn f(n: usize) -> usize { let mut i: usize = 0; while i < n { i += 2; } i }";
    refused(src, "without a measure");
    let t = translate_source(&WHILE, src, &[], &[]).unwrap_or_else(|e| panic!("{e}"));
    assert!(t.contains("@Rust.loopDec UInt64 UInt64") && t.contains("Rust.measureOf"), "{t}");
    // `while c { body }` is `loop { if !c { break; } body }`.
    assert!(t.contains("(if (decide (i_2 < n)) = true then") && t.contains(".ok (Rust.Ctl.brk i_2)"), "{t}");
    let t = translate_source(&WHILE, "pub fn f(n: usize) -> usize { let mut i: usize = 0; while i < n { if i == 5 { break; } i += 1; } i }", &[], &[])
        .unwrap_or_else(|e| panic!("{e}"));
    assert!(t.contains("Rust.Ctl.brk"), "{t}");
    refused_in(&WHILE, "pub fn f(n: usize) -> usize { let mut i: usize = 0; while let Some(x) = Some(i) { i = x + 1; } i }", "`while let`");
    refused_in(&WHILE, "pub fn f(n: usize) -> usize { let mut i: usize = 0; 'a: while i < n { i += 1; } i }", "labelled");
    refused_in(&WHILE, "pub fn f(n: usize) -> usize { let mut i: usize = 0; while n { i += 1; } i }", "bool");
}

#[test]
fn locks_inside_loops_are_refused() {
    let src = "use crate::sync::IrqSpinLock;\nstatic L: IrqSpinLock<usize> = IrqSpinLock::new(0);\n\
               pub fn f() { for i in 0..4usize { let mut g = L.lock(); *g += i; } }";
    refused(src, "inside a loop");
}

#[test]
fn raw_pointers() {
    let t = ok("pub unsafe fn f(p: *mut u64, v: u64) { p.add(2).write_volatile(v); }");
    assert!(t.contains("Rust.ptrAdd 8 p (2 : UInt64)"), "{t}");
    assert!(t.contains("Rust.writeUsize"), "{t}");
    let t = ok("pub fn f(p: *const u64) -> u64 { unsafe { p.read_volatile() } }");
    assert!(t.contains("Rust.readUsize"), "{t}");
    refused("pub fn f(p: *const u64) -> u64 { p.read_volatile() }", "outside `unsafe`");
    refused("pub fn f(p: *const u64) -> *const u64 { p.add(1) }", "outside `unsafe`");
    refused("pub unsafe fn g() {}\npub fn f() { g() }", "outside `unsafe`");
}

#[test]
fn static_mut_is_raw_memory() {
    let t = ok("pub static mut X: u64 = 0;\npub fn f() -> u64 { unsafe { core::ptr::addr_of!(X).read_volatile() } }");
    assert!(t.contains("X : UInt64") && t.contains("Rust.readUsize st.mem c.X"), "{t}");
    refused("pub fn f() -> u64 { unsafe { core::ptr::addr_of!(Y).read_volatile() } }", "not a `static mut`");
}

#[test]
fn asm_primitives() {
    let t = ok("use core::arch::asm;\n\
                pub fn f(x: u64) { unsafe { asm!(\"dsb ishst\", \"tlbi vae1is, {}\", \"dsb ish\", \"isb\", in(reg) x, options(nostack, preserves_flags)); } }");
    assert!(t.contains("import Rust.Arm"), "{t}");
    assert!(
        t.contains("asm := st.asm ++ [Rust.Arm.Insn.dsbIshst, Rust.Arm.Insn.tlbiVae1is x, Rust.Arm.Insn.dsbIsh, Rust.Arm.Insn.isb]"),
        "{t}"
    );
    let u = "use core::arch::asm;\n";
    refused(&format!("{u}pub fn f(x: u64) {{ asm!(\"tlbi vae1is, {{}}\", in(reg) x); }}"), "outside `unsafe`");
    refused(&format!("{u}pub fn f() {{ unsafe {{ asm!(\"dc cvau, x0\"); }} }}"), "unsupported instruction");
    refused(&format!("{u}pub fn f() {{ unsafe {{ asm!(\"dc civac, {{}}\", in(reg) 0u64); }} }}"), "unsupported instruction");
    let t = ok(&format!("{u}pub fn f(a: u64) {{ unsafe {{ asm!(\"dc cvau, {{}}\", in(reg) a); asm!(\"ic ialluis\"); }} }}"));
    assert!(t.contains("[Rust.Arm.Insn.dcCvau a]") && t.contains("[Rust.Arm.Insn.icIalluis]"), "{t}");
    refused(&format!("{u}pub fn f() {{ unsafe {{ asm!(\"isb\", options(noreturn)); }} }}"), "options");
    refused(&format!("{u}pub fn f(x: u64) {{ unsafe {{ asm!(\"isb\", in(reg) x); }} }}"), "operands");
}

#[test]
fn system_register_reads() {
    let u = "use core::arch::asm;\n";
    let read = "pub fn f() -> u64 { let x: u64; unsafe { asm!(\"mrs {}, ctr_el0\", out(reg) x, options(nomem, nostack, preserves_flags)); } x }";
    let t = translate_source(&CTR, &format!("{u}{read}"), &[], &[]).unwrap_or_else(|e| panic!("{e}"));
    assert!(t.contains("CTR_EL0 : UInt64") && t.contains("let x := c.CTR_EL0"), "{t}");
    // Not a register of the unit.
    refused(&format!("{u}{read}"), "not a system register of the unit");
    let refused_ctr = |src: &str, msg: &str| refused_in(&CTR, &format!("{u}{src}"), msg);
    // Only a lone `mrs` has an output or `nomem`.
    refused_ctr("pub fn f() -> u64 { let x: u64; unsafe { asm!(\"isb\", \"mrs {}, ctr_el0\", out(reg) x); } x }", "lone `mrs");
    refused_ctr("pub fn f() { unsafe { asm!(\"isb\", options(nomem)); } }", "lone `mrs");
    refused_ctr("pub fn f(a: u64) -> u64 { let x: u64; unsafe { asm!(\"mrs {}, ctr_el0\", in(reg) a, out(reg) x); } x }", "lone `mrs");
    refused_ctr("pub fn f() -> u64 { let x: u64; unsafe { asm!(\"mrs {}, ctr_el0\", inout(reg) x); } x }", "operands");
    refused_ctr("pub fn f() -> u64 { let x: u64; unsafe { asm!(\"mrs {}, ctr_el0\", out(xreg) x); } x }", "out(reg)");
    // The output: a `u64` local, outside loops.
    refused_ctr(
        "pub fn f() -> u64 { let mut x: u64 = 0; for _i in 0..2usize { unsafe { asm!(\"mrs {}, ctr_el0\", out(reg) x); } } x }",
        "inside a loop",
    );
    refused_ctr("pub fn f() -> u8 { let x: u8; unsafe { asm!(\"mrs {}, ctr_el0\", out(reg) x); } x }", "without an initializer");
    // `let x: u64;` is read only after the `asm!` sets it, and set by nothing else.
    refused("pub fn f() -> u64 { let x: u64; x }", "before an `asm!` output sets it");
    refused("pub fn f() -> u64 { let x: u64; x = 3; x }", "only by an `asm!` output");
    refused("pub fn f() -> u64 { let mut x: u64; x = 3; x }", "without an initializer");
    refused("pub fn f() -> u64 { let x; x = 3u64; x }", "without an initializer");
}

#[test]
fn try_and_let_else() {
    let t = ok("pub fn f(a: Option<usize>) -> Option<usize> { let x = a?; Some(x) }");
    assert!(t.contains("| .none =>"), "{t}");
    let t = ok("pub enum E { A }\npub fn f(a: Option<usize>) -> Result<usize, E> { let x = a.ok_or(E::A)?; Ok(x) }");
    assert!(t.contains("Rust.okOr a E.A"), "{t}");
    let t = ok("pub fn f(a: Option<usize>) -> usize { let Some(x) = a else { return 0; }; x }");
    assert!(t.contains("| _ =>"), "{t}");
    refused("pub fn f(a: Option<usize>) -> usize { let Some(x) = a else { 0 }; x }", "must diverge");
    refused("pub fn f(a: Option<usize>) -> usize { a? }", "`?`");
}

#[test]
fn inferred_literals_are_refused() {
    refused("pub fn f() -> u64 { let mut s = 30; s += 1; s as u64 }", "unsuffixed literal");
    ok("pub fn f() -> u64 { let s: u64 = 30; s }");
    ok("pub fn f() -> u64 { let s = 30u64; s }");
}

#[test]
fn drop_types() {
    let d = "pub struct D { x: usize }\nimpl Drop for D { fn drop(&mut self) { self.x = 0; } }\n";
    let t = ok(d);
    assert!(t.contains("def D.drop"), "{t}");
    refused(&format!("{d}pub fn f() {{ let d = D {{ x: 0 }}; }}"), "`Drop`");
    refused(&format!("{d}pub fn f(d: D) {{}}"), "would be dropped");
}

#[test]
fn debug_assert_follows_the_profile() {
    let t = ok("pub fn f(a: usize) -> usize { debug_assert!(a != 0); a }");
    assert!(t.contains("match c.ov with") && t.contains(".panic"), "{t}");
}

#[test]
fn calls_into_a_dependency() {
    let dep = "pub fn g(x: usize) -> usize { x }";
    let src = "use crate::d;\npub fn f() -> usize { d::g(1) }";
    let deps = [(&WITH_DEP.deps[0], dep.to_string())];
    let t = translate_source(&WITH_DEP, src, &[], &deps).unwrap_or_else(|e| panic!("{e}"));
    assert!(t.contains("import D") && t.contains("D.g c.d (1 : UInt64)"), "{t}");
    let r = translate_source(&WITH_DEP, "use crate::d;\npub fn f() -> usize { d::h(1) }", &[], &deps);
    assert!(r.is_err_and(|e| e.contains("unknown function")));
}
