//! The translator on small programs: what it produces for the supported
//! subset, and that it refuses what is outside it.

use basalt_rust::translate::{
    DEVICE_MEASURE, Dep, ExternOpaque, FmtWriter, LoopHint, Object, Opaque, OpaqueDrop, Prim, SysReg, THREAD_MEASURE, Unit,
    UnitFile,
    translate_files, translate_source,
};

const T: Unit = Unit {
    name: "test",
    file: "src/t.rs",
    namespace: "T",
    output: "T.lean",
    extern_consts: &[],
    extern_fns: &[],
    boards: &[],
    lock_type: "crate::sync::IrqSpinLock",
    mutex_type: "",
    revision: "test",
    copies: "",
    module: "T",
    test: "t.rs",
    deps: &[],
    ignored_imports: &[],
    skip: &[],
    loop_hints: &[],
    sys_regs: &[],
    rust_module: "crate::t",
    only: &[],
    objects: &[],
    opaque: &[],
    files: &[],
    features: &[],
    prims: &[],
    extern_opaque: &[],
    heap: false,
    arcs: &[],
    mmio: &[],
    dev_regs: &[],
    opaque_drops: &[],
    records: &[],
    type_hints: &[],
    fmt_writers: &[],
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

/// `T` with an object `S` (fields `a`, `n` and `cur` modelled).
const OBJ: Unit = Unit { objects: &[Object { name: "S", fields: &["a", "n", "cur"] }], ..T };

/// `T` with an opaque function `g`.
const OPQ: Unit = Unit { opaque: &[Opaque { name: "g", reason: "test" }], ..T };

/// `T` translating only `f` (and `C`).
const ONLY: Unit = Unit { only: &["f", "C"], ..T };

/// A unit of two files (`src/t.rs`, `src/u.rs`) with an object `Tcb`
/// counted by `Arc`, the kernel heap, a primitive, an opaque function of
/// another module and the feature `on`.
const U_FILE: UnitFile = UnitFile { file: "src/u.rs", rust_module: "crate::u" };
const MULTI: Unit = Unit {
    objects: &[Object { name: "Tcb", fields: &["state"] }],
    files: &[U_FILE],
    prims: &[Prim { path: "crate::p::ipi", lean: "Rust.sendReschedIpi", params: &["usize"], ret: "()", doc: "a test" }],
    extern_opaque: &[ExternOpaque { path: "crate::c::sw", sig: "fn sw(a: usize) -> usize", reason: "a test" }],
    heap: true,
    arcs: &["Tcb"],
    features: &["on"],
    only: &["src/u.rs:helper", "f"],
    ..T
};
const MULTI_H: &str = "use alloc::sync::Arc;\nuse alloc::vec::Vec;\nuse core::sync::atomic::{AtomicU8, Ordering};\npub struct Tcb { pub state: AtomicU8 }\n";

fn multi(src: &str) -> Result<String, String> {
    translate_files(&MULTI, &format!("{MULTI_H}{src}"), &[(&U_FILE, "pub fn helper(x: usize) -> usize { x }\n".to_string())], &[], &[])
}

fn multi_ok(src: &str) -> String {
    multi(src).unwrap_or_else(|e| panic!("{e}\n{src}"))
}

fn multi_refused(src: &str, msg: &str) {
    match multi(src) {
        Ok(t) => panic!("translated:\n{t}"),
        Err(e) => assert!(e.contains(msg), "{e}"),
    }
}

fn ok_in(u: &Unit, src: &str) -> String {
    translate_source(u, src, &[], &[]).unwrap_or_else(|e| panic!("{e}\n{src}"))
}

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
    // An `isb` before the read is logged.
    let t = translate_source(&CTR, &format!("{u}pub fn f() -> u64 {{ let x: u64; unsafe {{ asm!(\"isb\", \"mrs {{}}, ctr_el0\", out(reg) x); }} x }}"), &[], &[])
        .unwrap_or_else(|e| panic!("{e}"));
    assert!(t.contains("asm := st.asm ++ [Rust.Arm.Insn.isb]") && t.contains("let x := c.CTR_EL0"), "{t}");
    refused_ctr("pub fn f() -> u64 { let x: u64; unsafe { asm!(\"dsb ish\", \"mrs {}, ctr_el0\", out(reg) x); } x }", "lone `mrs");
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

const S_DECL: &str = "use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};\nuse core::cell::UnsafeCell;\nuse alloc::sync::Arc;\n\
    pub struct S { pub a: AtomicBool, pub n: usize, pub cur: UnsafeCell<Option<Arc<S>>>, pub other: AtomicU64 }\n";

#[test]
fn objects_and_atomics() {
    let t = ok_in(&OBJ, &format!("{S_DECL}pub fn f(s: &S) -> bool {{ s.a.load(Ordering::Relaxed) }}"));
    assert!(t.contains("S_a : (Rust.Field Bool)") && t.contains("st.S_a s"), "{t}");
    let t = ok_in(&OBJ, &format!("{S_DECL}pub fn f(s: &S) -> usize {{ s.n }}"));
    assert!(t.contains("st.S_n s"), "{t}");
    let t = ok_in(&OBJ, &format!("{S_DECL}pub fn f(s: &S) {{ s.a.store(true, Ordering::Release) }}"));
    assert!(t.contains("Rust.Field.set st.S_a s true"), "{t}");
    let t = ok_in(&OBJ, &format!("{S_DECL}pub fn f(s: &S) -> bool {{ s.a.swap(false, Ordering::AcqRel) }}"));
    assert!(t.contains("let old := st.S_a s") && t.contains("Rust.Field.set st.S_a s false"), "{t}");
    let t = ok_in(&OBJ, &format!("{S_DECL}pub fn f(s: &S) -> bool {{ unsafe {{ (*s.cur.get()).as_ref().expect(\"x\").a.load(Ordering::Relaxed) }} }}"));
    assert!(t.contains("Rust.expect (st.S_cur s)"), "{t}");
    let t = ok_in(&OBJ, &format!("{S_DECL}pub fn f(p: u64) -> usize {{ let s = unsafe {{ &*(p as *const S) }}; s.n }}"));
    assert!(t.contains("Rust.objRef p"), "{t}");
    let no = |src: &str, msg: &str| refused_in(&OBJ, &format!("{S_DECL}{src}"), msg);
    no("pub fn f(s: &S) -> u64 { s.other.load(Ordering::Relaxed) }", "not modelled");
    no("pub fn f(s: &S) -> bool { s.a.fetch_or(true, Ordering::Relaxed) }", "unsupported atomic method");
    no("pub fn f(s: &S) -> bool { s.a.load(Ordering::Weird) }", "expected an `Ordering`");
    no("pub fn f(s: &S) -> bool { let x = &s.a; true }", "unsupported");
    no("pub fn f(s: &S) -> usize { s.cur }", "only used through its methods");
    no("pub fn f(s: &mut S) {}", "unsupported type");
    no("pub fn f(s: &S) -> usize { (*s.cur.get()).as_ref().expect(\"x\").n }", "outside `unsafe`");
    no("pub fn f(p: u64) -> usize { let s = &*(p as *const S); s.n }", "outside `unsafe`");
    no("pub fn f(s: &S) { s.a.store(1, Ordering::Relaxed) }", "another type");
    // `==` on references compares values.
    no("pub fn f(s: &S, t: &S) -> bool { s == t }", "reference to an object");
    // The field types the subset models, from the right crates.
    let bad = "use core::cell::UnsafeCell;\npub struct S { pub a: UnsafeCell<usize>, pub n: usize, pub cur: usize }\n";
    refused_in(&OBJ, &format!("{bad}pub fn f() {{}}"), "`UnsafeCell` field");
    let bad = "pub struct AtomicBool;\npub struct S { pub a: AtomicBool, pub n: usize, pub cur: usize }\n";
    refused_in(&OBJ, &format!("{bad}pub fn f() {{}}"), "unsupported type");
    refused_in(&OBJ, "pub struct S { pub a: usize }\npub fn f() {}", "has no field `n`");
}

#[test]
fn closures_of_generic_functions() {
    let src = format!(
        "{S_DECL}pub fn w<R>(s: &S, f: impl FnOnce(&S) -> R) -> R {{ f(s) }}\n\
         pub fn g(s: &S) -> bool {{ w(s, |t| t.a.load(Ordering::Relaxed)) }}"
    );
    let t = ok_in(&OBJ, &src);
    assert!(t.contains("def w {R : Type} (c : Ctx)") && t.contains("@w Bool c s (fun t st_1 =>"), "{t}");
    let no = |src: &str, msg: &str| refused_in(&OBJ, &format!("{S_DECL}pub fn w<R>(s: &S, f: impl FnOnce(&S) -> R) -> R {{ f(s) }}\n{src}"), msg);
    no("pub fn g(s: &S) -> bool { w(s, |t| { return true; }) }", "unsupported in a closure");
    no("pub fn g(s: &S) -> usize { let mut x: usize = 0; w(s, |t| { x = 1; }); x }", "unsupported in a closure");
    no("pub fn g(s: &S) -> usize { w(s, |t| { let mut i: usize = 0; for j in 0..3 { i += j; } i }) }", "unsupported in a closure");
    no("pub fn g(s: &S, h: impl FnOnce(&S) -> bool) -> bool { w(s, h) }", "takes a closure expression");
    no("pub fn g(s: &S) -> bool { w(s, |t, u| true) }", "closure parameters");
    refused_in(&OBJ, &format!("{S_DECL}pub fn w<R>(x: R) -> R {{ x }}"), "not the result of a closure parameter");
    refused_in(&OBJ, &format!("{S_DECL}pub fn w<R: Copy>(f: impl FnOnce() -> R) -> R {{ f() }}"), "unsupported function signature");
    refused_in(&OBJ, &format!("{S_DECL}pub fn w(f: impl Fn(&S) -> bool + Send) -> bool {{ true }}"), "unsupported type");
}

#[test]
fn opaque_functions() {
    let t = ok_in(&OPQ, "fn g(b: bool) { loop {} }\npub fn f() { g(true) }\npub fn h() { f() }");
    assert!(t.contains("def f (c : Ctx) (g : Bool → St → Rust.Out (Unit × St)) (st : St)"), "{t}");
    assert!(t.contains("g true st") && t.contains("f c g st"), "{t}");
    refused_in(&OPQ, "pub fn f() {}", "no function `g` to leave opaque");
    refused_in(&OPQ, "fn g(k: impl FnOnce() -> bool) {}", "unsupported parameter for an opaque function");
}

#[test]
fn only_listed_items() {
    let t = ok_in(&ONLY, "use crate::nothing::Here;\npub const C: usize = 3;\npub fn f() -> usize { C }\npub fn g(x: f64) -> f64 { x }\nmod m;");
    assert!(t.contains("def f") && !t.contains("def g"), "{t}");
    refused_in(&ONLY, "pub const C: usize = 3;\npub fn g() {}", "no item `f`");
    // What is used must still resolve.
    refused_in(&ONLY, "use crate::nothing::h;\npub const C: usize = 3;\npub fn f() { h() }", "unknown function");
}

#[test]
fn extern_c_and_aliases() {
    let t = ok("pub type T = u64;\npub extern \"C\" fn f(x: T) -> T { x }");
    assert!(t.contains("def f (c : Ctx) (x : UInt64)"), "{t}");
    refused("pub extern \"system\" fn f() {}", "unsupported function signature");
}

#[test]
fn daif() {
    let u = "use core::arch::asm;\n";
    let t = ok(&format!(
        "{u}pub fn s() -> u64 {{ let d: u64; unsafe {{ asm!(\"mrs {{}}, daif\", \"msr daifset, #2\", out(reg) d, options(nostack, preserves_flags)); }} d }}\n\
         pub fn r(d: u64) {{ unsafe {{ asm!(\"msr daif, {{}}\", in(reg) d, options(nostack, preserves_flags)); }} }}"
    ));
    assert!(t.contains("daif : UInt64") && t.contains("let d := st.daif"), "{t}");
    assert!(t.contains("Rust.Arm.Insn.daifSet (2 : UInt64)") && t.contains("daif := (Rust.Arm.daifSetVal st.daif (2 : UInt64))"), "{t}");
    assert!(t.contains("Rust.Arm.Insn.msrDaif d") && t.contains("daif := (Rust.Arm.msrDaifVal d)"), "{t}");
    refused(&format!("{u}pub fn f() {{ unsafe {{ asm!(\"msr daifset, #16\"); }} }}"), "bad immediate");
    refused(&format!("{u}pub fn f(a: u64) -> u64 {{ let d: u64; unsafe {{ asm!(\"mrs {{}}, daif\", in(reg) a, out(reg) d); }} d }}"), "one output and no input");
    refused(&format!("{u}pub fn f() -> u64 {{ let d: u64; unsafe {{ asm!(\"mrs {{}}, daif\", \"isb\", out(reg) d); }} d }}"), "after `mrs {}, daif`");
}

#[test]
fn address_of_an_array_element() {
    let decl = "pub const N: usize = 16;\n#[repr(C, align(16))]\nstruct B([[u8; N]; 4]);\nstatic mut X: B = B([[0; N]; 4]);\n";
    let t = ok(&format!("{decl}pub fn f(i: usize) -> usize {{ unsafe {{ core::ptr::addr_of!(X.0[i]) as usize }} }}"));
    assert!(t.contains("Rust.elemAddr (4 : UInt64).toNat (N c).toNat c.X i"), "{t}");
    let norepr = "pub const N: usize = 16;\nstruct B([[u8; N]; 4]);\nstatic mut X: B = B([[0; N]; 4]);\n";
    refused(&format!("{norepr}pub fn f(i: usize) -> usize {{ unsafe {{ core::ptr::addr_of!(X.0[i]) as usize }} }}"), "`#[repr(C)]`");
    refused(&format!("{decl}pub fn f(i: usize) -> usize {{ unsafe {{ core::ptr::addr_of!(Y.0[i]) as usize }} }}"), "not a `static mut`");
}

#[test]
fn arcs_are_counted() {
    // `clone` adds a reference; the clone is dropped at the end of its scope.
    let t = multi_ok("pub fn f(t: Arc<Tcb>) -> Arc<Tcb> { let u = t.clone(); u }");
    assert!(t.contains("Rust.Arc.clone st.Tcb_strong t") && t.contains("Rust.Arc.drop st_1.Tcb_strong st_1.heap t"), "{t}");
    assert!(t.contains("Tcb_strong : (Rust.Field Nat)") && t.contains("heap : Rust.Heap"), "{t}");
    // `into_raw` keeps the reference (no drop); `from_raw` takes it back.
    let t = multi_ok("pub fn f(t: Arc<Tcb>) -> usize { Arc::into_raw(t) as usize }");
    assert!(t.contains(".ok t") && !t.contains("Rust.Arc.drop"), "{t}");
    let t = multi_ok("pub fn f(p: usize) -> u8 { let t = unsafe { Arc::from_raw(p as *const Tcb) }; t.state.load(Ordering::Relaxed) }");
    assert!(t.contains("Rust.Arc.fromRaw st.Tcb_strong p") && t.contains("Rust.Arc.drop st.Tcb_strong st.heap t_1"), "{t}");
    // An early return drops what the function still owns; a returned `Arc` is not dropped.
    let t = multi_ok("pub fn f(t: Arc<Tcb>, b: bool) -> Option<Arc<Tcb>> { if b { return None; } Some(t) }");
    assert!(t.contains("Rust.Arc.drop st.Tcb_strong st.heap t") && t.contains(".ok (Option.some t, st)"), "{t}");
    // Borrows do not move.
    let t = multi_ok("pub fn f(t: Arc<Tcb>) -> bool { Arc::ptr_eq(&t, &t) }");
    assert!(t.contains("decide (t = t)") && t.contains("Rust.Arc.drop"), "{t}");
    // What the translation cannot follow is refused.
    multi_refused("pub fn f(t: Arc<Tcb>) { for _i in 0..2usize { drop(t); } }", "`t` moved inside a loop");
    multi_refused("pub fn f(t: Arc<Tcb>) { let _ = t; }", "a pattern that drops an `Arc`");
    multi_refused("pub fn f(t: Option<Arc<Tcb>>) { if let Some(_) = t { } }", "a pattern that drops an `Arc`");
    multi_refused("pub fn f(t: Option<Arc<Tcb>>) -> usize { match t { Some(_) => 1, None => 0 } }", "a pattern that drops an `Arc`");
    multi_refused("pub fn f(t: Arc<Tcb>) { let k = |x: usize| { drop(t); x }; }", "moved out of a closure");
    multi_refused("pub fn f(t: Arc<Tcb>) { let mut a = t; for _i in 0..2usize { a = a.clone(); } }", "a loop assigns a variable holding an `Arc`");
    // A reference to an `Arc` is not cloned through.
    multi_refused("pub fn f(t: &Arc<Tcb>) { let u = t.clone(); }", "unknown method");
}

#[test]
fn units_of_several_files() {
    // A function of another file of the unit, by its path.
    let t = multi_ok("pub fn f(t: Arc<Tcb>) -> usize { crate::u::helper(1) }");
    assert!(t.contains("def helper (c : Ctx) (x : UInt64)") && t.contains("Rust.bind (helper c (1 : UInt64))"), "{t}");
    // Primitives and opaque functions of other modules.
    let t = multi_ok("pub fn f(x: usize) -> usize { crate::p::ipi(x); crate::c::sw(x) }");
    assert!(t.contains("Rust.bind (Rust.sendReschedIpi x)"), "{t}");
    assert!(t.contains("def f (c : Ctx) (sw : UInt64 → St → Rust.Out (UInt64 × St)) (x : UInt64)"), "{t}");
    // `cfg`: the unit's features.
    let t = multi_ok("pub fn f(x: usize) -> usize { #[cfg(feature = \"on\")] let y: usize = 1; #[cfg(feature = \"off\")] let y: usize = 2; x + y }");
    assert!(t.contains("let y := (1 : UInt64)") && !t.contains("(2 : UInt64)"), "{t}");
    multi_refused("pub fn f(x: usize) -> usize { #[cfg(windows)] let y: usize = 1; x }", "`cfg`");
    // Lists, the library functions.
    let t = multi_ok("pub fn f(v: Vec<usize>) -> usize { v.len() }");
    assert!(t.contains("(v : (List UInt64))") && t.contains("Rust.len v"), "{t}");
    let t = multi_ok("pub fn f(x: u64) -> u64 { x.saturating_sub(3) }");
    assert!(t.contains("Rust.satSub x (3 : UInt64)"), "{t}");
    let t = multi_ok("pub fn f(x: u64) -> u64 { x.saturating_add(3) }");
    assert!(t.contains("Rust.satAdd x (3 : UInt64)"), "{t}");
    let t = multi_ok("pub fn f(x: u8, n: usize) -> u8 { x << n }");
    assert!(t.contains("Rust.shl8 c.ov x n"), "{t}");
    let t = multi_ok("pub fn f() -> usize { let mut s: usize = 0; for i in (0..4usize).rev() { s += i; } s }");
    assert!(t.contains("Rust.forRangeRev UInt64 UInt64 (0 : UInt64) (4 : UInt64)"), "{t}");
    // A continuation shared by branches is a join point.
    let t = multi_ok(
        "pub fn f(t: Arc<Tcb>, b: bool) -> u8 { if b { t.state.store(1, Ordering::Relaxed); } else { t.state.store(2, Ordering::Relaxed); } \
         let x = t.state.load(Ordering::Relaxed); let y = t.state.load(Ordering::Relaxed); x & y }",
    );
    assert!(t.contains("def f.j (c : Ctx) (t : UInt64)") && t.contains("f.j c t st_3"), "{t}");
}

#[test]
fn match_guards_are_refused() {
    refused("pub fn f(a: Option<usize>) -> usize { match a { Some(x) if x > 3 => x, _ => 0 } }", "unsupported pattern");
    refused("pub fn f(a: usize) -> usize { match a { 0 if a > 3 => 1, _ => 0 } }", "unsupported pattern");
}

/// A unit of two files for the interrupt path's constructs: device
/// functions (`src/d.rs:rd`, `wr`), the counter as a device register, a
/// `while let` loop that runs while a device answers, a `static` array of
/// objects, a sleep queue of `Arc`s, an enum with a variant with a field.
const D_FILE: UnitFile = UnitFile { file: "src/d.rs", rust_module: "crate::d" };
const IRQT: Unit = Unit {
    objects: &[Object { name: "Tcb", fields: &["state"] }, Object { name: "Cpu", fields: &["n", "on"] }],
    files: &[D_FILE],
    prims: &[Prim { path: "crate::p::halt", lean: "Rust.halt", params: &[], ret: "()", doc: "a test" }],
    heap: true,
    arcs: &["Tcb"],
    mmio: &["src/d.rs:rd", "src/d.rs:wr"],
    dev_regs: &[SysReg { reg: "cntpct_el0", field: "CNTPCT_EL0" }],
    loop_hints: &[LoopHint { func: "f", measure: DEVICE_MEASURE }],
    only: &["E", "CPUS", "Q", "src/d.rs:R", "src/d.rs:K", "src/d.rs:rd", "src/d.rs:wr", "src/d.rs:ack", "f"],
    ..T
};
const IRQT_H: &str = "use alloc::sync::Arc;\nuse alloc::vec::Vec;\nuse core::arch::asm;\n\
    use core::sync::atomic::{AtomicBool, AtomicU8, AtomicUsize, Ordering};\nuse crate::sync::IrqSpinLock;\n\
    pub struct Tcb { pub state: AtomicU8 }\npub struct Cpu { pub n: AtomicUsize, pub on: AtomicBool }\n\
    pub enum E { A, B(u32) }\npub static CPUS: [Cpu; 2] = [Cpu::new(), Cpu::new()];\n\
    static Q: IrqSpinLock<Vec<(u64, Arc<Tcb>)>> = IrqSpinLock::new(Vec::new());\n";
const IRQT_D: &str = "use core::ptr::{read_volatile, write_volatile};\npub const R: usize = 0x1000;\npub const K: u32 = 7;\n\
    pub fn rd(a: usize) -> u32 { unsafe { read_volatile(a as *const u32) } }\n\
    pub fn wr(a: usize, v: u32) { unsafe { write_volatile(a as *mut u32, v) } }\n\
    pub fn ack() -> Option<u32> { let v = rd(R); if v == K { None } else { Some(v) } }\n";

fn irqt(u: &Unit, src: &str) -> Result<String, String> {
    translate_files(u, &format!("{IRQT_H}{src}"), &[(&D_FILE, IRQT_D.to_string())], &[], &[])
}

fn irqt_ok(src: &str) -> String {
    irqt(&IRQT, src).unwrap_or_else(|e| panic!("{e}\n{src}"))
}

fn irqt_refused(src: &str, msg: &str) {
    match irqt(&IRQT, src) {
        Ok(t) => panic!("translated:\n{t}"),
        Err(e) => assert!(e.contains(msg), "{e}"),
    }
}

#[test]
fn devices() {
    // The device functions' volatile accesses are MMIO on `St.dev`.
    let t = irqt_ok("pub fn f() -> u32 { crate::d::rd(4096) }");
    assert!(t.contains("Rust.mmioRead32 st.dev a") && t.contains("Rust.mmioWrite32 st.dev a v"), "{t}");
    assert!(t.contains("dev : Rust.Dev"), "{t}");
    // Anywhere else they are refused.
    irqt_refused("pub fn f(a: usize) -> u32 { unsafe { core::ptr::read_volatile(a as *const u32) } }", "device functions");
    // The counter is a device register: each read the next value.
    let t = irqt_ok(
        "pub fn f() -> u64 { let c: u64; unsafe { asm!(\"isb\", \"mrs {}, cntpct_el0\", out(reg) c, options(nomem, nostack, preserves_flags)); } c }",
    );
    assert!(t.contains("Rust.Dev.readReg st.dev") && t.contains("Rust.Arm.Insn.isb"), "{t}");
    // A `while let` that runs while the device answers, measured by the device reads left.
    let t = irqt_ok("pub fn f() { while let Some(v) = crate::d::ack() { crate::d::wr(4096, v); } }");
    assert!(t.contains("Rust.Dev.left") && t.contains("Rust.loopDec") && t.contains("Rust.Ctl.brk"), "{t}");
    irqt_refused("pub fn f() { loop { crate::d::wr(4096, 1); } }", "for a `while let` loop only");
    // Without the device measure, `while let` stays refused.
    refused("pub fn f(a: Option<usize>) { while let Some(x) = a { } }", "`while let`");
    // The timer's registers, `nomem` on a block that writes them.
    let t = irqt_ok("pub fn f(d: u64) { unsafe { asm!(\"msr cntp_cval_el0, {}\", \"msr cntp_ctl_el0, {}\", \"isb\", in(reg) d, in(reg) 1u64, options(nomem, nostack, preserves_flags)); } }");
    assert!(t.contains("Rust.Arm.Insn.msrCntpCval d, Rust.Arm.Insn.msrCntpCtl (1 : UInt64), Rust.Arm.Insn.isb"), "{t}");
    // A primitive that does not return.
    let t = irqt_ok("pub fn f() { crate::p::halt(); }");
    assert!(t.contains("Rust.bind Rust.halt"), "{t}");
}

#[test]
fn enums_with_fields_and_u32() {
    let t = irqt_ok("pub fn f(x: u32) -> u32 { match E::B(x) { E::A => 0, E::B(y) => y } }");
    assert!(t.contains("| B (f0 : UInt32)") && t.contains("E.B x") && t.contains("| .B y =>"), "{t}");
    refused("pub enum E { A(u32) }", "only enums of unit variants");
    // A constant of another file of the unit as a pattern.
    let t = irqt_ok("pub fn f(x: u32) -> u32 { match x { crate::d::K => 1, _ => 0 } }");
    assert!(t.contains("decide (x = (K c))"), "{t}");
    // Checked `u32` arithmetic.
    let t = irqt_ok("pub fn f(x: u32) -> u32 { x - 1 }");
    assert!(t.contains("Rust.sub32 c.ov x (1 : UInt32)"), "{t}");
    // `compare_exchange` and `is_ok`.
    let t = irqt_ok("pub fn f(t: Arc<Tcb>) -> bool { t.state.compare_exchange(1, 2, Ordering::SeqCst, Ordering::Acquire).is_ok() }");
    assert!(t.contains("Rust.isOk") && t.contains("Rust.Result.ok old") && t.contains("Rust.Arc.drop"), "{t}");
    // `u64::MAX`.
    let t = irqt_ok("pub fn f() -> u64 { u64::MAX }");
    assert!(t.contains("18446744073709551615"), "{t}");
}

#[test]
fn queues_of_arcs() {
    let t = irqt_ok(
        "pub fn f(now: u64) { let mut q = Q.lock(); let n = q.partition_point(|(d, _)| *d <= now); \
         let v: Vec<_> = q.drain(..n).collect(); let e = q.first().map_or(u64::MAX, |(d, _)| *d); drop(q); \
         for (_, t) in v { drop(t); } }",
    );
    for x in ["Rust.partitionPoint (fun (x : (UInt64 × UInt64)) => decide (x.1 ≤ now))", "Rust.drainTo q n", "Rust.Heap.collect",
        "Rust.firstMapOr", "@Rust.forList", "Q := q_1", "Rust.Arc.drop"]
    {
        assert!(t.contains(x), "{x}:\n{t}");
    }
    // A `Vec` of `Arc`s that is not moved would be dropped: refused.
    irqt_refused("pub fn f(n: usize) { let mut q = Q.lock(); let v: Vec<_> = q.drain(..n).collect(); }", "a `Vec` holding `Arc`s is dropped");
    irqt_refused(
        "pub fn f(n: usize) { let mut q = Q.lock(); let v: Vec<_> = q.drain(..n).collect(); drop(q); for (_, _) in v { } }",
        "a pattern that drops an `Arc`",
    );
    // `partition_point`'s predicate must be pure.
    irqt_refused("pub fn f(now: u64) -> usize { let q = Q.lock(); q.partition_point(|(d, _)| *d / now <= 1) }", "must be pure");
    // `collect` only into a `Vec`.
    irqt_refused("pub fn f(n: usize) { let mut q = Q.lock(); let v = q.drain(..n).collect(); }", "`collect` into a `Vec` only");
}

#[test]
fn iterators_over_static_objects() {
    let t = irqt_ok(
        "pub fn f() -> usize { if CPUS.iter().any(|c| c.on.load(Ordering::Relaxed)) { return 1; } \
         let on = |c: &&Cpu| c.on.load(Ordering::Relaxed); \
         if let Some(c) = CPUS.iter().filter(on).find(|c| c.n.load(Ordering::Relaxed) == 0) { return c.n.load(Ordering::Relaxed); } \
         CPUS.iter().filter(on).min_by_key(|c| (c.n.load(Ordering::Relaxed), true)).map(|c| c.n.load(Ordering::Relaxed)).unwrap_or(0) }",
    );
    for x in ["@Rust.anyM UInt64 St", "@Rust.filterFindM UInt64 St", "@Rust.filterMinByKeyM UInt64 (UInt64 × Bool) St",
        "(fun (a b : (UInt64 × Bool)) =>", "@Rust.mapOptM UInt64 UInt64 St", "Rust.unwrapOr", "Rust.Arr.toList c.CPUS (2 : UInt64).toNat"]
    {
        assert!(t.contains(x), "{x}:\n{t}");
    }
    // `for c in S.iter()`: each element's address in turn.
    let t = irqt_ok("pub fn f() -> usize { let mut k: usize = 0; for c in CPUS.iter() { if c.on.load(Ordering::Relaxed) { k += 1; } } k }");
    assert!(t.contains("@Rust.forList") && t.contains("UInt64 (Rust.Arr.toList c.CPUS (2 : UInt64).toNat)"), "{t}");
    // A short-circuit operand that uses the state.
    let t = irqt_ok("pub fn f(b: bool) -> bool { b || CPUS.iter().any(|c| c.on.load(Ordering::Relaxed)) }");
    assert!(t.contains("if b = true then .ok (true, st)"), "{t}");
    // Other iterator adaptors are refused.
    irqt_refused("pub fn f() -> usize { CPUS.iter().count() }", "unknown name `CPUS`");
}

/// A unit of two files of another crate (`os/src/m.rs`, `os/src/e.rs`) for
/// the memory map's constructs, calling a dependency unit `SP` (path
/// `lib::sp`): its types (a struct with `Drop`, a `Copy` struct, an enum),
/// constants and methods; `impl From` and `?`/`.into()` through it; byte
/// slices; `i64`/`i32`; a `Vec` of `Copy` structs; one measure per loop.
const SP: Unit = Unit { name: "sp", file: "src/sp.rs", namespace: "SP", module: "SP", ..T };
const SP_SRC: &str = "pub const PAGE: u64 = 4096;\n\
    #[derive(Clone, Copy)]\npub struct Perms { pub write: bool }\n\
    impl Perms { pub const RW: Self = Self { write: true }; }\n\
    #[derive(Clone, Copy, PartialEq)]\npub enum Fault { A, B }\n\
    pub struct Space { pub n: u64 }\n\
    impl Space {\n\
      pub fn new() -> Result<Self, Fault> { Ok(Self { n: 0 }) }\n\
      pub fn grow(&mut self, k: u64) -> Result<u64, Fault> { if k == 0 { return Err(Fault::A); } self.n = k; Ok(k) }\n\
      pub fn get(&self) -> u64 { self.n }\n\
    }\n\
    impl Drop for Space { fn drop(&mut self) {} }\n";
const E_FILE: UnitFile = UnitFile { file: "os/src/e.rs", rust_module: "crate::e" };
const E_SRC: &str = "use lib::sp::Fault;\npub struct Code(pub i32);\n\
    impl Code { pub const A: Code = Code(1); pub const B: Code = Code(2); }\n\
    impl From<Fault> for Code { fn from(f: Fault) -> Self { match f { Fault::A => Code::A, Fault::B => Code::B } } }\n";
const MM_DEPS: &[Dep] = &[Dep { path: "lib::sp", unit: &SP, field: "sp" }];
const MMT: Unit = Unit {
    file: "os/src/m.rs",
    rust_module: "crate::m",
    deps: MM_DEPS,
    files: &[E_FILE],
    heap: true,
    loop_hints: &[LoopHint { func: "M::two#1", measure: "n - i.min(n)" }, LoopHint { func: "M::two#2", measure: "i" }],
    only: &["os/src/e.rs:Code", "os/src/e.rs:Code::A", "os/src/e.rs:Code::B", "os/src/e.rs:Code::from", "K", "R", "M", "f"],
    ..T
};
const MMT_H: &str = "use lib::sp::{Space, Perms, Fault, PAGE};\nuse crate::e::Code;\nuse alloc::vec::Vec;\n\
    #[derive(Clone, Copy)]\npub struct R { pub lo: u64, pub hi: u64, pub kind: K }\n\
    #[derive(Clone, Copy, PartialEq)]\npub enum K { X, Y }\n\
    pub struct M { sp: Space, rs: Vec<R> }\n";

fn mmt(only: &'static [&'static str], loop_hints: &'static [LoopHint], src: &str) -> Result<String, String> {
    let u = Unit { only, loop_hints, ..MMT };
    translate_files(&u, &format!("{MMT_H}{src}"), &[(&E_FILE, E_SRC.to_string())], &[], &[(&MM_DEPS[0], SP_SRC.to_string())])
}

const CODE: [&str; 4] = ["os/src/e.rs:Code", "os/src/e.rs:Code::A", "os/src/e.rs:Code::B", "os/src/e.rs:Code::from"];

fn mmt_ok(methods: &[&'static str], src: &str) -> String {
    let only: Vec<&'static str> = CODE.iter().copied().chain(["K", "R", "M"]).chain(methods.iter().copied()).chain(["f"]).collect();
    mmt(Box::leak(only.into_boxed_slice()), MMT.loop_hints, src).unwrap_or_else(|e| panic!("{e}\n{src}"))
}

fn mmt_refused(methods: &[&'static str], src: &str, msg: &str) {
    let only: Vec<&'static str> = CODE.iter().copied().chain(["K", "R", "M"]).chain(methods.iter().copied()).chain(["f"]).collect();
    match mmt(Box::leak(only.into_boxed_slice()), MMT.loop_hints, src) {
        Ok(t) => panic!("translated:\n{t}"),
        Err(e) => assert!(e.contains(msg), "{e}"),
    }
}

#[test]
fn dependency_types_and_from() {
    // A tuple struct with an `i32` field, its constants, `impl From` of a
    // dependency's enum (with its variants as patterns).
    let t = mmt_ok(&[], "pub fn f() {}");
    assert!(t.contains("structure Code where\n  f0 : UInt32"), "{t}");
    assert!(t.contains("def Code.A (c : Ctx) : Code := ({ f0 := (1 : UInt32) } : Code)"), "{t}");
    assert!(t.contains("def Code.«from» (c : Ctx) (f : SP.Fault)") && t.contains("| .A =>"), "{t}");
    // A struct holding a dependency's struct; its associated function, `?` through `From`.
    let t = mmt_ok(&["M::new"], "impl M { pub fn new() -> Result<Self, Code> { Ok(Self { sp: Space::new()?, rs: Vec::new() }) } }\npub fn f() {}");
    assert!(t.contains("sp : SP.Space") && t.contains("rs : (List R)"), "{t}");
    assert!(t.contains("SP.Space.new c.sp") && t.contains("Rust.bind (Code.«from» c e)"), "{t}");
    // A `&mut self` method of the dependency on a field: state passing, `.into()`.
    let t = mmt_ok(
        &["M::g"],
        "impl M { pub fn g(&mut self, k: u64) -> Result<u64, Code> { match self.sp.grow(k) { Ok(v) => Ok(v + PAGE), Err(e) => Err(e.into()) } } }\npub fn f() {}",
    );
    assert!(t.contains("SP.Space.grow c.sp self.sp k") && t.contains("{ self with sp := t.2 }"), "{t}");
    assert!(t.contains("(SP.PAGE c.sp)") && t.contains("Code.«from» c e"), "{t}");
    // Without an `impl From`, `?` across error types is still refused.
    mmt_refused(&["M::g"], "impl M { pub fn g(&mut self) -> Result<u64, u64> { let v = self.sp.grow(1)?; Ok(v) } }\npub fn f() {}", "`From`");
    // A local holding a struct with drop glue (the dependency's `Drop` inside) is refused.
    mmt_refused(
        &["M::new"],
        "impl M { pub fn new() -> Result<Self, Code> { Ok(Self { sp: Space::new()?, rs: Vec::new() }) } }\n\
         pub fn f() -> Result<u64, Code> { let m = M::new()?; Ok(0) }",
        "`Drop`",
    );
}

#[test]
fn lists_slices_and_signed() {
    let only: &'static [&'static str] = &["os/src/e.rs:Code", "K", "R", "M", "M::two", "f"];
    // `iter().find`/`any` with pure closures, `&R` of a `Copy` struct, `iter_mut().find` assignments.
    let t = mmt_ok(
        &["M::at", "M::any", "M::mark"],
        "impl M { fn at(&self, a: u64) -> Option<&R> { self.rs.iter().find(|r| r.lo <= a && a < r.hi) }\n\
         pub fn any(&self, a: u64) -> bool { self.rs.iter().any(|r| r.lo <= a) }\n\
         pub fn mark(&mut self, v: u64) { if let Some(r) = self.rs.iter_mut().find(|r| r.kind == K::Y) { r.hi = v; } } }\npub fn f() {}",
    );
    assert!(t.contains("Rust.Out (Option R)") && t.contains("List.find? (fun (x : R) =>"), "{t}");
    assert!(t.contains("List.any self.rs (fun (x_1 : R)") || t.contains("List.any self.rs (fun (x : R)"), "{t}");
    assert!(t.contains("Rust.updateFirst (fun (x") && t.contains("(match x") && t.contains("{ r with hi := v }"), "{t}");
    mmt_refused(
        &["M::mark"],
        "impl M { pub fn mark(&mut self, v: u64) { if let Some(r) = self.rs.iter_mut().find(|r| r.lo < v) { r.hi = v; } else { } } }\npub fn f() {}",
        "without `else`",
    );
    // Byte slices and `copy_nonoverlapping`; `checked_add`; `i64` comparisons and `unsigned_abs`.
    let t = mmt_ok(
        &[],
        "pub fn f(buf: &mut [u8], src: u64, x: u64, i: i64) -> Option<u64> { let d = buf.as_mut_ptr(); \
         unsafe { core::ptr::copy_nonoverlapping(src as *const u8, d, buf.len()) }; \
         if i >= 0 { x.checked_add(i as u64) } else { x.checked_sub(i.unsigned_abs()) } }",
    );
    assert!(t.contains("(buf : Rust.Slice)") && t.contains("Rust.copyNonoverlapping st.mem src d buf.len"), "{t}");
    assert!(t.contains("Rust.sle64 (0 : UInt64) i") && t.contains("Rust.unsignedAbs64 i") && t.contains("Rust.checkedAdd x i"), "{t}");
    mmt_refused(&[], "pub fn f(i: i64) -> i64 { i + 1 }", "only comparisons on `i64`");
    // An unsuffixed `let` whose type a later use fixes; one measure per loop.
    let hints: &'static [LoopHint] = &[LoopHint { func: "M::two#1", measure: "n - i.min(n)" }, LoopHint { func: "M::two#2", measure: "i" }];
    let t = mmt(
        only,
        hints,
        "impl M { pub fn two(&self, n: usize) -> usize { let mut i = 0; while i < n { i += 1; } while i > 0 { i -= 1; } i } }\npub fn f() {}",
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert!(t.contains("let i := (0 : UInt64)") && t.contains("Rust.min i_1 n") && t.contains("Rust.measureOf (.ok i_"), "{t}");
    mmt_refused(&[], "pub fn f() -> u8 { let z = 0; 1 }", "unsuffixed literal");
    let one: &'static [LoopHint] = &[LoopHint { func: "M::two#1", measure: "n - i.min(n)" }];
    match mmt(only, one, "impl M { pub fn two(&self, n: usize) -> usize { let mut i = 0; while i < n { i += 1; } while i > 0 { i -= 1; } i } }\npub fn f() {}") {
        Ok(t) => panic!("translated:\n{t}"),
        Err(e) => assert!(e.contains("without a measure"), "{e}"),
    }
}

/// A unit of two files for the boot path's constructs: a device behind a
/// `static` of plain fields with a `const fn` constructor, whose methods
/// pass `*mut u32` values to volatile accesses, a `u32` `step_by` loop,
/// `msr tpidr_el1` of an object's address, a function `-> !` ending in a
/// function an `extern "Rust"` block declares.
const B_FILE: UnitFile = UnitFile { file: "src/d.rs", rust_module: "crate::d" };
const BOOTT: Unit = Unit {
    objects: &[Object { name: "Cpu", fields: &["on"] }],
    files: &[B_FILE],
    mmio: &["src/d.rs:Dev::init", "src/d.rs:wr", "src/d.rs:rd"],
    extern_opaque: &[ExternOpaque { path: "crate::t::main_entry", sig: "fn main_entry() -> !", reason: "a test" }],
    only: &[
        "src/d.rs:Dev",
        "src/d.rs:UART",
        "src/d.rs:T",
        "CPUS",
        "LEVEL",
        "src/d.rs:Dev::reg",
        "src/d.rs:Dev::init",
        "src/d.rs:wr",
        "src/d.rs:rd",
        "src/d.rs:setup",
        "f",
    ],
    ..T
};
const BOOTT_H: &str = "use core::sync::atomic::{AtomicBool, AtomicU8, Ordering};\nuse crate::d;\n\
    pub struct Cpu { pub on: AtomicBool }\npub static CPUS: [Cpu; 2] = [Cpu::new(), Cpu::new()];\n\
    static LEVEL: AtomicU8 = AtomicU8::new(0);\n";
const BOOTT_D: &str = "use core::ptr::{read_volatile, write_volatile};\npub struct Dev { base: usize }\n\
    impl Dev {\n    pub const fn new(base: usize) -> Self { Self { base } }\n\
    fn reg(&self, off: usize) -> *mut u32 { (self.base + off) as *mut u32 }\n\
    pub fn init(&self, d: (u32, u32)) { unsafe { for _ in 0..10 { if read_volatile(self.reg(4)) & (1 << 3) == 0 { break; } \
    core::hint::spin_loop(); } write_volatile(self.reg(8), d.0); write_volatile(self.reg(8), (0b11 << 5) | 1); } }\n}\n\
    pub static UART: Dev = Dev::new(0x0900_0000);\npub const T: u32 = 30;\n\
    pub fn wr(a: usize, v: u32) { unsafe { write_volatile(a as *mut u32, v) } }\n\
    pub fn rd(a: usize) -> u32 { unsafe { read_volatile(a as *const u32) } }\n\
    pub fn setup() { UART.init((13, 1)); let lines = ((rd(4) & 0x1f) + 1) * 32; for i in (32..lines).step_by(32) { wr(0x100 + (i as usize / 32) * 4, u32::MAX); } \
    wr(0x200, (1 << T) | 0xffff); }\n";

fn boott(src: &str, d: &str) -> Result<String, String> {
    translate_files(&BOOTT, &format!("{BOOTT_H}{src}"), &[(&B_FILE, d.to_string())], &[], &[])
}

#[test]
fn boot_path_constructs() {
    let main = "pub fn f(el: u64) -> ! { LEVEL.store(el as u8, Ordering::Relaxed); \
        let p = &CPUS[0] as *const Cpu as u64; \
        unsafe { core::arch::asm!(\"msr tpidr_el1, {}\", in(reg) p, options(nostack, preserves_flags)) }; \
        d::setup(); CPUS[0].on.store(true, Ordering::Release); \
        extern \"Rust\" { fn main_entry() -> !; } unsafe { main_entry() } }";
    let t = boott(main, BOOTT_D).unwrap_or_else(|e| panic!("{e}"));
    for x in [
        // A `static` of plain fields is a constant, its `const fn` inlined.
        "def UART (c : Ctx) : Dev := ({ base := (150994944 : UInt64) } : Dev)",
        // Volatile accesses through `*mut u32` values.
        "Rust.mmioRead32 st_1.dev t",
        "Rust.mmioWrite32 st_3.dev t_2 d.1",
        // A device read is a `u32`: the literals compared with it too.
        "(t_1.1 &&& ((1 : UInt32) <<< (3 : UInt32))) = (0 : UInt32)",
        // `u32` literals, shifts and the `step_by` loop.
        "(((3 : UInt32) <<< (5 : UInt32)) ||| (1 : UInt32))",
        "Rust.mul32 c.ov",
        "@Rust.forRangeStep32 St (Unit × St) (32 : UInt32) lines (32 : UInt32)",
        "(UInt32.toUInt64 i) / (32 : UInt64)",
        "(4294967295 : UInt32)",
        "Rust.shl32 c.ov (1 : UInt32) (T c)",
        // `msr tpidr_el1` of an object's address; the log is in the state.
        "Rust.Arm.Insn.msrTpidr p",
        "asm : List Rust.Arm.Insn",
        // `-> !`, ending in the declared function's parameter.
        "(main_entry : St → Rust.Out (Unit × St))",
        "Rust.bind (main_entry st_",
    ] {
        assert!(t.contains(x), "{x}:\n{t}");
    }
    // An `extern` block declaring a function that is not configured.
    let r = boott(&main.replace("main_entry", "other"), BOOTT_D);
    assert!(r.is_err_and(|e| e.contains("is declared but is not an `extern_opaque`")));
    // `step_by` takes a nonzero literal.
    let r = boott(main, &BOOTT_D.replace("step_by(32)", "step_by(lines)"));
    assert!(r.is_err_and(|e| e.contains("`step_by` takes a nonzero literal")));
    let r = boott(main, &BOOTT_D.replace("step_by(32)", "step_by(0)"));
    assert!(r.is_err_and(|e| e.contains("`step_by` takes a nonzero literal")));
    // A volatile access through a `*mut u32` outside the device functions.
    let r = boott(main, &BOOTT_D.replace("pub fn setup() {", "pub fn setup() { unsafe { read_volatile(UART.reg(0)) }; "));
    assert!(r.as_ref().is_err_and(|e| e.contains("device functions")), "{r:?}");
}

/// A dependency whose function has an extern input.
const DX: Unit = Unit {
    name: "dep",
    file: "src/d.rs",
    namespace: "D",
    module: "D",
    extern_fns: &[basalt_rust::translate::ExternFn { path: "crate::x::k", ret: "usize" }],
    ..T
};
const WITH_DX: Unit = Unit { deps: &[Dep { path: "crate::d", unit: &DX, field: "d" }], ..T };

#[test]
fn extern_inputs_of_a_dependency() {
    let dep = "pub fn g() -> usize { crate::x::k() }";
    let deps = [(&WITH_DX.deps[0], dep.to_string())];
    // The caller takes the input as its own parameter and passes it on.
    let t = translate_source(&WITH_DX, "use crate::d;\npub fn f() -> usize { d::g() }", &[], &deps).unwrap_or_else(|e| panic!("{e}"));
    assert!(t.contains("def f (c : Ctx) (k : UInt64)") && t.contains("D.g c.d k"), "{t}");
    // Each input once per run.
    let r = translate_source(&WITH_DX, "use crate::d;\npub fn f() -> usize { d::g() + d::g() }", &[], &deps);
    assert!(r.is_err_and(|e| e.contains("is called twice")));
}

#[test]
fn the_loaders_constructs() {
    // A function's first parameter `&mut M` for a struct `M` of the unit:
    // state passing, as `&mut self`; it is returned with the result.
    let t = mmt_ok(
        &["M::g"],
        "impl M { pub fn g(&mut self, k: u64) -> Result<u64, Code> { match self.sp.grow(k) { Ok(v) => Ok(v), Err(e) => Err(e.into()) } } }\n\
         pub fn f(m: &mut M, k: u64) -> Result<u64, Code> { let v = m.g(k)?; Ok(v) }",
    );
    assert!(t.contains("def f (c : Ctx) (m : M) (k : UInt64)") && t.contains("Rust.Out ((Rust.Result UInt64 Code) × M)"), "{t}");
    assert!(t.contains("M.g c m k") && t.contains(".ok (Rust.Result.ok v, m_1)"), "{t}");
    // Anywhere else a `&mut` parameter is refused, and so is a call of such a function.
    mmt_refused(&[], "pub fn f(k: u64, m: &mut M) -> u64 { k }", "a `&mut` parameter other than the first");
    mmt_refused(&["h"], "pub fn h(m: &mut M) -> u64 { 0 }\npub fn f(m: &mut M) -> u64 { h(m) }", "a call of a function with a `&mut` parameter");
    // `u16`: literals, comparisons and the cast to `usize`.
    let t = mmt_ok(&[], "pub fn f(x: u16) -> usize { if x != 2 { x as usize } else { 0 } }");
    assert!(t.contains("(x : UInt16)") && t.contains("decide (x ≠ (2 : UInt16))") && t.contains("Rust.u16ToU64 x"), "{t}");
    mmt_refused(&[], "pub fn f(x: u16) -> u16 { x + 1 }", "arithmetic is only supported");
    // Bytes of a byte slice: an index, a subslice compared with a byte
    // string, `get` of a range.
    let t = mmt_ok(
        &[],
        "pub fn f(s: &[u8]) -> Result<u64, Code> { if s.len() < 4 || s[0..2] != *b\"ab\" || s[3] != 1 { return Err(Code::A); } \
         let t = s.get(1..3).ok_or(Code::B)?; Ok(t.len()) }",
    );
    assert!(t.contains("Rust.sliceEqBytes st.mem s (0 : UInt64) (2 : UInt64) [(97 : UInt8), (98 : UInt8)]"), "{t}");
    assert!(t.contains("Rust.sliceIndex st.mem s (3 : UInt64)") && t.contains("Rust.sliceGet s (1 : UInt64) (3 : UInt64)"), "{t}");
    mmt_refused(&[], "pub fn f(s: &[u8]) -> bool { s[0..2] == s[1..3] }", "a subslice compared with something other than");
    mmt_refused(&[], "pub fn f(s: &[u8]) -> u8 { let t = &s[1..=2]; 0 }", "a range `lo..hi`");
    mmt_refused(&[], "pub fn f(s: &[u8]) -> bool { s.get(1).is_some() }", "`get` of a byte slice with a range only");
    // A short-circuit operand that may return (`?`): `if`, whose branches
    // go on to the same code.
    let t = mmt_ok(
        &["M::g"],
        "impl M { pub fn g(&mut self, k: u64) -> Result<u64, Code> { match self.sp.grow(k) { Ok(v) => Ok(v), Err(e) => Err(e.into()) } } }\n\
         pub fn f(m: &mut M, k: u64) -> Result<u64, Code> { if k == 0 || m.g(k)? == 1 { return Ok(1); } Ok(2) }",
    );
    assert!(t.contains("(if (decide (k = (0 : UInt64))) = true then") && t.contains(".ok (Rust.Result.err e, m_1)"), "{t}");
    // A struct of a dependency built with its fields.
    let t = mmt_ok(&[], "pub fn f(b: bool) -> bool { let p = Perms { write: b }; p.write }");
    assert!(t.contains("({ write := b } : SP.Perms)"), "{t}");
}

#[test]
fn stack_byte_arrays() {
    // `[0u8; N]` on the stack: a byte slice of the memory at the run's next
    // stack address, zeroed; the state has `stack`. Subslices, `&mut`,
    // `iter().position`, `extend_from_slice` into a `Vec<u8>` (whose type
    // that use fixes) and `u64::from_le_bytes`.
    let t = mmt_ok(
        &["g"],
        "pub fn f(n: usize) -> Result<Vec<u8>, Code> { let mut b = [0u8; 8]; g(&mut b[..n]); let mut out = Vec::new(); \
         if let Some(z) = b[..n].iter().position(|&x| x == 0) { out.extend_from_slice(&b[..z]); } \
         let v = u64::from_le_bytes(b); if v == 0 { return Err(Code::A); } Ok(out) }\n\
         fn g(s: &mut [u8]) {}",
    );
    assert!(t.contains("  stack : Rust.Stack") && t.contains("Rust.stackBuf st.mem st.stack (8 : UInt64)"), "{t}");
    assert!(t.contains("{ st with mem := t.2.1, stack := t.2.2 }") && t.contains("Rust.subslice b (0 : UInt64) n"), "{t}");
    assert!(t.contains("Rust.slicePosition st_1.mem") && t.contains("(fun (x : UInt8) => decide (x = (0 : UInt8)))"), "{t}");
    assert!(t.contains("Rust.sliceBytes") && t.contains("Rust.readLe64") && t.contains("Rust.Heap.grow"), "{t}");
    // Only `[0u8; N]` bound to a name is a stack buffer.
    mmt_refused(&[], "pub fn f() -> u8 { let a = [1u8; 4]; 0 }", "unsupported expression");
    mmt_refused(&[], "pub fn f(s: &[u8]) { let t = &mut s[..1]; }", "`&mut` of a shared byte slice");
    mmt_refused(&[], "pub fn f() -> u64 { let (a, b) = ([0u8; 8], 1u64); b }", "unsupported expression");
}

/// `MMT` with a `Mutex` type (the `os` crate's constructs), an object `P`
/// whose `mm` field is a `Mutex<Option<M>>`, a type `F` with an opaque drop
/// and two opaque functions of another module.
const OST: Unit = Unit {
    mutex_type: "lib::sync::Mutex",
    objects: &[Object { name: "P", fields: &["mm"] }],
    opaque_drops: &[OpaqueDrop { name: "F", reason: "a test" }],
    extern_opaque: &[
        ExternOpaque { path: "crate::v::open", sig: "fn open(p: &str) -> Result<Arc<F>, Code>", reason: "a test" },
        ExternOpaque { path: "crate::v::write", sig: "fn write(d: &[u8]) -> usize", reason: "a test" },
    ],
    ..MMT
};
const OST_H: &str = "use lib::sync::Mutex;\nuse alloc::sync::Arc;\nuse alloc::string::String;\nuse crate::v;\npub struct P { pub mm: Mutex<Option<M>> }\npub struct F;\n";

fn ost(src: &str) -> Result<String, String> {
    let only: Vec<&'static str> = CODE.iter().copied().chain(["K", "R", "M", "f"]).collect();
    let u = Unit { only: Box::leak(only.into_boxed_slice()), ..OST };
    translate_files(&u, &format!("{MMT_H}{OST_H}{src}"), &[(&E_FILE, E_SRC.to_string())], &[], &[(&MM_DEPS[0], SP_SRC.to_string())])
}

fn ost_refused(src: &str, msg: &str) {
    match ost(src) {
        Ok(t) => panic!("translated:\n{t}"),
        Err(e) => assert!(e.contains(msg), "{e}"),
    }
}

#[test]
fn the_system_call_layers_constructs() {
    // Strings are their bytes; `vec![0u8; n]` is a heap buffer; a byte list
    // borrowed as a slice is placed in the memory; an `Arc` with an opaque
    // drop is dropped through `drop_F`; a guarded arm and the arm of the same
    // constructor after it are one arm; `matches!`; `to_le_bytes`.
    let t = ost(
        "pub fn f(p: &P, s: &str, n: usize) -> Result<usize, Code> { \
         let last = s.rsplit('/').next().unwrap_or(\"\"); if last == \"..\" || s.ends_with('/') { return Err(Code::A); } \
         let file = v::open(s)?; let b = vec![0u8; n]; let w = v::write(&b); \
         let x = w.to_le_bytes(); let y = v::write(&x); \
         match Ok::<usize, Code>(y) { Ok(z) => Ok(z), Err(e) if w == 0 => Err(e), Err(_) => Ok(0) } }",
    );
    let t = t.unwrap_or_else(|e| panic!("{e}"));
    assert!(t.contains("Rust.strAfterLast s (47 : UInt8)") && t.contains("Rust.strEq last ([(46 : UInt8), (46 : UInt8)] : List UInt8)"), "{t}");
    assert!(t.contains("Rust.heapBuf") && t.contains("Rust.placeBytes") && t.contains("Rust.leBytes64"), "{t}");
    assert!(t.contains("drop_F file") && t.contains("  bufs : Rust.Bufs"), "{t}");
    // Refused.
    ost_refused("pub fn f(n: usize) -> usize { let b = vec![1u8; n]; n }", "other than `vec![0u8; n]`");
    ost_refused(
        "pub fn f(r: Result<usize, Code>, w: usize) -> usize { match r { Err(_) if w == 0 => 1, Ok(x) => x, Err(_) => 2 } }",
        "followed by an arm of the same constructor",
    );
    ost_refused("pub fn f(s: &str) -> bool { s.ends_with('é') }", "an ASCII character literal");
    ost_refused("pub fn f(o: Option<u64>) -> bool { matches!(o, Some(x)) }", "binds a name");
    ost_refused(
        "pub fn f(r: Result<(usize, usize), Code>) -> Result<usize, Code> { r.and_then(|(a, _)| Ok(a)) }",
        "a closure parameter must be a name or `_`",
    );
    ost_refused("pub fn f(a: Arc<R>) {}", "an `Arc` of something other than an object");
    // Without a `Mutex` type, a match guard is not translated.
    mmt_refused(&[], "pub fn f(r: Result<u64, Code>) -> u64 { match r { Ok(x) if x == 0 => 1, Ok(x) => x, Err(_) => 0 } }", "unsupported pattern");
}

#[test]
fn opaque_functions_have_distinct_names() {
    let u = Unit {
        extern_opaque: &[
            ExternOpaque { path: "crate::a::stats", sig: "fn stats() -> usize", reason: "a test" },
            ExternOpaque { path: "crate::b::stats", sig: "fn stats() -> usize", reason: "a test" },
        ],
        ..OST
    };
    let e = translate_files(&u, &format!("{MMT_H}{OST_H}pub fn f() {{}}"), &[(&E_FILE, E_SRC.to_string())], &[], &[(&MM_DEPS[0], SP_SRC.to_string())]);
    assert!(e.is_err_and(|e| e.contains("two opaque functions named `stats`")));
}

/// `OST` for process creation and reaping: a counted object `P` (its `mm` a
/// `Mutex<Option<M>>`, `M` holding the dependency's `Space`, which has
/// `Drop`: drop glue), a `static TABLE` of a `BTreeMap` of `Arc<P>`s, a wait
/// queue, the opaque drop `F`, the opaque functions `v::open`, `v::write`
/// and `P::kind`, and the record `G` (`G::zero()` a `const fn`).
const PCT: Unit = Unit {
    objects: &[Object { name: "P", fields: &["mm", "id", "files"] }],
    arcs: &["P"],
    opaque: &[
        Opaque { name: "P::kind", reason: "a test" },
        Opaque { name: "N::with", reason: "a test" },
        Opaque { name: "pick", reason: "a test" },
    ],
    opaque_drops: &[
        OpaqueDrop { name: "F", reason: "a test" },
        OpaqueDrop { name: "N", reason: "a test" },
        OpaqueDrop { name: "T2", reason: "a test" },
        OpaqueDrop { name: "O", reason: "a test" },
    ],
    records: &[basalt_rust::translate::Record { name: "G", fields: &["x", "a"] }],
    extern_opaque: &[
        ExternOpaque { path: "crate::v::open", sig: "fn open(p: &str) -> Result<Arc<F>, Code>", reason: "a test" },
        ExternOpaque { path: "crate::v::write", sig: "fn write(d: &[u8]) -> usize", reason: "a test" },
        ExternOpaque { path: "crate::v::table", sig: "fn table() -> Result<Option<Arc<F>>, Code>", reason: "a test" },
        ExternOpaque { path: "preemptive_threads::Builder::new", sig: "fn builder_new() -> Builder", reason: "a test" },
        ExternOpaque { path: "preemptive_threads::Builder::name", sig: "fn builder_name(b: Builder, n: String) -> Builder", reason: "a test" },
    ],
    type_hints: &[basalt_rust::translate::TypeHint { func: "f", var: "out", ty: "Option<u32>" }],
    ..OST
};
const PCT_H: &str = "use lib::sync::Mutex;\nuse alloc::sync::Arc;\nuse alloc::string::String;\nuse alloc::collections::BTreeMap;\n\
    use crate::sync::IrqSpinLock;\nuse preemptive_threads::sync::WaitQueue;\nuse preemptive_threads::Builder;\nuse crate::v;\n\
    pub struct F;\npub struct N;\npub struct T2 { pub n: u64 }\n\
    pub struct P { pub id: u32, pub mm: Mutex<Option<M>>, pub files: Mutex<T2>, pub n: u64 }\n\
    impl P { pub fn kind(&self) -> u32 { 0 } }\n\
    impl N { pub fn with<Q>(&self, f: impl FnOnce(&[u8]) -> Q) -> Result<Q, Code> { Err(Code::A) } }\n\
    pub fn pick(t: &BTreeMap<u32, Arc<P>>) -> u32 { 0 }\n\
    pub struct G { pub x: [u64; 4], pub a: u64, pub b: u64 }\n\
    impl G { pub const fn zero() -> Self { Self { x: [0; 4], a: 0, b: 0 } } }\n\
    impl M { pub fn mk() -> Result<M, Code> { Ok(M { sp: Space::new()?, rs: Vec::new() }) }\n\
      pub fn grow(&mut self, k: u64) -> Result<u64, Code> { Ok(self.sp.grow(k)?) } }\n\
    pub fn load(m: &mut M, d: &[u8]) -> Result<u64, Code> { let w = v::write(d); m.grow(w as u64) }\n\
    pub struct O { pub f: Option<T2>, pub k: u64 }\n\
    pub fn run(p: Arc<P>, g: G) {}\n\
    static TABLE: IrqSpinLock<BTreeMap<u32, Arc<P>>> = IrqSpinLock::new(BTreeMap::new());\n\
    static Q: WaitQueue = WaitQueue::new();\n";

fn pct(extra: &[&'static str], src: &str) -> Result<String, String> {
    let only: Vec<&'static str> = CODE
        .iter()
        .copied()
        .chain(["TABLE", "Q", "K", "R", "M", "T2", "O", "P::kind", "N::with", "pick"])
        .chain(extra.iter().copied())
        .chain(["f"])
        .collect();
    let u = Unit { only: Box::leak(only.into_boxed_slice()), ..PCT };
    translate_files(&u, &format!("{MMT_H}{PCT_H}{src}"), &[(&E_FILE, E_SRC.to_string())], &[], &[(&MM_DEPS[0], SP_SRC.to_string())])
}

fn pct_ok(extra: &[&'static str], src: &str) -> String {
    pct(extra, src).unwrap_or_else(|e| panic!("{e}\n{src}"))
}

fn pct_refused(extra: &[&'static str], src: &str, msg: &str) {
    match pct(extra, src) {
        Ok(t) => panic!("translated:\n{t}"),
        Err(e) => assert!(e.contains(msg), "{e}"),
    }
}

#[test]
fn process_creation_lists_and_buffers() {
    // `l.iter().map(f).sum()`: `Rust.sumMapM` with `+` that overflows as the
    // build says.
    let t = pct_ok(&[], "pub fn f(a: &[&[u8]]) -> usize { a.iter().map(|x| x.len() + 1).sum() }");
    assert!(t.contains("Rust.sumMapM c.ov (fun (x : Rust.Slice)") && t.contains("Rust.add c.ov x.len (1 : UInt64)"), "{t}");
    // `Vec::with_capacity(n)` typed by a later `push`; `for x in &v`.
    let t = pct_ok(&[], "pub fn f(n: u64) -> u64 { let mut v = Vec::with_capacity(4); v.push(n); let mut s = 0u64; for x in &v { s += *x; } s }");
    assert!(t.contains("let v := ([] : (List UInt64))") && t.contains("let v_1 := v ++ [n]") && t.contains("@Rust.forList (UInt64 × St) (UInt64 × St) UInt64 v_1"), "{t}");
    // `&[a, ..]` where a byte slice is expected: placed in the memory;
    // `v.resize(n, x)`: `Rust.resize`, which may allocate.
    let t = pct_ok(&[], "pub fn f(n: usize) { let w = v::write(&[0, 1]); let mut b = Vec::new(); b.extend_from_slice(&n.to_le_bytes()); b.resize(16, 0); let w2 = v::write(&b); }");
    assert!(t.contains("Rust.placeBytes st.mem st.bufs ([(0 : UInt8), (1 : UInt8)] : List UInt8)"), "{t}");
    assert!(t.contains("Rust.resize b_1 (16 : UInt64) (0 : UInt8)") && t.contains("Rust.Heap.grow st_3.heap"), "{t}");
    // Refused: `sum` of a closure that is not a `usize`, a list of `Arc`s.
    pct_refused(&[], "pub fn f(a: &[&[u8]]) -> usize { a.iter().map(|x| x.len() == 0).sum() }", "`sum` of `usize`s only");
    pct_refused(&[], "pub fn f() { let mut b: Vec<u64> = Vec::new(); b.resize(2, true); }", "an element of the list's type");
    // A field of an owned struct that owns a value is only borrowed.
    pct_refused(&[], "pub fn f(o: O) -> Option<T2> { let x = o.f; x }", "a field that owns a value moved out of a struct");
    let t = pct_ok(&[], "pub fn f(o: O) -> u64 { o.k }");
    assert!(t.contains("o.k") && t.contains("drop_O o"), "{t}");
}

#[test]
fn process_creation_maps_and_counted_objects() {
    // A `BTreeMap` in a locked `static` is a list of pairs in the state
    // (`St.TABLE`), read and written there while it is locked, so functions
    // called meanwhile see it.
    let t = pct_ok(&[], "pub fn f() -> usize { TABLE.lock().len() }");
    assert!(t.contains("TABLE : (List (UInt32 × UInt64))") && t.contains(".ok (Rust.len st.TABLE, st)"), "{t}");
    assert!(t.contains("def TABLE.init (c : Ctx) : (List (UInt32 × UInt64)) := ([] : (List (UInt32 × UInt64)))"), "{t}");
    // `get(&k).cloned()`: a new reference (counted).
    let t = pct_ok(&[], "pub fn f(k: u32) -> Option<Arc<P>> { TABLE.lock().get(&k).cloned() }");
    assert!(t.contains("Rust.Arc.cloneOpt st.P_strong (Rust.mapGet k st.TABLE)"), "{t}");
    // `insert`, `remove` (their old values dropped through `P.dropArc`),
    // `values().filter(f).count()`, `values().any(f)`, a stateful call (an
    // opaque function given `&t`) while the guard is held.
    let t = pct_ok(&[], "pub fn f(k: u32, p: Arc<P>) -> bool { let mut t = TABLE.lock(); let n = pick(&t); let old = t.insert(n, p); drop(old); let r = t.remove(&k); let c = t.values().filter(|q| q.kind() == k).count(); let a = t.values().any(|q| q.id == k); drop(r); c > 0 && a }");
    assert!(t.contains("pick st.TABLE st") && t.contains("Rust.mapInsert (fun (a b : UInt32) => decide (a < b)) n p st_1.TABLE"), "{t}");
    assert!(t.contains("Rust.dropOptM (P.dropArc c drop_T2) old st_2") && t.contains("Rust.mapRemove k st_3.TABLE"), "{t}");
    assert!(t.contains("Rust.filterCountM") && t.contains("@Rust.anyM UInt64 St") && t.contains("st_8.P_id x_1"), "{t}");
    // `for (k, v) in t.iter()` over the pairs.
    let t = pct_ok(&[], "pub fn f(k: u32) -> u32 { let t = TABLE.lock(); let mut s = 0u32; for (i, q) in t.iter() { if q.kind() == k { s = *i; break; } } s }");
    assert!(t.contains("@Rust.forList (UInt32 × St) (UInt32 × St) (UInt32 × UInt64) st.TABLE"), "{t}");
    // The drop of an `Arc<P>`: `P.dropArc`, which at the last reference drops
    // the fields with drops (the memory map's glue `M.drop`, the opaque
    // `drop_T2`), leaving an `Option` field `None`.
    assert!(t.contains("def M.drop (c : Ctx) (self : M) (st : St)") && t.contains("SP.Space.drop c.sp self.sp"), "{t}");
    assert!(t.contains("def P.dropArc (c : Ctx) (drop_T2 : T2 → St → Rust.Out (Unit × St)) (a : UInt64) (st : St)"), "{t}");
    assert!(t.contains("{ st_0 with P_mm := Rust.Field.set st_0.P_mm a Option.none }") && t.contains("drop_T2 (st_v.P_files a) st_0"), "{t}");
    // `Arc::new(P { .. })`: an allocation at the run's next address, the
    // modelled fields set there (a lock's `new(e)` gives `e`).
    let t = pct_ok(&["M::mk"], "pub fn f(k: u32) -> Result<Arc<P>, Code> { let m = M::mk()?; let t = T2 { n: 0 }; Ok(Arc::new(P { id: k, mm: Mutex::new(Some(m)), files: Mutex::new(t), n: 0 })) }");
    assert!(t.contains("Rust.Arc.new st.P_strong st.objs") && t.contains("P_mm := Rust.Field.set st.P_mm a.1 (Option.some m)"), "{t}");
    assert!(t.contains("  objs : Rust.Objs"), "{t}");
    // Refused.
    pct_refused(&[], "pub fn f() -> Arc<T2> { Arc::new(T2 { n: 0 }) }", "not a counted object");
    pct_refused(
        &[],
        "pub fn f(k: u32) -> Arc<P> { Arc::new(P { id: k, mm: Mutex::new(None), files: Mutex::new(T2 { n: 0 }), n: v::write(&[1]) as u64 }) }",
        "must have no effect",
    );
    pct_refused(
        &[],
        "pub fn f(k: u32, f: Arc<F>) -> Arc<P> { Arc::new(P { id: k, mm: Mutex::new(None), files: Mutex::new(T2 { n: 0 }), n: f }) }",
        "takes a value that owns something",
    );
    pct_refused(&[], "pub fn f(k: u32) -> Arc<P> { Arc::new(P { id: k, mm: Mutex::new(None), n: 0 }) }", "is not given");
    pct_refused(&[], "pub fn f(k: u32) -> bool { TABLE.lock().get(&k).is_some() }", "unsupported method `get` of a map");
    pct_refused(&[], "pub fn f() { let mut t = TABLE.lock(); *t = BTreeMap::new(); }", "a value that owns something");
    pct_refused(&[], "pub fn f() { let t = TABLE.lock(); let u = TABLE.lock(); }", "locked twice");
}

#[test]
fn process_creation_options_and_matches() {
    // `o.clone()`, `o.unwrap_or_else(|| e)` (in place), `o.map_or(d, f)` of an
    // object reference with `f` reading its fields.
    let t = pct_ok(&[], "pub fn f(o: Option<String>, q: Option<Arc<P>>) -> u32 { let s = o.clone().unwrap_or_else(|| String::from(\"/\")); q.as_ref().map_or(0, |x| x.id) }");
    assert!(t.contains("(match o with") && t.contains("([(47 : UInt8)] : List UInt8)") && t.contains("Rust.mapOrM (0 : UInt32)"), "{t}");
    pct_refused(&[], "pub fn f(o: Option<u32>) -> u32 { o.unwrap_or_else(|| { return 1; }) }", "`return`, `?` or a closure");
    // A tuple match: nested `match`es and `if`s, column by column.
    let t = pct_ok(&[], "pub fn f(a: Option<u32>, b: Option<Arc<P>>, d: u32) -> u32 { match (a, &b) { (Some(0), _) | (None, None) => d, (Some(g), _) => g, (None, Some(q)) => q.kind() } }");
    assert!(t.contains("(if v = (0 : UInt32) then") && t.contains("(match b with") && t.contains("P_kind v_1 st"), "{t}");
    pct_refused(&[], "pub fn f(a: Option<u32>, b: Option<u32>) -> u32 { match (a, b) { (Some(x), _) if x > 1 => x, _ => 0 } }", "a tuple match with guards");
    pct_refused(&[], "pub fn f(a: Option<u32>, b: u32) -> u32 { match (a, b) { (Some(x), 1..) => x, _ => 0 } }", "a tuple pattern");
    // `None if g => a` followed by `None => b`.
    let t = pct_ok(&[], "pub fn f(a: Option<u32>, w: bool) -> u32 { match a { Some(x) => x, None if w => 1, None => 2 } }");
    assert!(t.contains("| .none =>") && t.contains("(if w = true then"), "{t}");
    pct_refused(&[], "pub fn f(a: Option<u32>, w: bool) -> u32 { match a { None if w => 1, Some(x) => x, None => 2 } }", "followed by an arm of the same constructor");
    // `format!` of integers.
    let t = pct_ok(&[], "pub fn f(k: u32) -> String { format!(\"pid{}x\", k) }");
    assert!(t.contains("(Rust.decimal k.toNat) ++ ([(120 : UInt8)] : List UInt8)"), "{t}");
    pct_refused(&[], "pub fn f(s: String) -> String { format!(\"{}\", s) }", "`format!` of integers");
    pct_refused(&[], "pub fn f(k: u32) -> String { format!(\"{:x}\", k) }", "only placeholders are `{}` and `{:#x}`");
}

#[test]
fn process_creation_memory_maps() {
    // A local struct with drop glue (`M`, holding a `Space`): dropped through
    // `M.drop` at an early return; `f(&mut m, ..)` passes it as state; a
    // closure method (`N::with`) runs its closure's body in place, `??`.
    let t = pct_ok(
        &["M::mk", "M::grow", "load"],
        "pub fn f(d: &[u8], n: Arc<N>) -> Result<u64, Code> { let mut m = M::mk()?; let a = n.with(|x| load(&mut m, x))??; let b = load(&mut m, d)?; Ok(a + b) }",
    );
    assert!(t.contains("Rust.bind (N_with n st)") && t.contains("load c write m x_1 st_1") && t.contains("let m_1 := t_2.2.1"), "{t}");
    assert!(t.contains("M.drop c m_2 st_5") && t.contains("M.drop c m st_1"), "{t}");
    assert!(t.contains("`N::with` is not translated (a test); it calls its closure at most once"), "{t}");
    // A local holding glue rebound on two branches: one join point taking it.
    let t = pct_ok(
        &["M::mk", "M::grow", "load"],
        "pub fn f(d: &[u8], e: &[u8], w: bool) -> Result<u64, Code> { let mut m = M::mk()?; if w { load(&mut m, d)?; } else { load(&mut m, e)?; } let x = load(&mut m, d)?; let y = load(&mut m, e)?; Ok(x + y) }",
    );
    assert!(t.contains("def f.j"), "{t}");
    // Refused.
    pct_refused(&["M::mk", "M::grow", "load"], "pub fn f(n: Arc<N>) -> Result<u64, Code> { let mut m = M::mk()?; let a = n.with(|x| load(&mut m, x)?)?; Ok(a) }", "`return`, `?` or a closure");
    pct_refused(&["M::mk", "M::grow", "load"], "pub fn f(d: &[u8]) -> Result<u64, Code> { load(&mut M::mk()?, d) }", "`x` a local");
}

#[test]
fn process_creation_threads_and_waits() {
    // A record built by a `const fn` (`G::zero()`), its fields assigned; a
    // thread spawned with `move || run(p, g)` (`Builder_spawn_run`), the
    // moved `Arc` dropped on `Err`.
    let t = pct_ok(&[], "pub fn f(p: Arc<P>, k: u32) -> bool { let mut g = G::zero(); g.a = 3; g.x[1] = 2; let b = Builder::new().name(format!(\"p{}\", k)); match b.spawn(move || run(p, g)) { Ok(_) => true, Err(_) => false } }");
    assert!(t.contains("({ x := (Rust.Arr.repeat (0 : UInt64)), a := (0 : UInt64) } : G)") && t.contains("Builder_spawn_run b p g_2 st_2"), "{t}");
    assert!(t.contains("P.dropArc c drop_T2 p st_3") && t.contains("(Builder_spawn_run : Nat → UInt64 → G → St → Rust.Out ((Rust.Result Nat Unit) × St))"), "{t}");
    pct_refused(&[], "pub fn f(p: Arc<P>, g: G) -> bool { let b = Builder::new(); b.spawn(|| run(p, g)).is_ok() }", "a `move ||` closure");
    pct_refused(&[], "pub fn f(p: Arc<P>, g: G) -> bool { let b = Builder::new(); b.spawn(move || run(p.clone(), g)).is_ok() }", "must be locals");
    // A wait queue and a local closure: `Rust.waitUntil` (the closure's
    // assigned variables passed along), `Rust.waitUntilI`.
    let t = pct_ok(&[], "pub fn f(k: u32) -> Option<u32> { let mut out = None; let mut check = || { let t = TABLE.lock(); if t.len() > 0 { out = Some(k); true } else { false } }; Q.wait_until(&mut check); out }");
    assert!(t.contains("Rust.waitUntil Q_block (fun (s : (Option UInt32)) (st_1 : St) =>") && t.contains("st.waits out st"), "{t}");
    assert!(t.contains("  waits : Nat") && t.contains("`static Q` is a wait queue"), "{t}");
    let t = pct_ok(&[], "pub fn f(k: u32) -> Result<Option<u32>, Code> { let mut out = None; let mut check = || { out = Some(k); true }; Q.wait_until_interruptible(&mut check).map_err(|_| Code::A)?; Ok(out) }");
    assert!(t.contains("Rust.waitUntilI Q_interrupted Q_block"), "{t}");
    pct_refused(&[], "pub fn f(k: u32) -> bool { let mut c = |x: u32| x == k; Q.wait_until(&mut c); true }", "`&mut f` of a local closure");
    pct_refused(&[], "pub fn f(k: u32) -> Option<u32> { let mut out = None; let mut c = || { if k == 0 { return true; } out = Some(k); true }; Q.wait_until(&mut c); out }", "`return` or `?` in a local closure");
    pct_refused(&[], "pub fn f() -> bool { let mut c = || true; Q.wait(&mut c); true }", "`wait_until` or `wait_until_interruptible`");
}

#[test]
fn process_creation_drops() {
    // `let _ = e` of a temporary holding `Arc`s: dropped at once, through the
    // nested drops; `Arc::clone` of a type with an opaque drop: the same
    // address, each reference dropped through `drop_F`.
    let t = pct_ok(&[], "pub fn f() -> Result<usize, Code> { let _ = v::table(); let f = v::open(\"/\")?; let g = f.clone(); Ok(0) }");
    assert!(t.contains("(Rust.dropResM (Rust.dropOptM drop_F)) x_1 st_1") && t.contains("let g := f") && t.contains("drop_F g st_3"), "{t}");
    // A `let _ = x` of a variable holding an `Arc` stays refused.
    pct_refused(&[], "pub fn f(p: Arc<P>) { let _ = p; }", "a pattern that drops an `Arc`");
    // A `let _ = e` of a tuple holding an `Arc` (whose drop is not followed).
    pct_refused(&[], "pub fn f() -> Result<usize, Code> { let _ = (v::open(\"/\")?, 1u64); Ok(0) }", "a `_` pattern on a value holding an `Arc`");
}

/// `PCT` with a thread's run loop in `f` (`THREAD_MEASURE`), the record `G`
/// also an object (its field `x`), an enum with named fields, `&mut G` and
/// `Display` opaque functions.
const THR: Unit = Unit {
    objects: &[Object { name: "P", fields: &["mm", "id", "files", "st"] }, Object { name: "G", fields: &["x"] }],
    loop_hints: &[LoopHint { func: "f", measure: THREAD_MEASURE }],
    extern_opaque: &[
        ExternOpaque { path: "crate::v::write", sig: "fn write(d: &[u8]) -> usize", reason: "a test" },
        ExternOpaque { path: "crate::v::go", sig: "fn go(g: &mut G) -> u64", reason: "a test" },
        ExternOpaque { path: "crate::v::E::fmt", sig: "fn E_fmt(e: E) -> String", reason: "a test" },
    ],
    type_hints: &[basalt_rust::translate::TypeHint { func: "f", var: "s", ty: "i32" }],
    opaque: &[],
    opaque_drops: &[OpaqueDrop { name: "F", reason: "a test" }, OpaqueDrop { name: "T2", reason: "a test" }],
    ..PCT
};
const THR_H: &str = "use lib::sync::Mutex;\nuse alloc::sync::Arc;\nuse alloc::string::String;\nuse alloc::collections::BTreeMap;\n\
    use crate::sync::IrqSpinLock;\nuse preemptive_threads::sync::WaitQueue;\nuse core::sync::atomic::{fence, Ordering};\nuse crate::v;\n\
    pub struct F;\npub struct N;\npub struct T2 { pub n: u64 }\n\
    pub struct P { pub id: u32, pub mm: Mutex<Option<M>>, pub files: Mutex<T2>, pub st: IrqSpinLock<Option<i32>>, pub n: u64 }\n\
    pub struct G { pub x: [u64; 4], pub a: u64, pub b: u64 }\n\
    pub enum E { A { a: u64, k: u16 }, B(u16), C }\n\
    pub fn h(g: &G) -> u64 { 0 }\n\
    static TABLE: IrqSpinLock<BTreeMap<u32, Arc<P>>> = IrqSpinLock::new(BTreeMap::new());\n\
    static Q: WaitQueue = WaitQueue::new();\n";

fn thr(extra: &[&'static str], src: &str) -> Result<String, String> {
    let only: Vec<&'static str> =
        CODE.iter().copied().chain(["E", "TABLE", "Q", "K", "R", "M", "T2"]).chain(extra.iter().copied()).chain(["f"]).collect();
    let u = Unit { only: Box::leak(only.into_boxed_slice()), ..THR };
    translate_files(&u, &format!("{MMT_H}{THR_H}{src}"), &[(&E_FILE, E_SRC.to_string())], &[], &[(&MM_DEPS[0], SP_SRC.to_string())])
}

fn thr_ok(extra: &[&'static str], src: &str) -> String {
    thr(extra, src).unwrap_or_else(|e| panic!("{e}\n{src}"))
}

fn thr_refused(extra: &[&'static str], src: &str, msg: &str) {
    match thr(extra, src) {
        Ok(t) => panic!("translated:\n{t}"),
        Err(e) => assert!(e.contains(msg), "{e}"),
    }
}

#[test]
fn process_threads() {
    // A thread's run loop: `f.pre`, `f.loop_1` (one iteration), `f.post`, and
    // `f` their composition with at most `st.iters` iterations; `break v`'s
    // value carried in the loop state; `&mut g` of a record to an opaque
    // function (its new value given back); `&g` of the record where the
    // object is expected (on the stack, `Rust.stackObj`); `fence` does
    // nothing; a `mut` record parameter.
    let t = thr_ok(
        &["h"],
        "pub fn f(p: Arc<P>, mut g: G) { fence(Ordering::SeqCst); \
         let s = loop { let e = v::go(&mut g); if e == 0 { break 3; } let w = h(&g); g.a = w; }; let z = s; }",
    );
    assert!(t.contains("def f.pre ") && t.contains("def f.loop_1 ") && t.contains("def f.post "), "{t}");
    assert!(t.contains("@Rust.loopFuel (G × UInt32 × St) (Unit × St) s0.2.2.iters s0 (fun s1 => f.loop_1 c go drop_T2 p g s1)"), "{t}");
    assert!(t.contains("  iters : Nat") && t.contains(".ok (g, (0 : UInt32), st)"), "{t}");
    assert!(t.contains("Rust.bind (go g_1 st_1)") && t.contains("let g_2 := t.1.2"), "{t}");
    assert!(t.contains("Rust.bind (Rust.stackObj st_2.stack)") && t.contains("G_x := Rust.Field.set st_2.G_x o.1 g_2.x") && t.contains("h c o.1"), "{t}");
    assert!(t.contains("let brk := (3 : UInt32)\n  .ok (Rust.Ctl.brk (g_2, brk, st_2))") && t.contains("let s_2 := brk'_1"), "{t}");
    thr_refused(&[], "pub fn f(s0: u64) { loop { break; } }", "the composition's names");
    // Refused: a second run loop, a nested one, a local of what precedes the
    // loop used in it, `&mut` of something other than a local record, a
    // run loop's value of another type.
    thr_refused(&[], "pub fn f() { loop { break; } loop { break; } }", "a second run loop");
    thr_refused(&[], "pub fn f() { loop { loop { break; } } }", "inside a loop");
    thr_refused(&[], "pub fn f(p: Arc<P>) { let k = p.id; loop { if k == 0 { break; } } }", "does not carry");
    thr_refused(&[], "pub fn f(mut g: G) { loop { let e = v::go(&mut g.x); break; } }", "of a local record");
    thr_refused(&[], "pub fn f() { let s = loop { break 1u64; }; }", "another type");
    thr_refused(&[], "pub fn f(mut k: u64) { loop { break; } }", "only plain identifier parameters");
}

#[test]
fn process_exit_constructs() {
    let f = |src: &str| format!("pub fn f() {{ loop {{ break; }} }}\n{src}");
    // `x.f.lock().take()` of an `Option` with drop glue; `values()` of a
    // locked map as a loop and through `filter`/`map`/`collect`;
    // `v.extend(o)` of an `Option`; a wait queue's `wake_all()`; `IrqSpinLock<Option<i32>>`.
    let t = thr_ok(
        &["g"],
        &f("pub fn g(p: &Arc<P>) { drop(p.mm.lock().take()); *p.st.lock() = Some(3); let mut r: Vec<Arc<P>> = Vec::new(); \
            { let mut t = TABLE.lock(); for c in t.values() { if c.id == 0 { } } \
              let gone: Vec<u32> = t.values().filter(|c| c.id != 0).map(|c| c.id).collect(); \
              for k in gone { r.extend(t.remove(&k)); } } drop(r); Q.wake_all(); }"),
    );
    assert!(t.contains("let v := (st.P_mm p)\nlet st_1 := { st with P_mm := Rust.Field.set st.P_mm p Option.none }\nRust.bind (Rust.dropOptM (M.drop c) v st_1)"), "{t}");
    assert!(t.contains("Rust.mapValues") && t.contains("@Rust.filterMapM") && t.contains("Rust.Heap.collect"), "{t}");
    assert!(t.contains("Rust.Heap.extendOpt") && t.contains("Rust.optToList") && t.contains("Q_wake_all"), "{t}");
    assert!(t.contains("Rust.dropListM (P.dropArc c"), "{t}");
    // Patterns of variants with named fields, a literal inside a variant's
    // pattern (a match of one column), `{:#x}` and an enum's `Display`.
    let t = thr_ok(
        &["g"],
        &f("pub fn g(e: E, x: u64) -> String { let n = match e { E::A { a, .. } => a, E::B(0) => 1, E::B(_) => 2, E::C => 3 }; \
            format!(\"{} {:#x} {}\", n, x, e) }"),
    );
    assert!(t.contains("| A (a : UInt64) (k : UInt16)") || t.contains("| A (f0 : UInt64) (f1 : UInt16)"), "{t}");
    assert!(t.contains("(if x_") && t.contains("= (0 : UInt16) then"), "{t}");
    assert!(t.contains("Rust.hexAlt x.toNat") && t.contains("E_fmt e"), "{t}");
    // Refused: a field that is not the variant's, a pattern missing fields,
    // other placeholders, `{}` of an enum without its `Display`.
    thr_refused(&["g"], &f("pub fn g(e: E) -> u64 { match e { E::A { z, .. } => z, _ => 0 } }"), "no field `z`");
    thr_refused(&["g"], &f("pub fn g(e: E) -> u64 { match e { E::A { a } => a, _ => 0 } }"), "missing fields");
    thr_refused(&["g"], &f("pub fn g(x: u64) -> String { format!(\"{:#o}\", x) }"), "`{}` and `{:#x}`");
    thr_refused(&["g"], &f("pub fn g(k: K) -> String { format!(\"{}\", k) }"), "without its `Display`");
    thr_refused(&["g"], &f("pub fn g(p: &Arc<P>) { let o = p.files.lock().take(); }"), "unknown method `T2::take`");
}

/// A unit with a writer of `write!` (`Unit::fmt_writers`): `crate::con::W`
/// in a second file, an object `O`, two system registers and an opaque
/// `halt`.
const CON_FILE: UnitFile = UnitFile { file: "src/con.rs", rust_module: "crate::con" };
const FMT: Unit = Unit {
    objects: &[Object { name: "O", fields: &["x", "a"] }],
    files: &[CON_FILE],
    sys_regs: &[SysReg { reg: "esr_el1", field: "ESR_EL1" }, SysReg { reg: "far_el1", field: "FAR_EL1" }],
    extern_opaque: &[ExternOpaque { path: "crate::h::halt", sig: "fn halt() -> !", reason: "a test" }],
    features: &["on"],
    only: &["f"],
    fmt_writers: &[FmtWriter { path: "crate::con::W", reason: "a test" }],
    ..T
};
const CON: &str = "use core::fmt::{self, Write};\npub struct W;\nimpl Write for W { fn write_str(&mut self, _s: &str) -> fmt::Result { Ok(()) } }\n";
const FMT_H: &str = "pub struct O { pub x: [u64; 31], pub a: u64 }\n";

fn fmtw_with(con: &str, src: &str) -> Result<String, String> {
    translate_files(&FMT, &format!("{FMT_H}{src}"), &[(&CON_FILE, con.to_string())], &[], &[])
}

fn fmtw_ok(src: &str) -> String {
    fmtw_with(CON, src).unwrap_or_else(|e| panic!("{e}\n{src}"))
}

fn fmtw_refused(src: &str, msg: &str) {
    match fmtw_with(CON, src) {
        Ok(t) => panic!("translated:\n{t}"),
        Err(e) => assert!(e.contains(msg), "{e}"),
    }
}

#[test]
fn formatted_output() {
    // `writeln!` into the writer: the arguments in order, then
    // `Rust.writeFmt` with the formatter and `write_str` as parameters; the
    // template is the format string with `writeln!`'s newline.
    let t = fmtw_ok(
        "pub fn f(o: &O, k: u64) { let mut w = crate::con::W; use core::fmt::Write; \
         let s: &str = \"ab\"; let _ = writeln!(w, \"{} {:#018x} {:<2} {{}}\", k, o.a, s); let _ = write!(w, \"x\"); }",
    );
    assert!(t.contains("(core_fmt : Rust.Fmt → List (List UInt8))"), "{t}");
    assert!(t.contains("(W_write_str : List UInt8 → St → Rust.Out (Rust.Result Unit Unit × St))"), "{t}");
    assert!(t.contains("Rust.writeFmt core_fmt W_write_str ({ template := ([(123 : UInt8), (125 : UInt8), (32 : UInt8)"), "{t}");
    assert!(t.contains("(125 : UInt8), (10 : UInt8)] : List UInt8), args := [Rust.FmtArg.int k.toNat, Rust.FmtArg.int (st.O_a o).toNat, Rust.FmtArg.str s] } : Rust.Fmt)"), "{t}");
    assert!(t.contains("template := ([(120 : UInt8)] : List UInt8), args := []"), "{t}");
    // Several `mrs` reads in one block; `let (a, b): (u64, u64);`.
    let t = fmtw_ok(
        "pub fn f() -> u64 { let (a, b): (u64, u64); unsafe { core::arch::asm!(\"mrs {}, esr_el1\", \"mrs {}, far_el1\", out(reg) a, out(reg) b) } a ^ b }",
    );
    assert!(t.contains("let a := c.ESR_EL1\nlet b := c.FAR_EL1"), "{t}");
    // `(lo..hi).step_by(k)` over `usize` when the body indexes with the
    // variable; an object reference's address; a `-> !` function ending in
    // the opaque `halt`; `cfg_attr` adding a lint attribute.
    let t = fmtw_ok(
        "#[cfg_attr(feature = \"on\", allow(dead_code))]\npub fn f(o: &O) -> ! { let mut w = crate::con::W; \
         for i in (0..31).step_by(2) { let _ = writeln!(w, \"{}\", o.x[i]); } \
         let _ = writeln!(w, \"{:#x}\", o as *const _ as usize + 8); crate::h::halt() }",
    );
    assert!(t.contains("@Rust.forRangeStep St (Unit × St) (0 : UInt64) (31 : UInt64) (2 : UInt64)"), "{t}");
    assert!(t.contains("Rust.index (31 : UInt64).toNat (st_1.O_x o) i"), "{t}");
    assert!(t.contains("Rust.add c.ov o (8 : UInt64)") && t.contains("Rust.bind (halt st_"), "{t}");
    // Refused: placeholders other than the next argument's, a named
    // argument, a count that does not match, a writer that is not one,
    // arguments other than integers and strings, other imports, other
    // attributes, a register outside `sys_regs`.
    let w = |fmt: &str| format!("pub fn f(k: u64) {{ let mut w = crate::con::W; let _ = writeln!(w, {fmt}); }}");
    fmtw_refused(&w("\"{0}\", k"), "placeholders");
    fmtw_refused(&w("\"{k}\""), "placeholders");
    fmtw_refused(&w("\"{:?}\", k"), "placeholders");
    fmtw_refused(&w("\"{:1$}\", k, k"), "placeholders");
    fmtw_refused(&w("\"{:.*}\", k, k"), "placeholders");
    fmtw_refused(&w("\"{} {}\", k"), "placeholders");
    fmtw_refused(&w("\"{\", k"), "placeholders");
    fmtw_refused(&w("\"{a}\", a = k"), "placeholders");
    fmtw_refused(&w("\"{}\", k == 0"), "integers and strings only");
    fmtw_refused("pub fn f(k: u64) { let _ = writeln!(k, \"x\"); }", "into a local writer");
    fmtw_refused("pub fn f(k: u64) { let mut w = crate::con::W; let f = \"{}\"; let _ = writeln!(w, f, k); }", "format string literal");
    fmtw_refused("pub fn f() { use core::fmt::Debug; }", "`core::fmt::Write` only");
    fmtw_refused("#[cfg_attr(feature = \"on\", inline)]\npub fn f() {}", "unsupported attribute");
    fmtw_refused(
        "pub fn f() -> u64 { let (a, b): (u64, u64); unsafe { core::arch::asm!(\"mrs {}, esr_el1\", \"mrs {}, sctlr_el1\", out(reg) a, out(reg) b) } a }",
        "not a system register of the unit",
    );
    for con in [
        "use core::fmt::{self, Write};\npub struct W { a: u64 }\nimpl Write for W { fn write_str(&mut self, _s: &str) -> fmt::Result { Ok(()) } }\n",
        "pub struct W;\n",
    ] {
        match fmtw_with(con, "pub fn f() {}") {
            Ok(t) => panic!("translated:\n{t}"),
            Err(e) => assert!(e.contains("must be a unit struct with an `impl core::fmt::Write`"), "{e}"),
        }
    }
    // Without a writer, `write!` stays outside the subset.
    refused("pub fn f(k: u64) { let _ = writeln!(k, \"{}\", k); }", "unsupported macro `writeln!`");
}
