//! The translation (see `rust/README.md` for the subset and its semantics).
//!
//! Every function is translated in continuation-passing style: a Rust
//! expression is translated together with what happens after it (the
//! continuation `k`), so that effects (a possible panic, an update of a
//! local, a write to memory) are sequenced explicitly with `Rust.bind` and
//! `let`. Branches (`if`, `match`) get a copy of the continuation each.
//! Every Lean binder gets a name that is unique in its function, so a
//! continuation can never see the wrong variable.

use proc_macro2::Span;
use std::collections::HashMap;
use std::fmt::Write as _;
use std::rc::Rc;
use syn::punctuated::Punctuated;
use syn::spanned::Spanned;
use syn::{BinOp, Block, Expr, Fields, FnArg, ImplItem, Item, Lit, Member, Pat, ReturnType, Stmt, Type, UnOp};

pub type R<T> = Result<T, String>;

mod fmt;
mod os;
mod procs;

/// A constant imported from another module of the crate, e.g.
/// `crate::platform::memory_map::RAM_START`. Its value differs per board,
/// so it becomes a field of the generated `Ctx`.
pub struct ExternConst {
    /// The full path of the constant as the `use` declaration names it.
    pub path: &'static str,
    /// Its Rust type.
    pub ty: &'static str,
}

/// A function of another module that translated code calls. Its result is
/// an input of the calling function (a parameter of the translation).
pub struct ExternFn {
    /// The full path, as written at the call site.
    pub path: &'static str,
    /// Its Rust return type (it takes no arguments).
    pub ret: &'static str,
}

/// A board: where the values of the [`ExternConst`]s are defined.
pub struct Board {
    /// The name of the generated `Ctx` instance, e.g. `virt`.
    pub name: &'static str,
    /// The source file, relative to the crate root.
    pub file: &'static str,
    /// The inline module of that file holding the constants.
    pub module: &'static str,
}

/// Another translation unit whose public functions this one calls
/// (`frame::alloc_frame()`). Its `static`s become fields of this unit's
/// state too, and its context a field of this unit's `Ctx`.
pub struct Dep {
    /// The module path the `use` declaration names, e.g.
    /// `crate::mem::frame`; calls are written `frame::f(..)`.
    pub path: &'static str,
    pub unit: &'static Unit,
    /// The field of `Ctx` holding the dependency's context.
    pub field: &'static str,
}

/// A function of the unit that is not translated, and why. Calling it from
/// translated code is an error.
pub struct Skip {
    pub name: &'static str,
    pub reason: &'static str,
}

/// A system register translated code reads with `asm!("mrs {}, <reg>",
/// out(reg) x)`. Only read-only registers whose value is fixed for the
/// run (identification registers such as `CTR_EL0`) qualify: the value
/// becomes a field of the generated `Ctx`, and the read has no effect.
pub struct SysReg {
    /// The register as the `asm!` template names it, e.g. `ctr_el0`.
    pub reg: &'static str,
    /// The field of `Ctx` holding its value, e.g. `CTR_EL0`.
    pub field: &'static str,
}

/// The measure of the `loop`s and `while` loops of a function: a Rust expression of type
/// `usize`/`u64` over the variables the loop assigns, which every iteration
/// must decrease (`Rust.loopDec`).
pub struct LoopHint {
    pub func: &'static str,
    pub measure: &'static str,
}

/// A struct of the file that translated code reaches only through shared
/// references (`&T`, `&'static T`, `&Arc<T>`, `&*(p as *const T)`): its
/// values are addresses, and each listed field is a field of the state,
/// `St.<T>_<field>`, mapping an object's address to the field's value.
/// Every other field is not modelled: translated code may not touch it.
pub struct Object {
    pub name: &'static str,
    /// The modelled fields: plain `usize`/`u64`/`u8`/`bool`/`Option` of
    /// those (read only, as through `&`), `AtomicBool`/`AtomicU8`/
    /// `AtomicU64`/`AtomicUsize` (`load`, `store`, `swap`), and
    /// `UnsafeCell<Option<Arc<U>>>` for an object `U` (read in place with
    /// `(*x.f.get()).as_ref()`).
    pub fields: &'static [&'static str],
}

/// A function of the file that is not translated but that translated
/// functions call: each caller (and its callers, in this unit and the
/// units depending on it) takes it as a parameter of its Lean type, so a
/// theorem about a caller holds for whatever the function does, under the
/// hypotheses the theorem states about it.
pub struct Opaque {
    pub name: &'static str,
    pub reason: &'static str,
}

/// One translation unit: a source file and what it may use from outside.
pub struct Unit {
    /// The name the command line uses, e.g. `ptos-frame`.
    pub name: &'static str,
    /// The source file, relative to the crate root.
    pub file: &'static str,
    /// The Lean namespace of the output.
    pub namespace: &'static str,
    /// The checked-in output, relative to the Basalt workspace root.
    pub output: &'static str,
    pub extern_consts: &'static [ExternConst],
    pub extern_fns: &'static [ExternFn],
    pub boards: &'static [Board],
    /// The full path of the lock type whose `lock()` gives exclusive access
    /// to a `static` (e.g. `crate::sync::IrqSpinLock`).
    pub lock_type: &'static str,
    /// The full path of a sleeping lock (`preemptive_threads::sync::Mutex`)
    /// an object's field may be (empty: none): `x.f.lock()` gives the
    /// field's value, as the unit's lock type does.
    pub mutex_type: &'static str,
    /// The revision of the source the checked-in translation was made
    /// from (e.g. `pt-os 95dd5b8`).
    pub revision: &'static str,
    /// Where copies of the files at that revision are kept, relative to
    /// the workspace root (the crate root of the copies).
    pub copies: &'static str,
    /// The Lean module of the output (e.g. `PtOs.Generated.Frame`).
    pub module: &'static str,
    /// The test that translates the copies again and compares.
    pub test: &'static str,
    pub deps: &'static [Dep],
    /// Imports that only untranslated code may use (the initializers of
    /// `static mut`s): any use in translated code is an error.
    pub ignored_imports: &'static [&'static str],
    pub skip: &'static [Skip],
    pub loop_hints: &'static [LoopHint],
    pub sys_regs: &'static [SysReg],
    /// The Rust module the file is (`crate::sched`): `use` declarations
    /// and the paths of calls are resolved against it, and a dependency is
    /// found by its module path (`Dep::path`).
    pub rust_module: &'static str,
    /// If not empty, only these items of the file are translated
    /// (functions as `f` or `Type::f`, `const`, `static`, `struct`,
    /// `enum` and `type` items by name; `objects` are always included).
    /// Every other item is left out, and its `use` declarations are only
    /// checked when translated code uses what they import.
    pub only: &'static [&'static str],
    pub objects: &'static [Object],
    pub opaque: &'static [Opaque],
    /// Further files of the unit (empty for a unit of one file). Their
    /// items join the unit's, in one namespace; with them, `only` names
    /// the items to translate as `file:item` (`item` alone for the main
    /// file), and they are translated in the order `only` lists them.
    pub files: &'static [UnitFile],
    /// The Cargo features enabled in the build the translation is of:
    /// an item or statement under `#[cfg(feature = "f")]` is translated
    /// only if `f` is listed (`#[cfg(not(feature = "f"))]` only if not).
    pub features: &'static [&'static str],
    /// Functions of other modules that are named primitives (`Rust/Std.lean`).
    pub prims: &'static [Prim],
    /// Functions of other modules that are not translated and are called
    /// through a parameter, as `opaque` functions of the file are.
    pub extern_opaque: &'static [ExternOpaque],
    /// The unit allocates and frees (`St.heap`, `Rust.Heap`): collections
    /// that grow, `dealloc`, `Arc`s dropped to zero.
    pub heap: bool,
    /// The objects whose `Arc`s translated code owns, clones and drops:
    /// each has a field `St.<T>_strong` (`Rust/Std.lean`), its strong
    /// counts by address.
    pub arcs: &'static [&'static str],
    /// The functions (`file:fn`, or `fn` of the main file) whose volatile
    /// 32-bit accesses (`read_volatile(a as *const u32)`,
    /// `write_volatile(a as *mut u32, v)`) are device (MMIO) accesses:
    /// `Rust.mmioRead32`/`Rust.mmioWrite32` on `St.dev`, which touch no
    /// memory of the model. Anywhere else such an access is refused.
    pub mmio: &'static [&'static str],
    /// System registers whose `mrs` reads are device reads: each read takes
    /// the next value of the run's device input (`Rust.Dev.readReg`),
    /// instead of one value for the run (`sys_regs`).
    pub dev_regs: &'static [SysReg],
    /// Types of the `os` crate (a unit with a `Mutex` type) whose drop glue
    /// translated code runs through a parameter `drop_T : T → St →
    /// Rust.Out (Unit × St)` (for an `Arc<T>`, `T` is not translated and the
    /// parameter takes its address): what dropping one does is a
    /// hypothesis of the theorems.
    pub opaque_drops: &'static [OpaqueDrop],
    /// Structs read through some of their fields (`Record`), in the order
    /// their translations are emitted.
    pub records: &'static [Record],
    /// The types of `let` bindings rustc infers from later uses the
    /// translator does not follow (`let mut pgid = None;`): checked by the
    /// translation of those uses.
    pub type_hints: &'static [TypeHint],
    /// Unit structs of other modules that implement `core::fmt::Write`
    /// (`crate::console::PanicWriter`): a local of one is the writer of
    /// `write!`/`writeln!`, whose formatting (`core::fmt`) and `write_str`
    /// are parameters (`Rust.writeFmt`).
    pub fmt_writers: &'static [FmtWriter],
}

/// A writer of `write!`/`writeln!` (`Unit::fmt_writers`).
pub struct FmtWriter {
    /// The full path of the unit struct (`crate::console::PanicWriter`).
    pub path: &'static str,
    /// What its `write_str` does, for the generated documentation.
    pub reason: &'static str,
}

/// The type of a local of a function (`Unit::type_hints`).
pub struct TypeHint {
    pub func: &'static str,
    pub var: &'static str,
    pub ty: &'static str,
}

/// A struct of another file of the `os` crate's unit, of which translated
/// code only reads the listed fields of values that opaque functions return
/// (`preemptive_threads::BootInfo`): a structure of those fields.
pub struct Record {
    pub name: &'static str,
    pub fields: &'static [&'static str],
}

/// A type whose drop glue is a parameter (`Unit::opaque_drops`).
pub struct OpaqueDrop {
    pub name: &'static str,
    pub reason: &'static str,
}

/// A further file of a unit (`Unit::files`).
pub struct UnitFile {
    /// The source file, relative to the crate root.
    pub file: &'static str,
    /// The Rust module the file is (`crate::sched::runqueue`).
    pub rust_module: &'static str,
}

/// A function of another module whose meaning is a definition of
/// `Rust/Std.lean` (a device access the model does not otherwise see):
/// a call is `lean args`, of type `Rust.Out ret`.
pub struct Prim {
    /// The full path (`crate::platform::send_resched_ipi`).
    pub path: &'static str,
    pub lean: &'static str,
    /// Its Rust parameter types and result type.
    pub params: &'static [&'static str],
    pub ret: &'static str,
    /// What the primitive stands for, for the generated documentation.
    pub doc: &'static str,
}

/// A function of another module that is not translated: its callers take
/// it as a parameter named after it, of the Lean type of `sig` (with the
/// unit's state), and so do their callers (as `Opaque`).
pub struct ExternOpaque {
    /// The full path (`crate::arch::context::switch_context`).
    pub path: &'static str,
    /// Its Rust signature, `fn name(params) -> ret`.
    pub sig: &'static str,
    pub reason: &'static str,
}

/// SHA-256 of `data`, in hex.
pub fn sha256_hex(data: &[u8]) -> String {
    basalt_arm64::sha256::sha256_hex(data)
}

/// Translate `unit` from the crate at `root`. The output records the
/// SHA-256 of every file read.
pub fn translate_unit(unit: &Unit, root: &std::path::Path) -> R<String> {
    let read = |rel: &str| -> R<String> {
        std::fs::read_to_string(root.join(rel)).map_err(|e| format!("{}: {e}", root.join(rel).display()))
    };
    let src = read(unit.file)?;
    let mut boards = Vec::new();
    for b in unit.boards {
        let text = read(b.file)?;
        boards.push((b, text));
    }
    let mut deps = Vec::new();
    for d in all_deps(unit) {
        let text = read(d.unit.file)?;
        deps.push((d, text));
    }
    let mut extra = Vec::new();
    for uf in unit.files {
        extra.push((uf, read(uf.file)?));
    }
    let mut header = String::new();
    let _ = writeln!(header, "/-!\n# `{}`, translated from Rust\n", unit.file);
    let _ = writeln!(
        header,
        "Generated by `basalt-rust {} --root {}` from {}; do not edit\n(`{}` translates the copies again and compares).\nThe translation is trusted: `rust/README.md` says how and what it assumes.\n",
        unit.name,
        unit.copies,
        unit.revision,
        unit.test
    );
    let _ = writeln!(header, "* `{}`: SHA-256 `{}`", unit.file, sha256_hex(src.as_bytes()));
    for (uf, text) in &extra {
        let _ = writeln!(header, "* `{}`: SHA-256 `{}`", uf.file, sha256_hex(text.as_bytes()));
    }
    for (d, text) in &deps {
        let _ = writeln!(header, "* `{}`: SHA-256 `{}`", d.unit.file, sha256_hex(text.as_bytes()));
    }
    for (b, text) in &boards {
        let _ = writeln!(header, "* `{}`: SHA-256 `{}`", b.file, sha256_hex(text.as_bytes()));
    }
    if !unit.files.is_empty() {
        let mut items: Vec<String> = unit.objects.iter().map(|o| format!("`{}` (an object)", o.name)).collect();
        items.extend(unit.only.iter().map(|n| format!("`{n}`")));
        let _ = writeln!(
            header,
            "\nOnly these items of the files are translated (`file:item`; the first file's without a prefix): {}. The rest of the files is not.",
            items.join(", ")
        );
    } else if !unit.only.is_empty() {
        let mut items: Vec<String> = unit.objects.iter().map(|o| format!("`{}` (an object)", o.name)).collect();
        items.extend(unit.only.iter().map(|n| format!("`{n}`")));
        let _ = writeln!(
            header,
            "\nOnly these items of `{}` are translated: {}. The rest of the file is not.",
            unit.file,
            items.join(", ")
        );
    }
    if !unit.skip.is_empty() {
        header.push_str("\nNot translated (calling them from translated code is an error):\n");
        for sk in unit.skip {
            let _ = writeln!(header, "* `{}`: {}", sk.name, sk.reason);
        }
    }
    if !unit.opaque.is_empty() || !unit.extern_opaque.is_empty() {
        header.push_str("\nNot translated, and called by translated code through a parameter of the same name:\n");
        for o in unit.opaque {
            let _ = writeln!(header, "* `{}`: {}", o.name, o.reason);
        }
        for o in unit.extern_opaque {
            let _ = writeln!(header, "* `{}`: {}", o.path, o.reason);
        }
    }
    if !unit.fmt_writers.is_empty() {
        header.push_str(
            "\n`write!`/`writeln!` into these writers is `Rust.writeFmt` with two parameters: `core_fmt`, the formatter (`core::fmt`: the strings it passes to `write_str`), and the writer's `write_str`:\n",
        );
        for w in unit.fmt_writers {
            let name = w.path.rsplit("::").next().unwrap_or(w.path);
            let _ = writeln!(header, "* `{}` (`{name}_write_str`): {}", w.path, w.reason);
        }
    }
    if !unit.prims.is_empty() {
        header.push_str("\nCalls of these functions are named primitives (`Rust/Std.lean`):\n");
        for p in unit.prims {
            let _ = writeln!(header, "* `{}` is `{}`: {}", p.path, p.lean, p.doc);
        }
    }
    header.push_str("-/\n\n");
    let body = translate_files(unit, &src, &extra, &boards, &deps)?;
    Ok(header + &body)
}

/// The dependencies of `unit`, transitively, each once, in the order a
/// depth-first walk meets them.
pub fn all_deps(unit: &Unit) -> Vec<&'static Dep> {
    fn walk(u: &Unit, out: &mut Vec<&'static Dep>) {
        for d in u.deps {
            if !out.iter().any(|e| e.unit.name == d.unit.name) {
                out.push(d);
                walk(d.unit, out);
            }
        }
    }
    let mut out = Vec::new();
    walk(unit, &mut out);
    out
}

/// The SHA-256 lines recorded in a generated file's header: `(file, hash)`.
pub fn recorded_hashes(generated: &str) -> Vec<(String, String)> {
    let mut v = Vec::new();
    for line in generated.lines() {
        if let Some(rest) = line.strip_prefix("* `")
            && let Some((file, rest)) = rest.split_once("`: SHA-256 `")
            && let Some(hash) = rest.strip_suffix('`')
        {
            v.push((file.to_string(), hash.to_string()));
        }
        if line == "-/" {
            break;
        }
    }
    v
}

/// Translate the source text of `unit.file` (the boards' and the
/// dependencies' sources given: every unit `unit` depends on, directly or
/// not).
pub fn translate_source(unit: &Unit, src: &str, boards: &[(&Board, String)], deps: &[(&Dep, String)]) -> R<String> {
    translate_files(unit, src, &[], boards, deps)
}

/// `translate_source` for a unit with further files (`Unit::files`), whose
/// sources are `extra`.
pub fn translate_files(
    unit: &Unit,
    src: &str,
    extra: &[(&UnitFile, String)],
    boards: &[(&Board, String)],
    deps: &[(&Dep, String)],
) -> R<String> {
    FEATURES.with(|f| *f.borrow_mut() = unit.features.iter().map(|s| s.to_string()).collect());
    if !unit.files.is_empty() {
        return translate_multi(unit, src, extra, boards, deps);
    }
    let file = syn::parse_file(src).map_err(|e| format!("{}: {}: {e}", unit.file, line_of(e.span())))?;
    let mut infos = Vec::new();
    for d in unit.deps {
        let Some((_, text)) = deps.iter().find(|(e, _)| e.unit.name == d.unit.name) else {
            return Err(format!("{}: the sources of the dependencies are missing", unit.file));
        };
        infos.push(dep_info(d, text, deps)?);
    }
    let mut cx = Cx::new(unit, src);
    cx.set_deps(infos);
    cx.check_uses(&file)?;
    cx.scan_static_muts(&file)?;
    cx.parse_hints()?;
    cx.scan_objects(&file)?;
    cx.scan_daif(&file);
    let mut out = String::new();
    out.push_str("import Rust.Core\n");
    if cx.state_has_asm() {
        out.push_str("import Rust.Arm\n");
    }
    for d in &cx.deps {
        let _ = writeln!(out, "import {}", d.module);
    }
    let _ = writeln!(out, "\nnamespace {}\n", unit.namespace);
    cx.emit_ctx(&mut out, boards)?;
    // `static`s become the fields of `St`, emitted after the last one
    // (functions using the state that come before it are emitted after it).
    let last_static = file
        .items
        .iter()
        .rposition(|i| matches!(i, Item::Static(s) if !matches!(s.mutability, syn::StaticMutability::Mut(_)) && cx.selected(&s.ident.to_string())));
    if last_static.is_none() {
        cx.emit_state(&mut out);
    }
    for (n, item) in file.items.iter().enumerate() {
        cx.item(item, &mut out)?;
        if Some(n) == last_static {
            cx.emit_state(&mut out);
        }
    }
    for o in unit.opaque {
        if !cx.opaques.contains_key(o.name) {
            return Err(format!("{}: no function `{}` to leave opaque", unit.file, o.name));
        }
    }
    for n in unit.only {
        if !cx.seen.contains(&n.to_string()) {
            return Err(format!("{}: no item `{n}` to translate", unit.file));
        }
    }
    let _ = writeln!(out, "end {}", unit.namespace);
    Ok(out)
}

/// The item of an entry of `Unit::only` of a unit of several files, and
/// the index of its file (0 for the main file).
fn only_entry(unit: &Unit, e: &str) -> R<(usize, String)> {
    match e.split_once(".rs:") {
        None => Ok((0, e.to_string())),
        Some((f, item)) => match unit.files.iter().position(|uf| uf.file.strip_suffix(".rs") == Some(f)) {
            Some(i) => Ok((i + 1, item.to_string())),
            None => Err(format!("{}: `only` names `{f}.rs`, not a file of the unit", unit.file)),
        },
    }
}

/// A unit of several files: the items of `Unit::only`, in its order.
fn translate_multi(
    unit: &Unit,
    src: &str,
    extra: &[(&UnitFile, String)],
    boards: &[(&Board, String)],
    deps: &[(&Dep, String)],
) -> R<String> {
    let mut files = vec![(unit.file, unit.rust_module, src)];
    for uf in unit.files {
        let Some((_, text)) = extra.iter().find(|(e, _)| e.file == uf.file) else {
            return Err(format!("{}: the source of `{}` is missing", unit.file, uf.file));
        };
        files.push((uf.file, uf.rust_module, text.as_str()));
    }
    let mut parsed = Vec::new();
    for (f, _, text) in &files {
        parsed.push(syn::parse_file(text).map_err(|e| format!("{f}: {}: {e}", line_of(e.span())))?);
    }
    let mut infos = Vec::new();
    for d in unit.deps {
        let Some((_, text)) = deps.iter().find(|(e, _)| e.unit.name == d.unit.name) else {
            return Err(format!("{}: the sources of the dependencies are missing", unit.file));
        };
        infos.push(dep_info(d, text, deps)?);
    }
    // Each opaque function of another module is the parameter named by its
    // signature: two must not share a name.
    for (i, o) in unit.extern_opaque.iter().enumerate() {
        let name = |o: &ExternOpaque| syn::parse_str::<syn::Signature>(o.sig).map(|s| s.ident.to_string()).unwrap_or_default();
        if unit.extern_opaque[..i].iter().any(|p| name(p) == name(o)) {
            return Err(format!("{}: two opaque functions named `{}`", unit.file, name(o)));
        }
    }
    let mut cx = Cx::new(unit, src);
    cx.set_deps(infos);
    for (i, (f, m, text)) in files.iter().enumerate() {
        cx.scopes.push(Scope { file: f, module: m, src: text, imports: HashMap::new(), child_mods: Vec::new() });
        cx.enter(i);
        cx.imports.clear();
        cx.child_mods.clear();
        cx.check_uses(&parsed[i])?;
        cx.scopes[i].imports = cx.imports.clone();
        cx.scopes[i].child_mods = cx.child_mods.clone();
        cx.scan_static_muts(&parsed[i])?;
        cx.scan_const_ctors(&parsed[i]);
    }
    // Each writer of `write!` is a unit struct of a file of the unit with an
    // `impl core::fmt::Write` that defines `write_str`.
    for w in unit.fmt_writers {
        let (module, name) = w.path.rsplit_once("::").unwrap_or(("", w.path));
        let Some(fi) = files.iter().position(|(_, m, _)| *m == module) else {
            return Err(format!("{}: the writer `{}` is not in a file of the unit", unit.file, w.path));
        };
        cx.enter(fi);
        let unit_struct = parsed[fi]
            .items
            .iter()
            .any(|i| matches!(i, Item::Struct(st) if st.ident == name && matches!(st.fields, Fields::Unit) && st.generics.params.is_empty()));
        let writes = parsed[fi].items.iter().any(|i| match i {
            Item::Impl(im) => {
                matches!(&*im.self_ty, Type::Path(p) if p.path.is_ident(name))
                    && im.trait_.as_ref().is_some_and(|(tp, _)| {
                        let t: Vec<String> = tp.segments.iter().map(|s| s.ident.to_string()).collect();
                        cx.resolve(&t.join("::")) == "core::fmt::Write"
                    })
                    && im.items.iter().any(|it| matches!(it, ImplItem::Fn(f) if f.sig.ident == "write_str"))
            }
            _ => false,
        });
        if !unit_struct || !writes {
            return Err(format!("{}: the writer `{}` must be a unit struct with an `impl core::fmt::Write` defining `write_str`", files[fi].0, w.path));
        }
    }
    cx.enter(0);
    cx.parse_hints()?;
    // The objects' names first (a type may mention them), their fields
    // once the structs they use are translated.
    let mut obj_files = Vec::new();
    for o in unit.objects {
        let found = parsed.iter().position(|f| f.items.iter().any(|i| matches!(i, Item::Struct(s) if s.ident == o.name)));
        let Some(fi) = found else { return Err(format!("{}: no struct `{}` for the object", unit.file, o.name)) };
        if cx.all_objects.contains_key(o.name) {
            return Err(format!("{}: object `{}` declared twice", unit.file, o.name));
        }
        cx.objects.insert(o.name.to_string(), vec![]);
        cx.all_objects.insert(o.name.to_string(), vec![]);
        obj_files.push(fi);
    }
    for a in unit.arcs {
        if !cx.objects.contains_key(*a) {
            return Err(format!("{}: `arcs` names `{a}`, not an object of the unit", unit.file));
        }
    }
    let mut entries = Vec::new();
    for e in unit.only {
        entries.push(only_entry(unit, e)?);
    }
    // `static`s of object type and arrays of objects: addresses in `Ctx`.
    for (fi, name) in &entries {
        cx.enter(*fi);
        for item in &parsed[*fi].items {
            if let Item::Static(st) = item
                && st.ident == name.as_str()
                && !matches!(st.mutability, syn::StaticMutability::Mut(_))
            {
                cx.scan_object_static(st)?;
            }
        }
    }
    cx.enter(0);
    let mut daif = false;
    let mut logs = false;
    for (fi, f) in parsed.iter().enumerate() {
        cx.enter(fi);
        cx.scan_daif(f);
        daif |= cx.uses_daif;
        logs |= cx.logs_asm;
    }
    cx.uses_daif = daif;
    cx.uses_asm |= logs;
    cx.enter(0);
    // A translated function with a byte array `[0u8; N]` on the stack.
    for (fi, name) in &entries {
        let blocks: Vec<&Block> = parsed[*fi]
            .items
            .iter()
            .flat_map(|i| -> Vec<&Block> {
                match (i, name.split_once("::")) {
                    (Item::Fn(func), None) if func.sig.ident == name.as_str() => vec![&*func.block],
                    (Item::Impl(im), Some((t, m))) if matches!(&*im.self_ty, Type::Path(p) if p.path.is_ident(t)) => im
                        .items
                        .iter()
                        .filter_map(|it| match it {
                            ImplItem::Fn(f) if f.sig.ident == m => Some(&f.block),
                            _ => None,
                        })
                        .collect(),
                    _ => vec![],
                }
            })
            .collect();
        if blocks.iter().any(|b| stack_buf_in(b)) {
            cx.stack_bufs = true;
        }
        if !unit.mutex_type.is_empty() {
            cx.uses_objs |= blocks.iter().any(|b| procs::calls_in(b, "new", "Arc"));
            cx.uses_waits |= blocks.iter().any(|b| procs::methods_in(b, &["wait_until", "wait_until_interruptible"]));
            cx.uses_iters |= cx.thread_hints.iter().any(|h| h == name);
        }
    }
    let mut out = String::new();
    out.push_str("import Rust.Core\n");
    if cx.state_has_asm() {
        out.push_str("import Rust.Arm\n");
    }
    out.push_str("import Rust.Std\n");
    for d in &cx.deps {
        let _ = writeln!(out, "import {}", d.module);
    }
    let _ = writeln!(out, "\nnamespace {}\n", unit.namespace);
    cx.emit_ctx(&mut out, boards)?;
    for (fi, name) in &entries {
        cx.enter(*fi);
        let file = &parsed[*fi];
        if let Some((tname, mname)) = name.split_once("::") {
            // An associated constant of an inherent impl.
            let konst = file.items.iter().find_map(|i| match i {
                Item::Impl(im) if im.trait_.is_none() && matches!(&*im.self_ty, Type::Path(p) if p.path.is_ident(tname)) => {
                    im.items.iter().find_map(|it| match it {
                        ImplItem::Const(c) if c.ident == mname => Some((im, c)),
                        _ => None,
                    })
                }
                _ => None,
            });
            if let Some((im, c)) = konst {
                cx.assoc_const(im, tname, c, &mut out)?;
                continue;
            }
            // `From::from` of an `impl From<A> for T`.
            if mname == "from"
                && let Some(im) = file.items.iter().find_map(|i| match i {
                    Item::Impl(im)
                        if matches!(&*im.self_ty, Type::Path(p) if p.path.is_ident(tname))
                            && im.trait_.as_ref().is_some_and(|(p, _)| p.segments.len() == 1 && p.segments[0].ident == "From") =>
                    {
                        Some(im)
                    }
                    _ => None,
                })
            {
                cx.translate_from_impl(im, tname, &mut out)?;
                continue;
            }
            // A method: only it, of its impl.
            let found = file.items.iter().find_map(|i| match i {
                Item::Impl(im) if im.trait_.is_none() && matches!(&*im.self_ty, Type::Path(p) if p.path.is_ident(tname)) => {
                    im.items.iter().find_map(|it| match it {
                        ImplItem::Fn(m) if m.sig.ident == mname => Some((im, m)),
                        _ => None,
                    })
                }
                _ => None,
            });
            let Some((im, m)) = found else { return Err(format!("{}: no method `{name}` to translate", cx.file())) };
            if !cx.state_emitted {
                cx.object_fields(&parsed, &obj_files, &mut out)?;
                cx.enter(*fi);
            }
            if let Some(o) = unit.opaque.iter().find(|o| o.name == name.as_str()) {
                cx.opaque_method(o, tname, &m.sig, &m.block, &mut out)?;
                continue;
            }
            cx.method(im, tname, m, &mut out)?;
            continue;
        }
        let found = file.items.iter().find(|i| match i {
            Item::Mod(md) => !unit.mutex_type.is_empty() && md.ident == name.as_str(),
            Item::Const(c) => c.ident == name.as_str(),
            Item::Struct(s) => s.ident == name.as_str(),
            Item::Enum(e) => e.ident == name.as_str(),
            Item::Static(s) => s.ident == name.as_str(),
            Item::Type(t) => t.ident == name.as_str(),
            Item::Fn(f) => f.sig.ident == name.as_str(),
            _ => false,
        });
        let Some(item) = found else { return Err(format!("{}: no item `{name}` to translate", cx.file())) };
        if matches!(item, Item::Fn(_)) && !cx.state_emitted {
            cx.object_fields(&parsed, &obj_files, &mut out)?;
            cx.enter(*fi);
        }
        cx.item(item, &mut out)?;
    }
    cx.enter(0);
    if !cx.state_emitted {
        cx.object_fields(&parsed, &obj_files, &mut out)?;
    }
    for o in unit.opaque {
        if !cx.opaques.contains_key(o.name) {
            return Err(format!("{}: no function `{}` to leave opaque", unit.file, o.name));
        }
    }
    let _ = writeln!(out, "end {}", unit.namespace);
    Ok(out)
}

/// What a unit needs to know of a dependency: its public functions and
/// the fields of its state.
struct DepInfo {
    /// The module's last path segment, as calls name it (`frame`).
    alias: String,
    /// The module's path (`crate::mem::frame`).
    path: String,
    namespace: String,
    module: String,
    field: String,
    fns: HashMap<String, FnSig>,
    /// The fields of its `St` other than `mem`, `asm` and `daif` (its
    /// `static`s, its objects' fields and its dependencies'), with their
    /// Lean types.
    statics: Vec<(String, String)>,
    /// Its `St` has `asm` (the log of `asm!` instructions) and `daif`.
    asm: bool,
    daif: bool,
    /// Its `St` has `dev` (`Rust.Dev`, the devices).
    dev: bool,
    /// Its objects and theirs: name → modelled fields.
    objects: HashMap<String, Vec<(String, Ty)>>,
    /// Its structs, enums, constants and associated constants, by name
    /// (`AddressSpace`, `PAGE_SIZE`, `PagePerms::RW`), types qualified.
    items: Vec<(String, DepItem)>,
    /// Its methods and associated functions (`AddressSpace::map`), Lean
    /// names and types qualified.
    methods: Vec<(String, FnSig)>,
    /// Its types with drop glue (qualified).
    drops: Vec<String>,
}

/// Translate a dependency to learn its signatures (the output is not used);
/// `all` has the sources of the units it depends on in turn.
fn dep_info(d: &Dep, text: &str, all: &[(&Dep, String)]) -> R<DepInfo> {
    let u = d.unit;
    let file = syn::parse_file(text).map_err(|e| format!("{}: {}: {e}", u.file, line_of(e.span())))?;
    let mut infos = Vec::new();
    for e in u.deps {
        let Some((_, t)) = all.iter().find(|(x, _)| x.unit.name == e.unit.name) else {
            return Err(format!("{}: the sources of the dependencies are missing", u.file));
        };
        infos.push(dep_info(e, t, all)?);
    }
    let mut cx = Cx::new(u, text);
    cx.set_deps(infos);
    cx.check_uses(&file)?;
    cx.scan_static_muts(&file)?;
    cx.parse_hints()?;
    cx.scan_objects(&file)?;
    cx.scan_daif(&file);
    let mut scratch = String::new();
    cx.emit_state(&mut scratch);
    for item in &file.items {
        cx.item(item, &mut scratch)?;
    }
    let adts: Vec<String> = cx.structs.keys().chain(cx.enums.keys()).cloned().collect();
    let ns = u.namespace;
    let mut fns = HashMap::new();
    let mut adts_st = adts.clone();
    adts_st.push("St".into());
    for (k, sig) in cx.fns.iter() {
        if sig.recv == Recv::None && !k.contains("::") {
            let mut sig = sig.clone();
            sig.lean = format!("{ns}.{}", sig.lean);
            sig.ret = qualify(&sig.ret, ns, &adts);
            sig.params = sig.params.iter().map(|t| qualify(t, ns, &adts)).collect();
            sig.opaques = sig.opaques.iter().map(|(n, t)| (n.clone(), qualify_lean(t, ns, &adts_st))).collect();
            fns.insert(k.clone(), sig);
        }
    }
    let statics = cx.state_fields().into_iter().map(|(n, t)| (n, qualify_lean(&t, ns, &adts))).collect::<Vec<_>>();
    let alias = d.path.rsplit("::").next().unwrap_or(d.path).to_string();
    let mut items = Vec::new();
    for (n, fs) in &cx.structs {
        let fs = fs.iter().map(|(f, t)| (f.clone(), qualify(t, ns, &adts))).collect();
        items.push((n.clone(), DepItem::Struct(format!("{ns}.{n}"), fs)));
    }
    for (n, vs) in &cx.enums {
        items.push((n.clone(), DepItem::Enum(format!("{ns}.{n}"), vs.clone())));
    }
    for (n, t) in &cx.consts {
        items.push((n.clone(), DepItem::Const(format!("({ns}.{} c.{})", lean_ident(n), d.field), qualify(t, ns, &adts))));
    }
    for (n, t) in &cx.assoc_consts {
        let (tn, cn) = n.split_once("::").expect("associated constant");
        items.push((n.clone(), DepItem::Const(format!("({ns}.{tn}.{} c.{})", lean_ident(cn), d.field), qualify(t, ns, &adts))));
    }
    let mut methods = Vec::new();
    for (k, sig) in cx.fns.iter() {
        if let Some((tn, _)) = k.split_once("::") {
            let mut sig = sig.clone();
            sig.lean = format!("{ns}.{}", sig.lean);
            sig.ret = qualify(&sig.ret, ns, &adts);
            sig.params = sig.params.iter().map(|t| qualify(t, ns, &adts)).collect();
            sig.opaques = sig.opaques.iter().map(|(n, t)| (n.clone(), qualify_lean(t, ns, &adts_st))).collect();
            methods.push((format!("{ns}.{tn}::{}", &k[tn.len() + 2..]), sig));
        }
    }
    let drops = cx.drops.iter().map(|n| format!("{ns}.{n}")).collect();
    Ok(DepInfo {
        alias,
        path: d.path.to_string(),
        namespace: ns.to_string(),
        module: u.module.to_string(),
        field: d.field.to_string(),
        fns,
        statics,
        asm: cx.state_has_asm(),
        daif: cx.state_has_daif(),
        dev: cx.state_has_dev(),
        objects: cx.all_objects.clone(),
        items,
        methods,
        drops,
    })
}

/// A Lean type of a dependency's state field, with its own structures
/// named in full (`Asids` → `PtOs.Mmu.Asids`).
fn qualify_lean(t: &str, ns: &str, adts: &[String]) -> String {
    let mut out = String::new();
    let mut word = String::new();
    let flush = |word: &mut String, out: &mut String| {
        if adts.contains(word) {
            out.push_str(&format!("{ns}.{word}"));
        } else {
            out.push_str(word);
        }
        word.clear();
    };
    for ch in t.chars() {
        if ch.is_alphanumeric() || ch == '_' || ch == '.' {
            word.push(ch);
        } else {
            flush(&mut word, &mut out);
            out.push(ch);
        }
    }
    flush(&mut word, &mut out);
    out
}

/// A type of a dependency, with its own structs and enums named in full.
fn qualify(t: &Ty, ns: &str, adts: &[String]) -> Ty {
    match t {
        Ty::Adt(n) if adts.contains(n) => Ty::Adt(format!("{ns}.{n}")),
        Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(|t| qualify(t, ns, adts)).collect()),
        Ty::Option(a) => Ty::Option(Box::new(qualify(a, ns, adts))),
        Ty::Result(a, b) => Ty::Result(Box::new(qualify(a, ns, adts)), Box::new(qualify(b, ns, adts))),
        Ty::Array(a, n) => Ty::Array(Box::new(qualify(a, ns, adts)), n.clone()),
        Ty::Ptr(a) => Ty::Ptr(Box::new(qualify(a, ns, adts))),
        t => t.clone(),
    }
}

fn line_of(s: Span) -> usize {
    s.start().line
}

fn err<T>(s: Span, file: &str, msg: impl std::fmt::Display) -> R<T> {
    Err(format!("{file}:{}: {msg}", line_of(s)))
}

/// Lean keywords that may not be used as identifiers.
const LEAN_KEYWORDS: &[&str] = &[
    "def", "theorem", "lemma", "axiom", "abbrev", "opaque", "example", "inductive", "structure", "class", "instance",
    "namespace", "section", "end", "variable", "include", "omit", "universe", "open", "import", "mutual", "notation", "fun", "let",
    "have", "show", "from", "if", "then", "else", "match", "with", "by", "calc", "do", "where", "extends", "deriving",
    "Type", "Sort", "Prop", "sorry", "forall", "in", "at", "private", "protected", "partial", "unsafe", "local",
];

/// A Rust identifier as a Lean identifier.
fn lean_ident(s: &str) -> String {
    if LEAN_KEYWORDS.contains(&s) { format!("«{s}»") } else { s.to_string() }
}

/// The types of the subset.
#[derive(Clone, Debug, PartialEq)]
enum Ty {
    /// `usize` or `u64`.
    U64,
    U8,
    U32,
    /// `u16` (in a unit of several files): literals, comparisons, bitwise
    /// operators and the cast to `usize`/`u64`.
    U16,
    /// `i64`, as its two's-complement bits (a `UInt64`): only literals,
    /// casts, comparisons and `unsigned_abs`.
    I64,
    /// `i32`, as its two's-complement bits (a `UInt32`): only literals and
    /// casts.
    I32,
    /// A byte slice `&[u8]` (`false`) or `&mut [u8]` (`true`): its address
    /// and length (`Rust.Slice`); its bytes are bytes of `St.mem`.
    Slice(bool),
    /// `Vec<T>`: a list.
    Vec(Box<Ty>),
    /// `String` or `&str` (in a unit with a `Mutex` type): its UTF-8 bytes,
    /// a list.
    Str,
    /// A struct of the unit with an opaque drop (`Unit::opaque_drops`): its
    /// value, owned, moved and dropped (through `drop_T`).
    Owned(String),
    /// A struct of the unit with drop glue held by a local (in the `os`
    /// crate: an `Mm`, whose `AddressSpace` has `Drop`): its value, owned,
    /// moved and dropped through its glue (`S.drop`).
    Glue(String),
    /// A value type of the core crate (in the `os` crate): `Duration` (its
    /// nanoseconds, a `Nat`), `Instant` (its counter value, a `UInt64`), and
    /// `u128` (`Duration::as_nanos`, a `Nat`).
    Ext(&'static str),
    /// `VecDeque<T>`: a list, front first.
    Deque(Box<Ty>),
    /// `BTreeMap<K, V>` (in the `os` crate): a list of key-value pairs,
    /// keys ascending.
    Map(Box<Ty>, Box<Ty>),
    /// The guard of the lock around a `static` (in the `os` crate), whose
    /// contents are read and written in the state (`St.<static>`) while it
    /// is held, so functions called meanwhile see them.
    SGuard(String),
    /// The type of an object's field `IrqSpinLock<T>` (the unit's lock type).
    Lock(Box<Ty>),
    /// The guard of the lock in the object field `St.<field>` of the
    /// object `obj` (a Lean term), holding a `T`.
    FGuard(String, String, Box<Ty>),
    /// `x.f.get()` for an object's `UnsafeCell<usize>` field `f`: a raw
    /// pointer to the field, represented by the object's address; only
    /// an opaque function may take it.
    FieldPtr(String, String),
    /// `alloc::alloc::Layout`.
    Layout,
    Bool,
    Unit,
    Tuple(Vec<Ty>),
    /// A struct or enum of the unit.
    Adt(String),
    Option(Box<Ty>),
    Result(Box<Ty>, Box<Ty>),
    /// `[T; N]` with `N` as a Lean term of type `UInt64`.
    Array(Box<Ty>, String),
    /// The guard of the lock around a `static`.
    Guard(String),
    /// A raw pointer `*const T`/`*mut T`: its address.
    Ptr(Box<Ty>),
    /// A shared reference to an object of the unit or a dependency (`&T`,
    /// `&Arc<T>`): its address.
    Obj(String),
    /// The type of an object's field: an atomic holding a `T`.
    Atomic(Box<Ty>),
    /// The type of an object's field: an `UnsafeCell<T>`.
    Cell(Box<Ty>),
    /// An `Arc<T>`: held in an object's field (borrowed with `as_ref`),
    /// or owned (`Unit::arcs`): cloned, moved and dropped.
    Arc(String),
    /// A type parameter of a generic function.
    Param(String),
    /// `impl FnOnce(A, ..) -> B` (also `Fn`, `FnMut`): a closure, which
    /// may use the state.
    Fn(Vec<Ty>, Box<Ty>),
    /// Not determined (`None` without context); only for values whose type
    /// Lean infers.
    Infer,
    /// A unit struct of `Unit::fmt_writers` (`crate::console::PanicWriter`),
    /// by its full path: the writer of `write!`/`writeln!`, of no data
    /// (`()`).
    Writer(String),
}

impl Ty {
    fn is_int(&self) -> bool {
        matches!(self, Ty::U64 | Ty::U8)
    }
}

/// How a method takes `self`.
#[derive(Clone, Debug, PartialEq)]
enum Recv {
    None,
    Ref,
    Mut,
}

/// A translated function's signature.
#[derive(Clone, Debug)]
struct FnSig {
    lean: String,
    ret: Ty,
    recv: Recv,
    /// Reads or writes a `static` or raw memory: takes and returns `St`.
    stateful: bool,
    /// Calls functions outside the unit (whose results are parameters).
    has_externs: bool,
    /// Those calls: the function's path, and the parameter (name and
    /// type) that stands for its result, in the order of the Lean
    /// definition's parameters.
    extern_ins: Vec<(String, (String, Ty))>,
    /// The opaque functions (`Unit::opaque`) it calls, directly or not:
    /// parameters of its Lean definition (after `c`), which its callers
    /// pass on; name and Lean type.
    opaques: Vec<(String, String)>,
    /// An `unsafe fn`: callable only in an `unsafe` context.
    unsafe_: bool,
    /// The types of its parameters (after `self`).
    params: Vec<Ty>,
    /// Its type parameters.
    generics: Vec<String>,
    /// An opaque function: `lean` is the parameter that stands for it.
    opaque: bool,
}

struct Cx<'s> {
    unit: &'s Unit,
    src: &'s str,
    /// The file being translated (`Unit::file`, or one of `Unit::files`)
    /// and its Rust module.
    cur_file: &'s str,
    module: &'s str,
    /// Its index (0 for `Unit::file`).
    cur: usize,
    /// The unit has several files (`Unit::files`).
    multi: bool,
    /// Per file of a unit of several files: file, module, source, the
    /// names its `use` declarations import, its child modules.
    scopes: Vec<Scope<'s>>,
    /// `static`s of atomic type (fields of `St`), of object type (their
    /// addresses are fields of `Ctx`) and arrays of objects (an array of
    /// addresses in `Ctx`): name → type.
    atomic_statics: Vec<(String, Ty)>,
    object_statics: Vec<(String, Ty)>,
    consts: HashMap<String, Ty>,
    structs: HashMap<String, Vec<(String, Ty)>>,
    enums: HashMap<String, Vec<String>>,
    fns: HashMap<String, FnSig>,
    statics: Vec<(String, Ty)>,
    extern_consts: HashMap<String, Ty>,
    /// path → (parameter name, type)
    extern_fns: HashMap<String, (String, Ty)>,
    lock_imported: bool,
    deps: Vec<DepInfo>,
    /// `core::arch::asm` is imported: the state has the `asm` log.
    uses_asm: bool,
    /// `static mut`s: name → pointee type (their addresses are fields of
    /// `Ctx`, their contents raw memory).
    static_muts: Vec<(String, Type, String)>,
    /// Associated constants: `Type::NAME` → type.
    assoc_consts: HashMap<String, Ty>,
    /// Types with a `Drop` impl.
    drops: Vec<String>,
    /// Loop measures by function.
    hints: HashMap<String, Expr>,
    /// Measures of single loops, by function and the loop's position
    /// (`LoopHint` `func#n`: the `n`-th `loop`/`while` of `func` in source
    /// order, from 1).
    indexed_hints: HashMap<String, Vec<(usize, Expr)>>,
    state_emitted: bool,
    /// Functions using the state that come before `St`: emitted after it.
    pending: String,
    /// `use` declarations: the name they bring into scope → the full path.
    imports: HashMap<String, String>,
    /// The unit's objects: name → modelled fields.
    objects: HashMap<String, Vec<(String, Ty)>>,
    /// The unit's objects and its dependencies'.
    all_objects: HashMap<String, Vec<(String, Ty)>>,
    /// The order the unit's objects are declared in.
    object_order: Vec<String>,
    /// `type` aliases.
    aliases: HashMap<String, Ty>,
    /// Opaque functions (`Unit::opaque`) by name.
    opaques: HashMap<String, FnSig>,
    /// An `asm!` of the unit reads or writes `DAIF`.
    uses_daif: bool,
    /// A translated function puts a byte array on the stack (`[0u8; N]`):
    /// the state has the stack buffers' input `stack` (`Rust.Stack`).
    stack_bufs: bool,
    /// The type parameters of the function being translated.
    generics: Vec<String>,
    /// Structs with `#[repr(C)]` (field `0` of a tuple struct at offset 0).
    repr_c: Vec<String>,
    /// The items of `Unit::only` met so far.
    seen: Vec<String>,
    /// The modules the file declares (`mod m;`).
    child_mods: Vec<String>,
    /// Explicit discriminants of enum variants (`Ready = 0`), by `Enum::Variant`.
    discr: HashMap<String, u128>,
    /// The fields of enum variants with fields (`Other(u32)`), by `Enum::Variant`.
    variant_fields: HashMap<String, Vec<Ty>>,
    /// The field names of enum variants with named fields (`Exception {
    /// esr, far }`), by `Enum::Variant`, in declaration order.
    variant_names: HashMap<String, Vec<String>>,
    /// Functions whose `while let` runs while a device answers
    /// (`LoopHint` with the measure `DEVICE_MEASURE`).
    dev_hints: Vec<String>,
    /// The functions whose `loop` is a thread's run loop (`THREAD_MEASURE`).
    thread_hints: Vec<String>,
    /// A translated function has a thread's run loop: the state has `iters`,
    /// how many iterations it may make (`Rust.loopFuel`).
    uses_iters: bool,
    /// Structs of the unit that derive `Copy` (a shared reference to one is
    /// its value).
    copy_structs: Vec<String>,
    /// The structs, enums, constants, associated constants and methods of
    /// the dependencies, by their full Rust path (`preemptive_threads::arch::mmu::AddressSpace`).
    dep_items: HashMap<String, DepItem>,
    /// `impl From<A> for B`: the Lean name of `B::from`, by `(A, B)`.
    froms: Vec<(Ty, Ty, String)>,
    /// The methods and associated functions of the dependencies' types, by
    /// `Qualified::name`, with the dependency's path.
    dep_fns: HashMap<String, (FnSig, String)>,
    /// `const fn`s of the unit's structs whose body is a struct expression
    /// of their parameters (`const fn new(base: usize) -> Self { Self { base
    /// } }`), by `Type::f`: parameter names and the expression, inlined in
    /// constant initializers.
    const_ctors: HashMap<String, (Vec<String>, syn::ExprStruct)>,
    /// A translated function of the file being scanned has an `asm!` with
    /// an instruction of the log (`scan_daif`).
    logs_asm: bool,
    /// The constants of inline modules (`mod nr { pub const EXIT: u64 = 0; }`,
    /// in the `os` crate), by full path: Lean term and type.
    mod_consts: HashMap<String, (String, Ty)>,
    /// Enums whose variants hold `Arc`s (addresses, in the `os` crate): only
    /// borrowed (`&E`), never owned.
    borrow_enums: Vec<String>,
    /// The `#[default]` variant of enums (in the `os` crate).
    enum_defaults: HashMap<String, String>,
    /// Structs that derive `Default` (in the `os` crate).
    default_structs: Vec<String>,
    /// The drop glue definitions (in the `os` crate): `Mm.drop`,
    /// `Process.dropArc`, by the type's name, with the opaque functions
    /// they take (name, Lean type).
    glues: HashMap<String, (String, Vec<(String, String)>)>,
    /// A translated function allocates an object (`Arc::new`, in the `os`
    /// crate): the state has the objects' addresses `objs` (`Rust.Objs`).
    uses_objs: bool,
    /// A translated function waits on a wait queue (in the `os` crate): the
    /// state has `waits`, how often a wait may block (`Rust.waitUntil`).
    uses_waits: bool,
    /// `static`s that are wait queues (in the `os` crate).
    wait_queues: Vec<String>,
}

/// An item of a dependency that the unit may name (`DepInfo`).
#[derive(Clone, Debug)]
enum DepItem {
    /// A struct (its qualified name and fields) or an enum (its qualified
    /// name and variants).
    Struct(String, Vec<(String, Ty)>),
    Enum(String, Vec<String>),
    /// A constant: its Lean term (with the dependency's context) and type.
    Const(String, Ty),
}

/// One file of a unit of several files.
#[derive(Clone)]
struct Scope<'s> {
    file: &'s str,
    module: &'s str,
    src: &'s str,
    imports: HashMap<String, String>,
    child_mods: Vec<String>,
}

/// The standard library items the subset models (`rust/README.md`): any
/// unit may import them.
const STD_IMPORTS: &[&str] = &[
    "core::sync::atomic::AtomicBool",
    "core::sync::atomic::AtomicU8",
    "core::sync::atomic::AtomicU32",
    "alloc::collections::VecDeque",
    "alloc::vec::Vec",
    "alloc::alloc::Layout",
    "alloc::alloc::dealloc",
    "core::sync::atomic::AtomicU64",
    "core::sync::atomic::AtomicUsize",
    "core::sync::atomic::Ordering",
    "core::cell::UnsafeCell",
    "alloc::sync::Arc",
    "alloc::string::String",
];

/// Methods of values that take `&self` (in the `os` crate): their receiver
/// is borrowed.
const BORROWING: &[&str] = &["is_err", "is_ok", "is_some", "is_none", "as_ref", "as_bytes", "len", "ends_with", "contains", "clone"];

const NEEDS_STATE: &str = "\u{0}needs state";

/// The measure of a `LoopHint` for a loop that runs while a device answers
/// (`while let Some(x) = device_read()`): the device reads left before the
/// run's bound, `Rust.Dev.left`. Each iteration must read the device.
pub const DEVICE_MEASURE: &str = "@device";

/// The measure of a `LoopHint` for a thread's run loop (`process_main`'s
/// `loop`), which need not end: its body is translated as a definition of its
/// own, `f.loop_1` (one iteration), what precedes it as `f.pre` and what
/// follows it as `f.post`; the function runs at most `St.iters` iterations
/// (`Rust.loopFuel`). `let x = loop { .. break v .. }` is supported.
pub const THREAD_MEASURE: &str = "@thread";

/// The hidden local carrying a thread loop's `break` value.
const THREAD_BRK: &str = "brk'";

impl<'s> Cx<'s> {
    fn new(unit: &'s Unit, src: &'s str) -> Self {
        Cx {
            unit,
            src,
            cur_file: unit.file,
            cur: 0,
            module: unit.rust_module,
            multi: !unit.files.is_empty(),
            scopes: Vec::new(),
            atomic_statics: Vec::new(),
            object_statics: Vec::new(),
            consts: HashMap::new(),
            structs: HashMap::new(),
            enums: HashMap::new(),
            fns: HashMap::new(),
            statics: Vec::new(),
            extern_consts: HashMap::new(),
            extern_fns: HashMap::new(),
            lock_imported: false,
            deps: Vec::new(),
            uses_asm: false,
            static_muts: Vec::new(),
            assoc_consts: HashMap::new(),
            drops: Vec::new(),
            hints: HashMap::new(),
            indexed_hints: HashMap::new(),
            state_emitted: false,
            pending: String::new(),
            imports: HashMap::new(),
            objects: HashMap::new(),
            all_objects: HashMap::new(),
            object_order: Vec::new(),
            aliases: HashMap::new(),
            opaques: HashMap::new(),
            uses_daif: false,
            stack_bufs: false,
            generics: Vec::new(),
            repr_c: Vec::new(),
            seen: Vec::new(),
            child_mods: Vec::new(),
            discr: HashMap::new(),
            variant_fields: HashMap::new(),
            variant_names: HashMap::new(),
            dev_hints: Vec::new(),
            thread_hints: Vec::new(),
            uses_iters: false,
            copy_structs: Vec::new(),
            dep_items: HashMap::new(),
            froms: Vec::new(),
            dep_fns: HashMap::new(),
            const_ctors: HashMap::new(),
            logs_asm: false,
            mod_consts: HashMap::new(),
            borrow_enums: Vec::new(),
            enum_defaults: HashMap::new(),
            default_structs: Vec::new(),
            glues: HashMap::new(),
            uses_objs: false,
            uses_waits: false,
            wait_queues: Vec::new(),
        }
    }

    fn set_deps(&mut self, infos: Vec<DepInfo>) {
        for d in &infos {
            for (k, v) in &d.objects {
                self.all_objects.insert(k.clone(), v.clone());
            }
            for (n, it) in &d.items {
                self.dep_items.insert(format!("{}::{n}", d.path), it.clone());
            }
            for (k, sig) in &d.methods {
                self.dep_fns.insert(k.clone(), (sig.clone(), d.path.clone()));
            }
            for n in &d.drops {
                self.drops.push(n.clone());
            }
        }
        self.deps = infos;
    }

    /// The item of a dependency that the path `name` names, through the
    /// `use` declarations (`AddressSpace`, `PagePerms::RW`).
    fn dep_item(&self, name: &str) -> Option<&DepItem> {
        if self.dep_items.is_empty() {
            return None;
        }
        self.dep_items.get(&self.resolve(name))
    }

    /// The qualified name of the struct or enum of a dependency the type
    /// name `name` names.
    fn dep_adt(&self, name: &str) -> Option<String> {
        match self.dep_item(name)? {
            DepItem::Struct(q, _) | DepItem::Enum(q, _) => Some(q.clone()),
            DepItem::Const(..) => None,
        }
    }

    /// The fields of a struct of the unit or of a dependency (by its
    /// qualified name).
    fn struct_fields(&self, name: &str) -> Option<&Vec<(String, Ty)>> {
        self.structs.get(name).or_else(|| {
            self.dep_items.values().find_map(|it| match it {
                DepItem::Struct(q, fs) if q == name => Some(fs),
                _ => None,
            })
        })
    }

    /// The variants of an enum of the unit or of a dependency.
    fn enum_variants(&self, name: &str) -> Option<&Vec<String>> {
        self.enums.get(name).or_else(|| {
            self.dep_items.values().find_map(|it| match it {
                DepItem::Enum(q, vs) if q == name => Some(vs),
                _ => None,
            })
        })
    }

    /// The enum (of the unit or of a dependency) the path segment `en`
    /// names, as `Ty::Adt` names it.
    fn enum_named(&self, en: &str) -> Option<String> {
        if self.enums.contains_key(en) {
            return Some(en.to_string());
        }
        match self.dep_item(en)? {
            DepItem::Enum(q, _) => Some(q.clone()),
            _ => None,
        }
    }

    /// Whether the item named `name` is translated (`Unit::only`).
    fn selected(&self, name: &str) -> bool {
        if self.multi {
            return self.unit.only.iter().any(|e| only_entry(self.unit, e).is_ok_and(|(i, n)| i == self.cur && n == name));
        }
        self.unit.only.is_empty() || self.unit.only.contains(&name)
    }

    /// The state has the `asm` log: the unit or a dependency has `asm!`.
    fn state_has_asm(&self) -> bool {
        self.uses_asm || self.deps.iter().any(|d| d.asm)
    }

    /// The state has `daif`.
    fn state_has_daif(&self) -> bool {
        self.uses_daif || self.deps.iter().any(|d| d.daif)
    }

    /// The state has `dev` (`Rust.Dev`): the unit or a dependency reads or
    /// writes a device.
    fn state_has_dev(&self) -> bool {
        !self.unit.mmio.is_empty() || !self.unit.dev_regs.is_empty() || self.deps.iter().any(|d| d.dev)
    }

    /// The fields of `St` other than `mem`, `asm`, `daif`: name, Lean type.
    fn state_fields(&self) -> Vec<(String, String)> {
        let mut v: Vec<(String, String)> = self.statics.iter().map(|(n, t)| (n.clone(), self.lean_ty(t))).collect();
        for (n, t) in &self.atomic_statics {
            v.push((n.clone(), self.lean_ty(t)));
        }
        for o in &self.object_order {
            for (f, t) in &self.objects[o] {
                v.push((format!("{o}_{f}"), format!("(Rust.Field {})", self.lean_ty(t))));
            }
        }
        for a in self.unit.arcs {
            v.push((format!("{a}_strong"), "(Rust.Field Nat)".into()));
        }
        for d in &self.deps {
            for (n, t) in &d.statics {
                if !v.iter().any(|(m, _)| m == n) {
                    v.push((n.clone(), t.clone()));
                }
            }
        }
        v
    }

    /// A `static` of a unit of several files that is an object (`STACKS:
    /// StackPool`) or an array of objects (`PERCPU: [PerCpu; N]`): its
    /// address, or the array of addresses, is a field of `Ctx`.
    fn scan_object_static(&mut self, st: &syn::ItemStatic) -> R<()> {
        let name = st.ident.to_string();
        if let Some(o) = self.object_name(&st.ty) {
            self.object_statics.push((name, Ty::Obj(o)));
        } else if let Type::Array(a) = &*st.ty
            && let Some(o) = self.object_name(&a.elem)
        {
            let len = self.const_expr(&a.len)?;
            self.object_statics.push((name, Ty::Array(Box::new(Ty::Obj(o)), len)));
        }
        Ok(())
    }

    /// A unit of several files: the modelled fields of its objects (their
    /// types may use the unit's structs, translated by now), their notes,
    /// and `St`.
    fn object_fields(&mut self, parsed: &[syn::File], obj_files: &[usize], out: &mut String) -> R<()> {
        self.records(parsed, out)?;
        for (o, &fi) in self.unit.objects.iter().zip(obj_files) {
            self.enter(fi);
            let s = parsed[fi]
                .items
                .iter()
                .find_map(|i| match i {
                    Item::Struct(s) if s.ident == o.name => Some(s),
                    _ => None,
                })
                .expect("found before");
            let Fields::Named(fs) = &s.fields else { return err(s.span(), self.file(), "an object must have named fields") };
            if !s.generics.params.is_empty() {
                return err(s.span(), self.file(), "generic object");
            }
            let mut fields = Vec::new();
            for name in o.fields {
                let fld = fs
                    .named
                    .iter()
                    .find(|f| f.ident.as_ref().is_some_and(|i| i == name))
                    .ok_or_else(|| format!("{}: object `{}` has no field `{name}`", self.file(), o.name))?;
                fields.push((name.to_string(), self.object_field_ty(&fld.ty)?));
            }
            self.objects.insert(o.name.to_string(), fields.clone());
            self.all_objects.insert(o.name.to_string(), fields);
            self.object_order.push(o.name.to_string());
            let (a, b) = (line_of(s.struct_token.span), line_of(fs.brace_token.span.close()));
            let fs: Vec<String> = self.objects[o.name].iter().map(|(n, _)| format!("`{n}` (`St.{}_{n}`)", o.name)).collect();
            let _ = writeln!(
                out,
                "/-! {}: `struct {}` is an object: a value is its address, and the\nfields translated code uses are fields of the state, by address: {}. -/\n",
                self.lines(a, b),
                o.name,
                fs.join(", ")
            );
        }
        self.enter(0);
        self.emit_state(out);
        Ok(())
    }

    /// One method of an impl (a unit of several files translates the
    /// methods `Unit::only` lists, one by one).
    fn method(&mut self, i: &syn::ItemImpl, tname: &str, m: &syn::ImplItemFn, out: &mut String) -> R<()> {
        let f = self.file().to_string();
        check_attrs(&i.attrs, &f)?;
        if !i.generics.params.is_empty() {
            return err(i.span(), &f, "generic impl");
        }
        // (In the `os` crate, a method of an enum of the unit too: `FaultKind::signal`.)
        let os_enum = !self.unit.mutex_type.is_empty() && self.enums.contains_key(tname);
        if !self.structs.contains_key(tname) && !self.objects.contains_key(tname) && !os_enum {
            return err(i.span(), &f, format!("impl of `{tname}`, not a struct or object of the unit"));
        }
        check_attrs_with(&m.attrs, &f, &["inline"])?;
        self.function(Some(tname), &m.sig, &m.block, out)
    }

    /// One associated constant of an inherent impl.
    fn assoc_const(&mut self, i: &syn::ItemImpl, tname: &str, c: &syn::ImplItemConst, out: &mut String) -> R<()> {
        let f = self.file().to_string();
        check_attrs(&i.attrs, &f)?;
        check_attrs(&c.attrs, &f)?;
        if !i.generics.params.is_empty() {
            return err(i.span(), &f, "generic impl");
        }
        if !self.structs.contains_key(tname) {
            return err(i.span(), &f, format!("impl of `{tname}`, not a struct of the unit"));
        }
        let ty = self.ty(&c.ty, Some(tname))?;
        let name = c.ident.to_string();
        let v = self.const_val_self(&c.expr, Some(&ty), Some(tname))?.0;
        let (a, b) = (line_of(c.const_token.span), line_of(c.semi_token.span));
        let _ = writeln!(out, "/-- {}: `const {tname}::{name}`. -/", self.lines(a, b));
        let _ = writeln!(out, "def {tname}.{} (c : Ctx) : {} := {v}\n", lean_ident(&name), self.lean_ty(&ty));
        self.assoc_consts.insert(format!("{tname}::{name}"), ty);
        Ok(())
    }

    /// `impl From<A> for T { fn from(x: A) -> Self { .. } }`: the function
    /// `T.from`, which `.into()` and `?` use to turn an `A` into a `T`.
    fn translate_from_impl(&mut self, i: &syn::ItemImpl, tname: &str, out: &mut String) -> R<()> {
        let f = self.file().to_string();
        check_attrs(&i.attrs, &f)?;
        if !i.generics.params.is_empty() || i.unsafety.is_some() {
            return err(i.span(), &f, "generic or unsafe impl");
        }
        let Some((p, _)) = &i.trait_ else { return err(i.span(), &f, "expected `impl From<A> for T`") };
        let syn::PathArguments::AngleBracketed(a) = &p.segments[0].arguments else {
            return err(i.span(), &f, "expected `impl From<A> for T`");
        };
        let [syn::GenericArgument::Type(src)] = a.args.iter().collect::<Vec<_>>()[..] else {
            return err(i.span(), &f, "expected `impl From<A> for T`");
        };
        let src = self.ty(src, None)?;
        if !self.structs.contains_key(tname) {
            return err(i.span(), &f, format!("impl of `{tname}`, not a struct of the unit"));
        }
        let [ImplItem::Fn(m)] = i.items.iter().collect::<Vec<_>>()[..] else {
            return err(i.span(), &f, "`impl From` must consist of `fn from`");
        };
        if m.sig.ident != "from" {
            return err(m.span(), &f, "`impl From` must consist of `fn from`");
        }
        check_attrs_with(&m.attrs, &f, &["inline"])?;
        self.function(Some(tname), &m.sig, &m.block, out)?;
        let sig = self.fns.get(&format!("{tname}::from")).expect("translated");
        if sig.stateful || !sig.opaques.is_empty() || sig.has_externs || sig.params != vec![src.clone()] {
            return err(m.span(), &f, "`from` must be a pure function of its argument");
        }
        self.froms.push((src, Ty::Adt(tname.to_string()), sig.lean.clone()));
        Ok(())
    }

    /// The Lean function turning a value of type `a` into one of type `b`
    /// (`impl From<a> for b`).
    fn conversion(&self, a: &Ty, b: &Ty) -> Option<String> {
        self.froms.iter().find(|(x, y, _)| x == a && y == b).map(|(_, _, l)| l.clone())
    }

    /// The structs of `Unit::objects`: their modelled fields.
    fn scan_objects(&mut self, file: &syn::File) -> R<()> {
        for o in self.unit.objects {
            let s = file
                .items
                .iter()
                .find_map(|i| match i {
                    Item::Struct(s) if s.ident == o.name => Some(s),
                    _ => None,
                })
                .ok_or_else(|| format!("{}: no struct `{}` for the object", self.file(), o.name))?;
            if self.all_objects.contains_key(o.name) {
                return Err(format!("{}: object `{}` declared twice", self.file(), o.name));
            }
            let Fields::Named(_) = &s.fields else { return err(s.span(), self.file(), "an object must have named fields") };
            if !s.generics.params.is_empty() {
                return err(s.span(), self.file(), "generic object");
            }
            // Register the names first: a field may hold an `Arc` of another object.
            self.objects.insert(o.name.to_string(), vec![]);
            self.all_objects.insert(o.name.to_string(), vec![]);
        }
        for o in self.unit.objects {
            let s = file
                .items
                .iter()
                .find_map(|i| match i {
                    Item::Struct(s) if s.ident == o.name => Some(s),
                    _ => None,
                })
                .expect("found above");
            let Fields::Named(fs) = &s.fields else { unreachable!() };
            let mut fields = Vec::new();
            for name in o.fields {
                let fld = fs
                    .named
                    .iter()
                    .find(|f| f.ident.as_ref().is_some_and(|i| i == name))
                    .ok_or_else(|| format!("{}: object `{}` has no field `{name}`", self.file(), o.name))?;
                fields.push((name.to_string(), self.object_field_ty(&fld.ty)?));
            }
            self.objects.insert(o.name.to_string(), fields.clone());
            self.all_objects.insert(o.name.to_string(), fields);
            self.object_order.push(o.name.to_string());
        }
        Ok(())
    }

    /// The type of a modelled field of an object.
    fn object_field_ty(&self, t: &Type) -> R<Ty> {
        let f = self.file();
        // `Name<args>` with `Name` a path of one segment.
        fn one(t: &Type) -> Option<(String, Vec<&Type>)> {
            let Type::Path(p) = t else { return None };
            if p.qself.is_some() || p.path.segments.len() != 1 {
                return None;
            }
            let seg = &p.path.segments[0];
            let args = match &seg.arguments {
                syn::PathArguments::None => vec![],
                syn::PathArguments::AngleBracketed(a) => a
                    .args
                    .iter()
                    .map(|g| if let syn::GenericArgument::Type(t) = g { Some(t) } else { None })
                    .collect::<Option<Vec<_>>>()?,
                syn::PathArguments::Parenthesized(_) => return None,
            };
            Some((seg.ident.to_string(), args))
        }
        if let Some((n, args)) = one(t) {
            let atomic = |inner: Ty| Ok(Ty::Atomic(Box::new(inner)));
            match (n.as_str(), args.as_slice()) {
                ("AtomicBool", []) if self.is_std(&n, "core::sync::atomic::AtomicBool") => return atomic(Ty::Bool),
                ("AtomicU8", []) if self.is_std(&n, "core::sync::atomic::AtomicU8") => return atomic(Ty::U8),
                ("AtomicU32", []) if self.is_std(&n, "core::sync::atomic::AtomicU32") => return atomic(Ty::U32),
                // In the `os` crate: `AtomicI32` (`Process::kill_status`), its
                // two's-complement bits.
                ("AtomicI32", []) if !self.unit.mutex_type.is_empty() && self.is_std(&n, "core::sync::atomic::AtomicI32") => {
                    return atomic(Ty::I32);
                }
                ("AtomicU64", []) if self.is_std(&n, "core::sync::atomic::AtomicU64") => return atomic(Ty::U64),
                ("AtomicUsize", []) if self.is_std(&n, "core::sync::atomic::AtomicUsize") => return atomic(Ty::U64),
                ("UnsafeCell", [a]) if self.is_std(&n, "core::cell::UnsafeCell") => {
                    // `UnsafeCell<Option<Arc<U>>>`.
                    if let Some((o, oa)) = one(a)
                        && o == "Option"
                        && let [b] = oa.as_slice()
                        && let Some((arc, ba)) = one(b)
                        && self.is_std(&arc, "alloc::sync::Arc")
                        && let [u] = ba.as_slice()
                        && let Some((un, ua)) = one(u)
                        && ua.is_empty()
                    {
                        return Ok(Ty::Cell(Box::new(Ty::Option(Box::new(Ty::Arc(un))))));
                    }
                    // `UnsafeCell<usize>`, `UnsafeCell<Option<S>>` for a struct `S` of the unit.
                    if self.multi {
                        match self.ty(a, None) {
                            Ok(Ty::U64) => return Ok(Ty::Cell(Box::new(Ty::U64))),
                            Ok(Ty::Option(s)) if matches!(&*s, Ty::Adt(n) if self.structs.contains_key(n)) => {
                                return Ok(Ty::Cell(Box::new(Ty::Option(s))));
                            }
                            _ => {}
                        }
                    }
                    return err(t.span(), f, "an `UnsafeCell` field must hold an `Option<Arc<T>>`");
                }
                (_, [a]) if self.multi && self.resolve(&n) == self.unit.lock_type => {
                    // `IrqSpinLock<T>`: a struct of the unit or a `Vec` of one.
                    let inner = self.ty(a, None)?;
                    let ok = match &inner {
                        Ty::Adt(n) => self.structs.contains_key(n),
                        Ty::Vec(e) => matches!(&**e, Ty::Adt(n) if self.structs.contains_key(n)),
                        // In the `os` crate: an `Option` of a value of the core
                        // crate (`Option<Thread>`), of an integer (`Option<i32>`)
                        // or of a struct of the unit (`Option<Fault>`).
                        Ty::Option(e) => {
                            !self.unit.mutex_type.is_empty()
                                && (matches!(&**e, Ty::Ext(_) | Ty::I32 | Ty::U32 | Ty::U64)
                                    || matches!(&**e, Ty::Adt(n) if self.structs.contains_key(n)))
                        }
                        _ => false,
                    };
                    if !ok {
                        return err(t.span(), f, "a lock field must hold a struct of the unit or a `Vec` of one");
                    }
                    return Ok(Ty::Lock(Box::new(inner)));
                }
                (_, [a]) if self.multi && !self.unit.mutex_type.is_empty() && self.resolve(&n) == self.unit.mutex_type => {
                    // `Mutex<T>`: an `Option` of a struct of the unit, a struct
                    // of the unit, or a `String`.
                    let inner = self.ty(a, None)?;
                    let ok = match &inner {
                        Ty::Adt(n) | Ty::Owned(n) => self.structs.contains_key(n),
                        Ty::Option(s) => matches!(&**s, Ty::Adt(n) if self.structs.contains_key(n)),
                        Ty::Str => true,
                        _ => false,
                    };
                    if !ok {
                        return err(t.span(), f, "a `Mutex` field must hold a struct of the unit, an `Option` of one or a `String`");
                    }
                    return Ok(Ty::Lock(Box::new(inner)));
                }
                _ => {}
            }
        }
        let ty = self.ty(t, None)?;
        match &ty {
            Ty::U64 | Ty::U8 | Ty::Bool => Ok(ty),
            // A `u32` (in the `os` crate: `Process::pid`), read only.
            Ty::U32 if !self.unit.mutex_type.is_empty() => Ok(ty),
            // An array of integers (in the `os` crate and in a unit with a
            // writer of `write!`: `TrapFrame::x`), read only.
            Ty::Array(e, _)
                if (!self.unit.mutex_type.is_empty() || !self.unit.fmt_writers.is_empty()) && matches!(**e, Ty::U64) =>
            {
                Ok(ty)
            }
            Ty::Option(a) if matches!(**a, Ty::U64 | Ty::U8 | Ty::Bool) => Ok(ty),
            // A struct of the unit (read only).
            Ty::Adt(n) if self.multi && self.structs.contains_key(n) => Ok(ty),
            _ => err(t.span(), f, "unsupported type for an object field"),
        }
    }

    /// Whether an `asm!` of a translated function names `daif`.
    fn scan_daif(&mut self, file: &syn::File) {
        struct V(bool, bool);
        impl<'ast> syn::visit::Visit<'ast> for V {
            fn visit_macro(&mut self, m: &'ast syn::Macro) {
                if m.path.segments.last().is_some_and(|s| s.ident == "asm") {
                    let t = m.tokens.to_string();
                    if t.contains("daif") {
                        self.0 = true;
                    }
                    // An instruction the log records (`core::arch::asm!`
                    // written out in full, without `use core::arch::asm`).
                    if ASM_INSNS.iter().any(|(i, _, _)| t.contains(&format!("\"{i}"))) {
                        self.1 = true;
                    }
                }
            }
        }
        let mut v = V(false, false);
        for item in &file.items {
            if let Item::Fn(func) = item
                && self.selected(&func.sig.ident.to_string())
                && self.skipped(&func.sig.ident.to_string()).is_none()
                && !self.unit.opaque.iter().any(|o| func.sig.ident == o.name)
            {
                syn::visit::Visit::visit_item_fn(&mut v, func);
            }
        }
        self.uses_daif = v.0;
        self.logs_asm = v.1;
    }

    /// `static mut`s are raw memory at an address that is a field of
    /// `Ctx`; their initializers are not translated.
    /// The `const fn`s whose body is one struct expression (`const_ctors`).
    fn scan_const_ctors(&mut self, file: &syn::File) {
        for item in &file.items {
            let Item::Impl(im) = item else { continue };
            if im.trait_.is_some() || !im.generics.params.is_empty() {
                continue;
            }
            let Type::Path(tp) = &*im.self_ty else { continue };
            let Some(tname) = tp.path.get_ident().map(|i| i.to_string()) else { continue };
            for it in &im.items {
                let ImplItem::Fn(m) = it else { continue };
                if m.sig.constness.is_none() || m.block.stmts.len() != 1 {
                    continue;
                }
                let Stmt::Expr(Expr::Struct(es), None) = &m.block.stmts[0] else { continue };
                let mut ps = Vec::new();
                for a in &m.sig.inputs {
                    match a {
                        FnArg::Typed(pt) => match &*pt.pat {
                            Pat::Ident(pi) => ps.push(pi.ident.to_string()),
                            _ => continue,
                        },
                        FnArg::Receiver(_) => continue,
                    }
                }
                if ps.len() != m.sig.inputs.len() {
                    continue;
                }
                self.const_ctors.insert(format!("{tname}::{}", m.sig.ident), (ps, es.clone()));
            }
        }
    }

    fn scan_static_muts(&mut self, file: &syn::File) -> R<()> {
        for item in &file.items {
            if let Item::Static(s) = item
                && matches!(s.mutability, syn::StaticMutability::Mut(_))
                && self.selected(&s.ident.to_string())
            {
                check_attrs_with(&s.attrs, self.file(), &["no_mangle", "link_section"])?;
                let a = line_of(s.attrs.first().map(|a| a.span()).unwrap_or(s.static_token.span));
                let lines = self.lines(a, line_of(s.semi_token.span));
                self.static_muts.push((s.ident.to_string(), (*s.ty).clone(), lines));
            }
        }
        Ok(())
    }

    fn parse_hints(&mut self) -> R<()> {
        for h in self.unit.loop_hints {
            // A loop that runs while a device answers: its measure is the
            // device reads left before the run's bound (`Rust.Dev.left`).
            if h.measure == DEVICE_MEASURE {
                self.dev_hints.push(h.func.to_string());
                continue;
            }
            if h.measure == THREAD_MEASURE {
                self.thread_hints.push(h.func.to_string());
                continue;
            }
            let e: Expr = syn::parse_str(h.measure).map_err(|e| format!("loop hint `{}`: {e}", h.measure))?;
            if let Some((func, n)) = h.func.split_once('#') {
                let n: usize = n.parse().map_err(|_| format!("loop hint `{}`: bad loop number", h.func))?;
                self.indexed_hints.entry(func.to_string()).or_default().push((n, e));
                continue;
            }
            self.hints.insert(h.func.to_string(), e);
        }
        Ok(())
    }

    fn skipped(&self, name: &str) -> Option<&'static str> {
        self.unit.skip.iter().find(|s| s.name == name).map(|s| s.reason)
    }

    fn dep(&self, alias: &str) -> Option<&DepInfo> {
        self.deps.iter().find(|d| d.alias == alias)
    }

    fn file(&self) -> &str {
        self.cur_file
    }

    /// Translate in the scope of file `i` of a unit of several files.
    fn enter(&mut self, i: usize) {
        self.cur = i;
        let sc = &self.scopes[i];
        self.cur_file = sc.file;
        self.module = sc.module;
        self.src = sc.src;
        self.imports = sc.imports.clone();
        self.child_mods = sc.child_mods.clone();
    }

    /// The source lines `a..=b`, for documentation.
    fn lines(&self, a: usize, b: usize) -> String {
        if a == b { format!("`{}:{a}`", self.file()) } else { format!("`{}:{a}-{b}`", self.file()) }
    }

    /// The text of source line `n`, trimmed.
    fn line_text(&self, n: usize) -> &str {
        self.src.lines().nth(n.saturating_sub(1)).unwrap_or("").trim()
    }

    /// Every `use` must import a configured extern constant or the lock
    /// type; the extern constants are then known by their last segment.
    fn check_uses(&mut self, file: &syn::File) -> R<()> {
        let mut paths = Vec::new();
        for item in &file.items {
            if let Item::Use(u) = item {
                flatten_use(&u.tree, String::new(), &mut paths);
            }
            if let Item::Mod(m) = item {
                self.child_mods.push(m.ident.to_string());
            }
        }
        // What each `use` brings into scope, by its full path.
        for (path, _) in &paths {
            let (full, name) = match path.split_once(" as ") {
                Some((p, n)) => (p.to_string(), n.to_string()),
                None => match path.strip_suffix("::self") {
                    Some(p) => (p.to_string(), p.rsplit("::").next().unwrap_or(p).to_string()),
                    None => (path.clone(), path.rsplit("::").next().unwrap_or(path).to_string()),
                },
            };
            if name != "*" {
                let full = self.absolute(&full);
                self.imports.insert(name, full);
            }
        }
        for (path, span) in paths {
            if STD_IMPORTS.contains(&path.as_str()) {
                continue;
            }
            if !self.unit.only.is_empty()
                && self.unit.extern_consts.iter().all(|c| c.path != path)
                && path != self.unit.lock_type
                && path != "core::arch::asm"
            {
                // Checked where translated code uses what it imports.
                continue;
            }
            if let Some(c) = self.unit.extern_consts.iter().find(|c| c.path == path) {
                let name = path.rsplit("::").next().unwrap_or(&path).to_string();
                let ty = self.parse_ty_str(c.ty)?;
                self.extern_consts.insert(name, ty);
            } else if path == self.unit.lock_type {
                self.lock_imported = true;
            } else if path == "core::arch::asm" {
                self.uses_asm = true;
            } else if self.unit.deps.iter().any(|d| d.path == path) || self.unit.ignored_imports.contains(&path.as_str()) {
            } else {
                return err(span, self.file(), format!("`use {path}` is not a configured import"));
            }
        }
        for f in self.unit.extern_fns {
            let name = f.path.rsplit("::").next().unwrap_or(f.path).to_string();
            let ty = self.parse_ty_str(f.ret)?;
            self.extern_fns.insert(f.path.to_string(), (name, ty));
        }
        Ok(())
    }

    /// A path made absolute: `crate::…`, or a path of another crate
    /// (`core::…`); `super`, `self` and the file's child modules are
    /// resolved against `Unit::rust_module`.
    fn absolute(&self, path: &str) -> String {
        let (first, rest) = match path.split_once("::") {
            Some((a, b)) => (a, Some(b)),
            None => (path, None),
        };
        let join = |base: &str| match rest {
            Some(r) => format!("{base}::{r}"),
            None => base.to_string(),
        };
        let module = self.module;
        match first {
            "self" => join(module),
            "super" => join(module.rsplit_once("::").map(|(a, _)| a).unwrap_or("crate")),
            m if self.child_mods.iter().any(|c| c == m) && !module.is_empty() => format!("{module}::{path}"),
            _ => path.to_string(),
        }
    }

    /// A path of the code resolved through the `use` declarations.
    fn resolve(&self, path: &str) -> String {
        let (first, rest) = match path.split_once("::") {
            Some((a, b)) => (a, Some(b)),
            None => (path, None),
        };
        match (self.imports.get(first), rest) {
            (Some(full), Some(r)) => format!("{full}::{r}"),
            (Some(full), None) => full.clone(),
            (None, _) => self.absolute(path),
        }
    }

    /// The dependency a resolved function path belongs to, and the
    /// function's name.
    fn dep_of(&self, path: &str) -> Option<(&DepInfo, String)> {
        let full = self.resolve(path);
        if let Some((m, f)) = full.rsplit_once("::")
            && let Some(d) = self.deps.iter().find(|d| d.path == m)
        {
            return Some((d, f.to_string()));
        }
        // A dependency named by its last segment (`frame::f`).
        let (alias, f) = path.rsplit_once("::")?;
        self.dep(alias).map(|d| (d, f.to_string()))
    }

    /// Whether the type name `name` (as written) is the standard library
    /// item `std` (`core::sync::atomic::AtomicBool`).
    /// Whether `n` is a type with an opaque drop (`Unit::opaque_drops`).
    fn opaque_drop(&self, n: &str) -> bool {
        self.unit.opaque_drops.iter().any(|d| d.name == n)
    }

    /// Whether `m` (a full module path) is the module of a file of the unit.
    fn unit_module(&self, m: &str) -> bool {
        m == self.unit.rust_module || self.unit.files.iter().any(|uf| uf.rust_module == m)
    }

    fn is_std(&self, name: &str, std: &str) -> bool {
        self.resolve(name) == std
    }

    fn parse_ty_str(&self, s: &str) -> R<Ty> {
        let t: Type = syn::parse_str(s).map_err(|e| format!("type `{s}`: {e}"))?;
        self.ty(&t, None)
    }

    /// A Rust type of the subset.
    fn ty(&self, t: &Type, self_ty: Option<&str>) -> R<Ty> {
        match t {
            Type::Paren(p) => self.ty(&p.elem, self_ty),
            Type::Group(g) => self.ty(&g.elem, self_ty),
            Type::Tuple(tt) if tt.elems.is_empty() => Ok(Ty::Unit),
            Type::Tuple(tt) => Ok(Ty::Tuple(tt.elems.iter().map(|e| self.ty(e, self_ty)).collect::<R<_>>()?)),
            Type::Array(a) => {
                let elem = self.ty(&a.elem, self_ty)?;
                let len = self.const_expr(&a.len)?;
                Ok(Ty::Array(Box::new(elem), len))
            }
            // `crate::process::Pid` (in the `os` crate): a type of a file of
            // the unit, by its path.
            Type::Path(p)
                if !self.unit.mutex_type.is_empty()
                    && p.qself.is_none()
                    && p.path.segments.len() > 1
                    && p.path.segments.iter().all(|s| s.arguments.is_none())
                    && self.unit_module(&self.resolve(
                        &p.path.segments.iter().take(p.path.segments.len() - 1).map(|s| s.ident.to_string()).collect::<Vec<_>>().join("::"),
                    )) =>
            {
                let last = p.path.segments.last().expect("segment").ident.clone();
                let t1: Type = Type::Path(syn::TypePath { attrs: Vec::new(), qself: None, path: syn::Path::from(last) });
                self.ty(&t1, self_ty)
            }
            Type::Path(p) if p.qself.is_none() && p.path.segments.len() == 1 => {
                let seg = &p.path.segments[0];
                let name = seg.ident.to_string();
                let args: Vec<&Type> = match &seg.arguments {
                    syn::PathArguments::None => vec![],
                    syn::PathArguments::AngleBracketed(a) => a
                        .args
                        .iter()
                        // A lifetime (in the `os` crate: `Image<'_>`) is not a type.
                        .filter(|g| !(matches!(g, syn::GenericArgument::Lifetime(_)) && !self.unit.mutex_type.is_empty()))
                        .map(|g| match g {
                            syn::GenericArgument::Type(t) => Ok(t),
                            _ => err(g.span(), self.file(), "unsupported generic argument"),
                        })
                        .collect::<R<_>>()?,
                    syn::PathArguments::Parenthesized(_) => return err(t.span(), self.file(), "unsupported type"),
                };
                match (name.as_str(), args.as_slice()) {
                    ("usize" | "u64", []) => Ok(Ty::U64),
                    ("u8", []) => Ok(Ty::U8),
                    ("u32", []) => Ok(Ty::U32),
                    ("u16", []) if self.multi => Ok(Ty::U16),
                    ("i64", []) if self.multi => Ok(Ty::I64),
                    ("i32", []) if self.multi => Ok(Ty::I32),
                    ("Vec", [a]) if self.is_std("Vec", "alloc::vec::Vec") => Ok(Ty::Vec(Box::new(self.ty(a, self_ty)?))),
                    ("String", []) if !self.unit.mutex_type.is_empty() && self.is_std("String", "alloc::string::String") => Ok(Ty::Str),
                    ("Duration", []) if !self.unit.mutex_type.is_empty()
                        && matches!(self.resolve("Duration").as_str(), "preemptive_threads::Duration" | "core::time::Duration") =>
                    {
                        Ok(Ty::Ext("Duration"))
                    }
                    ("Instant", []) if !self.unit.mutex_type.is_empty() && self.resolve("Instant") == "preemptive_threads::Instant" => {
                        Ok(Ty::Ext("Instant"))
                    }
                    // The core crate's thread types (in the `os` crate): opaque
                    // values.
                    ("Builder", []) if !self.unit.mutex_type.is_empty() && self.resolve("Builder") == "preemptive_threads::Builder" => {
                        Ok(Ty::Ext("Builder"))
                    }
                    ("Thread", []) if !self.unit.mutex_type.is_empty() && self.resolve("Thread") == "preemptive_threads::Thread" => {
                        Ok(Ty::Ext("Thread"))
                    }
                    // (`JoinHandle` is named only by the unit's `extern_opaque`
                    // signatures: the core crate's, which `process.rs` does not import.)
                    ("JoinHandle", []) if !self.unit.mutex_type.is_empty()
                        && matches!(self.resolve("JoinHandle").as_str(), "preemptive_threads::JoinHandle" | "JoinHandle") =>
                    {
                        Ok(Ty::Ext("JoinHandle"))
                    }
                    ("BTreeMap", [a, b]) if !self.unit.mutex_type.is_empty() && self.is_std("BTreeMap", "alloc::collections::BTreeMap") => {
                        Ok(Ty::Map(Box::new(self.ty(a, self_ty)?), Box::new(self.ty(b, self_ty)?)))
                    }
                    ("VecDeque", [a]) if self.is_std("VecDeque", "alloc::collections::VecDeque") => {
                        Ok(Ty::Deque(Box::new(self.ty(a, self_ty)?)))
                    }
                    ("Arc", [a]) if self.is_std("Arc", "alloc::sync::Arc") => match self.object_name(a) {
                        Some(o) => Ok(Ty::Arc(o)),
                        // An `Arc` of a type with an opaque drop (`Arc<File>`).
                        None if let Type::Path(ap) = a
                            && ap.qself.is_none()
                            && ap.path.segments.len() == 1
                            && ap.path.segments[0].arguments.is_none()
                            && self.opaque_drop(&ap.path.segments[0].ident.to_string()) =>
                        {
                            Ok(Ty::Arc(ap.path.segments[0].ident.to_string()))
                        }
                        None => err(t.span(), self.file(), "an `Arc` of something other than an object"),
                    },
                    ("Layout", []) if self.is_std("Layout", "alloc::alloc::Layout") => Ok(Ty::Layout),
                    ("bool", []) => Ok(Ty::Bool),
                    ("Option", [a]) => Ok(Ty::Option(Box::new(self.ty(a, self_ty)?))),
                    ("Result", [a, b]) => Ok(Ty::Result(Box::new(self.ty(a, self_ty)?), Box::new(self.ty(b, self_ty)?))),
                    ("Self", []) => match self_ty {
                        Some(s) if self.opaque_drop(s) && self.structs.contains_key(s) => Ok(Ty::Owned(s.to_string())),
                        Some(s) => Ok(Ty::Adt(s.to_string())),
                        None => err(t.span(), self.file(), "`Self` outside an impl"),
                    },
                    (n, []) if (self.structs.contains_key(n) || self.enums.contains_key(n)) && self.opaque_drop(n) => Ok(Ty::Owned(n.to_string())),
                    (n, []) if self.borrow_enums.iter().any(|e| e == n) => {
                        err(t.span(), self.file(), format!("a value of `{n}`, whose variants hold `Arc`s (only `&{n}`)"))
                    }
                    (n, []) if self.structs.contains_key(n) || self.enums.contains_key(n) => Ok(Ty::Adt(n.to_string())),
                    (n, []) if self.aliases.contains_key(n) => Ok(self.aliases[n].clone()),
                    (n, []) if self.generics.iter().any(|g| g == n) => Ok(Ty::Param(n.to_string())),
                    // A struct or enum of a dependency (`AddressSpace`).
                    (n, []) if let Some(q) = self.dep_adt(n) => Ok(Ty::Adt(q)),
                    _ => err(t.span(), self.file(), format!("unsupported type `{name}`")),
                }
            }
            Type::Ptr(p) => {
                if let Some(o) = self.object_name(&p.elem) {
                    return Ok(Ty::Ptr(Box::new(Ty::Obj(o))));
                }
                let elem = self.ty(&p.elem, self_ty)?;
                Ok(Ty::Ptr(Box::new(elem)))
            }
            // `&[u8]` and `&mut [u8]` (in a unit of several files): a byte
            // slice, its address and length.
            Type::Reference(r)
                if self.multi
                    && let Type::Slice(sl) = &*r.elem
                    && self.ty(&sl.elem, self_ty).is_ok_and(|t| t == Ty::U8) =>
            {
                Ok(Ty::Slice(r.mutability.is_some()))
            }
            // `&T` for a `Copy` struct `T` of the unit (in a unit of several
            // files): the value (nothing can change it while it is borrowed).
            Type::Reference(r)
                if self.multi
                    && r.mutability.is_none()
                    && let Type::Path(p) = &*r.elem
                    && p.qself.is_none()
                    && p.path.segments.len() == 1
                    && p.path.segments[0].arguments.is_none()
                    && self.copy_structs.contains(&p.path.segments[0].ident.to_string()) =>
            {
                Ok(Ty::Adt(p.path.segments[0].ident.to_string()))
            }
            // `&E` for an enum or a struct `E` of the unit (in the `os` crate):
            // its value, borrowed.
            Type::Reference(r)
                if r.mutability.is_none()
                    && !self.unit.mutex_type.is_empty()
                    && let Type::Path(p) = &*r.elem
                    && p.qself.is_none()
                    && p.path.segments.len() == 1
                    && p.path.segments[0].arguments.is_none()
                    && (self.enums.contains_key(&p.path.segments[0].ident.to_string())
                        || self.structs.contains_key(&p.path.segments[0].ident.to_string())
                            && !self.opaque_drop(&p.path.segments[0].ident.to_string())
                            && !self.all_objects.contains_key(&p.path.segments[0].ident.to_string())) =>
            {
                Ok(Ty::Adt(p.path.segments[0].ident.to_string()))
            }
            // `&[&[u8]]` (in the `os` crate): a list of byte slices.
            Type::Reference(r)
                if r.mutability.is_none()
                    && !self.unit.mutex_type.is_empty()
                    && let Type::Slice(sl) = &*r.elem
                    && self.ty(&sl.elem, self_ty).is_ok_and(|t| t == Ty::Slice(false)) =>
            {
                Ok(Ty::Vec(Box::new(Ty::Slice(false))))
            }
            // `&BTreeMap<K, V>` (in the `os` crate): the map, borrowed.
            Type::Reference(r)
                if r.mutability.is_none()
                    && !self.unit.mutex_type.is_empty()
                    && let Ok(t @ Ty::Map(..)) = self.ty(&r.elem, self_ty) =>
            {
                Ok(t)
            }
            // `&str` (in a unit with a `Mutex` type, or with a writer of
            // `write!`): its bytes.
            Type::Reference(r)
                if r.mutability.is_none()
                    && (!self.unit.mutex_type.is_empty() || !self.unit.fmt_writers.is_empty())
                    && matches!(&*r.elem, Type::Path(p) if p.qself.is_none() && p.path.is_ident("str")) =>
            {
                Ok(Ty::Str)
            }
            // `&T`, `&'static T` and `&Arc<T>` for an object `T`.
            Type::Reference(r) if r.mutability.is_none() => {
                if let Some(o) = self.object_name(&r.elem) {
                    return Ok(Ty::Obj(o));
                }
                // `&&T` (an iterator's closure parameter): the object's address too.
                if let Type::Reference(r2) = &*r.elem
                    && r2.mutability.is_none()
                    && let Some(o) = self.object_name(&r2.elem)
                {
                    return Ok(Ty::Obj(o));
                }
                if let Type::Path(p) = &*r.elem
                    && p.qself.is_none()
                    && p.path.segments.len() == 1
                    && self.is_std(&p.path.segments[0].ident.to_string(), "alloc::sync::Arc")
                    && let syn::PathArguments::AngleBracketed(a) = &p.path.segments[0].arguments
                    && a.args.len() == 1
                    && let Some(syn::GenericArgument::Type(inner)) = a.args.first()
                    && let Some(o) = self.object_name(inner)
                {
                    return Ok(Ty::Obj(o));
                }
                err(t.span(), self.file(), "unsupported type: a reference to something other than an object")
            }
            // `_` (as in `let v: Vec<_> = ..`): the value's type.
            Type::Infer(_) => Ok(Ty::Infer),
            // `impl FnOnce(A, ..) -> B` (or `Fn`, `FnMut`), as a parameter.
            Type::ImplTrait(it) => {
                let [syn::TypeParamBound::Trait(tb)] = it.bounds.iter().collect::<Vec<_>>().as_slice() else {
                    return err(t.span(), self.file(), "unsupported type");
                };
                let seg = tb.path.segments.last().expect("segment");
                if tb.path.segments.len() != 1
                    || !matches!(seg.ident.to_string().as_str(), "FnOnce" | "Fn" | "FnMut")
                    || tb.lifetimes.is_some()
                    || tb.maybe.is_some()
                {
                    return err(t.span(), self.file(), "unsupported type");
                }
                let syn::PathArguments::Parenthesized(a) = &seg.arguments else { return err(t.span(), self.file(), "unsupported type") };
                let ps = a.inputs.iter().map(|t| self.ty(&t.ty, self_ty)).collect::<R<Vec<_>>>()?;
                let ret = match &a.output {
                    ReturnType::Default => Ty::Unit,
                    ReturnType::Type(_, t) => self.ty(t, self_ty)?,
                };
                Ok(Ty::Fn(ps, Box::new(ret)))
            }
            _ => err(t.span(), self.file(), "unsupported type"),
        }
    }

    fn lean_ty(&self, t: &Ty) -> String {
        match t {
            Ty::U64 => "UInt64".into(),
            Ty::U8 => "UInt8".into(),
            Ty::U32 => "UInt32".into(),
            Ty::U16 => "UInt16".into(),
            Ty::I64 => "UInt64".into(),
            Ty::I32 => "UInt32".into(),
            Ty::Slice(_) => "Rust.Slice".into(),
            Ty::Vec(t) | Ty::Deque(t) => format!("(List {})", self.lean_ty(t)),
            Ty::Str => "(List UInt8)".into(),
            Ty::Owned(n) | Ty::Glue(n) => n.clone(),
            Ty::Ext("Instant") => "UInt64".into(),
            Ty::Ext(_) => "Nat".into(),
            Ty::Lock(t) | Ty::FGuard(_, _, t) => self.lean_ty(t),
            Ty::FieldPtr(..) => "UInt64".into(),
            Ty::Layout => "Rust.Layout".into(),
            Ty::Bool => "Bool".into(),
            Ty::Unit | Ty::Writer(_) => "Unit".into(),
            Ty::Tuple(ts) => format!("({})", ts.iter().map(|t| self.lean_ty(t)).collect::<Vec<_>>().join(" × ")),
            Ty::Adt(n) => n.clone(),
            Ty::Option(t) => format!("(Option {})", self.lean_ty(t)),
            Ty::Result(a, b) => format!("(Rust.Result {} {})", self.lean_ty(a), self.lean_ty(b)),
            Ty::Array(t, _) => format!("(Rust.Arr {})", self.lean_ty(t)),
            Ty::Guard(s) | Ty::SGuard(s) => self.static_ty(s).map(|t| self.lean_ty(t)).unwrap_or_else(|| "?".into()),
            Ty::Map(k, v) => format!("(List ({} × {}))", self.lean_ty(k), self.lean_ty(v)),
            Ty::Ptr(_) => "UInt64".into(),
            Ty::Obj(_) | Ty::Arc(_) => "UInt64".into(),
            Ty::Atomic(t) | Ty::Cell(t) => self.lean_ty(t),
            Ty::Param(n) => n.clone(),
            Ty::Fn(ps, r) => {
                let mut v: Vec<String> = ps.iter().map(|t| self.lean_ty(t)).collect();
                v.push("St".into());
                format!("({} → Rust.Out ({} × St))", v.join(" → "), self.lean_ty(r))
            }
            Ty::Infer => "_".into(),
        }
    }

    /// The object a type names (a path of one segment).
    fn object_name(&self, t: &Type) -> Option<String> {
        let Type::Path(p) = t else { return None };
        // `crate::sched::percpu::PerCpu` (in a unit with a writer of
        // `write!`): an object of the unit named by the path of its
        // module, a file of the unit.
        if !self.unit.fmt_writers.is_empty()
            && p.qself.is_none()
            && p.path.segments.len() > 1
            && p.path.segments.iter().all(|s| s.arguments.is_none())
        {
            let segs: Vec<String> = p.path.segments.iter().map(|s| s.ident.to_string()).collect();
            let (n, m) = segs.split_last().expect("segments");
            if self.unit_module(&self.resolve(&m.join("::"))) && self.objects.contains_key(n) {
                return Some(n.clone());
            }
            return None;
        }
        if p.qself.is_some() || p.path.segments.len() != 1 || !p.path.segments[0].arguments.is_none() {
            return None;
        }
        let n = p.path.segments[0].ident.to_string();
        self.all_objects.contains_key(&n).then_some(n)
    }

    fn static_ty(&self, s: &str) -> Option<&Ty> {
        self.statics.iter().find(|(n, _)| n == s).map(|(_, t)| t)
    }

    /// A constant expression (a `const` initializer, an array length, a
    /// `static` initializer): evaluated by rustc at compile time, which
    /// rejects overflow, so it is translated with Lean's (wrapping) `UInt64`
    /// operations and no outcome.
    fn const_expr(&self, e: &Expr) -> R<String> {
        Ok(self.const_val(e, None)?.0)
    }

    fn const_val(&self, e: &Expr, exp: Option<&Ty>) -> R<(String, Ty)> {
        self.const_val_self(e, exp, None)
    }

    fn const_val_self(&self, e: &Expr, exp: Option<&Ty>, self_ty: Option<&str>) -> R<(String, Ty)> {
        let f = self.file();
        match e {
            // A string literal (in a unit with a writer of `write!`): its
            // UTF-8 bytes.
            Expr::Lit(syn::ExprLit { lit: Lit::Str(l), .. }) if !self.unit.fmt_writers.is_empty() => {
                Ok((bytes_list(l.value().as_bytes()), Ty::Str))
            }
            Expr::Lit(l) => lit(&l.lit, exp, f),
            Expr::Paren(p) => self.const_val_self(&p.expr, exp, self_ty),
            Expr::Group(g) => self.const_val_self(&g.expr, exp, self_ty),
            Expr::Cast(c) => {
                let to = self.ty(&c.ty, self_ty)?;
                // `Enum::Variant as u8` with an explicit discriminant.
                if let Some(p) = path_string(&c.expr)
                    && let Some(&d) = self.discr.get(&p)
                {
                    let (max, lt) = match to {
                        Ty::U8 => (0xff, "UInt8"),
                        Ty::U64 => (u64::MAX as u128, "UInt64"),
                        _ => return err(e.span(), f, "unsupported cast in a constant"),
                    };
                    if d > max {
                        return err(e.span(), f, "discriminant out of range");
                    }
                    return Ok((format!("({d} : {lt})"), to));
                }
                let (v, from) = self.const_val_self(&c.expr, None, self_ty)?;
                match (&from, &to) {
                    (Ty::U64, Ty::U64) => Ok((v, to)),
                    (Ty::U8, Ty::U64) => Ok((format!("(Rust.u8ToU64 {})", paren(&v)), to)),
                    (Ty::U64, Ty::U8) => Ok((format!("(Rust.u64ToU8 {})", paren(&v)), to)),
                    _ => err(e.span(), f, "unsupported cast in a constant"),
                }
            }
            Expr::Array(a) => {
                let elem = match exp {
                    Some(Ty::Array(t, _)) => Some((**t).clone()),
                    _ => None,
                };
                let mut vs = Vec::new();
                let mut ety = elem.clone();
                for x in &a.elems {
                    let (v, t) = self.const_val_self(x, elem.as_ref(), self_ty)?;
                    vs.push(v);
                    ety = Some(t);
                }
                let Some(ety) = ety else { return err(e.span(), f, "empty array") };
                let d = match ety {
                    Ty::U64 => "(0 : UInt64)",
                    Ty::U8 => "(0 : UInt8)",
                    Ty::Str if !self.unit.fmt_writers.is_empty() => "([] : List UInt8)",
                    _ => return err(e.span(), f, "unsupported array element"),
                };
                Ok((format!("(Rust.Arr.ofList {d} [{}])", vs.join(", ")), Ty::Array(Box::new(ety), format!("({} : UInt64)", a.elems.len()))))
            }
            // `u64::MAX`, `usize::MAX`.
            Expr::Path(p)
                if p.qself.is_none()
                    && p.path.segments.len() == 2
                    && ["u64", "usize"].contains(&p.path.segments[0].ident.to_string().as_str())
                    && p.path.segments[1].ident == "MAX" =>
            {
                Ok((format!("({} : UInt64)", u64::MAX), Ty::U64))
            }
            Expr::Path(p) if p.qself.is_none() && p.path.segments.len() == 1 => {
                let n = p.path.segments[0].ident.to_string();
                if let Some(t) = self.consts.get(&n) {
                    Ok((format!("({} c)", lean_ident(&n)), t.clone()))
                } else if let Some(t) = self.extern_consts.get(&n) {
                    Ok((format!("c.{}", lean_ident(&n)), t.clone()))
                } else if let Some(DepItem::Const(t, ty)) = self.dep_item(&n) {
                    Ok((t.clone(), ty.clone()))
                } else {
                    err(e.span(), f, format!("`{n}` is not a constant"))
                }
            }
            Expr::Binary(b) => {
                let (l, lt) = self.const_val(&b.left, exp)?;
                let (r, _) = self.const_val(&b.right, Some(&lt))?;
                let op = match b.op {
                    BinOp::Add(_) => "+",
                    BinOp::Sub(_) => "-",
                    BinOp::Mul(_) => "*",
                    BinOp::Div(_) => "/",
                    BinOp::Rem(_) => "%",
                    BinOp::BitAnd(_) => "&&&",
                    BinOp::BitOr(_) => "|||",
                    BinOp::BitXor(_) => "^^^",
                    BinOp::Shl(_) => "<<<",
                    BinOp::Shr(_) => ">>>",
                    _ => return err(e.span(), f, "unsupported operator in a constant"),
                };
                Ok((format!("({l} {op} {r})"), lt))
            }
            // `T::new(args)` for a `const fn` of `const_ctors`: its struct
            // expression, with the arguments for the parameters.
            Expr::Call(call)
                if let Some(p) = path_string(&call.func)
                    && let Some((ps, es)) = self.const_ctors.get(&p).cloned() =>
            {
                let tname = p.split_once("::").map(|(t, _)| t.to_string()).unwrap_or_default();
                if es.rest.is_some() || ps.len() != call.args.len() {
                    return err(e.span(), f, "unsupported constructor in a constant");
                }
                let fields = self.structs.get(&tname).ok_or_else(|| format!("{f}: unknown struct `{tname}`"))?.clone();
                let mut parts = Vec::new();
                for fv in &es.fields {
                    let Member::Named(id) = &fv.member else { return err(fv.span(), f, "unnamed field") };
                    let fty = fields.iter().find(|(n, _)| id == n).map(|(_, t)| t.clone());
                    let v = match path_string(&fv.expr).and_then(|n| ps.iter().position(|q| *q == n)) {
                        Some(i) => self.const_val_self(&call.args[i], fty.as_ref(), self_ty)?.0,
                        None => self.const_val_self(&fv.expr, fty.as_ref(), Some(&tname))?.0,
                    };
                    parts.push(format!("{} := {v}", lean_ident(&id.to_string())));
                }
                Ok((format!("({{ {} }} : {tname})", parts.join(", ")), Ty::Adt(tname)))
            }
            // `Vec::new()`: the empty list.
            Expr::Call(call)
                if call.args.is_empty()
                    && path_string(&call.func).as_deref() == Some("Vec::new")
                    && self.is_std("Vec", "alloc::vec::Vec")
                    && matches!(exp, Some(Ty::Vec(_))) =>
            {
                Ok(("[]".into(), exp.cloned().expect("type")))
            }
            // `BTreeMap::new()` (in the `os` crate): the empty map.
            Expr::Call(call)
                if call.args.is_empty()
                    && path_string(&call.func).as_deref() == Some("BTreeMap::new")
                    && self.is_std("BTreeMap", "alloc::collections::BTreeMap")
                    && matches!(exp, Some(Ty::Map(..))) =>
            {
                Ok((format!("({} : {})", "[]", self.lean_ty(exp.expect("type"))), exp.cloned().expect("type")))
            }
            // `S(a, ..)` for a tuple struct `S` of the unit (in a unit of
            // several files): its fields `f0`, ...
            Expr::Call(call)
                if self.multi
                    && let Some(mut name) = path_string(&call.func)
                    && (name == "Self" || !name.contains("::"))
                    && {
                        if name == "Self"
                            && let Some(t) = self_ty
                        {
                            name = t.to_string();
                        }
                        self.structs.get(&name).is_some_and(|fs| fs.len() == call.args.len() && fs.iter().enumerate().all(|(i, (n, _))| *n == format!("f{i}")))
                    } =>
            {
                let name = if name == "Self" { self_ty.unwrap_or_default().to_string() } else { name };
                let fields = self.structs[&name].clone();
                let mut parts = Vec::new();
                for (a, (n, t)) in call.args.iter().zip(&fields) {
                    let (v, vt) = self.const_val_self(a, Some(t), self_ty)?;
                    if vt != *t {
                        return err(a.span(), f, "a field of another type");
                    }
                    parts.push(format!("{n} := {v}"));
                }
                Ok((format!("({{ {} }} : {name})", parts.join(", ")), Ty::Adt(name)))
            }
            Expr::MethodCall(m) if m.method == "div_ceil" && m.args.len() == 1 => {
                let (a, t) = self.const_val(&m.receiver, exp)?;
                let (b, _) = self.const_val(&m.args[0], Some(&t))?;
                Ok((format!("(Rust.constDivCeil {a} {b})"), t))
            }
            Expr::Repeat(r) => {
                let elem = match exp {
                    Some(Ty::Array(t, _)) => Some((**t).clone()),
                    _ => None,
                };
                let (v, t) = self.const_val(&r.expr, elem.as_ref())?;
                let len = self.const_expr(&r.len)?;
                Ok((format!("(Rust.Arr.repeat {v})"), Ty::Array(Box::new(t), len)))
            }
            Expr::Struct(s) if s.rest.is_none() && s.path.segments.len() == 1 => {
                let mut name = s.path.segments[0].ident.to_string();
                if name == "Self"
                    && let Some(t) = self_ty
                {
                    name = t.to_string();
                }
                let fields = self.structs.get(&name).ok_or_else(|| format!("{f}: unknown struct `{name}`"))?.clone();
                let mut parts = Vec::new();
                for fv in &s.fields {
                    let Member::Named(id) = &fv.member else { return err(fv.span(), f, "unnamed field") };
                    let fty = fields.iter().find(|(n, _)| id == n).map(|(_, t)| t.clone());
                    let (v, _) = self.const_val_self(&fv.expr, fty.as_ref(), self_ty)?;
                    parts.push(format!("{} := {v}", lean_ident(&id.to_string())));
                }
                Ok((format!("({{ {} }} : {name})", parts.join(", ")), Ty::Adt(name)))
            }
            _ => err(e.span(), f, "unsupported constant expression"),
        }
    }

    fn item(&mut self, item: &Item, out: &mut String) -> R<()> {
        let f = self.file().to_string();
        if !self.unit.only.is_empty() && !self.multi {
            // Only the listed items (and the objects) are translated.
            let name = match item {
                Item::Const(c) => Some(c.ident.to_string()),
                Item::Struct(s) => Some(s.ident.to_string()),
                Item::Enum(e) => Some(e.ident.to_string()),
                Item::Static(s) => Some(s.ident.to_string()),
                Item::Type(t) => Some(t.ident.to_string()),
                Item::Fn(func) => Some(func.sig.ident.to_string()),
                _ => None,
            };
            match (item, name) {
                (Item::Struct(s), _) if self.objects.contains_key(&s.ident.to_string()) => {}
                (Item::Fn(func), _) if self.unit.opaque.iter().any(|o| func.sig.ident == o.name) => {}
                (Item::Impl(i), _) => {
                    // An impl is looked at if one of its methods is listed.
                    let tname = match &*i.self_ty {
                        Type::Path(p) => p.path.segments.last().map(|s| s.ident.to_string()).unwrap_or_default(),
                        _ => String::new(),
                    };
                    let listed = i.items.iter().any(|it| {
                        matches!(it, ImplItem::Fn(m) if self.unit.only.contains(&format!("{tname}::{}", m.sig.ident).as_str()))
                    });
                    if !listed {
                        return Ok(());
                    }
                }
                (_, Some(n)) if self.unit.only.contains(&n.as_str()) => self.seen.push(n),
                _ => return Ok(()),
            }
        }
        match item {
            Item::Use(_) => Ok(()),
            Item::Mod(md) if !self.unit.mutex_type.is_empty() => self.inline_mod(md, out),
            Item::Type(t) => {
                check_attrs(&t.attrs, &f)?;
                if !t.generics.params.is_empty() {
                    return err(t.span(), &f, "generic type alias");
                }
                let ty = self.ty(&t.ty, None)?;
                let name = t.ident.to_string();
                let a = line_of(t.type_token.span);
                let _ = writeln!(out, "/-! {}: `type {name}` is `{}` (the translation uses the type itself). -/\n", self.lines(a, a), self.lean_ty(&ty));
                self.aliases.insert(name, ty);
                Ok(())
            }
            Item::Const(c) => {
                check_attrs(&c.attrs, &f)?;
                let ty = self.ty(&c.ty, None)?;
                let name = c.ident.to_string();
                let v = self.const_val(&c.expr, Some(&ty))?.0;
                let (a, b) = (line_of(c.const_token.span), line_of(c.semi_token.span));
                let _ = writeln!(out, "/-- {}: `const {name}`. -/", self.lines(a, b));
                let _ = writeln!(out, "def {} (c : Ctx) : {} := {v}\n", lean_ident(&name), self.lean_ty(&ty));
                self.consts.insert(name, ty);
                Ok(())
            }
            Item::Struct(s) => {
                check_attrs_with(&s.attrs, &f, &["repr"])?;
                if !s.generics.params.is_empty() {
                    return err(s.span(), &f, "generic struct");
                }
                let name = s.ident.to_string();
                if !self.unit.mutex_type.is_empty() && derives(&s.attrs, "Default") {
                    self.default_structs.push(name.clone());
                }
                if let Some(fields) = self.objects.get(&name) {
                    let (a, b) = (line_of(s.struct_token.span), line_of(s.span()).max(match &s.fields {
                        Fields::Named(fs) => line_of(fs.brace_token.span.close()),
                        _ => line_of(s.struct_token.span),
                    }));
                    let fs: Vec<String> = fields.iter().map(|(n, _)| format!("`{n}` (`St.{name}_{n}`)")).collect();
                    let _ = writeln!(
                        out,
                        "/-! {}: `struct {name}` is an object: a value is its address, and the\nfields translated code uses are fields of the state, by address: {}. -/\n",
                        self.lines(a, b),
                        fs.join(", ")
                    );
                    return Ok(());
                }
                if s.attrs.iter().any(|a| a.path().is_ident("repr") && a.meta.require_list().is_ok_and(|l| l.tokens.to_string().split(',').any(|t| t.trim() == "C"))) {
                    self.repr_c.push(name.clone());
                }
                if let Fields::Unnamed(fs) = &s.fields {
                    // Only as a type (of a `static mut`): its fields `f0`, ...
                    // are never accessed by translated code.
                    self.structs.insert(name.clone(), vec![]);
                    let mut fields = Vec::new();
                    for (i, fld) in fs.unnamed.iter().enumerate() {
                        fields.push((format!("f{i}"), self.ty(&fld.ty, None)?));
                    }
                    let a = line_of(s.struct_token.span);
                    let _ = writeln!(out, "/-- {}: `struct {name}` (a tuple struct; field `i` is `f<i>`). -/", self.lines(a, a));
                    let _ = writeln!(out, "structure {name} where");
                    for (n, t) in &fields {
                        let _ = writeln!(out, "  {n} : {}", self.lean_ty(t));
                    }
                    out.push('\n');
                    self.structs.insert(name, fields);
                    return Ok(());
                }
                let Fields::Named(fs) = &s.fields else { return err(s.span(), &f, "only structs with named fields") };
                if self.multi && derives(&s.attrs, "Copy") {
                    self.copy_structs.push(name.clone());
                }
                // Register the name first: a field may not mention it, but
                // `ty` needs to know it is a struct.
                self.structs.insert(name.clone(), vec![]);
                let mut fields = Vec::new();
                for fld in &fs.named {
                    let id = fld.ident.as_ref().expect("named").to_string();
                    fields.push((id, self.ty(&fld.ty, None)?));
                }
                // A struct holding a value with drop glue has drop glue too.
                if fields.iter().any(|(_, t)| matches!(t, Ty::Adt(n) if self.drops.contains(n))) {
                    self.drops.push(name.clone());
                }
                let (a, b) = (line_of(s.struct_token.span), line_of(fs.brace_token.span.close()));
                let _ = writeln!(out, "/-- {}: `struct {name}`. -/", self.lines(a, b));
                let _ = writeln!(out, "structure {name} where");
                for (n, t) in &fields {
                    let _ = writeln!(out, "  {} : {}", lean_ident(n), self.lean_ty(t));
                }
                out.push('\n');
                self.structs.insert(name, fields);
                Ok(())
            }
            Item::Enum(e) => {
                // `repr(u8)` fixes the discriminants' type: they are only
                // used through `as` casts in constants.
                check_attrs_with(&e.attrs, &f, &["repr"])?;
                let name = e.ident.to_string();
                // Lifetimes (in the `os` crate: `Image<'a>`) are not types.
                if !e.generics.params.is_empty()
                    && (self.unit.mutex_type.is_empty() || e.generics.params.iter().any(|g| !matches!(g, syn::GenericParam::Lifetime(_))))
                {
                    return err(e.span(), &f, "generic enum");
                }
                let mut vs = Vec::new();
                // Variants with fields (`Other(u32)`): in a unit of several
                // files, of plain integer and `bool` types, without
                // discriminants.
                let mut payloads: Vec<Vec<Ty>> = Vec::new();
                for v in &e.variants {
                    let mut tys = Vec::new();
                    match &v.fields {
                        Fields::Unit => {}
                        Fields::Unnamed(fs) if self.multi && v.discriminant.is_none() => {
                            for fld in &fs.unnamed {
                                // An `Arc` field (in the `os` crate): the
                                // address; the enum is then only borrowed.
                                if !self.unit.mutex_type.is_empty()
                                    && let Type::Path(tp) = &fld.ty
                                    && tp.qself.is_none()
                                    && tp.path.segments.len() == 1
                                    && self.is_std(&tp.path.segments[0].ident.to_string(), "alloc::sync::Arc")
                                {
                                    if !self.opaque_drop(&name) {
                                        self.borrow_enums.push(name.clone());
                                    }
                                    tys.push(Ty::U64);
                                    continue;
                                }
                                let t = self.ty(&fld.ty, None)?;
                                if !matches!(t, Ty::U64 | Ty::U32 | Ty::U8 | Ty::Bool)
                                    && !(!self.unit.mutex_type.is_empty() && matches!(t, Ty::I64 | Ty::I32 | Ty::U16 | Ty::Str | Ty::Slice(false)))
                                {
                                    return err(fld.span(), &f, "a variant's field must be an integer or a `bool`");
                                }
                                tys.push(t);
                            }
                        }
                        // In the `os` crate, a variant with named fields
                        // (`Exception { esr: u64, far: u64 }`): integers,
                        // `bool`s and enums of the unit, in declaration order
                        // (`E::V { a, b }` patterns name them).
                        Fields::Named(fs) if self.multi && !self.unit.mutex_type.is_empty() && v.discriminant.is_none() => {
                            let mut names = Vec::new();
                            for fld in &fs.named {
                                let t = self.ty(&fld.ty, None)?;
                                let ok = matches!(t, Ty::U64 | Ty::U32 | Ty::U16 | Ty::U8 | Ty::Bool | Ty::I64 | Ty::I32)
                                    || matches!(&t, Ty::Adt(n) if self.enums.contains_key(n));
                                if !ok {
                                    return err(fld.span(), &f, "a variant's field must be an integer, a `bool` or an enum of the unit");
                                }
                                names.push(fld.ident.as_ref().map(|i| i.to_string()).unwrap_or_default());
                                tys.push(t);
                            }
                            self.variant_names.insert(format!("{name}::{}", v.ident), names);
                        }
                        _ => return err(v.span(), &f, "only enums of unit variants (and, in a unit of several files, of variants with integer fields)"),
                    }
                    if !self.unit.mutex_type.is_empty() && v.attrs.iter().any(|a| a.path().is_ident("default")) {
                        self.enum_defaults.insert(name.clone(), v.ident.to_string());
                    }
                    if let Some((_, d)) = &v.discriminant {
                        let Some(n) = int_lit(d) else { return err(v.span(), &f, "a discriminant must be a literal") };
                        self.discr.insert(format!("{name}::{}", v.ident), n);
                    }
                    if !tys.is_empty() {
                        self.variant_fields.insert(format!("{name}::{}", v.ident), tys.clone());
                    }
                    vs.push(v.ident.to_string());
                    payloads.push(tys);
                }
                let (a, b) = (line_of(e.enum_token.span), line_of(e.brace_token.span.close()));
                let _ = writeln!(out, "/-- {}: `enum {name}`. -/", self.lines(a, b));
                let _ = writeln!(out, "inductive {name} where");
                for (v, tys) in vs.iter().zip(&payloads) {
                    let args: String = tys.iter().enumerate().map(|(i, t)| format!(" (f{i} : {})", self.lean_ty(t))).collect();
                    let _ = writeln!(out, "  | {}{args}", lean_ident(v));
                }
                out.push('\n');
                self.enums.insert(name, vs);
                Ok(())
            }
            Item::Static(s) => {
                if matches!(s.mutability, syn::StaticMutability::Mut(_)) {
                    // Raw memory at `c.NAME` (`scan_static_muts`).
                    let name = s.ident.to_string();
                    let a = line_of(s.static_token.span);
                    let _ = writeln!(
                        out,
                        "/-! {}: `static mut {name}` is raw memory at `c.{name}`, reached only\nthrough `addr_of!`/`addr_of_mut!`; its initializer is not translated. -/\n",
                        self.lines(a, line_of(s.semi_token.span))
                    );
                    return Ok(());
                }
                check_attrs(&s.attrs, &f)?;
                let name = s.ident.to_string();
                let a = line_of(s.static_token.span);
                if self.object_statics.iter().any(|(n, _)| *n == name) {
                    let _ = writeln!(
                        out,
                        "/-! {}: `static {name}` holds objects: its address (an array of addresses for an array) is\n`c.{name}`; its initializer is not translated. -/\n",
                        self.lines(a, line_of(s.semi_token.span))
                    );
                    return Ok(());
                }
                // `static NAME: AtomicT = AtomicT::new(v);`: the field `St.NAME`.
                if self.multi
                    && let Ok(Ty::Atomic(inner)) = self.object_field_ty(&s.ty)
                {
                    let Expr::Call(call) = &*s.expr else { return err(s.expr.span(), &f, "expected `Atomic::new(..)`") };
                    if !path_string(&call.func).is_some_and(|p| p.ends_with("::new")) || call.args.len() != 1 {
                        return err(call.span(), &f, "expected `Atomic::new(..)`");
                    }
                    let v = self.const_val(&call.args[0], Some(&inner))?.0;
                    let _ = writeln!(
                        out,
                        "/-- {}: the initial value of `static {name}` (an atomic; its value is the field `St.{name}`). -/",
                        self.lines(a, line_of(s.semi_token.span))
                    );
                    let _ = writeln!(out, "def {name}.init (c : Ctx) : {} := {v}\n", self.lean_ty(&inner));
                    self.atomic_statics.push((name, *inner));
                    return Ok(());
                }
                // `static NAME: T = init;` for a struct `T` of the unit whose
                // fields are plain integers and `bool`s (no interior
                // mutability: the value never changes): a constant.
                if self.multi
                    && let Ok(Ty::Adt(tn)) = self.ty(&s.ty, None)
                    && let Some(fs) = self.structs.get(&tn)
                    && fs.iter().all(|(_, t)| matches!(t, Ty::U64 | Ty::U8 | Ty::U32 | Ty::Bool))
                {
                    let ty = Ty::Adt(tn);
                    let v = self.const_val(&s.expr, Some(&ty))?.0;
                    let _ = writeln!(
                        out,
                        "/-- {}: `static {name}`, a value of plain fields that never changes. -/",
                        self.lines(a, line_of(s.semi_token.span))
                    );
                    let _ = writeln!(out, "def {} (c : Ctx) : {} := {v}\n", lean_ident(&name), self.lean_ty(&ty));
                    self.consts.insert(name, ty);
                    return Ok(());
                }
                // `static NAME: WaitQueue = WaitQueue::new();` (in the `os`
                // crate): waits on it are `Rust.waitUntil`.
                if let Some(r) = self.wait_queue_static(s, out) {
                    return r;
                }
                // `static NAME: Lock<T> = Lock::new(init);`
                let inner = lock_inner(&s.ty, self.unit.lock_type)
                    .filter(|_| self.lock_imported)
                    .ok_or_else(|| format!("{f}:{}: a static must be a `{}`", line_of(s.span()), self.unit.lock_type))?;
                let ty = self.ty(inner, None)?;
                let Expr::Call(call) = &*s.expr else { return err(s.expr.span(), &f, "expected `Lock::new(..)`") };
                let lock_name = self.unit.lock_type.rsplit("::").next().unwrap_or("");
                if path_string(&call.func).as_deref() != Some(&format!("{lock_name}::new")) || call.args.len() != 1 {
                    return err(call.span(), &f, "expected `Lock::new(..)`");
                }
                let v = self.const_val(&call.args[0], Some(&ty))?.0;
                let name = s.ident.to_string();
                let (a, b) = (line_of(s.static_token.span), line_of(s.semi_token.span));
                let _ = writeln!(
                    out,
                    "/-- {}: the initial value of `static {name}` (a `{lock_name}`; its contents are the\nfield `St.{name}`). -/",
                    self.lines(a, b)
                );
                let _ = writeln!(out, "def {name}.init (c : Ctx) : {} := {v}\n", self.lean_ty(&ty));
                self.statics.push((name, ty));
                Ok(())
            }
            Item::Impl(i) => {
                check_attrs(&i.attrs, &f)?;
                // Inherent impls, and `impl Drop` (its `drop` is translated
                // as a method; no translated code drops a value of the type,
                // see `Fcx::check_no_drop`).
                let is_drop = match &i.trait_ {
                    None => false,
                    Some((p, _)) if p.is_ident("Drop") && i.unsafety.is_none() => true,
                    Some(_) => return err(i.span(), &f, "only inherent impls and `impl Drop`"),
                };
                if !i.generics.params.is_empty() {
                    return err(i.span(), &f, "generic impl");
                }
                let Type::Path(p) = &*i.self_ty else { return err(i.span(), &f, "impl of a non-path type") };
                let tname = p.path.segments.last().expect("segment").ident.to_string();
                if !self.structs.contains_key(&tname) {
                    return err(i.span(), &f, format!("impl of `{tname}`, not a struct of this file"));
                }
                if is_drop {
                    if i.items.len() != 1
                        || !matches!(&i.items[0], ImplItem::Fn(m) if m.sig.ident == "drop")
                    {
                        return err(i.span(), &f, "`impl Drop` must consist of `fn drop(&mut self)`");
                    }
                    self.drops.push(tname.clone());
                }
                for it in &i.items {
                    match it {
                        ImplItem::Fn(m) => {
                            check_attrs_with(&m.attrs, &f, &["inline"])?;
                            if let Some(r) = self.skipped(&format!("{tname}::{}", m.sig.ident)) {
                                self.skip_note(&format!("{tname}::{}", m.sig.ident), r, &m.sig, &m.block, out);
                                continue;
                            }
                            self.function(Some(&tname), &m.sig, &m.block, out)?;
                        }
                        ImplItem::Const(c) if !is_drop => {
                            check_attrs(&c.attrs, &f)?;
                            let ty = self.ty(&c.ty, Some(&tname))?;
                            let name = c.ident.to_string();
                            let v = self.const_val_self(&c.expr, Some(&ty), Some(&tname))?.0;
                            let (a, b) = (line_of(c.const_token.span), line_of(c.semi_token.span));
                            let _ = writeln!(out, "/-- {}: `const {tname}::{name}`. -/", self.lines(a, b));
                            let _ = writeln!(out, "def {tname}.{} (c : Ctx) : {} := {v}\n", lean_ident(&name), self.lean_ty(&ty));
                            self.assoc_consts.insert(format!("{tname}::{name}"), ty);
                        }
                        _ => return err(it.span(), &f, "only methods and constants in impls"),
                    }
                }
                Ok(())
            }
            Item::Fn(func) => {
                check_attrs_with(&func.attrs, &f, &["inline"])?;
                if let Some(o) = self.unit.opaque.iter().find(|o| func.sig.ident == o.name) {
                    return self.opaque_fn(o, &func.sig, &func.block, out);
                }
                if let Some(r) = self.skipped(&func.sig.ident.to_string()) {
                    self.skip_note(&func.sig.ident.to_string(), r, &func.sig, &func.block, out);
                    return Ok(());
                }
                self.function(None, &func.sig, &func.block, out)
            }
            _ => err(item.span(), &f, "unsupported item"),
        }
    }

    fn emit_ctx(&mut self, out: &mut String, boards: &[(&Board, String)]) -> R<()> {
        let mut names: Vec<(&String, &Ty)> = self.extern_consts.iter().collect();
        names.sort_by_key(|(n, _)| self.unit.extern_consts.iter().position(|c| c.path.ends_with(&format!("::{n}"))));
        out.push_str(
            "/-- What the translated code depends on besides its own items: whether\narithmetic overflow panics or wraps (the build profile), and the constants\nit imports, whose values depend on the board. -/\n",
        );
        out.push_str("structure Ctx where\n  ov : Rust.Overflow\n");
        for (n, t) in &names {
            let _ = writeln!(out, "  {} : {}", lean_ident(n), self.lean_ty(t));
        }
        for (n, ty, lines) in &self.static_muts {
            let t = match ty {
                Type::Path(p) => p.path.segments.last().map(|s| s.ident.to_string()).unwrap_or_default(),
                _ => "?".to_string(),
            };
            let _ = writeln!(out, "  /-- The address of `static mut {n}: {t}` ({lines}). -/\n  {} : UInt64", lean_ident(n));
        }
        for (n, t) in &self.object_statics {
            match t {
                Ty::Array(_, len) => {
                    let _ = writeln!(out, "  /-- The addresses of the elements of `static {n}` (an array of `{len}` objects). -/\n  {} : Rust.Arr UInt64", lean_ident(n));
                }
                _ => {
                    let _ = writeln!(out, "  /-- The address of `static {n}` (an object). -/\n  {} : UInt64", lean_ident(n));
                }
            }
        }
        for r in self.unit.sys_regs {
            let _ = writeln!(out, "  /-- The value of `{}` (read with `mrs`; fixed for the run). -/\n  {} : UInt64", r.reg.to_uppercase(), r.field);
        }
        for d in &self.deps {
            let _ = writeln!(out, "  /-- The context of `{}` (`{}::`). -/\n  {} : {}.Ctx", d.module, d.alias, d.field, d.namespace);
        }
        out.push('\n');
        if !boards.is_empty() && (!self.static_muts.is_empty() || !self.deps.is_empty() || !self.unit.sys_regs.is_empty()) {
            return Err(format!("{}: boards with `static mut`s, dependencies or system registers are not supported", self.file()));
        }
        for (b, text) in boards {
            let file = syn::parse_file(text).map_err(|e| format!("{}: {e}", b.file))?;
            let module = file
                .items
                .iter()
                .find_map(|i| match i {
                    Item::Mod(m) if m.ident == b.module => m.content.as_ref(),
                    _ => None,
                })
                .ok_or_else(|| format!("{}: no inline module `{}`", b.file, b.module))?;
            let mut fields = vec!["ov := ov".to_string()];
            let mut cites = Vec::new();
            for (n, t) in &names {
                let c = module
                    .1
                    .iter()
                    .find_map(|i| match i {
                        Item::Const(c) if c.ident == n.as_str() => Some(c),
                        _ => None,
                    })
                    .ok_or_else(|| format!("{}: no `const {n}` in `mod {}`", b.file, b.module))?;
                if self.ty(&c.ty, None)? != **t {
                    return Err(format!("{}: `{n}` has another type", b.file));
                }
                let (v, _) = lit_expr(&c.expr, Some(t), b.file)?;
                fields.push(format!("{} := {v}", lean_ident(n)));
                cites.push(format!("`{n}` at `{}:{}`", b.file, line_of(c.const_token.span)));
            }
            let _ = writeln!(out, "/-- The board `{}`: {}. -/", b.name, cites.join(", "));
            let _ = writeln!(out, "def Ctx.{} (ov : Rust.Overflow) : Ctx := {{ {} }}\n", b.name, fields.join(", "));
        }
        Ok(())
    }

    fn emit_state(&mut self, out: &mut String) {
        let asm = self.state_has_asm();
        let daif = self.state_has_daif();
        if self.deps.is_empty() && !asm && self.objects.is_empty() {
            out.push_str("/-- The state translated functions read and write: the contents of each\n`static` (accessed only under its lock) and raw memory. -/\n");
        } else {
            out.push_str("/-- The state translated functions read and write: the contents of each\n`static` (accessed only under its lock)");
            if !self.objects.is_empty() {
                out.push_str(", the modelled fields of the objects");
            }
            out.push_str(", the `static`s of the units this\none calls, raw memory");
            if asm {
                out.push_str(", and the log of the `asm!` instructions executed, oldest\nfirst (`Rust.Arm.run` gives their meaning in the ARM64 model)");
            }
            if daif {
                out.push_str("; `daif` is the value `mrs Xt, daif` reads");
            }
            if self.unit.heap {
                out.push_str("; `heap` is the kernel heap (`Rust.Heap`)");
            }
            if self.stack_bufs {
                out.push_str("; `stack` gives the addresses of the byte arrays put on the stack (`Rust.Stack`)");
            }
            if !self.unit.mutex_type.is_empty() {
                out.push_str("; `bufs` gives the addresses of the byte buffers on the heap and of the byte values borrowed as slices (`Rust.Bufs`)");
            }
            if self.uses_objs {
                out.push_str("; `objs` gives the addresses of the objects `Arc::new` allocates (`Rust.Objs`)");
            }
            if self.uses_waits {
                out.push_str("; `waits` bounds how often a wait on a wait queue blocks (`Rust.waitUntil`)");
            }
            if self.uses_iters {
                out.push_str("; `iters` bounds how many iterations a thread's run loop makes (`Rust.loopFuel`)");
            }
            if self.state_has_dev() {
                out.push_str("; `dev` is the devices (`Rust.Dev`: the values device reads return, and the log of MMIO accesses)");
            }
            if !self.unit.arcs.is_empty() {
                out.push_str("; `<T>_strong` are the strong counts of the `Arc<T>`s");
            }
            out.push_str(". -/\n");
        }
        out.push_str("structure St where\n");
        let fields = self.state_fields();
        for (n, t) in &fields {
            let _ = writeln!(out, "  {n} : {t}");
        }
        out.push_str("  mem : Rust.Mem\n");
        if asm {
            out.push_str("  asm : List Rust.Arm.Insn\n");
        }
        if daif {
            out.push_str("  daif : UInt64\n");
        }
        if self.unit.heap {
            out.push_str("  heap : Rust.Heap\n");
        }
        if self.stack_bufs {
            out.push_str("  stack : Rust.Stack\n");
        }
        if !self.unit.mutex_type.is_empty() {
            out.push_str("  bufs : Rust.Bufs\n");
        }
        if self.uses_objs {
            out.push_str("  objs : Rust.Objs\n");
        }
        if self.uses_waits {
            out.push_str("  waits : Nat\n");
        }
        if self.uses_iters {
            out.push_str("  iters : Nat\n");
        }
        let dev = self.state_has_dev();
        if dev {
            out.push_str("  dev : Rust.Dev\n");
        }
        out.push('\n');
        // The initial state is defined when it is determined by the
        // `static`s' initializers.
        if self.all_objects.is_empty() && !daif && !dev && !self.unit.heap {
            let _ = writeln!(out, "/-- The state before any translated function runs. -/");
            let mut inits: Vec<String> = self.statics.iter().map(|(n, _)| format!("{n} := {n}.init c")).collect();
            for d in &self.deps {
                for (n, _) in &d.statics {
                    inits.push(format!("{n} := {}.{n}.init c.{}", d.namespace, d.field));
                }
            }
            inits.push("mem := mem".into());
            if asm {
                inits.push("asm := []".into());
            }
            let _ = writeln!(out, "def St.init (c : Ctx) (mem : Rust.Mem) : St := {{ {} }}\n", inits.join(", "));
        }
        self.state_emitted = true;
        self.emit_glue(out);
        out.push_str(&std::mem::take(&mut self.pending));
    }

    /// The `St` of a dependency built from this unit's state `st`.
    fn dep_state(&self, d: &DepInfo, st: &str) -> String {
        let mut fs: Vec<String> = d.statics.iter().map(|(n, _)| format!("{n} := {st}.{n}")).collect();
        fs.push(format!("mem := {st}.mem"));
        if d.asm {
            fs.push(format!("asm := {st}.asm"));
        }
        if d.daif {
            fs.push(format!("daif := {st}.daif"));
        }
        if d.dev {
            fs.push(format!("dev := {st}.dev"));
        }
        format!("({{ {} }} : {}.St)", fs.join(", "), d.namespace)
    }

    /// This unit's state `st` updated with a dependency's state `r`.
    fn dep_writeback(&self, d: &DepInfo, st: &str, r: &str) -> String {
        let mut fs: Vec<String> = d.statics.iter().map(|(n, _)| format!("{n} := {r}.{n}")).collect();
        fs.push(format!("mem := {r}.mem"));
        if d.asm {
            fs.push(format!("asm := {r}.asm"));
        }
        if d.daif {
            fs.push(format!("daif := {r}.daif"));
        }
        if d.dev {
            fs.push(format!("dev := {r}.dev"));
        }
        format!("{{ {st} with {} }}", fs.join(", "))
    }

    /// An opaque function: its signature, for the parameter that stands
    /// for it.
    fn opaque_fn(&mut self, o: &Opaque, sig: &syn::Signature, block: &Block, out: &mut String) -> R<()> {
        let f = self.file().to_string();
        if !sig.generics.params.is_empty() || sig.asyncness.is_some() || sig.variadic.is_some() {
            return err(sig.span(), &f, "unsupported signature for an opaque function");
        }
        let mut params = Vec::new();
        for a in &sig.inputs {
            let FnArg::Typed(pt) = a else { return err(a.span(), &f, "an opaque function must not be a method") };
            let t = self.ty(&pt.ty, None)?;
            if matches!(t, Ty::Fn(..) | Ty::Param(_)) {
                return err(pt.span(), &f, "unsupported parameter for an opaque function");
            }
            params.push(t);
        }
        let ret = match &sig.output {
            ReturnType::Default => Ty::Unit,
            ReturnType::Type(_, t) => self.ty(t, None)?,
        };
        let mut lt: Vec<String> = params.iter().map(|t| self.lean_ty(t)).collect();
        lt.push("St".into());
        let lean_t = format!("{} → Rust.Out ({} × St)", lt.join(" → "), self.lean_ty(&ret));
        let name = sig.ident.to_string();
        let (a, b) = (line_of(sig.fn_token.span), line_of(block.brace_token.span.close()));
        let _ = writeln!(
            out,
            "/-! {}: `{name}` is not translated ({}); the functions calling it take it as\na parameter `{name} : {lean_t}`. -/\n",
            self.lines(a, b),
            o.reason
        );
        let unsafe_ = !matches!(sig.safety, syn::Safety::Default);
        self.opaques.insert(
            name.clone(),
            FnSig {
                lean: lean_ident(&name),
                ret,
                recv: Recv::None,
                stateful: true,
                has_externs: false,
                extern_ins: Vec::new(),
                opaques: vec![(lean_ident(&name), lean_t)],
                unsafe_,
                params,
                generics: vec![],
                opaque: true,
            },
        );
        Ok(())
    }

    fn skip_note(&mut self, name: &str, reason: &str, sig: &syn::Signature, block: &Block, out: &mut String) {
        let (a, b) = (line_of(sig.fn_token.span), line_of(block.brace_token.span.close()));
        let _ = writeln!(out, "/-! {}: `{name}` is not translated: {reason} -/\n", self.lines(a, b));
    }

    fn function(&mut self, self_ty: Option<&str>, sig: &syn::Signature, block: &Block, out: &mut String) -> R<()> {
        let f = self.file().to_string();
        // A `const fn` means the same at run time as a `fn`.
        // `extern "C"` changes the calling convention only.
        if sig.asyncness.is_some() || sig.variadic.is_some() {
            return err(sig.span(), &f, "unsupported function signature");
        }
        if let Some(abi) = &sig.abi
            && abi.name.as_ref().map(|n| n.value()) != Some("C".to_string())
        {
            return err(sig.span(), &f, "unsupported function signature");
        }
        // Type parameters without bounds, used only as the result of a
        // closure parameter and of the function.
        let mut generics = Vec::new();
        if sig.generics.where_clause.is_some() {
            return err(sig.span(), &f, "unsupported function signature");
        }
        for g in &sig.generics.params {
            match g {
                syn::GenericParam::Type(t) if t.bounds.is_empty() && t.default.is_none() && t.attrs.is_empty() => {
                    generics.push(t.ident.to_string());
                }
                _ => return err(sig.span(), &f, "unsupported function signature"),
            }
        }
        if !generics.is_empty() && self_ty.is_some() && self.unit.mutex_type.is_empty() {
            return err(sig.span(), &f, "generic method");
        }
        self.generics = generics.clone();
        // The body of an `unsafe fn` is an `unsafe` context (edition 2021).
        let unsafe_ = match sig.safety {
            syn::Safety::Default => false,
            syn::Safety::Unsafe(_) => true,
            _ => return err(sig.span(), &f, "unsupported function signature"),
        };
        let name = sig.ident.to_string();
        // A method named as a field of its struct (`fn asid(&self)`) would
        // clash with the field's projection: it gets a `_` suffix.
        let lean = match self_ty {
            Some(t) if self.structs.get(t).is_some_and(|fs| fs.iter().any(|(n, _)| *n == name)) => format!("{t}.{name}_"),
            Some(t) => format!("{t}.{}", lean_ident(&name)),
            None => lean_ident(&name),
        };
        let mut recv = Recv::None;
        let mut params: Vec<(String, Ty)> = Vec::new();
        // `x: &mut T`, the first parameter of a function without `self` (in
        // a unit of several files), for a struct `T` of the unit: state
        // passing, as `&mut self` (the function returns its final value).
        let mut mut_param: Option<(String, String)> = None;
        for (n, a) in sig.inputs.iter().enumerate() {
            if let FnArg::Typed(pt) = a
                && let Type::Reference(r) = &*pt.ty
                && r.mutability.is_some()
                && let Type::Path(tp) = &*r.elem
                && tp.qself.is_none()
                && tp.path.segments.len() == 1
                && tp.path.segments[0].arguments.is_none()
                && self.structs.contains_key(&tp.path.segments[0].ident.to_string())
            {
                let tname = tp.path.segments[0].ident.to_string();
                let Pat::Ident(pi) = &*pt.pat else { return err(pt.span(), &f, "only identifier parameters") };
                if !self.multi || self_ty.is_some() || n != 0 || self.objects.contains_key(&tname) {
                    return err(pt.span(), &f, "a `&mut` parameter other than the first of a function without `self`");
                }
                if pi.by_ref.is_some() || pi.subpat.is_some() || pi.mutability.is_some() {
                    return err(pt.span(), &f, "only plain identifier parameters");
                }
                mut_param = Some((pi.ident.to_string(), tname));
                recv = Recv::Mut;
                continue;
            }
            match a {
                FnArg::Receiver(r) => {
                    if n != 0 || self_ty.is_none() {
                        return err(r.span(), &f, "unexpected `self`");
                    }
                    if self_ty.is_some_and(|t| self.objects.contains_key(t))
                        && !matches!(&r.kind, syn::ReceiverKind::Reference(_, _, None))
                    {
                        return err(r.span(), &f, "a method of an object takes `&self`");
                    }
                    recv = match &r.kind {
                        syn::ReceiverKind::Reference(_, _, None) => Recv::Ref,
                        syn::ReceiverKind::Reference(_, _, Some(_)) => Recv::Mut,
                        // `self` of an enum of the unit (in the `os` crate; a
                        // `Copy` value): as `&self`.
                        syn::ReceiverKind::Value
                            if r.mutability.is_none()
                                && !self.unit.mutex_type.is_empty() && self_ty.is_some_and(|t| self.enums.contains_key(t)) =>
                        {
                            Recv::Ref
                        }
                        _ => return err(r.span(), &f, "only `&self` and `&mut self`"),
                    };
                }
                FnArg::Typed(pt) => {
                    let Pat::Ident(pi) = &*pt.pat else { return err(pt.span(), &f, "only identifier parameters") };
                    let ty = self.ty(&pt.ty, self_ty)?;
                    // `mut f: impl FnMut(..)`: a closure is a function here.
                    let fn_mut = pi.mutability.is_some() && matches!(ty, Ty::Fn(..));
                    // `mut x: T` (in the `os` crate) of a value that owns
                    // nothing (`mut frame: TrapFrame`): a local like any other.
                    let plain_mut = pi.mutability.is_some()
                        && !self.unit.mutex_type.is_empty()
                        && matches!(&ty, Ty::Adt(n) if self.unit.records.iter().any(|r| r.name == n));
                    if pi.by_ref.is_some() || pi.subpat.is_some() || (pi.mutability.is_some() && !fn_mut && !plain_mut) {
                        return err(pt.span(), &f, "only plain identifier parameters");
                    }
                    if let Ty::Adt(n) = &ty
                        && self.drops.contains(n)
                    {
                        return err(pt.span(), &f, format!("a parameter of type `{n}` would be dropped"));
                    }
                    if let Ty::Fn(ps, r) = &ty
                        && (ps.iter().any(|t| matches!(t, Ty::Fn(..) | Ty::Param(_))) || matches!(**r, Ty::Fn(..)))
                    {
                        return err(pt.span(), &f, "unsupported closure type");
                    }
                    params.push((pi.ident.to_string(), ty));
                }
            }
        }
        let ret = match &sig.output {
            ReturnType::Default => Ty::Unit,
            // `-> !` (in a unit of several files): the function ends in a
            // call that does not return (`kernel_main()`), whose outcome is
            // the function's; its result type is `()`.
            ReturnType::Type(_, t) if matches!(&**t, Type::Never(_)) && self.multi => Ty::Unit,
            ReturnType::Type(_, t) => self.ty(t, self_ty)?,
        };
        if matches!(ret, Ty::Fn(..)) {
            return err(sig.span(), &f, "a function returning a closure");
        }
        for g in &generics {
            let p = Ty::Param(g.clone());
            if !params.iter().any(|(_, t)| matches!(t, Ty::Fn(_, r) if **r == p)) {
                return err(sig.span(), &f, format!("type parameter `{g}` is not the result of a closure parameter"));
            }
            if params.iter().any(|(_, t)| *t == p) {
                return err(sig.span(), &f, format!("a parameter of type `{g}`"));
            }
        }
        // Names: `c`, `st`, `self` are reserved, then the parameters.
        let mut used: HashMap<String, u32> = HashMap::new();
        for r in ["c", "st", "self"] {
            used.insert(r.into(), 0);
        }
        let mut param_names = Vec::new();
        let mut mut_name = String::from("self");
        let no_macros = Macros::new();
        {
            let mut fx = Fcx::new(self, &no_macros, self_ty, false, recv.clone(), ret.clone());
            fx.used = used;
            if let Some((p, _)) = &mut_param {
                mut_name = fx.fresh(p);
            }
            for (p, _) in &params {
                param_names.push(fx.fresh(p));
            }
            used = fx.used;
        }
        // The type `&mut self` or the `&mut` parameter is state passing on.
        let mut_ty: Option<String> = mut_param.as_ref().map(|(_, t)| t.clone()).or(self_ty.map(String::from));
        let macros = collect_macros(block, &f);
        let mut result = None;
        let rust_key = match self_ty {
            Some(t) => format!("{t}::{name}"),
            None => name.clone(),
        };
        for stateful in [false, true] {
            let out_ty = self.out_ty(&ret, &recv, mut_ty.as_deref(), stateful);
            let mut fx = Fcx::new(self, &macros, self_ty, stateful, recv.clone(), ret.clone());
            if let Some((p, _)) = &mut_param {
                fx.recv_var = p.clone();
            }
            fx.used = used.clone();
            fx.out_ty = out_ty;
            fx.hint = self.hints.get(&rust_key);
            fx.indexed_hints = self.indexed_hints.get(&rust_key);
            fx.loop_spans = loop_spans(block);
            fx.dev_loop = self.dev_hints.contains(&rust_key);
            fx.thread_loop = self.thread_hints.contains(&rust_key);
            fx.mmio = self.unit.mmio.iter().any(|e| only_entry(self.unit, e).is_ok_and(|(i, n)| i == self.cur && n == rust_key));
            fx.lean = lean.clone();
            fx.generics = generics.clone();
            let mut env = Env { in_unsafe: unsafe_, ..Env::default() };
            if stateful {
                env.st = Some("st".into());
            }
            if let Some((p, t)) = &mut_param {
                env.vars.push(Var::new(p.clone(), mut_name.clone(), Ty::Adt(t.clone())));
            } else if recv != Recv::None {
                let n = self_ty.expect("method").to_string();
                // A method of an object takes its address.
                let t = if self.objects.contains_key(&n) { Ty::Obj(n) } else { Ty::Adt(n) };
                env.vars.push(Var::new("self", "self", t));
            }
            for ((p, t), l) in params.iter().zip(&param_names) {
                env.vars.push(Var::new(p.clone(), l.clone(), t.clone()));
            }
            fx.fn_params = env.vars.iter().map(|v| v.lean.clone()).collect();
            let finish: K<'_> = Rc::new(|fx: &mut Fcx<'_>, env: Env, v: Val| fx.finish(&env, &v));
            // A closure parameter uses the state: so does the function.
            if !stateful && params.iter().any(|(_, t)| matches!(t, Ty::Fn(..))) {
                continue;
            }
            match fx.block(block, env, Some(ret.clone()), finish) {
                Ok(body) => {
                    result = Some((body, stateful, fx.externs.clone(), fx.opaques.clone(), fx.joins.concat(), fx.thread.clone()));
                    break;
                }
                Err(e) if e == NEEDS_STATE && !stateful => continue,
                Err(e) => return Err(e),
            }
        }
        let Some((body, stateful, externs, opaques, joins, thread)) = result else {
            return err(sig.span(), &f, "the state is needed but not available");
        };
        let a = line_of(sig.fn_token.span);
        let b = line_of(block.brace_token.span.close());
        let rust_name = match self_ty {
            Some(t) => format!("{t}::{name}"),
            None => name.clone(),
        };
        let doc = format!("/-- {}: `{rust_name}` (`{}`). -/\n", self.lines(a, b), self.line_text(a).trim_end_matches(" {"));
        let mut header = format!("def {lean}");
        for g in &generics {
            let _ = write!(header, " {{{g} : Type}}");
        }
        header.push_str(" (c : Ctx)");
        for (n, t) in &opaques {
            let _ = write!(header, " ({n} : {t})");
        }
        for (_, (n, t)) in &externs {
            let _ = write!(header, " ({n} : {})", self.lean_ty(t));
        }
        if let Some((_, t)) = &mut_param {
            let _ = write!(header, " ({mut_name} : {t})");
        } else if recv != Recv::None {
            let n = self_ty.expect("method");
            let _ = write!(header, " (self : {})", if self.objects.contains_key(n) { "UInt64" } else { n });
        }
        for ((_, t), l) in params.iter().zip(&param_names) {
            let _ = write!(header, " ({l} : {})", self.lean_ty(t));
        }
        if stateful {
            header.push_str(" (st : St)");
        }
        let out_ty = self.out_ty(&ret, &recv, mut_ty.as_deref(), stateful);
        let text = match thread {
            None => format!("{joins}{doc}{header} :\n    Rust.Out {out_ty} :=\n{body}\n\n"),
            Some(t) => {
                let doc = format!("/-- {}: `{rust_name}` (`{}`): what precedes its run loop, then at most `st.iters` iterations of `{lean}.loop_1` (`Rust.loopFuel`), then `{lean}.post`. -/\n", self.lines(a, b), self.line_text(a).trim_end_matches(" {"));
                self.emit_thread(&lean, &header, &out_ty, &joins, &doc, &body, &t, sig.span())?
            }
        };
        if stateful && !self.state_emitted {
            self.pending.push_str(&text);
        } else {
            out.push_str(&text);
        }
        self.fns.insert(
            rust_key,
            FnSig {
                lean,
                ret,
                recv,
                stateful,
                has_externs: !externs.is_empty(),
                extern_ins: externs.clone(),
                opaques,
                unsafe_,
                params: params.iter().map(|(_, t)| t.clone()).collect(),
                generics,
                opaque: false,
            },
        );
        self.generics.clear();
        Ok(())
    }

    /// The payload type of a function's `Rust.Out`; `mut_ty` is the type
    /// `&mut self` (or the `&mut` parameter) is state passing on.
    fn out_ty(&self, ret: &Ty, recv: &Recv, mut_ty: Option<&str>, stateful: bool) -> String {
        match (recv, stateful) {
            (Recv::Mut, false) => format!("({} × {})", self.lean_ty(ret), mut_ty.expect("method")),
            (Recv::Mut, true) => format!("({} × {} × St)", self.lean_ty(ret), mut_ty.expect("method")),
            (_, true) => format!("({} × St)", self.lean_ty(ret)),
            _ => self.lean_ty(ret),
        }
    }
}

/// Only documentation, `derive` and lint attributes are allowed: anything
/// else (`cfg`, `inline(always)` is harmless but rejected for simplicity)
/// could change what the code means.
fn check_attrs(attrs: &[syn::Attribute], file: &str) -> R<()> {
    check_attrs_with(attrs, file, &[])
}

/// `check_attrs`, also admitting `extra` attributes where the caller
/// allows them: `repr` on a struct (layout only: values of structs are
/// abstract, and `static mut` tables are raw memory, `rust/README.md`),
/// `inline` on a function, `no_mangle` and `link_section` on a `static mut`
/// (symbol name and placement).
fn check_attrs_with(attrs: &[syn::Attribute], file: &str, extra: &[&str]) -> R<()> {
    for a in attrs {
        let p = a.path();
        if p.is_ident("doc") || p.is_ident("derive") || p.is_ident("allow") || extra.iter().any(|e| p.is_ident(e)) {
            continue;
        }
        // A `cfg` that holds in the build (`Unit::features`); a statement
        // whose `cfg` does not hold is left out (`Fcx::stmts`), anything
        // else is refused.
        if p.is_ident("cfg") && cfg_holds(a)? {
            continue;
        }
        // `cfg_attr(feature = "f", allow(..))`: a lint attribute, whichever
        // way the condition goes.
        if p.is_ident("cfg_attr") && cfg_attr_lint(a)? {
            continue;
        }
        return err(a.span(), file, "unsupported attribute");
    }
    Ok(())
}

thread_local! {
    /// The features of the unit being translated (`Unit::features`).
    static FEATURES: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Whether `#[cfg(..)]` holds: `feature = "f"`, `not(..)`, with the unit's
/// features; anything else is refused.
fn cfg_holds(a: &syn::Attribute) -> R<bool> {
    fn eval(m: &syn::Meta) -> R<bool> {
        match m {
            syn::Meta::NameValue(nv) if nv.path.is_ident("feature") => match &nv.value {
                Expr::Lit(syn::ExprLit { lit: Lit::Str(s), .. }) => {
                    Ok(FEATURES.with(|f| f.borrow().iter().any(|x| *x == s.value())))
                }
                _ => Err("unsupported `cfg`".into()),
            },
            syn::Meta::List(l) if l.path.is_ident("not") => {
                let inner: syn::Meta = l.parse_args().map_err(|e| format!("`cfg`: {e}"))?;
                Ok(!eval(&inner)?)
            }
            _ => Err("unsupported `cfg`".into()),
        }
    }
    let m: syn::Meta = a.parse_args().map_err(|e| format!("`cfg`: {e}"))?;
    eval(&m)
}

/// Whether `#[cfg_attr(c, allow(..), ..)]` only adds lint attributes: `c`
/// is a condition `cfg_holds` decides and every attribute it adds is
/// `allow(..)`.
fn cfg_attr_lint(a: &syn::Attribute) -> R<bool> {
    let ms = a
        .parse_args_with(Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated)
        .map_err(|e| format!("`cfg_attr`: {e}"))?;
    let mut it = ms.iter();
    let Some(cond) = it.next() else { return Ok(false) };
    let probe: syn::Attribute = syn::parse_quote!(#[cfg(#cond)]);
    cfg_holds(&probe)?;
    let mut any = false;
    for m in it {
        if !matches!(m, syn::Meta::List(l) if l.path.is_ident("allow")) {
            return Ok(false);
        }
        any = true;
    }
    Ok(any)
}

/// The outer attributes of a statement.
fn stmt_attrs(s: &Stmt) -> &[syn::Attribute] {
    match s {
        Stmt::Local(l) => &l.attrs,
        Stmt::Macro(m) => &m.attrs,
        Stmt::Expr(e, _) => match e {
            Expr::Unsafe(x) => &x.attrs,
            Expr::Block(x) => &x.attrs,
            Expr::Call(x) => &x.attrs,
            Expr::MethodCall(x) => &x.attrs,
            Expr::Macro(x) => &x.attrs,
            Expr::If(x) => &x.attrs,
            Expr::Assign(x) => &x.attrs,
            _ => &[],
        },
        Stmt::Item(_) => &[],
    }
}

fn flatten_use(t: &syn::UseTree, prefix: String, out: &mut Vec<(String, Span)>) {
    let join = |p: &str, s: &str| if p.is_empty() { s.to_string() } else { format!("{p}::{s}") };
    match t {
        syn::UseTree::Path(p) => flatten_use(&p.tree, join(&prefix, &p.ident.to_string()), out),
        syn::UseTree::Name(n) => out.push((join(&prefix, &n.ident.to_string()), n.ident.span())),
        syn::UseTree::Group(g) => {
            for i in &g.items {
                flatten_use(i, prefix.clone(), out);
            }
        }
        syn::UseTree::Rename(r) => out.push((format!("{} as {}", join(&prefix, &r.ident.to_string()), r.rename), r.span())),
        syn::UseTree::Glob(g) => out.push((join(&prefix, "*"), g.span())),
    }
}

/// Whether `#[derive(..)]` among `attrs` names `name`.
fn derives(attrs: &[syn::Attribute], name: &str) -> bool {
    attrs.iter().any(|a| {
        a.path().is_ident("derive") && a.meta.require_list().is_ok_and(|l| l.tokens.to_string().split(',').any(|t| t.trim() == name))
    })
}

/// `Lock<T>` → `T`.
fn lock_inner<'t>(t: &'t Type, lock_type: &str) -> Option<&'t Type> {
    let Type::Path(p) = t else { return None };
    let seg = p.path.segments.last()?;
    if p.path.segments.len() != 1 || seg.ident != lock_type.rsplit("::").next()? {
        return None;
    }
    let syn::PathArguments::AngleBracketed(a) = &seg.arguments else { return None };
    match a.args.first()? {
        syn::GenericArgument::Type(t) if a.args.len() == 1 => Some(t),
        _ => None,
    }
}

/// `a::b::c` for a path expression.
fn path_string(e: &Expr) -> Option<String> {
    let Expr::Path(p) = e else { return None };
    if p.qself.is_some() {
        return None;
    }
    Some(p.path.segments.iter().map(|s| s.ident.to_string()).collect::<Vec<_>>().join("::"))
}

/// A write of `DAIF` by an `asm!` instruction.
enum DaifWrite {
    Set(u8),
    Clr(u8),
    /// `msr daif, {}` with the operand of that index.
    Msr(usize),
}

impl DaifWrite {
    fn insn(&self) -> String {
        match self {
            DaifWrite::Set(i) => format!("Rust.Arm.Insn.daifSet ({i} : UInt64)"),
            DaifWrite::Clr(i) => format!("Rust.Arm.Insn.daifClr ({i} : UInt64)"),
            DaifWrite::Msr(_) => "Rust.Arm.Insn.msrDaif".into(),
        }
    }

    /// The value of `DAIF` after the write, from `d` before it.
    fn apply(&self, d: &str, ops: &[Val]) -> String {
        match self {
            DaifWrite::Set(i) => format!("(Rust.Arm.daifSetVal {} ({i} : UInt64))", paren(d)),
            DaifWrite::Clr(i) => format!("(Rust.Arm.daifClrVal {} ({i} : UInt64))", paren(d)),
            DaifWrite::Msr(o) => format!("(Rust.Arm.msrDaifVal {})", ops[*o].p()),
        }
    }
}

/// `msr daifset, #imm` / `msr daifclr, #imm` (`imm` < 16).
fn daif_imm(line: &str) -> Option<Result<DaifWrite, String>> {
    let (set, imm) = match line.strip_prefix("msr daifset, #") {
        Some(r) => (true, r),
        None => (false, line.strip_prefix("msr daifclr, #")?),
    };
    let v = match imm.strip_prefix("0x") {
        Some(h) => u8::from_str_radix(h, 16),
        None => imm.parse::<u8>(),
    };
    Some(match v {
        Ok(v) if v < 16 => Ok(if set { DaifWrite::Set(v) } else { DaifWrite::Clr(v) }),
        _ => Err(format!("bad immediate in `{line}`")),
    })
}

/// The size in bytes of a value of type `t` (a Lean `Nat` term).
fn size_of(t: &Ty) -> Option<String> {
    match t {
        Ty::U8 | Ty::Bool => Some("1".into()),
        Ty::U64 => Some("8".into()),
        Ty::Array(e, n) => match size_of(e)?.as_str() {
            "1" => Some(format!("{}.toNat", paren(n))),
            s => Some(format!("({s} * {}.toNat)", paren(n))),
        },
        _ => None,
    }
}

/// A type with a reference to an object, a closure or a type parameter in it.
fn has_ref(t: &Ty) -> bool {
    match t {
        Ty::Obj(_) | Ty::Arc(_) | Ty::Atomic(_) | Ty::Cell(_) | Ty::Fn(..) | Ty::Param(_) => true,
        Ty::Tuple(ts) => ts.iter().any(has_ref),
        Ty::Option(a) | Ty::Array(a, _) | Ty::Ptr(a) => has_ref(a),
        Ty::Result(a, b) => has_ref(a) || has_ref(b),
        _ => false,
    }
}

/// `t` with the type parameters replaced.
fn subst(t: &Ty, inst: &HashMap<String, Ty>) -> Ty {
    match t {
        Ty::Param(g) => inst.get(g).cloned().unwrap_or(Ty::Infer),
        Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(|t| subst(t, inst)).collect()),
        Ty::Option(a) => Ty::Option(Box::new(subst(a, inst))),
        Ty::Result(a, b) => Ty::Result(Box::new(subst(a, inst)), Box::new(subst(b, inst))),
        t => t.clone(),
    }
}

/// `+=` and the other compound assignments.
fn is_compound_assign(op: &BinOp) -> bool {
    matches!(
        op,
        BinOp::AddAssign(_)
            | BinOp::SubAssign(_)
            | BinOp::MulAssign(_)
            | BinOp::DivAssign(_)
            | BinOp::RemAssign(_)
            | BinOp::BitXorAssign(_)
            | BinOp::BitAndAssign(_)
            | BinOp::BitOrAssign(_)
            | BinOp::ShlAssign(_)
            | BinOp::ShrAssign(_)
    )
}

/// A literal, with its type from the suffix or the context.
fn lit(l: &Lit, exp: Option<&Ty>, file: &str) -> R<(String, Ty)> {
    match l {
        Lit::Int(i) => {
            let ty = match i.suffix() {
                "usize" | "u64" => Ty::U64,
                "u8" => Ty::U8,
                "u32" => Ty::U32,
                "u16" => Ty::U16,
                "" => match exp {
                    Some(Ty::U8) => Ty::U8,
                    Some(Ty::U32) => Ty::U32,
                    Some(Ty::U16) => Ty::U16,
                    Some(Ty::I64) => Ty::I64,
                    Some(Ty::I32) => Ty::I32,
                    _ => Ty::U64,
                },
                s => return err(i.span(), file, format!("unsupported literal suffix `{s}`")),
            };
            let v: u128 = i.base10_parse().map_err(|e| format!("{file}: {e}"))?;
            let max: u128 = match ty {
                Ty::U8 => 0xff,
                Ty::U32 => u32::MAX as u128,
                Ty::U16 => u16::MAX as u128,
                Ty::I64 => i64::MAX as u128,
                Ty::I32 => i32::MAX as u128,
                _ => u64::MAX as u128,
            };
            if v > max {
                return err(i.span(), file, "literal out of range");
            }
            let lean_t = match ty {
                Ty::U8 => "UInt8",
                Ty::U32 | Ty::I32 => "UInt32",
                Ty::U16 => "UInt16",
                _ => "UInt64",
            };
            Ok((format!("({v} : {lean_t})"), ty))
        }
        Lit::Bool(b) => Ok((b.value.to_string(), Ty::Bool)),
        _ => err(l.span(), file, "unsupported literal"),
    }
}

/// A board constant's initializer: a literal.
fn lit_expr(e: &Expr, exp: Option<&Ty>, file: &str) -> R<(String, Ty)> {
    match e {
        Expr::Lit(l) => lit(&l.lit, exp, file),
        _ => err(e.span(), file, "a board constant must be a literal"),
    }
}

/// A value: a Lean term (pure) and its Rust type.
#[derive(Clone, Debug)]
struct Val {
    t: String,
    ty: Ty,
}

impl Val {
    fn unit() -> Val {
        Val { t: "()".into(), ty: Ty::Unit }
    }
    /// The term, parenthesized unless it is atomic.
    fn p(&self) -> String {
        paren(&self.t)
    }
}

fn paren(t: &str) -> String {
    let atomic = t.chars().all(|c| c.is_alphanumeric() || c == '_' || c == '.' || c == '«' || c == '»')
        || (t.starts_with('(') && balanced_outer(t));
    if atomic { t.to_string() } else { format!("({t})") }
}

/// Whether `t` is `( ... )` with the first parenthesis closing at the end.
fn balanced_outer(t: &str) -> bool {
    let mut depth = 0i32;
    for (i, c) in t.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 && i != t.len() - 1 {
                    return false;
                }
            }
            _ => {}
        }
    }
    depth == 0
}

#[derive(Clone, Debug, PartialEq)]
struct Var {
    rust: String,
    lean: String,
    ty: Ty,
    /// It holds a value that must be dropped at the end of its scope (an
    /// `Arc`, `Option<Arc>`) and has not been moved out.
    owned: bool,
}

impl Var {
    fn new(rust: impl Into<String>, lean: impl Into<String>, ty: Ty) -> Var {
        let owned = owns(&ty);
        Var { rust: rust.into(), lean: lean.into(), ty, owned }
    }
}

/// A value of type `t` owns something that dropping it releases: an
/// `Arc` (`Option<Arc>`), or a `Vec` of values holding `Arc`s (which the
/// translation must see moved: dropping one is refused).
fn owns(t: &Ty) -> bool {
    match t {
        Ty::Arc(_) | Ty::Owned(_) | Ty::Glue(_) => true,
        Ty::Option(a) => matches!(**a, Ty::Arc(_) | Ty::Owned(_) | Ty::Glue(_)),
        Ty::Result(a, _) => matches!(**a, Ty::Arc(_) | Ty::Owned(_)),
        Ty::Vec(e) => has_arc(e),
        _ => false,
    }
}

/// A type with an `Arc` in it.
fn has_arc(t: &Ty) -> bool {
    match t {
        Ty::Arc(_) | Ty::Owned(_) => true,
        Ty::Tuple(ts) => ts.iter().any(has_arc),
        Ty::Option(a) | Ty::Array(a, _) | Ty::Vec(a) | Ty::Deque(a) => has_arc(a),
        Ty::Result(a, b) | Ty::Map(a, b) => has_arc(a) || has_arc(b),
        _ => false,
    }
}

/// The variables in scope (innermost last) with their current Lean names,
/// and the current name of the state.
#[derive(Clone, Debug, Default)]
struct Env {
    vars: Vec<Var>,
    st: Option<String>,
    in_unsafe: bool,
    /// The enclosing loops, innermost last: the variables each carries
    /// (indices into `vars`) and whether it carries the state.
    loops: Vec<Vec<usize>>,
    /// The number of variables in scope where each enclosing loop's body
    /// starts (a variable declared before may not be moved in the body).
    loop_base: Vec<usize>,
    /// Inside a closure's body.
    in_closure: bool,
}

impl Env {
    fn find(&self, rust: &str) -> Option<usize> {
        self.vars.iter().rposition(|v| v.rust == rust)
    }
}

type K<'a> = Rc<dyn Fn(&mut Fcx<'a>, Env, Val) -> R<String> + 'a>;
type KVals<'a> = Rc<dyn Fn(&mut Fcx<'a>, Env, Vec<Val>) -> R<String> + 'a>;

/// A loop's translation in parts (`Fcx::loop_parts`).
struct LoopParts {
    /// The call of the loop's combinator.
    call: String,
    /// The name of its result.
    t: String,
    /// The name of the final loop state, and what follows the loop.
    s2: String,
    after: String,
    /// What a `return` from the body does.
    ret: String,
    /// The number of components of the loop state.
    n: usize,
}

/// A thread's run loop (`THREAD_MEASURE`) in parts, emitted as the
/// definitions `f.pre`, `f.loop_1` and `f.post` (`Cx::emit_thread`).
#[derive(Clone)]
struct ThreadParts {
    /// The loop state's type, the result type of a `return`, the initial
    /// state (where the loop starts, in the function's body).
    sty: String,
    rty: String,
    init: String,
    /// The body: its binder, and the iteration.
    s: String,
    body: String,
    /// What follows the loop: its binder and its text.
    s2: String,
    after: String,
    /// The number of components of the loop state (the state last).
    n: usize,
}

/// A place: a variable followed by field and index steps.
#[derive(Clone, Debug)]
enum Step {
    Field(String),
    Index(Val, String, Ty),
}

#[derive(Clone, Debug)]
struct Place {
    var: usize,
    steps: Vec<Step>,
    ty: Ty,
}

/// Translation of one function.
struct Fcx<'a> {
    cx: &'a Cx<'a>,
    /// The names a `use` in the function's body brings into scope (in the
    /// `os` crate): name → full path.
    local_imports: HashMap<String, String>,
    /// The type the context of the method call being translated expects
    /// (in the `os` crate).
    os_exp: Option<Ty>,
    /// The arguments of every macro call of the function, parsed, by the
    /// position of the macro's path.
    macros: &'a Macros,
    self_ty: Option<&'a str>,
    stateful: bool,
    recv: Recv,
    ret: Ty,
    used: HashMap<String, u32>,
    /// Extern functions called: path → (parameter name, type).
    externs: Vec<(String, (String, Ty))>,
    /// Opaque functions called, directly or not: parameter name, Lean type.
    opaques: Vec<(String, String)>,
    /// The Lean payload type of the function's outcome (what `return` gives).
    out_ty: String,
    /// The measure of the function's `loop`s, if the unit supplies one.
    hint: Option<&'a Expr>,
    /// The measures of single loops (`LoopHint` `func#n`), and the
    /// positions of the function's `loop`s and `while` loops, in source order.
    indexed_hints: Option<&'a Vec<(usize, Expr)>>,
    loop_spans: Vec<(usize, usize)>,
    /// The statements after the `let` being translated (to infer the type
    /// of an unsuffixed literal).
    rest: &'a [Stmt],
    /// The next path expression is borrowed (a field's base, a method's
    /// receiver, the operand of `&`), not moved.
    borrow_next: bool,
    /// The next field expression is borrowed (a method's receiver, the
    /// operand of `&`): a field of an owned struct that owns a value may be
    /// read only so (in the `os` crate).
    borrow_field: bool,
    /// The Lean name of the function, and its type parameters.
    lean: String,
    generics: Vec<String>,
    /// The join points (`with_join`) made so far: definitions.
    joins: Vec<String>,
    /// The function's volatile 32-bit accesses are device accesses
    /// (`Unit::mmio`).
    mmio: bool,
    /// The function's `while let` runs while a device answers
    /// (`DEVICE_MEASURE`).
    dev_loop: bool,
    /// The function's `loop` is a thread's run loop (`THREAD_MEASURE`).
    thread_loop: bool,
    /// That loop, translated in parts.
    thread: Option<ThreadParts>,
    /// Translating it (its body and what follows it).
    in_thread_loop: bool,
    /// The Lean names of the function's parameters.
    fn_params: Vec<String>,
    /// Functions an `extern` block of the function declares: their names
    /// resolve to the module's path (`crate::kernel::kernel_main`).
    foreign: Vec<String>,
    /// The variable `&mut` state passing is on: `self`, or a function's
    /// `&mut` parameter.
    recv_var: String,
    /// Closures bound to locals (`let mut check = || ..;`, in the `os`
    /// crate), by name: translated where a wait queue calls them.
    local_closures: HashMap<String, &'a syn::ExprClosure>,
}

/// What runs after the drops at the end of a scope.
type DropK<'a> = Box<dyn FnOnce(&mut Fcx<'a>, Env) -> R<String> + 'a>;

type Saved = (HashMap<String, u32>, Vec<(String, (String, Ty))>, Vec<(String, String)>, usize);

/// The names a Lean term uses (the first component of each identifier).
fn lean_names(t: &str) -> std::collections::HashSet<String> {
    let mut out = std::collections::HashSet::new();
    let mut cur = String::new();
    let mut first = true;
    let chars: Vec<char> = t.chars().chain(std::iter::once(' ')).collect();
    for (i, &ch) in chars.iter().enumerate() {
        if ch.is_alphanumeric() || ch == '_' || ch == '\'' {
            if first {
                cur.push(ch);
            }
        } else if ch == '.' && !cur.is_empty() {
            first = false;
        } else {
            // A name followed by ` :=` is a field set in a structure update
            // (`{ st with Process_parent := .. }`) or a `let`'s binder: not a
            // use.
            let assigned = ch == ' ' && chars.get(i + 1) == Some(&':') && chars.get(i + 2) == Some(&'=');
            if !cur.is_empty() && !assigned {
                out.insert(std::mem::take(&mut cur));
            }
            cur.clear();
            first = true;
        }
    }
    out
}

impl<'a> Fcx<'a> {
    fn new(cx: &'a Cx<'a>, macros: &'a Macros, self_ty: Option<&'a str>, stateful: bool, recv: Recv, ret: Ty) -> Self {
        Fcx {
            cx,
            macros,
            self_ty,
            stateful,
            recv,
            ret,
            used: HashMap::new(),
            externs: Vec::new(),
            opaques: Vec::new(),
            out_ty: String::new(),
            hint: None,
            indexed_hints: None,
            loop_spans: Vec::new(),
            rest: &[],
            borrow_next: false,
            borrow_field: false,
            local_closures: HashMap::new(),
            lean: String::new(),
            generics: Vec::new(),
            joins: Vec::new(),
            mmio: false,
            dev_loop: false,
            thread_loop: false,
            thread: None,
            in_thread_loop: false,
            fn_params: Vec::new(),
            foreign: Vec::new(),
            recv_var: "self".into(),
            local_imports: HashMap::new(),
            os_exp: None,
        }
    }

    fn file(&self) -> &'a str {
        self.cx.cur_file
    }

    fn reserve(&mut self, n: &str) {
        self.used.insert(n.to_string(), 0);
    }

    /// A Lean name based on `base`, unique in the function.
    fn fresh(&mut self, base: &str) -> String {
        let base = if LEAN_KEYWORDS.contains(&base) { format!("{base}_") } else { base.to_string() };
        if !self.used.contains_key(&base) {
            self.used.insert(base.clone(), 0);
            return base;
        }
        let mut n = self.used[&base];
        loop {
            n += 1;
            let cand = format!("{base}_{n}");
            if !self.used.contains_key(&cand) {
                self.used.insert(base, n);
                self.used.insert(cand.clone(), 0);
                return cand;
            }
        }
    }

    /// A modelled field of object `o`: its name and type.
    fn object_field(&self, o: &str, m: &Member) -> R<(String, Ty)> {
        let f = self.file();
        let Member::Named(id) = m else { return err(m.span(), f, "unnamed field of an object") };
        let fields = self.cx.all_objects.get(o).ok_or_else(|| format!("{f}:{}: `{o}` is not an object", line_of(m.span())))?;
        fields
            .iter()
            .find(|(n, _)| id == n)
            .map(|(n, t)| (n.clone(), t.clone()))
            .ok_or_else(|| format!("{f}:{}: field `{id}` of `{o}` is not modelled", line_of(m.span())))
    }

    /// The memory ordering argument of an atomic access: no meaning
    /// here (single core, or a lock: `rust/README.md`), but it must be one.
    fn ordering(&self, e: &Expr) -> R<()> {
        let f = self.file();
        // `Ordering::Relaxed`, or the full path `core::sync::atomic::Ordering::Relaxed`.
        if let Expr::Path(p) = e
            && p.qself.is_none()
            && p.path.segments.len() >= 2
            && let Some((last, prefix)) = p.path.segments.iter().map(|s| s.ident.to_string()).collect::<Vec<_>>().split_last()
            && self.cx.is_std(&prefix.join("::"), "core::sync::atomic::Ordering")
            && ["Relaxed", "Acquire", "Release", "AcqRel", "SeqCst"].contains(&last.as_str())
        {
            return Ok(());
        }
        err(e.span(), f, "expected an `Ordering`")
    }

    fn st(&self, env: &Env) -> R<String> {
        env.st.clone().ok_or_else(|| NEEDS_STATE.to_string())
    }

    /// Evaluate `e` as a borrow: a variable named by `e` is not moved.
    fn borrow(&mut self, e: &'a Expr, env: Env, exp: Option<Ty>, k: K<'a>) -> R<String> {
        let mut x = e;
        while let Expr::Paren(p) = x {
            x = &p.expr;
        }
        if let Expr::Reference(r) = x
            && r.mutability.is_none()
            && matches!(&*r.expr, Expr::Path(_))
        {
            x = &r.expr;
        }
        if matches!(x, Expr::Path(_)) {
            self.borrow_next = true;
        }
        if matches!(x, Expr::Field(_)) {
            self.borrow_field = true;
        }
        self.expr(x, env, exp, k)
    }

    /// The arguments of a call, in order: closures for closure parameters
    /// (`fn_arg`), values for the others.
    fn call_args(&mut self, args: Vec<&'a Expr>, params: &[Ty], env: Env, k: KVals<'a>) -> R<String> {
        let mut fns: Vec<Option<String>> = Vec::new();
        let mut es = Vec::new();
        for (a, t) in args.iter().zip(params) {
            if let Ty::Fn(ps, _) = t {
                fns.push(Some(self.fn_arg(a, ps, &env)?.0));
            } else {
                fns.push(None);
                es.push((*a, Some(t.clone())));
            }
        }
        self.exprs(
            es,
            env,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                let mut it = vs.into_iter();
                let all: Vec<Val> = fns
                    .iter()
                    .map(|t| match t {
                        Some(t) => Val { t: t.clone(), ty: Ty::Infer },
                        None => it.next().expect("value"),
                    })
                    .collect();
                k(fx, env, all)
            }),
        )
    }

    /// `x.f.get()` for an `UnsafeCell` field `f` of an object `x`: `x`,
    /// the state's field, the cell's type.
    fn cell_of(&self, e: &'a Expr, env: &Env) -> Option<(&'a Expr, String, Ty)> {
        let mut e = e;
        while let Expr::Paren(p) = e {
            e = &p.expr;
        }
        let Expr::MethodCall(g) = e else { return None };
        if g.method != "get" || !g.args.is_empty() {
            return None;
        }
        let Expr::Field(fe) = &*g.receiver else { return None };
        let (Ty::Obj(o) | Ty::Arc(o)) = self.ty_of(&fe.base, env)? else { return None };
        let (n, Ty::Cell(inner)) = self.object_field(&o, &fe.member).ok()? else { return None };
        Some((&fe.base, format!("{o}_{n}"), *inner))
    }

    /// `*x.f.get()` (in parentheses or not).
    fn deref_cell(&self, e: &'a Expr, env: &Env) -> Option<(&'a Expr, String, Ty)> {
        let mut e = e;
        while let Expr::Paren(p) = e {
            e = &p.expr;
        }
        let Expr::Unary(u) = e else { return None };
        if !matches!(u.op, UnOp::Deref(_)) {
            return None;
        }
        self.cell_of(&u.expr, env)
    }

    /// `(*x.f.get()).take()`, `(*x.f.get()).clone()` on an object's
    /// `UnsafeCell<Option<..>>` field.
    fn cell_method(&mut self, m: &'a syn::ExprMethodCall, env: Env, k: K<'a>) -> Option<R<String>> {
        let (base, field, inner) = self.deref_cell(&m.receiver, &env)?;
        let method = m.method.to_string();
        if !m.args.is_empty() || !matches!(method.as_str(), "take" | "clone") || !matches!(inner, Ty::Option(_)) {
            return None;
        }
        let f = self.file();
        if !env.in_unsafe {
            return Some(err(m.span(), f, "dereferencing an `UnsafeCell` outside `unsafe`"));
        }
        Some(self.borrow(
            base,
            env,
            None,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, b: Val| {
                let st = fx.st(&env)?;
                let cur = format!("{st}.{field} {}", b.p());
                let ty = inner.clone();
                if method == "take" {
                    let new_st = format!("{{ {st} with {field} := Rust.Field.set {st}.{field} {} Option.none }}", b.p());
                    let k = k.clone();
                    return fx.let_("old", &cur, move |fx, x| {
                        fx.let_("st", &new_st, move |fx, st2| {
                            let mut env = env;
                            env.st = Some(st2);
                            k(fx, env, Val { t: x, ty })
                        })
                    });
                }
                // `clone`: of an `Option<Arc<T>>`, a new strong reference.
                let Ty::Option(a) = &ty else { unreachable!() };
                let Ty::Arc(o) = &**a else { return err(m.span(), fx.file(), "`clone` of a cell that holds no `Arc`") };
                if !fx.cx.unit.arcs.contains(&o.as_str()) {
                    return err(m.span(), fx.file(), format!("`Arc<{o}>` is not counted (`Unit::arcs`)"));
                }
                let o = o.clone();
                let k = k.clone();
                fx.let_("v", &cur, move |fx, x| {
                    let st = fx.st(&env)?;
                    let op = format!("Rust.Arc.cloneOpt {st}.{o}_strong {x}");
                    let c = fx.fresh("n");
                    let st2 = fx.fresh("st");
                    let mut env = env;
                    env.st = Some(st2.clone());
                    let body = k(fx, env, Val { t: x, ty })?;
                    Ok(format!("Rust.bind ({op}) (fun {c} =>\nlet {st2} := {{ {st} with {o}_strong := {c} }}\n{body})"))
                })
            }),
        ))
    }

    /// A closure argument: a closure expression, a closure variable or
    /// `&mut f` for one; its term and result type.
    fn fn_arg(&mut self, a: &'a Expr, ps: &[Ty], env: &Env) -> R<(String, Ty)> {
        let f = self.file();
        let mut x = a;
        if let Expr::Reference(r) = x {
            x = &r.expr;
        }
        match x {
            Expr::Closure(cl) => self.closure(cl, ps, env),
            Expr::Path(_) => {
                let n = path_string(x).unwrap_or_default();
                let Some(i) = env.find(&n) else { return err(a.span(), f, format!("`{n}` is not a closure")) };
                let Ty::Fn(qs, r) = &env.vars[i].ty else { return err(a.span(), f, format!("`{n}` is not a closure")) };
                if qs.as_slice() != ps {
                    return err(a.span(), f, "a closure of another type");
                }
                Ok((env.vars[i].lean.clone(), (**r).clone()))
            }
            _ => err(a.span(), f, "a closure argument must be a closure or a closure variable"),
        }
    }

    /// A closure whose body is pure (no effect and no failure), applied
    /// to a reference to an element of type `elem`: `fun x => t`, reading
    /// the state as it is where the closure is used. Its parameter is a
    /// name or a tuple pattern of names and `_` (Rust's default binding
    /// modes: each name is a reference to a component, `*name` its value;
    /// an `Arc` component is borrowed, its object's address).
    fn pure_closure(&mut self, cl: &'a syn::ExprClosure, elem: &Ty, env: &Env) -> R<(String, Ty)> {
        let f = self.file();
        if cl.lifetimes.is_some() || cl.constness.is_some() || cl.asyncness.is_some() || !matches!(cl.output, ReturnType::Default) {
            return err(cl.span(), f, "unsupported closure");
        }
        let [p] = cl.inputs.iter().collect::<Vec<_>>()[..] else { return err(cl.span(), f, "a closure of one parameter") };
        let borrowed = |t: &Ty| match t {
            Ty::Arc(o) => Ty::Obj(o.clone()),
            t => t.clone(),
        };
        let mut env2 = env.clone();
        env2.loops = Vec::new();
        env2.loop_base = Vec::new();
        env2.in_closure = true;
        for v in &mut env2.vars {
            v.owned = false;
        }
        let x = self.fresh("x");
        match (p, elem) {
            // `|&b|` for an integer element: its value.
            (Pat::Reference(pr), Ty::U8 | Ty::U64) if pr.mutability.is_none() && self.cx.multi => {
                let Pat::Ident(pi) = &*pr.pat else { return err(p.span(), f, "`&` of a name only") };
                if pi.by_ref.is_some() || pi.subpat.is_some() || pi.mutability.is_some() {
                    return err(p.span(), f, "`&` of a name only");
                }
                let mut v = Var::new(pi.ident.to_string(), x.clone(), elem.clone());
                v.owned = false;
                env2.vars.push(v);
            }
            (Pat::Ident(pi), _) if pi.by_ref.is_none() && pi.subpat.is_none() && pi.mutability.is_none() => {
                if has_arc(elem) && !matches!(elem, Ty::Arc(_)) {
                    return err(p.span(), f, "a closure parameter holding an `Arc` must be destructured");
                }
                let mut v = Var::new(pi.ident.to_string(), x.clone(), borrowed(elem));
                v.owned = false;
                env2.vars.push(v);
            }
            // `|_|` (in the `os` crate): the value is not used.
            (Pat::Wild(_), _) if self.os() && !has_arc(elem) => {}
            (Pat::Tuple(pt), Ty::Tuple(ts)) if pt.elems.len() == ts.len() => {
                for (i, (q, t)) in pt.elems.iter().zip(ts).enumerate() {
                    match q {
                        Pat::Wild(_) => {}
                        Pat::Ident(pi) if pi.by_ref.is_none() && pi.subpat.is_none() && pi.mutability.is_none() => {
                            if has_arc(t) && !matches!(t, Ty::Arc(_)) {
                                return err(q.span(), f, "a closure parameter holding an `Arc` must be destructured");
                            }
                            let mut v = Var::new(pi.ident.to_string(), proj(&x, i, ts.len()), borrowed(t));
                            v.owned = false;
                            env2.vars.push(v);
                        }
                        _ => return err(q.span(), f, "only names and `_` in a closure's tuple pattern"),
                    }
                }
            }
            _ => return err(p.span(), f, "a closure parameter must be a name or a tuple of names and `_`"),
        }
        let Some(v) = self.pure(&cl.body, &env2, None) else {
            return err(cl.body.span(), f, "this closure must be pure (no effect, no failure)");
        };
        Ok((format!("(fun ({x} : {}) => {})", self.cx.lean_ty(elem), v.t), v.ty))
    }

    /// `S.iter()` for a `static` array of objects: the list of their
    /// addresses, and the element type.
    fn static_iter(&self, e: &Expr) -> Option<(String, Ty)> {
        let Expr::MethodCall(it) = e else { return None };
        if it.method != "iter" || !it.args.is_empty() {
            return None;
        }
        let n = path_string(&it.receiver)?;
        let (_, Ty::Array(elem, len)) = self.cx.object_statics.iter().find(|(s, _)| *s == n)? else { return None };
        Some((format!("(Rust.Arr.toList c.{} {}.toNat)", lean_ident(&n), paren(len)), (**elem).clone()))
    }

    /// Calls on lists and iterators: `v.partition_point(p)`,
    /// `v.drain(..n).collect()` (into a `Vec`), `v.first().map_or(d, f)` on a
    /// `Vec`; `S.iter().any(f)`, `S.iter().filter(f).find(g)` and
    /// `S.iter().filter(f).min_by_key(k)` on a `static` array of objects,
    /// with closures run in Rust's (lazy) order. `None` for anything else.
    fn list_call(&mut self, m: &'a syn::ExprMethodCall, env: Env, exp: Option<Ty>, k: K<'a>) -> Option<R<String>> {
        let f = self.file();
        let method = m.method.to_string();
        let vec_elem = |fx: &Self, e: &Expr, env: &Env| match fx.ty_of(e, env).map(|t| fx.deref(&t)) {
            Some(Ty::Vec(a)) => Some(*a),
            _ => None,
        };
        match (method.as_str(), m.args.len()) {
            // `l.iter().map(f).sum()` of `usize`s over a list (in the `os`
            // crate): `f` of each element in turn, added up from 0 with `+`,
            // which overflows as the build says (`Rust.sumMapM`).
            ("sum", 0) if self.os() => {
                let Expr::MethodCall(mp) = &*m.receiver else { return None };
                let Expr::MethodCall(it) = &*mp.receiver else { return None };
                if mp.method != "map" || it.method != "iter" || !it.args.is_empty() {
                    return None;
                }
                let elem = vec_elem(self, &it.receiver, &env)?;
                Some((|| {
                    let [Expr::Closure(cl)] = mp.args.iter().collect::<Vec<_>>()[..] else {
                        return err(mp.span(), f, "`map` of a closure");
                    };
                    if has_arc(&elem) {
                        return err(m.span(), f, "`sum` over a list of values that own `Arc`s");
                    }
                    let (term, rty) = self.os_closure(cl, &elem, &env, Some(Ty::U64))?;
                    if rty != Ty::U64 {
                        return err(m.span(), f, "`sum` of `usize`s only");
                    }
                    let recv: &'a Expr = &it.receiver;
                    self.borrow(
                        recv,
                        env,
                        None,
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, l: Val| {
                            let st = fx.st(&env)?;
                            let op = format!("Rust.sumMapM c.ov {} {} (0 : UInt64) {st}", paren(&term), l.p());
                            fx.stateful_call(op, Ty::U64, m.span(), env, k.clone())
                        }),
                    )
                })())
            }
            // `v.partition_point(p)` (a binary search): the length of the
            // prefix of elements satisfying `p`, if `v` is partitioned by `p`
            // (`.ub` otherwise: Rust's result is then unspecified).
            ("partition_point", 1) => {
                let elem = vec_elem(self, &m.receiver, &env)?;
                let Expr::Closure(cl) = &m.args[0] else { return Some(err(m.span(), f, "`partition_point` of a closure")) };
                Some((|| {
                    let (p, rty) = self.pure_closure(cl, &elem, &env)?;
                    if rty != Ty::Bool {
                        return err(m.span(), f, "a predicate");
                    }
                    self.borrow(
                        &m.receiver,
                        env,
                        None,
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, l: Val| {
                            fx.bind(format!("Rust.partitionPoint {} {}", paren(&p), l.p()), Ty::U64, env, k.clone())
                        }),
                    )
                })())
            }
            // `v.drain(..n).collect()` into a `Vec`: the first `n` elements
            // (moved out), `v` keeps the rest; a panic if `n > v.len()`.
            ("collect", 0) => {
                let Expr::MethodCall(d) = &*m.receiver else { return None };
                if d.method != "drain" || d.args.len() != 1 {
                    return None;
                }
                let elem = vec_elem(self, &d.receiver, &env)?;
                Some((|| {
                    let Some(r) = range_of(&d.args[0]) else { return err(d.span(), f, "`drain(..n)` only") };
                    let (None, Some(end), syn::RangeLimits::HalfOpen(_)) = (&r.start, &r.end, &r.limits) else {
                        return err(d.span(), f, "`drain(..n)` only");
                    };
                    if !matches!(exp, Some(Ty::Vec(_))) {
                        return err(m.span(), f, "`collect` into a `Vec` only");
                    }
                    if !self.cx.unit.heap {
                        return err(m.span(), f, "`collect` in a unit without a heap (`Unit::heap`)");
                    }
                    let place = self.place(&d.receiver, &env)?;
                    let recv: &'a Expr = &d.receiver;
                    self.expr(
                        end,
                        env,
                        Some(Ty::U64),
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, n: Val| {
                            if n.ty != Ty::U64 {
                                return err(m.span(), fx.file(), "a `usize` bound");
                            }
                            let place = place.clone();
                            let elem = elem.clone();
                            let k = k.clone();
                            fx.borrow(
                                recv,
                                env,
                                None,
                                Rc::new(move |fx: &mut Fcx<'a>, env: Env, l: Val| {
                                    let place = place.clone();
                                    let elem = elem.clone();
                                    let k = k.clone();
                                    let ty = Ty::Tuple(vec![Ty::Vec(Box::new(elem.clone())), Ty::Vec(Box::new(elem.clone()))]);
                                    let n = n.clone();
                                    fx.bind(
                                        format!("Rust.drainTo {} {}", l.p(), n.p()),
                                        ty,
                                        env,
                                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, r: Val| {
                                            let res = Val { t: format!("{}.1", r.t), ty: Ty::Vec(Box::new(elem.clone())) };
                                            let k = k.clone();
                                            let then: K<'a> = Rc::new(move |fx: &mut Fcx<'a>, env: Env, _| k(fx, env, res.clone()));
                                            // `collect` allocates the new `Vec`'s buffer
                                            // (one block of `n` elements, none if `n = 0`).
                                            let st = fx.st(&env)?;
                                            let h = fx.fresh("h");
                                            let st2 = fx.fresh("st");
                                            let mut env = env;
                                            env.st = Some(st2.clone());
                                            let body = fx.write_place(&place, format!("{}.2", r.t), env, then)?;
                                            Ok(format!(
                                                "Rust.bind (Rust.Heap.collect {st}.heap {}) (fun {h} =>\nlet {st2} := {{ {st} with heap := {h} }}\n{body})",
                                                n.p()
                                            ))
                                        }),
                                    )
                                }),
                            )
                        }),
                    )
                })())
            }
            // `v.first().map_or(d, f)`: `f` of a reference to the first
            // element, `d` if there is none.
            ("map_or", 2) => {
                let Expr::MethodCall(fm) = &*m.receiver else { return None };
                if fm.method != "first" || !fm.args.is_empty() {
                    return None;
                }
                let elem = vec_elem(self, &fm.receiver, &env)?;
                let Expr::Closure(cl) = &m.args[1] else { return Some(err(m.span(), f, "`map_or` of a closure")) };
                Some((|| {
                    let (fun, rty) = self.pure_closure(cl, &elem, &env)?;
                    let recv: &'a Expr = &fm.receiver;
                    self.expr(
                        &m.args[0],
                        env,
                        Some(rty.clone()),
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, d: Val| {
                            if d.ty != rty {
                                return err(m.span(), fx.file(), "a default of another type");
                            }
                            let fun = fun.clone();
                            let rty = rty.clone();
                            let k = k.clone();
                            fx.borrow(
                                recv,
                                env,
                                None,
                                Rc::new(move |fx: &mut Fcx<'a>, env: Env, l: Val| {
                                    let t = format!("Rust.firstMapOr {} {} {}", l.p(), d.p(), paren(&fun));
                                    k(fx, env, Val { t, ty: rty.clone() })
                                }),
                            )
                        }),
                    )
                })())
            }
            // `v.iter().find(p)`, `v.iter().any(p)` on a `Vec` (in a unit of
            // several files) with a pure predicate: `List.find?`, `List.any`
            // (the element found is a copy: `&T` of a `Copy` struct is its value).
            ("find" | "any", 1)
                if self.cx.multi
                    && let Expr::MethodCall(it) = &*m.receiver
                    && it.method == "iter"
                    && it.args.is_empty()
                    && let Some(elem) = vec_elem(self, &it.receiver, &env)
                    && let Expr::Closure(cl) = &m.args[0] =>
            {
                Some((|| {
                    let (p, rty) = self.pure_closure(cl, &elem, &env)?;
                    if rty != Ty::Bool {
                        return err(m.span(), f, "a predicate");
                    }
                    if has_ref(&elem) || owns(&elem) {
                        return err(m.span(), f, "`find`/`any` on a list of references or `Arc`s");
                    }
                    let recv: &'a Expr = &it.receiver;
                    self.borrow(
                        recv,
                        env,
                        None,
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, l: Val| {
                            let (t, ty) = if method == "find" {
                                (format!("List.find? {} {}", paren(&p), l.p()), Ty::Option(Box::new(elem.clone())))
                            } else {
                                (format!("List.any {} {}", l.p(), paren(&p)), Ty::Bool)
                            };
                            k(fx, env, Val { t, ty })
                        }),
                    )
                })())
            }
            // `S.iter().any(f)`.
            ("any", 1) => {
                let (l, elem) = self.static_iter(&m.receiver)?;
                Some((|| {
                    let (fun, rty) = self.fn_arg(&m.args[0], std::slice::from_ref(&elem), &env)?;
                    if rty != Ty::Bool && rty != Ty::Infer {
                        return err(m.span(), f, "a predicate");
                    }
                    let st = self.st(&env)?;
                    let et = self.cx.lean_ty(&elem);
                    self.stateful_call(format!("@Rust.anyM {et} St {} {l} {st}", paren(&fun)), Ty::Bool, m.span(), env, k)
                })())
            }
            // `S.iter().filter(f).find(g)`, `S.iter().filter(f).min_by_key(g)`.
            ("find" | "min_by_key", 1) => {
                let Expr::MethodCall(fl) = &*m.receiver else { return None };
                if fl.method != "filter" || fl.args.len() != 1 {
                    return None;
                }
                let (l, elem) = self.static_iter(&fl.receiver)?;
                Some((|| {
                    let ps = std::slice::from_ref(&elem);
                    let (pf, rf) = self.fn_arg(&fl.args[0], ps, &env)?;
                    if rf != Ty::Bool && rf != Ty::Infer {
                        return err(fl.span(), f, "a predicate");
                    }
                    let (g, rg) = self.fn_arg(&m.args[0], ps, &env)?;
                    let st = self.st(&env)?;
                    let et = self.cx.lean_ty(&elem);
                    let op = if method == "find" {
                        if rg != Ty::Bool && rg != Ty::Infer {
                            return err(m.span(), f, "a predicate");
                        }
                        format!("@Rust.filterFindM {et} St {} {} {l} {st}", paren(&pf), paren(&g))
                    } else {
                        let kt = self.cx.lean_ty(&rg);
                        let Some(lt) = key_lt_typed(&rg, &kt) else { return err(m.span(), f, "a key of an unsupported type") };
                        format!("@Rust.filterMinByKeyM {et} {kt} St {} {} {lt} Option.none {l} {st}", paren(&pf), paren(&g))
                    };
                    self.stateful_call(op, Ty::Option(Box::new(elem.clone())), m.span(), env, k)
                })())
            }
            _ => None,
        }
    }

    /// Methods of `Vec` and `VecDeque` (lists): `len`, `push`/`push_back`
    /// (which may allocate: `Rust.Heap.grow`), `remove` of a `VecDeque`.
    fn vec_method(&mut self, m: &'a syn::ExprMethodCall, method: &str, elem: Ty, env: Env, k: K<'a>) -> R<String> {
        let f = self.file();
        let deque = matches!(self.ty_of(&m.receiver, &env).map(|t| self.deref(&t)), Some(Ty::Deque(_)));
        match (method, m.args.len(), deque) {
            ("len", 0, _) => self.borrow(
                &m.receiver,
                env,
                None,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, l: Val| k(fx, env, Val { t: format!("Rust.len {}", l.p()), ty: Ty::U64 })),
            ),
            // `v.extend_from_slice(s)` for a `Vec<u8>` and a byte slice `s`:
            // the bytes of the memory in `s` appended (it may allocate).
            ("extend_from_slice", 1, false) if elem == Ty::U8 && self.cx.multi => {
                if !self.cx.unit.heap {
                    return err(m.span(), f, "a collection that grows in a unit without a heap (`Unit::heap`)");
                }
                let place = self.place(&m.receiver, &env)?;
                let recv: &'a Expr = &m.receiver;
                self.expr(
                    &m.args[0],
                    env,
                    None,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, x: Val| {
                        // A byte list (in the `os` crate: `s.as_bytes()`,
                        // `x.to_le_bytes()`): its bytes appended.
                        let list = fx.os() && matches!(fx.deref(&x.ty), Ty::Str) || fx.deref(&x.ty) == Ty::Vec(Box::new(Ty::U8));
                        if !matches!(x.ty, Ty::Slice(_)) && !list {
                            return err(m.span(), fx.file(), "`extend_from_slice` of a byte slice only");
                        }
                        let place = place.clone();
                        let k = k.clone();
                        fx.borrow(
                            recv,
                            env,
                            None,
                            Rc::new(move |fx: &mut Fcx<'a>, env: Env, l: Val| {
                                let st = fx.st(&env)?;
                                let h = fx.fresh("h");
                                let st2 = fx.fresh("st");
                                let mut env = env;
                                env.st = Some(st2.clone());
                                let new = if list {
                                    format!("{} ++ {}", l.p(), x.p())
                                } else {
                                    format!("{} ++ Rust.sliceBytes {st}.mem {}", l.p(), x.p())
                                };
                                let body = fx.write_place(&place, new, env, k.clone())?;
                                Ok(format!("Rust.bind (Rust.Heap.grow {st}.heap) (fun {h} =>\nlet {st2} := {{ {st} with heap := {h} }}\n{body})"))
                            }),
                        )
                    }),
                )
            }
            // `v.resize(n, x)` (in the `os` crate): cut to `n` elements or
            // filled up to `n` with `x` (`Rust.resize`); it may allocate.
            ("resize", 2, false) if self.os() => {
                if !self.cx.unit.heap {
                    return err(m.span(), f, "a collection that grows in a unit without a heap (`Unit::heap`)");
                }
                if has_arc(&elem) {
                    return err(m.span(), f, "`resize` of a list of values that own `Arc`s");
                }
                let place = self.place(&m.receiver, &env)?;
                let recv: &'a Expr = &m.receiver;
                self.exprs(
                    vec![(&m.args[0], Some(Ty::U64)), (&m.args[1], Some(elem.clone()))],
                    env,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                        if vs[0].ty != Ty::U64 || fx.deref(&vs[1].ty) != elem {
                            return err(m.span(), fx.file(), "`resize` to a `usize` length with an element of the list's type");
                        }
                        let place = place.clone();
                        let k = k.clone();
                        fx.borrow(
                            recv,
                            env,
                            None,
                            Rc::new(move |fx: &mut Fcx<'a>, env: Env, l: Val| {
                                let st = fx.st(&env)?;
                                let h = fx.fresh("h");
                                let st2 = fx.fresh("st");
                                let mut env = env;
                                env.st = Some(st2.clone());
                                let new = format!("Rust.resize {} {} {}", l.p(), vs[0].p(), vs[1].p());
                                let body = fx.write_place(&place, new, env, k.clone())?;
                                Ok(format!("Rust.bind (Rust.Heap.grow {st}.heap) (fun {h} =>\nlet {st2} := {{ {st} with heap := {h} }}\n{body})"))
                            }),
                        )
                    }),
                )
            }
            ("push", 1, false) | ("push_back", 1, true) => {
                if !self.cx.unit.heap {
                    return err(m.span(), f, "a collection that grows in a unit without a heap (`Unit::heap`)");
                }
                let place = self.place(&m.receiver, &env)?;
                let recv: &'a Expr = &m.receiver;
                self.expr(
                    &m.args[0],
                    env,
                    Some(elem.clone()),
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, x: Val| {
                        let place = place.clone();
                        let k = k.clone();
                        fx.borrow(
                            recv,
                            env,
                            None,
                            Rc::new(move |fx: &mut Fcx<'a>, env: Env, l: Val| {
                                let st = fx.st(&env)?;
                                let h = fx.fresh("h");
                                let st2 = fx.fresh("st");
                                let mut env = env;
                                env.st = Some(st2.clone());
                                let new = format!("{} ++ [{}]", l.p(), x.t);
                                let body = fx.write_place(&place, new, env, k.clone())?;
                                Ok(format!("Rust.bind (Rust.Heap.grow {st}.heap) (fun {h} =>\nlet {st2} := {{ {st} with heap := {h} }}\n{body})"))
                            }),
                        )
                    }),
                )
            }
            // `v.extend(o)` of an `Option` (in the `os` crate): its value, if
            // any, pushed (moved into the list).
            ("extend", 1, false) if self.os() => {
                if !self.cx.unit.heap {
                    return err(m.span(), f, "a collection that grows in a unit without a heap (`Unit::heap`)");
                }
                let place = self.place(&m.receiver, &env)?;
                let recv: &'a Expr = &m.receiver;
                let oty = Ty::Option(Box::new(elem.clone()));
                self.expr(
                    &m.args[0],
                    env,
                    Some(oty.clone()),
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, x: Val| {
                        if fx.deref(&x.ty) != oty {
                            return err(m.span(), fx.file(), "`extend` of an `Option` of the list's elements only");
                        }
                        let place = place.clone();
                        let k = k.clone();
                        fx.borrow(
                            recv,
                            env,
                            None,
                            Rc::new(move |fx: &mut Fcx<'a>, env: Env, l: Val| {
                                let st = fx.st(&env)?;
                                let h = fx.fresh("h");
                                let st2 = fx.fresh("st");
                                let mut env = env;
                                env.st = Some(st2.clone());
                                let new = format!("{} ++ Rust.optToList {}", l.p(), paren(&x.t));
                                let body = fx.write_place(&place, new, env, k.clone())?;
                                Ok(format!(
                                    "Rust.bind (Rust.Heap.extendOpt {st}.heap {}) (fun {h} =>\nlet {st2} := {{ {st} with heap := {h} }}\n{body})",
                                    paren(&x.t)
                                ))
                            }),
                        )
                    }),
                )
            }
            ("remove", 1, true) => {
                let place = self.place(&m.receiver, &env)?;
                let recv: &'a Expr = &m.receiver;
                self.expr(
                    &m.args[0],
                    env,
                    Some(Ty::U64),
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, i: Val| {
                        let place = place.clone();
                        let k = k.clone();
                        let elem = elem.clone();
                        fx.borrow(
                            recv,
                            env,
                            None,
                            Rc::new(move |fx: &mut Fcx<'a>, env: Env, l: Val| {
                                let place = place.clone();
                                let k = k.clone();
                                let ty = Ty::Option(Box::new(elem.clone()));
                                fx.let_("r", &format!("Rust.dequeRemove {} {}", l.p(), i.p()), move |fx, r| {
                                    let res = Val { t: format!("{r}.1"), ty };
                                    let then: K<'a> = Rc::new(move |fx: &mut Fcx<'a>, env: Env, _| k(fx, env, res.clone()));
                                    fx.write_place(&place, format!("{r}.2"), env, then)
                                })
                            }),
                        )
                    }),
                )
            }
            _ => err(m.span(), f, format!("unsupported method `{method}` of a list")),
        }
    }

    /// Translate a construct whose branches all continue with `k`
    /// (`build` calls it once per branch). In a unit of several files, if
    /// every branch reaches `k` with the same variables, `k` is translated
    /// once, as a join point: a definition `f.j_n` of the variables it uses,
    /// its value and the state, which the branches call; otherwise (and in
    /// other units) `k` is translated per branch.
    fn with_join(&mut self, k: K<'a>, build: &dyn Fn(&mut Self, K<'a>) -> R<String>) -> R<String> {
        if !self.cx.multi || self.lean.is_empty() || !self.generics.is_empty() {
            return build(self, k);
        }
        let shapes: Rc<std::cell::RefCell<Vec<(Env, Ty)>>> = Rc::new(std::cell::RefCell::new(Vec::new()));
        let shapes2 = shapes.clone();
        let probe: K<'a> = Rc::new(move |_fx: &mut Fcx<'a>, env: Env, v: Val| {
            shapes2.borrow_mut().push((env, v.ty));
            Ok(String::new())
        });
        let saved = self.save();
        let ok = build(self, probe).is_ok();
        self.restore(saved);
        let shapes = shapes.borrow().clone();
        // Variables match if they are the same, or (in the `os` crate) are
        // the same local holding a struct with drop glue under another Lean
        // name (an `Mm` passed as `&mut` on each branch): the join point
        // takes it as a parameter.
        let same_var = |x: &Var, y: &Var| {
            x == y || (matches!(x.ty, Ty::Glue(_)) && x.rust == y.rust && x.ty == y.ty && x.owned == y.owned)
        };
        let same = |a: &(Env, Ty), b: &(Env, Ty)| {
            a.0.vars.len() == b.0.vars.len()
                && a.0.vars.iter().zip(&b.0.vars).all(|(x, y)| same_var(x, y))
                && a.0.loops == b.0.loops && a.0.in_unsafe == b.0.in_unsafe && a.0.st.is_some() == b.0.st.is_some()
                && (a.1 == b.1 || a.1 == Ty::Infer || b.1 == Ty::Infer)
        };
        if !ok || shapes.len() < 2 || !shapes.iter().all(|x| same(x, &shapes[0])) {
            return build(self, k);
        }
        let ty = shapes.iter().map(|x| x.1.clone()).find(|t| *t != Ty::Infer).unwrap_or(Ty::Infer);
        let mut env = shapes[0].0.clone();
        // Not in a loop body or a closure (the join's type would be theirs).
        if !env.loops.is_empty() || env.in_closure || ty == Ty::Infer {
            return build(self, k);
        }
        let saved = self.save();
        // The variables whose Lean names differ between the branches: fresh
        // names in the join point, each branch passing its own.
        let mut renamed: Vec<usize> = Vec::new();
        for i in 0..env.vars.len() {
            if shapes.iter().any(|x| x.0.vars[i].lean != env.vars[i].lean) {
                renamed.push(i);
            }
        }
        for &i in &renamed {
            let n = self.fresh(&env.vars[i].rust);
            env.vars[i].lean = n;
        }
        let j = self.fresh("j");
        let x = self.fresh("x");
        let value = ty != Ty::Unit;
        let stateful = env.st.is_some();
        let s = self.fresh("st");
        if stateful {
            env.st = Some(s.clone());
        }
        let v = if value { Val { t: x.clone(), ty: ty.clone() } } else { Val::unit() };
        let body = k(self, env.clone(), v)?;
        // A short continuation is not worth a join point.
        if body.lines().count() <= 2 {
            self.restore(saved);
            return build(self, k);
        }
        // Its parameters: the context, the opaque functions and extern
        // inputs, the variables it uses, the value, the state.
        let used = lean_names(&body);
        let mut params: Vec<(String, String)> = vec![("c".into(), "Ctx".into())];
        for (n, t) in &self.opaques {
            if used.contains(n) {
                params.push((n.clone(), t.clone()));
            }
        }
        for (_, (n, t)) in &self.externs {
            if used.contains(n) {
                params.push((n.clone(), self.cx.lean_ty(t)));
            }
        }
        for var in &env.vars {
            if var.lean.is_empty() || matches!(var.ty, Ty::FGuard(..)) || !used.contains(&var.lean) {
                continue;
            }
            if params.iter().any(|(n, _)| *n == var.lean) {
                continue;
            }
            let t = if var.lean == "self" { self.self_lean_ty() } else { self.cx.lean_ty(&var.ty) };
            params.push((var.lean.clone(), t));
        }
        if value {
            params.push((x.clone(), self.cx.lean_ty(&ty)));
        }
        if stateful {
            params.push((s.clone(), "St".into()));
        }
        let name = format!("{}.{j}", self.lean);
        let ps: Vec<String> = params.iter().map(|(n, t)| format!("({n} : {t})")).collect();
        self.joins.push(format!(
            "/-- A join point of `{}`: what follows a branch. -/\ndef {name} {} :\n    Rust.Out {} :=\n{body}\n\n",
            self.lean,
            ps.join(" "),
            self.out_ty
        ));
        let args: Vec<String> = params.iter().map(|(n, _)| n.clone()).collect();
        let join_vars: Vec<(usize, String)> = renamed.iter().map(|&i| (i, env.vars[i].lean.clone())).collect();
        let call: K<'a> = Rc::new(move |_fx: &mut Fcx<'a>, env: Env, v: Val| {
            let mut c = name.clone();
            for a in &args {
                if *a == x && value {
                    let _ = write!(c, " {}", v.p());
                } else if *a == s && stateful {
                    let _ = write!(c, " {}", env.st.clone().expect("state"));
                } else if let Some((i, _)) = join_vars.iter().find(|(_, n)| n == a) {
                    let _ = write!(c, " {}", env.vars[*i].lean);
                } else {
                    let _ = write!(c, " {a}");
                }
            }
            Ok(c)
        });
        build(self, call)
    }

    /// The Lean type of `self` in a method.
    fn self_lean_ty(&self) -> String {
        match self.self_ty {
            Some(n) if self.cx.objects.contains_key(n) => "UInt64".into(),
            Some(n) => n.to_string(),
            None => "Unit".into(),
        }
    }

    /// What translating something tentatively may change.
    fn save(&self) -> Saved {
        (self.used.clone(), self.externs.clone(), self.opaques.clone(), self.joins.len())
    }

    fn restore(&mut self, s: Saved) {
        self.used = s.0;
        self.externs = s.1;
        self.opaques = s.2;
        self.joins.truncate(s.3);
    }

    /// Evaluate `b` as a borrow, then `a`.
    fn borrow_then(&mut self, b: &'a Expr, a: &'a Expr, exp: Option<Ty>, env: Env, k: KVals<'a>) -> R<String> {
        self.borrow(
            b,
            env,
            None,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, bv: Val| {
                let k = k.clone();
                fx.expr(
                    a,
                    env,
                    exp.clone(),
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, av: Val| k(fx, env, vec![bv.clone(), av])),
                )
            }),
        )
    }

    /// A read-modify-write of an atomic: of the `static` `field` (`base`
    /// `None`) or of the field `field` of the object `base`. Integer
    /// atomics wrap.
    #[allow(clippy::too_many_arguments)]
    fn atomic_op(
        &mut self,
        m: &'a syn::ExprMethodCall,
        method: &str,
        base: Option<&'a Expr>,
        field: String,
        inner: Ty,
        env: Env,
        k: K<'a>,
    ) -> R<String> {
        let f = self.file();
        let nargs = if method == "load" { 1 } else { 2 };
        if m.args.len() != nargs {
            return err(m.span(), f, format!("unsupported atomic method `{method}`"));
        }
        self.ordering(&m.args[nargs - 1])?;
        let op: Option<&str> = match (method, &inner) {
            ("load", _) => None,
            ("store", _) => Some("store"),
            ("swap", _) => Some("swap"),
            ("fetch_add", Ty::U64 | Ty::U8 | Ty::U32) => Some("+"),
            ("fetch_sub", Ty::U64 | Ty::U8 | Ty::U32) => Some("-"),
            ("fetch_or", Ty::U64 | Ty::U8 | Ty::U32) => Some("|||"),
            _ => return err(m.span(), f, format!("unsupported atomic method `{method}`")),
        };
        let method = method.to_string();
        let exp = inner.clone();
        let go = move |fx: &mut Fcx<'a>, env: Env, b: Option<Val>, v: Option<Val>| -> R<String> {
            let st = fx.st(&env)?;
            let cur = match &b {
                Some(b) => format!("{st}.{field} {}", b.p()),
                None => format!("{st}.{field}"),
            };
            let Some(op) = op else { return k(fx, env, Val { t: cur, ty: inner.clone() }) };
            let v = v.expect("operand");
            if v.ty != inner {
                return err(m.span(), fx.file(), "a value of another type");
            }
            let new = match op {
                "store" | "swap" => v.t.clone(),
                o => format!("{} {o} {}", paren(&cur), v.p()),
            };
            let new_st = match &b {
                Some(b) => format!("{{ {st} with {field} := Rust.Field.set {st}.{field} {} {} }}", b.p(), paren(&new)),
                None => format!("{{ {st} with {field} := {new} }}"),
            };
            let ret = if method == "store" { Val::unit() } else { Val { t: cur.clone(), ty: inner.clone() } };
            let k = k.clone();
            if method == "store" {
                return fx.let_("st", &new_st, move |fx, st2| {
                    let mut env = env;
                    env.st = Some(st2);
                    k(fx, env, ret)
                });
            }
            // The old value is read before the state changes.
            let ty = ret.ty.clone();
            fx.let_("old", &ret.t, move |fx, x| {
                fx.let_("st", &new_st, move |fx, st2| {
                    let mut env = env;
                    env.st = Some(st2);
                    k(fx, env, Val { t: x, ty })
                })
            })
        };
        let go = Rc::new(go);
        match (base, nargs) {
            (None, 1) => go(self, env, None, None),
            (None, _) => {
                let go = go.clone();
                self.expr(&m.args[0], env, Some(exp), Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| go(fx, env, None, Some(v))))
            }
            (Some(b), 1) => {
                let go = go.clone();
                self.borrow(b, env, None, Rc::new(move |fx: &mut Fcx<'a>, env: Env, bv: Val| go(fx, env, Some(bv), None)))
            }
            (Some(b), _) => {
                let go = go.clone();
                self.borrow_then(
                    b,
                    &m.args[0],
                    Some(exp),
                    env,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| go(fx, env, Some(vs[0].clone()), Some(vs[1].clone()))),
                )
            }
        }
    }

    /// Drop the value `x` of type `t` if it holds an `Arc` (`Rust.Arc.drop`
    /// on the strong counts: freed at zero), then `k`.
    fn drop_val(&mut self, x: &str, t: &Ty, env: Env, k: impl FnOnce(&mut Self, Env) -> R<String>) -> R<String> {
        if let Some(r) = self.glue_drop_val(x, t, env.clone()) {
            let (pre, env, post) = r?;
            let body = k(self, env)?;
            return Ok(format!("{pre}{body}{post}"));
        }
        if let Some(r) = self.opaque_drop_val(x, t, env.clone()) {
            let (pre, env, post) = r?;
            let body = k(self, env)?;
            return Ok(format!("{pre}{body}{post}"));
        }
        if let Some(r) = self.nested_drop_val(x, t, env.clone()) {
            let (pre, env, post) = r?;
            let body = k(self, env)?;
            return Ok(format!("{pre}{body}{post}"));
        }
        if let Ty::Vec(e) = t
            && has_arc(e)
        {
            return Err(format!("{}: a `Vec` holding `Arc`s is dropped (only moving it is supported)", self.file()));
        }
        let (op, o) = match t {
            Ty::Arc(o) => ("Rust.Arc.drop", o.clone()),
            Ty::Option(a) => match &**a {
                Ty::Arc(o) => ("Rust.Arc.dropOpt", o.clone()),
                _ => return k(self, env),
            },
            _ => return k(self, env),
        };
        if !self.cx.unit.arcs.contains(&o.as_str()) {
            return Err(format!("{}: `Arc<{o}>` is not counted (`Unit::arcs`)", self.file()));
        }
        let st = self.st(&env)?;
        let r = self.fresh("r");
        let st2 = self.fresh("st");
        let mut env = env;
        env.st = Some(st2.clone());
        let body = k(self, env)?;
        Ok(format!(
            "Rust.bind ({op} {st}.{o}_strong {st}.heap {}) (fun {r} =>\nlet {st2} := {{ {st} with {o}_strong := {r}.1, heap := {r}.2 }}\n{body})",
            paren(x)
        ))
    }

    /// `Rust.bind (op) (fun t => k t)`.
    fn bind(&mut self, op: String, ty: Ty, env: Env, k: K<'a>) -> R<String> {
        let t = self.fresh("t");
        let body = k(self, env, Val { t: t.clone(), ty })?;
        Ok(format!("Rust.bind {} (fun {t} =>\n{body})", paren(&op)))
    }

    /// `let x := v` then `k`, with `x` fresh.
    fn let_(&mut self, base: &str, v: &str, k: impl FnOnce(&mut Self, String) -> R<String>) -> R<String> {
        let x = self.fresh(base);
        let body = k(self, x.clone())?;
        Ok(format!("let {x} := {v}\n{body}"))
    }

    /// The end of the function: write back every lock guard still held
    /// (an early `return`), then the result.
    fn finish(&mut self, env: &Env, v: &Val) -> R<String> {
        // Drop what the function's variables still hold, innermost first.
        if let Some(i) = env.vars.iter().rposition(|x| x.owned) {
            let mut env2 = env.clone();
            env2.vars[i].owned = false;
            let x = env.vars[i].lean.clone();
            let ty = env.vars[i].ty.clone();
            let v = v.clone();
            return self.drop_val(&x, &ty, env2, move |fx, env| fx.finish(&env, &v));
        }
        let mut pre = String::new();
        let mut st = env.st.clone();
        for var in env.vars.iter().rev() {
            if let Ty::Guard(s) = &var.ty {
                let cur = st.clone().expect("guard without state");
                let n = self.fresh("st");
                let _ = writeln!(pre, "let {n} := {{ {cur} with {s} := {} }}", var.lean);
                st = Some(n);
            }
        }
        let value = if self.recv == Recv::Mut {
            let s = env.find(&self.recv_var).map(|i| env.vars[i].lean.clone()).expect("self");
            if self.stateful { format!("({}, {s}, {})", v.t, st.expect("state")) } else { format!("({}, {s})", v.t) }
        } else if self.stateful {
            format!("({}, {})", v.t, st.expect("state"))
        } else {
            v.p()
        };
        // Inside a loop body, `return` leaves the loop with `Ctl.ret`.
        if !env.loops.is_empty() {
            return Ok(format!("{pre}.ok (Rust.Ctl.ret {})", paren(&value)));
        }
        Ok(format!("{pre}.ok {}", paren(&value)))
    }

    /// Leave a scope: drop the variables declared after `mark`, writing
    /// back the lock guards among them, then `k`.
    fn drop_scope(&mut self, mut env: Env, mark: usize, k: DropK<'a>) -> R<String> {
        let mut pre = String::new();
        while env.vars.len() > mark {
            let var = env.vars.last().expect("var").clone();
            if var.owned {
                // Drop the value, then the rest of the scope.
                env.vars.pop();
                let ty = var.ty.clone();
                let body = self.drop_val(&var.lean, &ty, env, move |fx, env| fx.drop_scope(env, mark, k))?;
                return Ok(pre + &body);
            }
            env.vars.pop();
            if let Ty::Guard(s) = &var.ty {
                let cur = env.st.clone().expect("guard without state");
                let n = self.fresh("st");
                let _ = writeln!(pre, "let {n} := {{ {cur} with {s} := {} }}", var.lean);
                env.st = Some(n);
            }
        }
        Ok(pre + &k(self, env)?)
    }

    fn block(&mut self, b: &'a Block, env: Env, exp: Option<Ty>, k: K<'a>) -> R<String> {
        let mark = env.vars.len();
        let k2: K<'a> = Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
            let k = k.clone();
            fx.drop_scope(env, mark, Box::new(move |fx, env| k(fx, env, v)))
        });
        self.stmts(&b.stmts, env, exp, k2)
    }

    fn stmts(&mut self, ss: &'a [Stmt], env: Env, exp: Option<Ty>, k: K<'a>) -> R<String> {
        let Some((s, rest)) = ss.split_first() else { return k(self, env, Val::unit()) };
        let f = self.file();
        // A statement whose `cfg` does not hold in the build.
        for a in stmt_attrs(s) {
            if a.path().is_ident("cfg") && !cfg_holds(a).map_err(|e| format!("{f}:{}: {e}", line_of(a.span())))? {
                if rest.is_empty() && !matches!(s, Stmt::Expr(_, Some(_)) | Stmt::Local(_)) {
                    return err(s.span(), f, "a final expression whose `cfg` does not hold");
                }
                return self.stmts(rest, env, exp, k);
            }
        }
        let next: K<'a> = {
            let k = k.clone();
            let exp = exp.clone();
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, _v: Val| fx.stmts(rest, env, exp.clone(), k.clone()))
        };
        match s {
            Stmt::Local(l) => {
                self.rest = rest;
                self.local(l, env, next)
            }
            Stmt::Expr(e, None) if rest.is_empty() => self.expr(e, env, exp, k),
            Stmt::Expr(e, _) => {
                // A discarded value holding an `Arc` is dropped.
                let next2: K<'a> = Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                    let next = next.clone();
                    let ty = v.ty.clone();
                    fx.drop_val(&v.t, &ty, env, move |fx, env| next(fx, env, Val::unit()))
                });
                self.expr(e, env, None, next2)
            }
            Stmt::Macro(m) => {
                check_attrs(&m.attrs, f)?;
                self.mac(&m.mac, env, next)
            }
            // `extern "Rust" { fn kernel_main() -> !; }`: a declaration of
            // functions of other crates, each one of the unit's
            // `extern_opaque` (by the path of the module, with the same
            // signature); nothing happens here.
            Stmt::Item(Item::ForeignMod(fm)) if fm.attrs.is_empty() && fm.unsafety.is_none() => {
                for it in &fm.items {
                    let syn::ForeignItem::Fn(ff) = it else { return err(it.span(), f, "an `extern` block of functions only") };
                    check_attrs(&ff.attrs, f)?;
                    let path = format!("{}::{}", self.cx.module, ff.sig.ident);
                    let declared = syn::Signature { abi: None, ..ff.sig.clone() };
                    let ok = self.cx.unit.extern_opaque.iter().any(|o| {
                        o.path == path
                            && syn::parse_str::<syn::Signature>(o.sig)
                                .is_ok_and(|g| quote_sig(&g) == quote_sig(&declared))
                    });
                    if !ok {
                        return err(ff.span(), f, format!("`{path}` is declared but is not an `extern_opaque` of the unit with this signature"));
                    }
                    self.foreign.push(ff.sig.ident.to_string());
                }
                self.stmts(rest, env, exp, k)
            }
            // `use m::{a, b};` (in the `os` crate): the names, for the rest of
            // the function.
            Stmt::Item(Item::Use(u)) if self.os() && u.attrs.is_empty() => {
                let mut paths = Vec::new();
                flatten_use(&u.tree, String::new(), &mut paths);
                for (path, sp) in paths {
                    if path.contains(" as ") || path.ends_with('*') || path.ends_with("::self") {
                        return err(sp, f, "a `use` of plain names only");
                    }
                    let name = path.rsplit("::").next().unwrap_or(&path).to_string();
                    let full = self.cx.resolve(&path);
                    self.local_imports.insert(name, full);
                }
                self.stmts(rest, env, exp, k)
            }
            // `use core::fmt::Write;` (in a unit with a writer of `write!`):
            // the trait `write!` calls, which the translation of `write!`
            // stands for.
            Stmt::Item(Item::Use(u)) if !self.cx.unit.fmt_writers.is_empty() && u.attrs.is_empty() => {
                let mut paths = Vec::new();
                flatten_use(&u.tree, String::new(), &mut paths);
                for (path, sp) in paths {
                    if self.cx.resolve(&path) != "core::fmt::Write" {
                        return err(sp, f, "a `use` of `core::fmt::Write` only");
                    }
                }
                self.stmts(rest, env, exp, k)
            }
            Stmt::Item(i) => err(i.span(), f, "items inside functions"),
        }
    }

    fn local(&mut self, l: &'a syn::Local, env: Env, k: K<'a>) -> R<String> {
        let f = self.file();
        check_attrs(&l.attrs, f)?;
        if let Some(r) = self.local_closure(l, env.clone(), k.clone()) {
            return r;
        }
        let (pat, ascribed) = match &l.pat {
            Pat::Type(pt) => (&*pt.pat, Some(self.cx.ty(&pt.ty, self.self_ty)?)),
            p => (p, None),
        };
        // `let x: u64;`, which only an `asm!` output may then set (rustc
        // checks that it is set before it is read; the translator refuses
        // a read before that and any other assignment).
        let Some(init) = &l.init else {
            return match (pat, &ascribed) {
                (Pat::Ident(pi), Some(Ty::U64)) if pi.by_ref.is_none() && pi.mutability.is_none() && pi.subpat.is_none() => {
                    let mut env = env;
                    env.vars.push(Var::new(pi.ident.to_string(), String::new(), Ty::U64));
                    k(self, env, Val::unit())
                }
                // `let (a, b): (u64, u64);` (in a unit with a writer of
                // `write!`): each name as `let a: u64;`.
                (Pat::Tuple(pt), Some(Ty::Tuple(ts)))
                    if !self.cx.unit.fmt_writers.is_empty()
                        && ts.iter().all(|t| *t == Ty::U64)
                        && pt.elems.len() == ts.len()
                        && pt.elems.iter().all(|p| {
                            matches!(p, Pat::Ident(pi) if pi.by_ref.is_none() && pi.mutability.is_none() && pi.subpat.is_none())
                        }) =>
                {
                    let mut env = env;
                    for p in &pt.elems {
                        let Pat::Ident(pi) = p else { unreachable!() };
                        env.vars.push(Var::new(pi.ident.to_string(), String::new(), Ty::U64));
                    }
                    k(self, env, Val::unit())
                }
                _ => err(l.span(), f, "`let` without an initializer (only `let x: u64;` set by an `asm!` output)"),
            };
        };
        // `let _ = e;` of a temporary (in the `os` crate) holding `Arc`s
        // (`let _ = t.set(fd, f);`, the file replaced): dropped at once.
        if self.os()
            && matches!(pat, Pat::Wild(_))
            && init.diverge.is_none()
            && !matches!(&*init.expr, Expr::Path(_))
            && self.ty_of(&init.expr, &env).is_some_and(|t| has_arc(&t))
        {
            return self.expr(
                &init.expr,
                env,
                ascribed,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                    let k = k.clone();
                    let x = fx.fresh("x");
                    let ty = v.ty.clone();
                    fx.let_("x", &v.t, move |fx, x2| {
                        let _ = &x;
                        fx.drop_val(&x2, &ty, env, move |fx, env| k(fx, env, Val::unit()))
                    })
                }),
            );
        }
        // rustc infers the type of an unsuffixed integer literal from later
        // uses (`let mut shift = 30;` may be an `i32`); the translator does
        // not, so it refuses such a `let`.
        let mut ascribed = ascribed;
        if ascribed.is_none()
            && let Pat::Ident(pi) = pat
            && let Some(t) = self.os_let_ty(&pi.ident.to_string(), &init.expr, &env)
        {
            ascribed = Some(t);
        }
        if ascribed.is_none() && literal_only(&init.expr) {
            // In a unit of several files: a later use that fixes the type
            // (`x < n`, `x += n` with `n` a `usize`), as rustc's inference.
            let inferred = match pat {
                Pat::Ident(pi) if self.cx.multi => self.literal_use_ty(&pi.ident.to_string(), self.rest, &env),
                _ => None,
            };
            match inferred {
                Some(t) => ascribed = Some(t),
                None => return err(l.span(), f, "the type of this `let` is inferred from an unsuffixed literal: add a suffix or a type"),
            }
        }
        // `let x = Vec::new();` whose element type a later
        // `x.extend_from_slice(s)` of a byte slice fixes (as rustc infers).
        if ascribed.is_none()
            && self.cx.multi
            && let Expr::Call(c) = &*init.expr
            && (c.args.is_empty() || self.os())
            && matches!(path_string(&c.func).as_deref(), Some("Vec::new" | "Vec::with_capacity"))
            && let Pat::Ident(pi) = pat
            && extends_bytes(&pi.ident.to_string(), self.rest)
        {
            ascribed = Some(Ty::Vec(Box::new(Ty::U8)));
        }
        // `let x = match .. { .. }` (in the `os` crate): the type of the
        // first arm whose type is known in full (`None` is not).
        if ascribed.is_none()
            && self.os()
            && let Expr::Match(mm) = &*init.expr
        {
            ascribed = mm.arms.iter().filter_map(|a| self.ty_of(&a.body, &env)).find(|t| !has_infer(t));
        }
        if let Some((_, els)) = &init.diverge {
            return self.let_else(pat, &init.expr, els, ascribed, env, k);
        }
        // `let x = [0u8; N];`: a byte array on the stack, `N` zero bytes of
        // the memory at the address the run gives the next stack buffer
        // (`Rust.stackBuf`); `x` is that byte slice.
        if let Expr::Repeat(r) = &*init.expr
            && zero_u8(&r.expr)
            && self.cx.stack_bufs
        {
            let Pat::Ident(pi) = pat else { return err(l.span(), f, "a stack byte array must be bound to a name") };
            if pi.by_ref.is_some() || pi.subpat.is_some() || ascribed.is_some() {
                return err(l.span(), f, "a stack byte array must be bound to a plain name");
            }
            let len = self.cx.const_expr(&r.len)?;
            let st = self.st(&env)?;
            let op = format!("Rust.stackBuf {st}.mem {st}.stack {}", paren(&len));
            let pat: &'a Pat = pat;
            return self.bind(
                op,
                Ty::Infer,
                env,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, t: Val| {
                    let k = k.clone();
                    let st = fx.st(&env)?;
                    fx.let_("st", &format!("{{ {st} with mem := {}.2.1, stack := {}.2.2 }}", t.t, t.t), move |fx, st2| {
                        let mut env = env;
                        env.st = Some(st2);
                        fx.bind_pat(pat, Val { t: format!("{}.1", t.t), ty: Ty::Slice(true) }, env, k)
                    })
                }),
            );
        }
        // `let mut g = x.f.lock();` (or `lock_irqs_off`) for a lock field
        // `f` of an object `x`: `g` stands for the field of the state
        // (`St.T_f` at `x`) until it is dropped.
        if let Expr::MethodCall(m) = &*init.expr
            && (m.method == "lock" || m.method == "lock_irqs_off")
            && m.args.is_empty()
            && let Expr::Field(fe) = &*m.receiver
            && let Some(Ty::Obj(o) | Ty::Arc(o)) = self.ty_of(&fe.base, &env)
            && let Ok((fname, Ty::Lock(inner))) = self.object_field(&o, &fe.member)
        {
            let Pat::Ident(pi) = pat else { return err(l.span(), f, "a lock guard must be bound to a name") };
            let name = pi.ident.to_string();
            let field = format!("{o}_{fname}");
            return self.borrow(
                &fe.base,
                env,
                None,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, b: Val| {
                    let k = k.clone();
                    let name = name.clone();
                    let field = field.clone();
                    let inner = inner.clone();
                    let push = move |fx: &mut Fcx<'a>, a: String, env: Env| {
                        let mut env = env;
                        if env.vars.iter().any(|v| matches!(&v.ty, Ty::FGuard(x, g, _) if *x == a && *g == field)) {
                            return err(m.span(), fx.file(), "a lock taken twice (a deadlock)");
                        }
                        env.vars.push(Var::new(name.clone(), String::new(), Ty::FGuard(a, field.clone(), inner.clone())));
                        k(fx, env, Val::unit())
                    };
                    if paren(&b.t) == b.t && !b.t.contains('(') && !b.t.contains(' ') {
                        push(fx, b.t.clone(), env)
                    } else {
                        let bt = b.t.clone();
                        fx.let_("a", &bt, move |fx, a| push(fx, a, env))
                    }
                }),
            );
        }
        // `let f = |x: T| ..;`: a closure, with the parameters' types given.
        if let Expr::Closure(cl) = &*init.expr {
            let Pat::Ident(pi) = pat else { return err(l.span(), f, "a closure must be bound to a name") };
            let mut ps = Vec::new();
            for p in &cl.inputs {
                let Pat::Type(pt) = p else { return err(p.span(), f, "a closure variable's parameters need types") };
                ps.push(self.cx.ty(&pt.ty, self.self_ty)?);
            }
            let (term, rty) = self.closure(cl, &ps, &env)?;
            let name = pi.ident.to_string();
            return self.let_(&name.clone(), &term, move |fx, x| {
                let mut env = env;
                env.vars.push(Var::new(name.clone(), x, Ty::Fn(ps.clone(), Box::new(rty.clone()))));
                k(fx, env, Val::unit())
            });
        }
        // `let mut p = STATIC.lock();`
        if let Expr::MethodCall(m) = &*init.expr
            && m.method == "lock"
            && m.args.is_empty()
            && let Some(s) = path_string(&m.receiver)
            && self.cx.static_ty(&s).is_some()
        {
            let Pat::Ident(pi) = pat else { return err(l.span(), f, "a lock guard must be bound to a name") };
            if !env.loops.is_empty() {
                return err(l.span(), f, "a lock taken inside a loop");
            }
            let st = self.st(&env)?;
            if env.vars.iter().any(|v| v.ty == Ty::Guard(s.clone()) || v.ty == Ty::SGuard(s.clone())) {
                return err(l.span(), f, format!("`{s}` is locked twice (a deadlock)"));
            }
            let name = pi.ident.to_string();
            // In the `os` crate the contents stay in the state while the
            // guard is held.
            if self.os() {
                let mut env = env;
                env.vars.push(Var::new(name, String::new(), Ty::SGuard(s.clone())));
                return k(self, env, Val::unit());
            }
            let v = format!("{st}.{s}");
            let base = name.clone();
            return self.let_(&base, &v, move |fx, x| {
                let mut env = env;
                env.vars.push(Var::new(name.clone(), x, Ty::Guard(s.clone())));
                k(fx, env, Val::unit())
            });
        }
        let pat = pat.clone();
        self.expr(
            &init.expr,
            env,
            ascribed,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| fx.bind_pat(&pat, v, env, k.clone())),
        )
    }

    /// The type a later use in `rest` gives the integer variable `x`: the
    /// first binary operation (not a shift) or compound assignment between
    /// `x` and an operand whose type is known to be `usize`/`u64`. rustc
    /// gives both operands of these operators the same type, so that is
    /// `x`'s type.
    fn literal_use_ty(&self, x: &str, rest: &[Stmt], env: &Env) -> Option<Ty> {
        struct V<'v, 'a> {
            fx: &'v Fcx<'a>,
            env: &'v Env,
            x: &'v str,
            found: Option<Ty>,
        }
        fn is_x(e: &Expr, x: &str) -> bool {
            match e {
                Expr::Paren(p) => is_x(&p.expr, x),
                _ => path_string(e).as_deref() == Some(x),
            }
        }
        impl<'ast> syn::visit::Visit<'ast> for V<'_, '_> {
            fn visit_expr(&mut self, e: &'ast Expr) {
                if self.found.is_some() {
                    return;
                }
                if let Expr::Binary(b) = e
                    && !matches!(b.op, BinOp::Shl(_) | BinOp::Shr(_) | BinOp::ShlAssign(_) | BinOp::ShrAssign(_) | BinOp::And(_) | BinOp::Or(_))
                {
                    let other = if is_x(&b.left, self.x) {
                        Some(&*b.right)
                    } else if is_x(&b.right, self.x) {
                        Some(&*b.left)
                    } else {
                        None
                    };
                    if let Some(o) = other
                        && !is_x(o, self.x)
                        && let Some(t @ Ty::U64) = self.fx.ty_of(o, self.env)
                    {
                        self.found = Some(t);
                        return;
                    }
                }
                syn::visit::visit_expr(self, e);
            }
        }
        let mut v = V { fx: self, env, x, found: None };
        for st in rest {
            // A later `let x` hides this `x`: what follows is about another one.
            if let Stmt::Local(l) = st {
                if let Some(init) = &l.init {
                    syn::visit::Visit::visit_expr(&mut v, &init.expr);
                }
                let binds = match &l.pat {
                    Pat::Ident(pi) => pi.ident == x,
                    Pat::Type(pt) => matches!(&*pt.pat, Pat::Ident(pi) if pi.ident == x),
                    _ => true,
                };
                if binds || v.found.is_some() {
                    break;
                }
                continue;
            }
            syn::visit::Visit::visit_stmt(&mut v, st);
        }
        v.found
    }

    /// `let PAT = e else { els };`: `els` must diverge (`return`, a panic,
    /// `continue` or `break`).
    fn let_else(&mut self, pat: &'a Pat, e: &'a Expr, els: &'a Expr, ascribed: Option<Ty>, env: Env, k: K<'a>) -> R<String> {
        self.expr(
            e,
            env,
            ascribed,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                fx.check_no_drop(&v.ty, pat.span())?;
                fx.check_discard(pat, &v.ty)?;
                let mut env2 = env.clone();
                let p = fx.pattern(pat, &v.ty, &mut env2)?;
                let yes = k(fx, env2, Val::unit())?;
                let no = fx.expr(
                    els,
                    env,
                    None,
                    Rc::new(|fx: &mut Fcx<'a>, _env: Env, _v: Val| err(els.span(), fx.file(), "the `else` of `let ... else` must diverge")),
                )?;
                Ok(format!("(match {} with\n| {p} =>\n{}\n| _ =>\n{})", v.p(), indent(&yes), indent(&no)))
            }),
        )
    }

    /// Values of a type with a `Drop` impl may not be bound: dropping them
    /// at the end of the scope would run `drop`, which the translation does
    /// not do.
    fn check_no_drop(&self, t: &Ty, span: Span) -> R<()> {
        let bad = match t {
            Ty::Adt(n) => self.cx.drops.contains(n),
            Ty::Option(a) | Ty::Ptr(a) => return self.check_no_drop(a, span),
            Ty::Result(a, b) => return self.check_no_drop(a, span).and_then(|_| self.check_no_drop(b, span)),
            Ty::Tuple(ts) => return ts.iter().try_for_each(|t| self.check_no_drop(t, span)),
            _ => false,
        };
        if bad { err(span, self.file(), "a local of a type with `Drop`") } else { Ok(()) }
    }

    /// Bind the value `v` to an irrefutable pattern.
    fn bind_pat(&mut self, pat: &Pat, v: Val, env: Env, k: K<'a>) -> R<String> {
        let f = self.file();
        // A struct with drop glue (in the `os` crate: an `Mm`) bound to a
        // name: owned by the local, dropped through its glue.
        let v = match &v.ty {
            Ty::Adt(n) if self.os() && self.cx.glues.contains_key(n) && matches!(pat, Pat::Ident(_)) => {
                Val { t: v.t.clone(), ty: Ty::Glue(n.clone()) }
            }
            _ => v,
        };
        self.check_no_drop(&v.ty, pat.span())?;
        self.check_discard(pat, &v.ty)?;
        match pat {
            // `_` on a value holding an `Arc` (in the `os` crate) would drop it
            // without the translation seeing the drop.
            Pat::Wild(_) if self.os() && (has_arc(&v.ty) || has_infer(&v.ty)) => {
                err(pat.span(), f, "a `_` pattern on a value holding an `Arc` (or of a type not known)")
            }
            Pat::Wild(_) => k(self, env, Val::unit()),
            Pat::Ident(pi) if pi.by_ref.is_none() && pi.subpat.is_none() => {
                let name = pi.ident.to_string();
                let ty = v.ty.clone();
                let base = name.clone();
                self.let_(&base, &v.t, move |fx, x| {
                    let mut env = env;
                    env.vars.push(Var::new(name.clone(), x, ty));
                    k(fx, env, Val::unit())
                })
            }
            Pat::Tuple(pt) => {
                let Ty::Tuple(tys) = v.ty.clone() else { return err(pt.span(), f, "tuple pattern on a non-tuple") };
                if tys.len() != pt.elems.len() {
                    return err(pt.span(), f, "tuple pattern of the wrong length");
                }
                let pats: Vec<Pat> = pt.elems.iter().cloned().collect();
                // Name the tuple, then bind its components.
                let bind_all = move |fx: &mut Fcx<'a>, base: String| -> R<String> {
                    let n = tys.len();
                    fx.bind_components(&pats, &tys, (0..n).map(|i| proj(&base, i, n)).collect(), env, k)
                };
                if paren(&v.t) == v.t && !v.t.contains('(') {
                    bind_all(self, v.t.clone())
                } else {
                    self.let_("t", &v.t, bind_all)
                }
            }
            _ => err(pat.span(), f, "unsupported pattern"),
        }
    }

    fn bind_components(&mut self, pats: &[Pat], tys: &[Ty], terms: Vec<String>, env: Env, k: K<'a>) -> R<String> {
        let Some((p, ps)) = pats.split_first() else { return k(self, env, Val::unit()) };
        let v = Val { t: terms[0].clone(), ty: tys[0].clone() };
        let ps = ps.to_vec();
        let tys2 = tys[1..].to_vec();
        let terms2 = terms[1..].to_vec();
        self.bind_pat(
            p,
            v,
            env,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, _| fx.bind_components(&ps, &tys2, terms2.clone(), env, k.clone())),
        )
    }

    /// Translate expressions left to right.
    fn exprs(&mut self, es: Vec<(&'a Expr, Option<Ty>)>, env: Env, k: KVals<'a>) -> R<String> {
        if es.is_empty() {
            return k(self, env, vec![]);
        }
        let (e, t) = es[0].clone();
        let rest = es[1..].to_vec();
        self.expr(
            e,
            env,
            t,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                let k = k.clone();
                let v2 = v.clone();
                fx.exprs(
                    rest.clone(),
                    env,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, mut vs: Vec<Val>| {
                        vs.insert(0, v2.clone());
                        k(fx, env, vs)
                    }),
                )
            }),
        )
    }

    /// The static type of an expression, when it can be read off without
    /// translating it (used to type integer literals).
    fn ty_of(&self, e: &Expr, env: &Env) -> Option<Ty> {
        match e {
            Expr::Paren(p) => self.ty_of(&p.expr, env),
            Expr::Group(g) => self.ty_of(&g.expr, env),
            Expr::Lit(l) => match &l.lit {
                Lit::Int(i) if i.suffix() == "u8" => Some(Ty::U8),
                Lit::Int(i) if i.suffix() == "u16" => Some(Ty::U16),
                Lit::Int(i) if i.suffix() == "u32" && self.os() => Some(Ty::U32),
                Lit::Int(i) if !i.suffix().is_empty() => Some(Ty::U64),
                Lit::Bool(_) => Some(Ty::Bool),
                Lit::Str(_) if self.strs() => Some(Ty::Str),
                _ => None,
            },
            Expr::Path(p) => {
                let n = path_string(e)?;
                if self.os() && p.path.segments.len() == 2 && p.path.segments[1].ident == "MAX" {
                    return match p.path.segments[0].ident.to_string().as_str() {
                        "u32" => Some(Ty::U32),
                        "u64" | "usize" => Some(Ty::U64),
                        _ => None,
                    };
                }
                if let Some((_, t)) = self.mod_const(&p.path.segments.iter().map(|s| s.ident.to_string()).collect::<Vec<_>>(), env) {
                    return Some(t);
                }
                if p.path.segments.len() != 1 {
                    return None;
                }
                if let Some(i) = env.find(&n) {
                    return Some(self.deref(&env.vars[i].ty));
                }
                if let Some((_, t)) = self.cx.object_statics.iter().find(|(s, _)| *s == n) {
                    return Some(t.clone());
                }
                if let Some(DepItem::Const(_, t)) = self.cx.dep_item(&n) {
                    return Some(t.clone());
                }
                self.cx.consts.get(&n).or_else(|| self.cx.extern_consts.get(&n)).cloned()
            }
            Expr::Field(fe) => {
                let base = self.ty_of(&fe.base, env)?;
                if let Ty::Obj(o) = &base {
                    return self.object_field(o, &fe.member).ok().map(|(_, t)| t);
                }
                self.field_ty(&base, &fe.member)
            }
            Expr::Reference(r) => match &*r.expr {
                Expr::Unary(u) if matches!(u.op, UnOp::Deref(_)) => match self.ty_of(&u.expr, env)? {
                    Ty::Ptr(t) if matches!(*t, Ty::Obj(_)) => Some(*t),
                    _ => None,
                },
                e @ (Expr::Path(_) | Expr::Index(_)) if self.cx.multi => match self.ty_of(e, env)? {
                    Ty::Slice(_) => Some(Ty::Slice(r.mutability.is_some())),
                    _ => None,
                },
                _ => None,
            },
            Expr::Index(ix) => match self.deref(&self.ty_of(&ix.expr, env)?) {
                Ty::Vec(e) if self.os() && range_of(&ix.index).is_some() && matches!(*e, Ty::U8) => Some(Ty::Vec(Box::new(Ty::U8))),
                Ty::Str if self.os() && range_of(&ix.index).is_some() => Some(Ty::Vec(Box::new(Ty::U8))),
                Ty::Array(t, _) => Some(*t),
                Ty::Slice(_) if range_of(&ix.index).is_none() => Some(Ty::U8),
                Ty::Slice(m) => Some(Ty::Slice(m)),
                _ => None,
            },
            Expr::Binary(b) => match b.op {
                BinOp::Eq(_) | BinOp::Ne(_) | BinOp::Lt(_) | BinOp::Le(_) | BinOp::Gt(_) | BinOp::Ge(_) | BinOp::And(_)
                | BinOp::Or(_) => Some(Ty::Bool),
                BinOp::Shl(_) | BinOp::Shr(_) => self.ty_of(&b.left, env),
                _ => self.ty_of(&b.left, env).or_else(|| self.ty_of(&b.right, env)),
            },
            Expr::Unary(u) => self.ty_of(&u.expr, env),
            Expr::Cast(c) => self.cx.ty(&c.ty, self.self_ty).ok(),
            Expr::MethodCall(m) => {
                if m.method == "contains" && range_of(&m.receiver).is_some() {
                    return Some(Ty::Bool);
                }
                if let Some(t) = self.os_chain_ty(m, env) {
                    return Some(t);
                }
                let r = self.deref(&self.ty_of(&m.receiver, env)?);
                match (r, m.method.to_string().as_str()) {
                    (Ty::U64, "is_multiple_of") => Some(Ty::Bool),
                    (Ty::U64, "checked_add" | "checked_sub") => Some(Ty::Option(Box::new(Ty::U64))),
                    (Ty::I64, "unsigned_abs") => Some(Ty::U64),
                    (Ty::Slice(_), "len") => Some(Ty::U64),
                    (Ty::Slice(_), "as_ptr" | "as_mut_ptr") => Some(Ty::Ptr(Box::new(Ty::U8))),
                    (Ty::Slice(_), "get") => Some(Ty::Option(Box::new(Ty::Slice(false)))),
                    (Ty::U64, _) => Some(Ty::U64),
                    (Ty::Adt(s), _) => self.cx.fns.get(&format!("{s}::{}", m.method)).map(|f| f.ret.clone()),
                    (Ty::Ptr(e), "add") => Some(Ty::Ptr(e)),
                    (Ty::Ptr(e), "read_volatile" | "read") => Some(*e),
                    (Ty::Option(a), "ok_or") => {
                        let e = m.args.first().and_then(|e| self.ty_of(e, env)).unwrap_or(Ty::Infer);
                        Some(Ty::Result(a, Box::new(e)))
                    }
                    (Ty::Result(a, _), "ok") => Some(Ty::Option(a)),
                    (Ty::Option(a), "expect") => Some(*a),
                    (Ty::Lock(t), "lock") if !self.cx.unit.mutex_type.is_empty() => Some(*t),
                    (Ty::Option(a), "as_ref") if !self.cx.unit.mutex_type.is_empty() && !owns(&a) => Some(Ty::Option(a)),
                    (Ty::Atomic(t), "load" | "swap") => Some(*t),
                    (Ty::Atomic(_), "store") => Some(Ty::Unit),
                    (Ty::Cell(t), "get") => Some(Ty::Cell(t)),
                    (Ty::Cell(t), "as_ref") => match *t {
                        Ty::Option(a) => match *a {
                            Ty::Arc(n) => Some(Ty::Option(Box::new(Ty::Obj(n)))),
                            _ => None,
                        },
                        _ => None,
                    },
                    (r, _) => self.os_method_ty(&r, m, env),
                }
            }
            Expr::Try(t) => match self.ty_of(&t.expr, env)? {
                Ty::Result(a, _) | Ty::Option(a) => Some(*a),
                _ => None,
            },
            Expr::Unsafe(u) => match u.block.stmts.last() {
                Some(Stmt::Expr(e, None)) => self.ty_of(e, env),
                _ => None,
            },
            Expr::Block(b) => match b.block.stmts.last() {
                Some(Stmt::Expr(e, None)) => self.ty_of(e, env),
                _ => None,
            },
            Expr::Macro(m) if self.os() && m.mac.path.is_ident("matches") => Some(Ty::Bool),
            Expr::Macro(m) if m.mac.path.segments.last().is_some_and(|s| s.ident == "addr_of" || s.ident == "addr_of_mut") => {
                Some(Ty::Ptr(Box::new(Ty::Unit)))
            }
            Expr::Call(c) if self.os() && path_string(&c.func).as_deref() == Some("Some") && c.args.len() == 1 => {
                Some(Ty::Option(Box::new(self.ty_of(&c.args[0], env)?)))
            }
            Expr::Call(c) => {
                let p = path_string(&c.func)?;
                // A device read in a device function: a `u32`.
                if self.mmio
                    && self.cx.resolve(&p) == "core::ptr::read_volatile"
                    && let [a] = &c.args.iter().collect::<Vec<_>>()[..]
                    && raw_ptr(a, "u64").is_none()
                {
                    return Some(Ty::U32);
                }
                if let Some((en, v)) = p.split_once("::")
                    && let en = if en == "Self" { self.self_ty.unwrap_or("Self") } else { en }
                    && self.cx.variant_fields.contains_key(&format!("{en}::{v}"))
                {
                    return Some(Ty::Adt(en.to_string()));
                }
                if let Some(i) = env.find(&p)
                    && let Ty::Fn(_, r) = &env.vars[i].ty
                {
                    return Some((**r).clone());
                }
                if let Some((d, fname)) = self.cx.dep_of(&p) {
                    return d.fns.get(&fname).map(|s| s.ret.clone());
                }
                let mut key = p.strip_prefix("Self::").map(|r| format!("{}::{r}", self.self_ty.unwrap_or(""))).unwrap_or(p.clone());
                // A function of another file of the unit (`vfs::lookup`).
                if self.cx.multi
                    && !self.cx.fns.contains_key(&key)
                    && let Some((md, name)) = self.cx.resolve(&p).rsplit_once("::")
                    && self.cx.unit_module(md)
                {
                    key = name.to_string();
                }
                if let Some(s) = self.cx.fns.get(&key).or_else(|| self.cx.opaques.get(&key)) {
                    if !s.generics.is_empty() {
                        return None;
                    }
                    return Some(s.ret.clone());
                }
                if let Some(t) = self.os_call_ty(&self.cx.resolve(&p)) {
                    return Some(t);
                }
                self.cx.extern_fns.get(&p).map(|(_, t)| t.clone())
            }
            _ => None,
        }
    }

    /// A guard is used as the value it guards.
    fn deref(&self, t: &Ty) -> Ty {
        match t {
            Ty::Guard(s) | Ty::SGuard(s) => self.cx.static_ty(s).cloned().unwrap_or(Ty::Infer),
            Ty::FGuard(_, _, t) => (**t).clone(),
            Ty::Glue(n) => Ty::Adt(n.clone()),
            t => t.clone(),
        }
    }

    fn field_ty(&self, base: &Ty, m: &Member) -> Option<Ty> {
        match (self.deref(base), m) {
            (Ty::Adt(s) | Ty::Owned(s), Member::Named(id)) => {
                self.cx.struct_fields(&s)?.iter().find(|(n, _)| id == n).map(|(_, t)| t.clone())
            }
            (Ty::Tuple(ts), Member::Unnamed(i)) => ts.get(i.index as usize).cloned(),
            // A field of a tuple struct (`f0`, ...).
            (Ty::Adt(s), Member::Unnamed(i)) => {
                let n = format!("f{}", i.index);
                self.cx.structs.get(&s)?.iter().find(|(m, _)| *m == n).map(|(_, t)| t.clone())
            }
            _ => None,
        }
    }

    fn field(&self, base: &Val, m: &Member) -> R<Val> {
        let f = self.file();
        let ty = self.field_ty(&base.ty, m).ok_or_else(|| format!("{f}:{}: unknown field", line_of(m.span())))?;
        let t = match (self.deref(&base.ty), m) {
            (Ty::Tuple(ts), Member::Unnamed(i)) => proj(&base.p(), i.index as usize, ts.len()),
            (Ty::Adt(_), Member::Unnamed(i)) => format!("{}.f{}", base.p(), i.index),
            (_, Member::Named(id)) => format!("{}.{}", base.p(), lean_ident(&id.to_string())),
            _ => return err(m.span(), f, "unsupported field"),
        };
        Ok(Val { t, ty })
    }

    fn expr(&mut self, e: &'a Expr, env: Env, exp: Option<Ty>, k: K<'a>) -> R<String> {
        let f = self.file();
        if let Some(r) = self.os_place(e, &env, &exp, k.clone()) {
            return r;
        }
        if let Some(r) = self.record_as_object(e, &env, &exp, k.clone()) {
            return r;
        }
        if let Expr::Index(ix) = e
            && let Some(r) = self.os_list_index(ix, env.clone(), k.clone())
        {
            return r;
        }
        // An array literal (in the `os` crate): a list of values.
        if self.os() && matches!(e, Expr::Array(_) | Expr::Repeat(_)) {
            return self.os_list_expr(e, env, exp, k);
        }
        match e {
            // A string literal (in the `os` crate, or in a unit with a
            // writer of `write!`): its UTF-8 bytes.
            Expr::Lit(l) if self.strs() && matches!(l.lit, Lit::Str(_)) => {
                let Lit::Str(sl) = &l.lit else { unreachable!() };
                k(self, env, Val { t: bytes_list(sl.value().as_bytes()), ty: Ty::Str })
            }
            Expr::Lit(l) => {
                let (t, ty) = lit(&l.lit, exp.as_ref(), f)?;
                k(self, env, Val { t, ty })
            }
            Expr::Paren(p) => self.expr(&p.expr, env, exp, k),
            Expr::Group(g) => self.expr(&g.expr, env, exp, k),
            Expr::Path(_) => {
                let borrow = std::mem::take(&mut self.borrow_next);
                let v = self.path_val(e, &env, exp.as_ref())?;
                // A variable holding an `Arc` used by value is moved out.
                let n = path_string(e).unwrap_or_default();
                if let Some(i) = env.find(&n)
                    && owns(&env.vars[i].ty)
                    && !borrow
                {
                    if !env.vars[i].owned {
                        return err(e.span(), f, format!("`{n}` moved out of a closure or twice"));
                    }
                    if env.loop_base.last().is_some_and(|&b| i < b) {
                        return err(e.span(), f, format!("`{n}` moved inside a loop"));
                    }
                    let mut env = env;
                    env.vars[i].owned = false;
                    return k(self, env, v);
                }
                k(self, env, v)
            }
            Expr::Binary(b) => self.binary(b, env, exp, k),
            Expr::Unary(u) => match u.op {
                UnOp::Not(_) => self.expr(
                    &u.expr,
                    env,
                    exp,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                        let t = if v.ty == Ty::Bool { format!("!{}", v.p()) } else { format!("~~~{}", v.p()) };
                        k(fx, env, Val { t, ty: v.ty })
                    }),
                ),
                // `*x.f.get()`: the value of an object's `UnsafeCell` field.
                // `*x` for a local `x` of an integer or `bool` type: `x` is a
                // reference to it (a closure's pattern binding, by Rust's
                // default binding modes: the subset has no other references
                // to integers), and `*x` its value.
                UnOp::Deref(_)
                    if let Expr::Path(_) = &*u.expr
                        && let Some(i) = env.find(&path_string(&u.expr).unwrap_or_default())
                        && matches!(env.vars[i].ty, Ty::U64 | Ty::U32 | Ty::U8 | Ty::Bool) =>
                {
                    self.expr(&u.expr, env, exp, k)
                }
                UnOp::Deref(_) if self.cell_of(&u.expr, &env).is_some() => {
                    if !env.in_unsafe {
                        return err(u.span(), f, "dereferencing an `UnsafeCell` outside `unsafe`");
                    }
                    let borrow = std::mem::take(&mut self.borrow_next);
                    let (base, field, inner) = self.cell_of(&u.expr, &env).expect("cell");
                    if owns(&inner) && !borrow {
                        return err(u.span(), f, "moving out of an `UnsafeCell`");
                    }
                    self.borrow(
                        base,
                        env,
                        None,
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, b: Val| {
                            let st = fx.st(&env)?;
                            k(fx, env, Val { t: format!("{st}.{field} {}", b.p()), ty: inner.clone() })
                        }),
                    )
                }
                // `-x` of an `i64` (in the `os` crate): `Rust.negI64` (overflows
                // for `i64::MIN`, as rustc's checked negation).
                UnOp::Neg(_) if self.os() => {
                    let want = if exp == Some(Ty::I32) { Ty::I32 } else { Ty::I64 };
                    self.expr(
                        &u.expr,
                        env,
                        Some(want),
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| match v.ty {
                            Ty::I64 => fx.bind(format!("Rust.negI64 c.ov {}", v.p()), Ty::I64, env, k.clone()),
                            // `-x` of an `i32` (`-kind.signal()`).
                            Ty::I32 => fx.bind(format!("Rust.negI32 c.ov {}", v.p()), Ty::I32, env, k.clone()),
                            _ => err(u.span(), fx.file(), "a negation of an `i64` or an `i32` only"),
                        }),
                    )
                }
                _ => err(u.span(), f, "unsupported unary operator"),
            },
            // `x.f.get()`: a pointer to an object's `UnsafeCell<usize>` field,
            // only passed on (to an opaque function).
            Expr::MethodCall(mc)
                if mc.method == "get"
                    && let Some((base, field, Ty::U64)) = self.cell_of(e, &env) =>
            {
                let _ = mc;
                self.borrow(
                    base,
                    env,
                    None,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, b: Val| {
                        k(fx, env, Val { t: b.t.clone(), ty: Ty::FieldPtr(b.t, field.clone()) })
                    }),
                )
            }
            Expr::Cast(c) if let Some(r) = self.os_cast(c, env.clone(), k.clone()) => r,
            // `r as *const _ as usize` (or `*const T`) for a reference `r` to
            // an object `T` (in a unit with a writer of `write!`): the
            // object's address.
            Expr::Cast(c)
                if !self.cx.unit.fmt_writers.is_empty()
                    && let Expr::Cast(inner) = &*c.expr
                    && let Type::Ptr(pt) = &*inner.ty
                    && matches!(pt.mutability, syn::PointerMutability::Const(_))
                    && let Some(Ty::Obj(o)) = self.ty_of(&inner.expr, &env)
                    && (matches!(&*pt.elem, Type::Infer(_)) || self.cx.object_name(&pt.elem).as_deref() == Some(o.as_str()))
                    && self.cx.ty(&c.ty, self.self_ty).is_ok_and(|t| t == Ty::U64) =>
            {
                self.expr(
                    &inner.expr,
                    env,
                    None,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                        if !matches!(v.ty, Ty::Obj(_)) {
                            return err(c.span(), fx.file(), "unsupported cast");
                        }
                        k(fx, env, Val { t: v.t, ty: Ty::U64 })
                    }),
                )
            }
            Expr::Cast(c) => {
                // Between `usize`/`u64` and raw pointers (all addresses
                // here), `u8` to `u64`, `u64` to `u8` (truncation).
                let to = self.cx.ty(&c.ty, self.self_ty)?;
                let from = self.ty_of(&c.expr, &env);
                match (&from, &to) {
                    (Some(Ty::U64) | None, Ty::U64) => self.expr(&c.expr, env, Some(Ty::U64), k),
                    (Some(Ty::Ptr(_)), Ty::U64 | Ty::Ptr(_)) | (Some(Ty::U64) | None, Ty::Ptr(_)) => {
                        let is_ref = matches!(&*c.expr, Expr::Reference(r) if r.mutability.is_none());
                        let exp = if from.is_none() && !is_ref { Some(Ty::U64) } else { None };
                        self.expr(
                            &c.expr,
                            env,
                            exp,
                            Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                                // `&o as *const T` for an object `o` of type
                                // `T`: its address.
                                let obj_ok = matches!((&v.ty, &to), (Ty::Obj(a), Ty::Ptr(b)) if **b == Ty::Obj(a.clone()));
                                if !matches!(v.ty, Ty::U64 | Ty::Ptr(_)) && !obj_ok {
                                    return err(c.span(), fx.file(), format!("unsupported cast {:?} {:?}", v.ty, to));
                                }
                                k(fx, env, Val { t: v.t, ty: to.clone() })
                            }),
                        )
                    }
                    (Some(Ty::U8), Ty::U64) => self.expr(
                        &c.expr,
                        env,
                        Some(Ty::U8),
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                            k(fx, env, Val { t: format!("Rust.u8ToU64 {}", v.p()), ty: Ty::U64 })
                        }),
                    ),
                    (Some(Ty::U64), Ty::U8) => self.expr(
                        &c.expr,
                        env,
                        Some(Ty::U64),
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                            k(fx, env, Val { t: format!("Rust.u64ToU8 {}", v.p()), ty: Ty::U8 })
                        }),
                    ),
                    (Some(Ty::U8), Ty::U8) => self.expr(&c.expr, env, Some(Ty::U8), k),
                    // `u16` to `usize`/`u64`: zero extension.
                    (Some(Ty::U16), Ty::U64) => self.expr(
                        &c.expr,
                        env,
                        Some(Ty::U16),
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                            k(fx, env, Val { t: format!("Rust.u16ToU64 {}", v.p()), ty: Ty::U64 })
                        }),
                    ),
                    // Between `i64` and `u64`/`usize`: the same 64 bits.
                    (Some(Ty::I64), Ty::U64) | (Some(Ty::U64), Ty::I64) | (Some(Ty::I64), Ty::I64) => {
                        let from = from.clone();
                        self.expr(
                            &c.expr,
                            env,
                            from,
                            Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                                if !matches!(v.ty, Ty::I64 | Ty::U64) {
                                    return err(c.span(), fx.file(), "unsupported cast");
                                }
                                k(fx, env, Val { t: v.t, ty: to.clone() })
                            }),
                        )
                    }
                    // `u32` to `i64` (in the `os` crate): zero extension.
                    (Some(Ty::U32), Ty::I64) if self.os() => self.expr(
                        &c.expr,
                        env,
                        Some(Ty::U32),
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                            k(fx, env, Val { t: format!("UInt32.toUInt64 {}", v.p()), ty: Ty::I64 })
                        }),
                    ),
                    // `i32` to `i64`: sign extension.
                    (Some(Ty::I32), Ty::I64) => self.expr(
                        &c.expr,
                        env,
                        Some(Ty::I32),
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                            k(fx, env, Val { t: format!("Rust.sext32 {}", v.p()), ty: Ty::I64 })
                        }),
                    ),
                    // `u32` to `usize`/`u64` (zero extension), and back
                    // (truncation), in a unit of several files.
                    (Some(Ty::U32), Ty::U64) if self.cx.multi => self.expr(
                        &c.expr,
                        env,
                        Some(Ty::U32),
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                            k(fx, env, Val { t: format!("UInt32.toUInt64 {}", v.p()), ty: Ty::U64 })
                        }),
                    ),
                    (Some(Ty::U32), Ty::U32) if self.cx.multi => self.expr(&c.expr, env, Some(Ty::U32), k),
                    // To `i64` from a value whose type is only known once it is
                    // translated (in the `os` crate: `Errno::ENOSYS.0 as i64`).
                    (None, Ty::I64) if self.os() => self.expr(
                        &c.expr,
                        env,
                        None,
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                            let t = match v.ty {
                                Ty::U32 => format!("UInt32.toUInt64 {}", v.p()),
                                Ty::I32 => format!("Rust.sext32 {}", v.p()),
                                Ty::I64 | Ty::U64 => v.t.clone(),
                                _ => return err(c.span(), fx.file(), "unsupported cast"),
                            };
                            k(fx, env, Val { t, ty: Ty::I64 })
                        }),
                    ),
                    _ => err(c.span(), f, "unsupported cast"),
                }
            }
            Expr::Try(t) => self.try_(t, env, k),
            Expr::ForLoop(fl) => self.for_loop(fl, env, k),
            Expr::Loop(l) if self.thread_loop => self.thread_loop_(l, env, exp, k),
            Expr::Loop(l) => self.loop_(l, env, k),
            Expr::While(w) => self.while_(w, env, k),
            Expr::Continue(c) => {
                if c.label.is_some() {
                    return err(c.span(), f, "labelled `continue`");
                }
                self.jump("next", &env, c.span())
            }
            // `break v` of a thread's run loop: `v` is the loop's value,
            // carried in its state (the hidden local `#brk`).
            Expr::Break(b) if self.thread_loop && b.label.is_none() && b.expr.is_some() => {
                let Some(i) = env.find(THREAD_BRK) else { return err(b.span(), f, "`break` with a value outside the run loop") };
                if env.loops.len() != 1 {
                    return err(b.span(), f, "`break` with a value inside a nested loop");
                }
                let t = env.vars[i].ty.clone();
                let span = b.span();
                self.expr(
                    b.expr.as_deref().expect("value"),
                    env,
                    Some(t.clone()),
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                        if v.ty != t {
                            return err(span, fx.file(), "a `break` value of another type");
                        }
                        let mut env = env;
                        fx.let_("brk", &v.t, move |fx, x| {
                            env.vars[i].lean = x;
                            fx.jump("brk", &env, span)
                        })
                    }),
                )
            }
            Expr::Break(b) => {
                if b.label.is_some() || b.expr.is_some() {
                    return err(b.span(), f, "`break` with a label or a value");
                }
                self.jump("brk", &env, b.span())
            }
            Expr::Field(fe) => {
                let borrowing = std::mem::take(&mut self.borrow_field);
                self.borrow(
                &fe.base,
                env,
                None,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, b: Val| {
                    // A field of an owned struct (in the `os` crate) that owns a
                    // value is only borrowed: moving it out is refused.
                    if let Ty::Owned(_) = fx.deref(&b.ty)
                        && let Some(t) = fx.field_ty(&b.ty, &fe.member)
                        && (owns(&t) || fx.drops_opaquely(&t))
                        && !borrowing
                    {
                        return err(fe.span(), fx.file(), "a field that owns a value moved out of a struct");
                    }
                    // A plain field of an object: a read of the state.
                    if let Ty::Obj(o) | Ty::Arc(o) = &b.ty {
                        let (n, t) = fx.object_field(o, &fe.member)?;
                        if matches!(t, Ty::Atomic(_) | Ty::Cell(_)) {
                            return err(fe.span(), fx.file(), "an atomic or `UnsafeCell` field is only used through its methods");
                        }
                        let st = fx.st(&env)?;
                        return k(fx, env, Val { t: format!("{st}.{o}_{n} {}", b.p()), ty: t });
                    }
                    let v = fx.field(&b, &fe.member)?;
                    k(fx, env, v)
                }),
            )
            }
            // `&S[i]` (or `S[i]`, as the base of a field or method) for a
            // `static` array of objects: the element's address (`i` is
            // checked).
            Expr::Reference(_) | Expr::Index(_)
                if let Some(ix) = (match e {
                    Expr::Reference(r) if r.mutability.is_none() => match &*r.expr {
                        Expr::Index(ix) => Some(ix),
                        _ => None,
                    },
                    Expr::Index(ix) => Some(ix),
                    _ => None,
                })
                    && let Some(n) = path_string(&ix.expr)
                    && let Some((_, Ty::Array(elem, len))) = self.cx.object_statics.iter().find(|(s, _)| *s == n).cloned() =>
            {
                let arr = format!("c.{}", lean_ident(&n));
                self.expr(
                    &ix.index,
                    env,
                    Some(Ty::U64),
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, i: Val| {
                        if i.ty != Ty::U64 {
                            return err(ix.span(), fx.file(), "a `usize` index");
                        }
                        let op = format!("Rust.index {}.toNat {arr} {}", paren(&len), i.p());
                        fx.bind(op, (*elem).clone(), env, k.clone())
                    }),
                )
            }
            // `&*x.f.get()`: the value of an object's `UnsafeCell` field.
            Expr::Reference(r)
                if r.mutability.is_none()
                    && let Expr::Unary(u) = &*r.expr
                    && matches!(u.op, UnOp::Deref(_))
                    && self.cell_of(&u.expr, &env).is_some() =>
            {
                let ue: &'a Expr = &r.expr;
                self.borrow_next = true;
                self.expr(ue, env, exp, k)
            }
            // `&s`, `&mut s` for a byte slice `s` (a stack byte array), and
            // `&s[..]`, `&mut s[..]`: the slice.
            Expr::Reference(r)
                if self.cx.multi
                    && matches!(&*r.expr, Expr::Path(_) | Expr::Index(_))
                    && matches!(self.ty_of(&r.expr, &env), Some(Ty::Slice(_))) =>
            {
                if r.mutability.is_some() && !matches!(self.ty_of(&r.expr, &env), Some(Ty::Slice(true))) {
                    return err(r.span(), f, "`&mut` of a shared byte slice");
                }
                let m = r.mutability.is_some();
                self.expr(
                    &r.expr,
                    env,
                    None,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| k(fx, env, Val { t: v.t, ty: Ty::Slice(m) })),
                )
            }
            // `&x` of a value (in the `os` crate): a string, a list, a struct
            // (a borrow of a variable, or a temporary that owns no `Arc`).
            Expr::Reference(r) if r.mutability.is_none() && let Some(res) = self.os_ref(r, env.clone(), exp.clone(), k.clone()) => res,
            // `&x` for a variable: a borrow.
            Expr::Reference(r) if r.mutability.is_none() && matches!(&*r.expr, Expr::Path(_)) => {
                let x: &'a Expr = &r.expr;
                self.borrow(
                    x,
                    env,
                    exp,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                        // `&Arc<T>` is the object's address.
                        let ty = match &v.ty {
                            Ty::Arc(o) => Ty::Obj(o.clone()),
                            Ty::Obj(_) => v.ty.clone(),
                            _ => return err(e.span(), fx.file(), "a reference to something other than an object"),
                        };
                        k(fx, env, Val { t: v.t, ty })
                    }),
                )
            }
            // `&*(p as *const T)` for an object `T`.
            Expr::Reference(r) if r.mutability.is_none() => {
                let Expr::Unary(u) = &*r.expr else { return err(e.span(), f, "unsupported reference") };
                if !matches!(u.op, UnOp::Deref(_)) {
                    return err(e.span(), f, "unsupported reference");
                }
                if !env.in_unsafe {
                    return err(e.span(), f, "dereferencing a raw pointer outside `unsafe`");
                }
                self.expr(
                    &u.expr,
                    env,
                    None,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, p: Val| {
                        let Ty::Ptr(t) = &p.ty else { return err(e.span(), fx.file(), "unsupported reference") };
                        let Ty::Obj(o) = &**t else { return err(e.span(), fx.file(), "a reference to an object only") };
                        fx.bind(format!("Rust.objRef {}", p.p()), Ty::Obj(o.clone()), env, k.clone())
                    }),
                )
            }
            // `s[i]` for a byte slice `s`: the byte at `s.ptr + i` of the
            // memory, a panic if `i` is out of bounds.
            // `s[lo..hi]`, `s[..hi]`, `s[lo..]` for a byte slice `s`: the
            // subslice, a panic unless `lo <= hi <= s.len()`.
            Expr::Index(ix)
                if self.cx.multi && matches!(self.ty_of(&ix.expr, &env), Some(Ty::Slice(_))) && range_of(&ix.index).is_some() =>
            {
                let r = range_of(&ix.index).expect("range");
                if !matches!(r.limits, syn::RangeLimits::HalfOpen(_)) {
                    return err(r.span(), f, "a range `lo..hi`");
                }
                let mutable = matches!(self.ty_of(&ix.expr, &env), Some(Ty::Slice(true)));
                let mut es: Vec<(&'a Expr, Option<Ty>)> = vec![(&*ix.expr, None)];
                if let Some(lo) = &r.start {
                    es.push((&**lo, Some(Ty::U64)));
                }
                if let Some(hi) = &r.end {
                    es.push((&**hi, Some(Ty::U64)));
                }
                let (has_lo, has_hi) = (r.start.is_some(), r.end.is_some());
                self.exprs(
                    es,
                    env,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                        if vs[1..].iter().any(|v| v.ty != Ty::U64) {
                            return err(ix.span(), fx.file(), "`usize` bounds");
                        }
                        let lo = if has_lo { vs[1].p() } else { "(0 : UInt64)".into() };
                        let hi = if has_hi { vs[vs.len() - 1].p() } else { format!("{}.len", vs[0].p()) };
                        let op = format!("Rust.subslice {} {lo} {hi}", vs[0].p());
                        fx.bind(op, Ty::Slice(mutable), env, k.clone())
                    }),
                )
            }
            Expr::Index(ix) if self.cx.multi && matches!(self.ty_of(&ix.expr, &env), Some(Ty::Slice(_))) => {
                self.exprs(
                    vec![(&*ix.expr, None), (&*ix.index, Some(Ty::U64))],
                    env,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                        if vs[1].ty != Ty::U64 {
                            return err(ix.span(), fx.file(), "a `usize` index");
                        }
                        let st = fx.st(&env)?;
                        let op = format!("Rust.sliceIndex {st}.mem {} {}", vs[0].p(), vs[1].p());
                        fx.bind(op, Ty::U8, env, k.clone())
                    }),
                )
            }
            Expr::Index(ix) => self.exprs(
                vec![(&*ix.expr, None), (&*ix.index, Some(Ty::U64))],
                env,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                    let Ty::Array(elem, len) = fx.deref(&vs[0].ty) else {
                        return err(ix.span(), fx.file(), "indexing a non-array");
                    };
                    let op = format!("Rust.index {}.toNat {} {}", paren(&len), vs[0].p(), vs[1].p());
                    fx.bind(op, *elem, env, k.clone())
                }),
            ),
            Expr::MethodCall(m) => self.method_call(m, env, exp, k),
            Expr::Call(c) => self.call(c, env, exp, k),
            Expr::Tuple(t) if t.elems.is_empty() => k(self, env, Val::unit()),
            Expr::Tuple(t) => {
                let exps: Vec<Option<Ty>> = match &exp {
                    Some(Ty::Tuple(ts)) if ts.len() == t.elems.len() => ts.iter().cloned().map(Some).collect(),
                    _ => vec![None; t.elems.len()],
                };
                let es = t.elems.iter().zip(exps).collect();
                self.exprs(
                    es,
                    env,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                        let t = tuple_term(&vs.iter().map(|v| v.t.clone()).collect::<Vec<_>>());
                        let ty = Ty::Tuple(vs.iter().map(|v| v.ty.clone()).collect());
                        k(fx, env, Val { t, ty })
                    }),
                )
            }
            Expr::Struct(s) => {
                if s.qself.is_none()
                    && s.path.segments.len() == 1
                    && let Some(r) = self.os_struct(s, &s.path.segments[0].ident.to_string(), env.clone(), k.clone())
                {
                    return r;
                }
                if s.rest.is_some() || s.qself.is_some() || s.path.segments.len() != 1 {
                    return err(s.span(), f, "unsupported struct expression");
                }
                let mut name = s.path.segments[0].ident.to_string();
                if name == "Self"
                    && let Some(t) = self.self_ty
                {
                    name = t.to_string();
                }
                if let Some(r) = self.os_struct(s, &name, env.clone(), k.clone()) {
                    return r;
                }
                // A struct of a dependency (`PagePerms { .. }`) by its qualified name.
                if !self.cx.structs.contains_key(&name)
                    && let Some(q) = self.cx.dep_adt(&name)
                    && self.cx.struct_fields(&q).is_some()
                {
                    name = q;
                }
                let fields = self.cx.struct_fields(&name).ok_or_else(|| format!("{f}: unknown struct `{name}`"))?;
                if fields.len() != s.fields.len() {
                    return err(s.span(), f, "every field must be given");
                }
                let mut es = Vec::new();
                let mut names = Vec::new();
                for fv in &s.fields {
                    let Member::Named(id) = &fv.member else { return err(fv.span(), f, "unnamed field") };
                    let fty = fields.iter().find(|(n, _)| id == n).map(|(_, t)| t.clone());
                    es.push((&fv.expr, fty));
                    names.push(lean_ident(&id.to_string()));
                }
                self.exprs(
                    es,
                    env,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                        let parts: Vec<String> = names.iter().zip(&vs).map(|(n, v)| format!("{n} := {}", v.t)).collect();
                        let t = format!("({{ {} }} : {name})", parts.join(", "));
                        k(fx, env, Val { t, ty: Ty::Adt(name.clone()) })
                    }),
                )
            }
            Expr::Block(b) => {
                if b.label.is_some() {
                    return err(b.span(), f, "labelled block");
                }
                self.block(&b.block, env, exp, k)
            }
            Expr::Unsafe(u) => {
                let was = env.in_unsafe;
                let mut env = env;
                env.in_unsafe = true;
                self.block(
                    &u.block,
                    env,
                    exp,
                    Rc::new(move |fx: &mut Fcx<'a>, mut env: Env, v: Val| {
                        env.in_unsafe = was;
                        k(fx, env, v)
                    }),
                )
            }
            Expr::If(i) => self.if_(i, env, exp, k),
            Expr::Match(m) => self.match_(m, env, exp, k),
            Expr::Macro(m) => self.mac(&m.mac, env, k),
            Expr::Return(r) => {
                let ret = self.ret.clone();
                let finish: K<'a> = Rc::new(|fx: &mut Fcx<'a>, env: Env, v: Val| fx.finish(&env, &v));
                match &r.expr {
                    Some(e) => self.expr(e, env, Some(ret), finish),
                    None => finish(self, env, Val::unit()),
                }
            }
            Expr::Assign(a) => self.assign(&a.left, None, &a.right, env, k),
            _ => err(e.span(), f, "unsupported expression"),
        }
    }

    /// `e?`: on `Err(x)` (`None`) the function returns `Err(x)` (`None`),
    /// with its state as it is (lock guards written back), as `return`.
    fn try_(&mut self, t: &'a syn::ExprTry, env: Env, k: K<'a>) -> R<String> {
        if let Some(r) = self.closure_try(t, env.clone(), k.clone()) {
            return r;
        }
        let fret = self.ret.clone();
        self.expr(
            &t.expr,
            env,
            None,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                let f = fx.file();
                // `?` converting the error with `From` (`impl From<E> for E2` of the unit).
                let mut conv: Option<String> = None;
                let (ok_pat, ty, err_val) = match (&v.ty, &fret) {
                    (Ty::Result(a, e), Ty::Result(_, e2)) => {
                        if **e != Ty::Infer && **e2 != Ty::Infer && e != e2 {
                            match fx.cx.conversion(e, e2) {
                                Some(l) => conv = Some(l),
                                None => return err(t.span(), f, "`?` would need a `From` conversion"),
                            }
                        }
                        ("ok", (**a).clone(), Some(if conv.is_some() { (**e2).clone() } else { (**e).clone() }))
                    }
                    (Ty::Option(a), Ty::Option(_)) => ("some", (**a).clone(), None),
                    _ => return err(t.span(), f, "`?` on an unsupported type"),
                };
                let x = fx.fresh("x");
                let okb = k(fx, env.clone(), Val { t: x.clone(), ty })?;
                let (err_pat, errb) = match err_val {
                    Some(ety) if conv.is_some() => {
                        let e = fx.fresh("e");
                        let e2 = fx.fresh("e");
                        let r = fx.finish(&env, &Val { t: format!("Rust.Result.err {e2}"), ty: Ty::Result(Box::new(Ty::Infer), Box::new(ety)) })?;
                        let l = conv.clone().expect("conversion");
                        (format!(".err {e}"), format!("Rust.bind ({l} c {e}) (fun {e2} =>\n{r})"))
                    }
                    Some(ety) => {
                        let e = fx.fresh("e");
                        let r = fx.finish(&env, &Val { t: format!("Rust.Result.err {e}"), ty: Ty::Result(Box::new(Ty::Infer), Box::new(ety)) })?;
                        (format!(".err {e}"), r)
                    }
                    None => (".none".to_string(), fx.finish(&env, &Val { t: "Option.none".into(), ty: fret.clone() })?),
                };
                Ok(format!("(match {} with\n| .{ok_pat} {x} =>\n{}\n| {err_pat} =>\n{})", v.p(), indent(&okb), indent(&errb)))
            }),
        )
    }

    /// The variables a loop body assigns (by name): the roots of the
    /// places assigned, compound-assigned, filled, or passed as `&mut self`.
    fn assigned_in(&self, b: &Block) -> Vec<String> {
        struct V<'c> {
            cx: &'c Cx<'c>,
            out: Vec<String>,
        }
        fn root(e: &Expr) -> Option<String> {
            match e {
                Expr::Path(_) => path_string(e).filter(|p| !p.contains("::")),
                Expr::Field(f) => root(&f.base),
                Expr::Index(i) => root(&i.expr),
                Expr::Paren(p) => root(&p.expr),
                _ => None,
            }
        }
        impl<'ast> syn::visit::Visit<'ast> for V<'_> {
            fn visit_expr(&mut self, e: &'ast Expr) {
                match e {
                    Expr::Assign(a) => self.out.extend(root(&a.left)),
                    Expr::Binary(b)
                        if matches!(
                            b.op,
                            BinOp::AddAssign(_)
                                | BinOp::SubAssign(_)
                                | BinOp::MulAssign(_)
                                | BinOp::DivAssign(_)
                                | BinOp::RemAssign(_)
                                | BinOp::BitAndAssign(_)
                                | BinOp::BitOrAssign(_)
                                | BinOp::BitXorAssign(_)
                                | BinOp::ShlAssign(_)
                                | BinOp::ShrAssign(_)
                        ) =>
                    {
                        self.out.extend(root(&b.left))
                    }
                    Expr::MethodCall(m)
                        if m.method == "fill"
                            || m.method == "extend_from_slice"
                            // The list methods that change their receiver
                            // (in the `os` crate; elsewhere a list changed in a
                            // loop body must be returned from the same iteration).
                            || (!self.cx.unit.mutex_type.is_empty()
                                && matches!(m.method.to_string().as_str(), "push" | "push_back" | "remove" | "drain" | "extend"))
                            || self.cx.fns.iter().any(|(k, f)| f.recv == Recv::Mut && k.ends_with(&format!("::{}", m.method)))
                            || self.cx.dep_fns.iter().any(|(k, (f, _))| f.recv == Recv::Mut && k.ends_with(&format!("::{}", m.method))) =>
                    {
                        self.out.extend(root(&m.receiver))
                    }
                    _ => {}
                }
                syn::visit::visit_expr(self, e);
            }
        }
        let mut v = V { cx: self.cx, out: Vec::new() };
        syn::visit::Visit::visit_block(&mut v, b);
        v.out
    }

    /// The loop state: the carried variables' current names (and the
    /// state), as a tuple, and its Lean type.
    fn loop_state(&self, env: &Env, carried: &[usize]) -> (String, String) {
        let mut ts: Vec<String> = carried.iter().map(|&i| env.vars[i].lean.clone()).collect();
        let mut tys: Vec<String> = carried.iter().map(|&i| self.cx.lean_ty(&env.vars[i].ty)).collect();
        if let Some(st) = &env.st {
            ts.push(st.clone());
            tys.push("St".into());
        }
        match ts.len() {
            0 => ("()".into(), "Unit".into()),
            1 => (ts[0].clone(), tys[0].clone()),
            _ => (tuple_term(&ts), format!("({})", tys.join(" × "))),
        }
    }

    /// Bind the components of the loop state `s` to fresh names for the
    /// carried variables (and the state) in `env`.
    fn unpack(&mut self, s: &str, env: &mut Env, carried: &[usize]) -> String {
        let n = carried.len() + usize::from(env.st.is_some());
        let mut pre = String::new();
        for (j, &i) in carried.iter().enumerate() {
            let x = self.fresh(&env.vars[i].rust.clone());
            let v = if n == 1 { s.to_string() } else { proj(s, j, n) };
            let _ = writeln!(pre, "let {x} := {v}");
            env.vars[i].lean = x;
        }
        if env.st.is_some() {
            let x = self.fresh("st");
            let v = if n == 1 { s.to_string() } else { proj(s, carried.len(), n) };
            let _ = writeln!(pre, "let {x} := {v}");
            env.st = Some(x);
        }
        pre
    }

    /// `continue` (`next`) or `break` (`brk`): leave the body with the
    /// carried variables' current values.
    fn jump(&mut self, ctor: &str, env: &Env, span: Span) -> R<String> {
        let Some(carried) = env.loops.last() else { return err(span, self.file(), "`break`/`continue` outside a loop") };
        let base = env.loop_base.last().copied().unwrap_or(0);
        if env.vars[base..].iter().any(|v| v.owned) {
            return err(span, self.file(), "`break`/`continue` while a variable of the loop body holds an `Arc`");
        }
        let (t, _) = self.loop_state(env, carried);
        Ok(format!(".ok (Rust.Ctl.{ctor} {})", paren(&t)))
    }

    /// The variables of `env` a loop body assigns.
    fn carried(&self, body: &Block, env: &Env) -> Vec<usize> {
        let mut names = self.assigned_in(body);
        // A thread's run loop also carries its `break` value and the
        // records it passes by `&mut` (`run_user(&mut frame)`).
        if self.thread_loop {
            names.push(THREAD_BRK.to_string());
            names.extend(procs::mut_refs_in(body));
        }
        // (A `static`'s lock guard is not carried: what it holds is in the
        // state.)
        let mut c: Vec<usize> = names.iter().filter_map(|n| env.find(n)).filter(|&i| !matches!(env.vars[i].ty, Ty::SGuard(_))).collect();
        c.sort_unstable();
        c.dedup();
        c
    }

    /// Translate a loop body: `fun i s => …` (`idx` names the index), and
    /// after the loop `Rust.loopThen`.
    #[allow(clippy::too_many_arguments)]
    fn loop_common(
        &mut self,
        body: &'a Block,
        cond: Option<&'a Expr>,
        env: Env,
        idx: Option<(String, Ty)>,
        elem: Option<(&'a Pat, Ty)>,
        op: impl FnOnce(&mut Self, String, String, String, String) -> R<String>,
        k: K<'a>,
    ) -> R<String> {
        let p = self.loop_parts(body, cond, env, idx, elem, op, k)?;
        Ok(format!("Rust.bind ({}) (fun {} =>\nRust.loopThen {} (fun {} =>\n{}) {})", p.call, p.t, p.t, p.s2, p.after, p.ret))
    }

    /// The parts of a loop's translation (`loop_common`): the call of the
    /// loop's combinator (`op` of the state's type, the result's, the initial
    /// state and the body `fun i s => ..`), and what follows it as a
    /// function of the final state `s2` (the carried variables unpacked).
    #[allow(clippy::too_many_arguments)]
    fn loop_parts(
        &mut self,
        body: &'a Block,
        cond: Option<&'a Expr>,
        env: Env,
        idx: Option<(String, Ty)>,
        elem: Option<(&'a Pat, Ty)>,
        op: impl FnOnce(&mut Self, String, String, String, String) -> R<String>,
        k: K<'a>,
    ) -> R<LoopParts> {
        let carried = self.carried(body, &env);
        let (init, sty) = self.loop_state(&env, &carried);
        let s = self.fresh("s");
        let mut benv = env.clone();
        let pre = self.unpack(&s, &mut benv, &carried);
        let mut binder = String::new();
        if let Some((name, ty)) = idx {
            let i = self.fresh(&name);
            binder = format!("{i} ");
            benv.vars.push(Var::new(name, i, ty));
        }
        // (In the `os` crate a loop may carry a struct with an opaque drop, or
        // a list of `Arc`s it moves values into: `reaped.extend(..)`.)
        if carried.iter().any(|&i| owns(&benv.vars[i].ty) && !(self.os() && matches!(benv.vars[i].ty, Ty::Owned(_) | Ty::Vec(_)))) {
            return err(body.span(), self.file(), "a loop assigns a variable holding an `Arc`");
        }
        benv.loops.push(carried.clone());
        let base = benv.vars.len();
        benv.loop_base.push(base);
        // `for PAT in list`: the element, bound to `PAT` (a name, or a
        // tuple of names and `_`) for one iteration, after the loop's base
        // (a value it holds may be moved in the body; what is not moved is
        // dropped at the end of the iteration).
        if let Some((pat, ety)) = elem {
            let x = self.fresh("x");
            binder = format!("{x} ");
            let f = self.file();
            match (pat, &ety) {
                (Pat::Ident(pi), _) if pi.by_ref.is_none() && pi.subpat.is_none() && pi.mutability.is_none() => {
                    if has_arc(&ety) && !owns(&ety) {
                        return err(pat.span(), f, "an element holding an `Arc` must be destructured");
                    }
                    benv.vars.push(Var::new(pi.ident.to_string(), x, ety.clone()));
                }
                (Pat::Tuple(pt), Ty::Tuple(ts)) if pt.elems.len() == ts.len() => {
                    for (i, (p, t)) in pt.elems.iter().zip(ts).enumerate() {
                        match p {
                            Pat::Wild(_) if has_arc(t) => return err(p.span(), f, "a pattern that drops an `Arc`"),
                            Pat::Wild(_) => {}
                            Pat::Ident(pi) if pi.by_ref.is_none() && pi.subpat.is_none() && pi.mutability.is_none() => {
                                if has_arc(t) && !owns(t) {
                                    return err(p.span(), f, "an element holding an `Arc` must be destructured");
                                }
                                benv.vars.push(Var::new(pi.ident.to_string(), proj(&x, i, ts.len()), t.clone()));
                            }
                            _ => return err(p.span(), f, "only names and `_` in a `for` pattern"),
                        }
                    }
                }
                _ => return err(pat.span(), f, "only a name or a tuple of names and `_` in a `for` pattern"),
            }
        }
        let carried2 = carried.clone();
        let end: K<'a> = Rc::new(move |fx: &mut Fcx<'a>, env: Env, _v: Val| {
            let carried2 = carried2.clone();
            fx.drop_scope(
                env,
                base,
                Box::new(move |fx, env| {
                    let (t, _) = fx.loop_state(&env, &carried2);
                    Ok(format!(".ok (Rust.Ctl.next {})", paren(&t)))
                }),
            )
        });
        let b = match cond {
            None => self.block(body, benv, Some(Ty::Unit), end)?,
            // `while let PAT = e { body }`: `loop { match e { PAT => body, _ => break } }`.
            Some(Expr::Let(l)) => {
                let carried3 = carried.clone();
                let scrut_ty = self.ty_of(&l.expr, &benv);
                self.expr(
                    &l.expr,
                    benv,
                    scrut_ty,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                        if owns(&v.ty) {
                            return err(l.span(), fx.file(), "`while let` on a value holding an `Arc`");
                        }
                        let (t, _) = fx.loop_state(&env, &carried3);
                        let mut env2 = env.clone();
                        let pat = fx.pattern(&l.pat, &v.ty, &mut env2)?;
                        let yes = fx.block(body, env2, Some(Ty::Unit), end.clone())?;
                        Ok(format!("(match {} with\n| {pat} =>\n{}\n| _ =>\n  .ok (Rust.Ctl.brk {}))", v.p(), indent(&yes), paren(&t)))
                    }),
                )?
            }
            // `while c { body }` is `loop { if !c { break; } body }`.
            Some(c) => {
                let carried3 = carried.clone();
                self.expr(
                    c,
                    benv,
                    Some(Ty::Bool),
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                        if v.ty != Ty::Bool {
                            return err(c.span(), fx.file(), "a `while` condition must be a `bool`");
                        }
                        let (t, _) = fx.loop_state(&env, &carried3);
                        let yes = fx.block(body, env, Some(Ty::Unit), end.clone())?;
                        Ok(format!("(if {} = true then\n{}\nelse\n  .ok (Rust.Ctl.brk {}))", v.p(), indent(&yes), paren(&t)))
                    }),
                )?
            }
        };
        let lam = format!("(fun {binder}{s} =>\n{pre}{b})");
        let call = op(self, sty, self.out_ty.clone(), init, lam)?;
        let s2 = self.fresh("s");
        let mut aenv = env.clone();
        let pre2 = self.unpack(&s2, &mut aenv, &carried);
        let after = k(self, aenv, Val::unit())?;
        let ret = if env.loops.is_empty() { "(fun r => .ok r)" } else { "(fun r => .ok (Rust.Ctl.ret r))" };
        let t = self.fresh("t");
        Ok(LoopParts { call, t, s2, after: format!("{pre2}{after}"), ret: ret.to_string(), n: carried.len() + usize::from(env.st.is_some()) })
    }

    /// `for i in lo..hi { body }` (`Rust.forRange`: the measure `hi - lo`
    /// is derived, the recursion structural on it).
    fn for_loop(&mut self, fl: &'a syn::ExprForLoop, env: Env, k: K<'a>) -> R<String> {
        let f = self.file();
        if fl.label.is_some() {
            return err(fl.span(), f, "labelled loop");
        }
        if let Some(r) = self.os_for(fl, env.clone(), k.clone()) {
            return r;
        }
        // `for PAT in v` for a local `v` of type `Vec<T>`: `v` is moved,
        // and each element is bound to `PAT` in turn (`Rust.forList`).
        if let Expr::Path(_) = &*fl.expr
            && let Some(Ty::Vec(elem)) = self.ty_of(&fl.expr, &env)
        {
            let body = &fl.body;
            let pat: &'a Pat = &fl.pat;
            let elem = *elem;
            return self.expr(
                &fl.expr,
                env,
                None,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, l: Val| {
                    let ety = fx.cx.lean_ty(&elem);
                    fx.loop_common(
                        body,
                        None,
                        env,
                        None,
                        Some((pat, elem.clone())),
                        move |_fx, sty, rty, init, lam| {
                            Ok(format!("@Rust.forList {} {} {ety} {} {} {lam}", paren(&sty), paren(&rty), l.p(), paren(&init)))
                        },
                        k.clone(),
                    )
                }),
            );
        }
        // `for PAT in S.iter()` for a `static` array of objects: each
        // element's address in turn (`Rust.forList` over the addresses).
        if let Some((l, elem)) = self.static_iter(&fl.expr) {
            let body = &fl.body;
            let pat: &'a Pat = &fl.pat;
            let ety = self.cx.lean_ty(&elem);
            return self.loop_common(
                body,
                None,
                env,
                None,
                Some((pat, elem.clone())),
                move |_fx, sty, rty, init, lam| {
                    Ok(format!("@Rust.forList {} {} {ety} {l} {} {lam}", paren(&sty), paren(&rty), paren(&init)))
                },
                k,
            );
        }
        let name = match &*fl.pat {
            Pat::Ident(pi) if pi.by_ref.is_none() && pi.subpat.is_none() && pi.mutability.is_none() => pi.ident.to_string(),
            Pat::Wild(_) => "_".to_string(),
            _ => return err(fl.pat.span(), f, "only `for i in lo..hi`"),
        };
        // `(lo..hi).step_by(k)` over `u32` (in a unit of several files),
        // `k` a nonzero literal: `lo`, `lo + k`, ... below `hi`.
        if let Expr::MethodCall(mc) = &*fl.expr
            && mc.method == "step_by"
        {
            let (Some(range), [step]) = (range_of(&mc.receiver), &mc.args.iter().collect::<Vec<_>>()[..]) else {
                return err(fl.expr.span(), f, "only `(lo..hi).step_by(k)`");
            };
            let Some(k_lit) = int_lit(step).filter(|v| *v > 0 && *v <= u32::MAX as u128) else {
                return err(step.span(), f, "`step_by` takes a nonzero literal");
            };
            let (Some(lo), Some(hi), syn::RangeLimits::HalfOpen(_)) = (&range.start, &range.end, &range.limits) else {
                return err(range.span(), f, "only `(lo..hi).step_by(k)`");
            };
            if !self.cx.multi {
                return err(fl.expr.span(), f, "`step_by` only in a unit of several files");
            }
            let body = &fl.body;
            // Over `usize` (in a unit with a writer of `write!`) when the body
            // indexes with the variable (`a[i]`), which fixes its type, as
            // rustc's inference does; `Rust.forRangeStep`.
            let (ety, lean_t, def) = if !self.cx.unit.fmt_writers.is_empty() && indexes_with(body, &name) {
                (Ty::U64, "UInt64", "Rust.forRangeStep")
            } else {
                (Ty::U32, "UInt32", "Rust.forRangeStep32")
            };
            return self.exprs(
                vec![(&**lo, Some(ety.clone())), (&**hi, Some(ety.clone()))],
                env,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                    if vs[0].ty != ety || vs[1].ty != ety {
                        return err(range.span(), fx.file(), "`step_by` over a range of `u32` (or of `usize`, indexing) only");
                    }
                    let (lo, hi) = (vs[0].p(), vs[1].p());
                    fx.loop_common(
                        body,
                        None,
                        env,
                        Some((name.clone(), ety.clone())),
                        None,
                        move |_fx, sty, rty, init, lam| {
                            Ok(format!(
                                "@{def} {} {} {lo} {hi} ({k_lit} : {lean_t}) {} {lam}",
                                paren(&sty),
                                paren(&rty),
                                paren(&init)
                            ))
                        },
                        k.clone(),
                    )
                }),
            );
        }
        // `(lo..hi).rev()`: from `hi - 1` down to `lo`.
        let (iter, rev) = match &*fl.expr {
            Expr::MethodCall(mc) if mc.method == "rev" && mc.args.is_empty() => (&*mc.receiver, true),
            e => (e, false),
        };
        let range = match iter {
            Expr::Range(r) => r,
            Expr::Paren(p) => match &*p.expr {
                Expr::Range(r) => r,
                _ => return err(fl.expr.span(), f, "only `for i in lo..hi`"),
            },
            _ => return err(fl.expr.span(), f, "only `for i in lo..hi`"),
        };
        let rng = if rev { "Rust.forRangeRev" } else { "Rust.forRange" };
        let (Some(lo), Some(hi), syn::RangeLimits::HalfOpen(_)) = (&range.start, &range.end, &range.limits) else {
            return err(range.span(), f, "only `for i in lo..hi`");
        };
        let body = &fl.body;
        self.exprs(
            vec![(&**lo, Some(Ty::U64)), (&**hi, Some(Ty::U64))],
            env,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                if vs[0].ty != Ty::U64 || vs[1].ty != Ty::U64 {
                    return err(range.span(), fx.file(), "a range of `usize`/`u64` only");
                }
                let (lo, hi) = (vs[0].p(), vs[1].p());
                fx.loop_common(
                    body,
                    None,
                    env,
                    Some((name.clone(), Ty::U64)),
                    None,
                    move |_fx, sty, rty, init, lam| Ok(format!("@{rng} {} {} {lo} {hi} {} {lam}", paren(&sty), paren(&rty), paren(&init))),
                    k.clone(),
                )
            }),
        )
    }

    /// `loop { body }` with the unit's measure for the function
    /// (`Rust.loopDec`).
    fn loop_(&mut self, l: &'a syn::ExprLoop, env: Env, k: K<'a>) -> R<String> {
        let f = self.file();
        if l.label.is_some() {
            return err(l.span(), f, "labelled loop");
        }
        // A `loop` that never `break`s (in a function returning a value)
        // only leaves by `return`: what would follow it cannot run (`.ub`).
        if self.cx.multi && self.ret != Ty::Unit && !breaks(&l.body) {
            let never: K<'a> = Rc::new(|_fx: &mut Fcx<'a>, _env: Env, _v: Val| Ok(".ub".to_string()));
            return self.measured_loop(&l.body, None, l.span(), env, never);
        }
        self.measured_loop(&l.body, None, l.span(), env, k)
    }

    /// `while c { body }` as `loop { if !c { break; } body }`, with the
    /// unit's measure for the function (`Rust.loopDec`).
    fn while_(&mut self, w: &'a syn::ExprWhile, env: Env, k: K<'a>) -> R<String> {
        let f = self.file();
        if w.label.is_some() {
            return err(w.span(), f, "labelled loop");
        }
        if matches!(&*w.cond, Expr::Let(_)) && !self.dev_loop {
            return err(w.span(), f, "`while let` (only a loop that runs while a device answers, with the measure `DEVICE_MEASURE`)");
        }
        self.measured_loop(&w.body, Some(&w.cond), w.span(), env, k)
    }

    fn measured_loop(&mut self, body: &'a Block, cond: Option<&'a Expr>, span: Span, env: Env, k: K<'a>) -> R<String> {
        let f = self.file();
        // A loop that runs while a device answers: its measure is the device
        // reads left before the run's bound, which each iteration must
        // decrease (by reading the device).
        if self.dev_loop {
            if !matches!(cond, Some(Expr::Let(_))) {
                return err(span, f, "the device measure is for a `while let` loop only");
            }
            if env.st.is_none() {
                return Err(NEEDS_STATE.to_string());
            }
            let carried = self.carried(body, &env);
            let ms = self.fresh("s");
            let mut menv = env.clone();
            let mpre = self.unpack(&ms, &mut menv, &carried);
            let st = menv.st.clone().expect("state");
            let measure = format!("(fun {ms} =>\n{mpre}Rust.Dev.left {st}.dev)");
            return self.loop_common(
                body,
                cond,
                env,
                None,
                None,
                move |_fx, sty, rty, init, lam| Ok(format!("@Rust.loopDec {} {} {measure} {} {lam}", paren(&sty), paren(&rty), paren(&init))),
                k,
            );
        }
        let indexed = self.indexed_hints.and_then(|hs| {
            let n = self.loop_spans.iter().position(|s| *s == span_key(span))? + 1;
            hs.iter().find(|(m, _)| *m == n).map(|(_, e)| e)
        });
        let Some(hint) = self.hint.or(indexed) else { return err(span, f, "a loop without a measure (a `LoopHint` of the unit)") };
        let carried = self.carried(body, &env);
        // The measure, over the loop state.
        let ms = self.fresh("s");
        let mut menv = env.clone();
        let mpre = self.unpack(&ms, &mut menv, &carried);
        let saved = self.out_ty.clone();
        self.out_ty = "UInt64".into();
        let m = self.expr(
            hint,
            menv,
            Some(Ty::U64),
            Rc::new(move |fx: &mut Fcx<'a>, _env: Env, v: Val| {
                if v.ty != Ty::U64 {
                    return err(span, fx.file(), "a loop measure is a `usize`/`u64`");
                }
                Ok(format!(".ok {}", v.p()))
            }),
        )?;
        self.out_ty = saved;
        let measure = format!("(fun {ms} =>\n{mpre}Rust.measureOf ({m}))");
        self.loop_common(
            body,
            cond,
            env,
            None,
            None,
            move |_fx, sty, rty, init, lam| Ok(format!("@Rust.loopDec {} {} {measure} {} {lam}", paren(&sty), paren(&rty), paren(&init))),
            k,
        )
    }

    /// A path in expression position: a local, a constant, an enum variant
    /// or `None`.
    fn path_val(&self, e: &Expr, env: &Env, exp: Option<&Ty>) -> R<Val> {
        let f = self.file();
        let Expr::Path(p) = e else { unreachable!() };
        if p.qself.is_some() {
            return err(e.span(), f, "qualified path");
        }
        let mut segs: Vec<String> = p.path.segments.iter().map(|s| s.ident.to_string()).collect();
        // `vfs::Kind::Dir` (in the `os` crate): a path into another file of
        // the unit is the item's.
        if self.os() && segs.len() == 3 && self.cx.unit_module(&self.cx.resolve(&segs[0])) {
            segs.remove(0);
        }
        if let Some((t, ty)) = self.mod_const(&segs, env) {
            return Ok(Val { t, ty });
        }
        // A writer of `write!` (`Unit::fmt_writers`), a unit struct.
        if segs.len() > 1
            && let Some(w) = self.cx.unit.fmt_writers.iter().find(|w| w.path == self.cx.resolve(&segs.join("::")))
        {
            return Ok(Val { t: "()".into(), ty: Ty::Writer(w.path.to_string()) });
        }
        match segs.as_slice() {
            [n] => {
                if let Some(i) = env.find(n)
                    && let Ty::FGuard(_, _, t) = &env.vars[i].ty
                {
                    return Ok(Val { t: self.var_term(env, i)?, ty: (**t).clone() });
                }
                if let Some(i) = env.find(n) {
                    let v = &env.vars[i];
                    if v.lean.is_empty() {
                        return err(e.span(), f, format!("`{n}` is read before an `asm!` output sets it"));
                    }
                    return Ok(Val { t: v.lean.clone(), ty: v.ty.clone() });
                }
                if let Some(t) = self.cx.consts.get(n) {
                    return Ok(Val { t: format!("({} c)", lean_ident(n)), ty: t.clone() });
                }
                if let Some(t) = self.cx.extern_consts.get(n) {
                    return Ok(Val { t: format!("c.{}", lean_ident(n)), ty: t.clone() });
                }
                // A constant of a dependency.
                if let Some(DepItem::Const(t, ty)) = self.cx.dep_item(n) {
                    return Ok(Val { t: t.clone(), ty: ty.clone() });
                }
                // A `static` object: its address.
                if let Some((_, t @ Ty::Obj(_))) = self.cx.object_statics.iter().find(|(s, _)| s == n) {
                    return Ok(Val { t: format!("c.{}", lean_ident(n)), ty: t.clone() });
                }
                if n == "None" {
                    let ty = match exp {
                        Some(Ty::Option(t)) => Ty::Option(t.clone()),
                        _ => Ty::Option(Box::new(Ty::Infer)),
                    };
                    return Ok(Val { t: "Option.none".into(), ty });
                }
                if self.cx.static_muts.iter().any(|(s, _, _)| s == n) {
                    return err(e.span(), f, format!("`static mut {n}` is reached only through `addr_of!`/`addr_of_mut!`"));
                }
                err(e.span(), f, format!("unknown name `{n}`"))
            }
            [en, v] if (en == "u64" || en == "usize") && v == "MAX" => {
                Ok(Val { t: format!("({} : UInt64)", u64::MAX), ty: Ty::U64 })
            }
            [en, v] if en == "u32" && v == "MAX" && self.cx.multi => {
                Ok(Val { t: format!("({} : UInt32)", u32::MAX), ty: Ty::U32 })
            }
            [en, v] if self.os() && self.cx.unit_module(&self.cx.resolve(en)) && self.cx.consts.contains_key(v) => {
                // A constant of another file of the unit (`vfs::MAX_FDS`).
                Ok(Val { t: format!("({} c)", lean_ident(v)), ty: self.cx.consts[v].clone() })
            }
            [en, v] => {
                let en = if en == "Self" { self.self_ty.unwrap_or("Self").to_string() } else { en.clone() };
                if let Some(t) = self.cx.assoc_consts.get(&format!("{en}::{v}")) {
                    return Ok(Val { t: format!("({en}.{} c)", lean_ident(v)), ty: t.clone() });
                }
                match self.cx.enums.get(&en) {
                    Some(vs) if vs.contains(v) => Ok(Val { t: format!("{en}.{}", lean_ident(v)), ty: Ty::Adt(en) }),
                    _ => {
                        // An associated constant or a variant of a dependency's type.
                        if let Some(DepItem::Const(t, ty)) = self.cx.dep_item(&format!("{en}::{v}")) {
                            return Ok(Val { t: t.clone(), ty: ty.clone() });
                        }
                        if let Some(DepItem::Enum(q, vs)) = self.cx.dep_item(&en)
                            && vs.contains(v)
                        {
                            return Ok(Val { t: format!("{q}.{}", lean_ident(v)), ty: Ty::Adt(q.clone()) });
                        }
                        err(e.span(), f, format!("unknown path `{en}::{v}`"))
                    }
                }
            }
            _ => err(e.span(), f, "unsupported path"),
        }
    }

    fn binary(&mut self, b: &'a syn::ExprBinary, env: Env, exp: Option<Ty>, k: K<'a>) -> R<String> {
        // Compound assignment.
        let assign_op = match b.op {
            BinOp::AddAssign(_) => Some("add"),
            BinOp::SubAssign(_) => Some("sub"),
            BinOp::MulAssign(_) => Some("mul"),
            BinOp::DivAssign(_) => Some("div"),
            BinOp::RemAssign(_) => Some("rem"),
            BinOp::BitAndAssign(_) => Some("and"),
            BinOp::BitOrAssign(_) => Some("or"),
            BinOp::BitXorAssign(_) => Some("xor"),
            BinOp::ShlAssign(_) => Some("shl"),
            BinOp::ShrAssign(_) => Some("shr"),
            _ => None,
        };
        if let Some(op) = assign_op {
            return self.assign(&b.left, Some(op), &b.right, env, k);
        }
        if let Some(r) = self.os_binary(b, env.clone(), k.clone()) {
            return r;
        }
        // `s[lo..hi] == *b"…"` (`!=`) for a byte slice `s` (in a unit of
        // several files): a panic unless `lo <= hi <= s.len()`, then whether
        // the bytes of the memory there are the string's.
        if self.cx.multi
            && matches!(b.op, BinOp::Eq(_) | BinOp::Ne(_))
            && let Expr::Index(ix) = &*b.left
            && let Some(r) = range_of(&ix.index)
            && matches!(self.ty_of(&ix.expr, &env), Some(Ty::Slice(_)))
        {
            let (Some(lo), Some(hi), syn::RangeLimits::HalfOpen(_)) = (&r.start, &r.end, &r.limits) else {
                return err(r.span(), self.file(), "a subslice `lo..hi` of a byte slice");
            };
            let Expr::Unary(u) = &*b.right else { return err(b.span(), self.file(), "a subslice compared with something other than `*b\"…\"`") };
            let (UnOp::Deref(_), Expr::Lit(l)) = (&u.op, &*u.expr) else {
                return err(b.span(), self.file(), "a subslice compared with something other than `*b\"…\"`");
            };
            let Lit::ByteStr(bs) = &l.lit else { return err(b.span(), self.file(), "a subslice compared with something other than `*b\"…\"`") };
            let bytes: Vec<String> = bs.value().iter().map(|x| format!("({x} : UInt8)")).collect();
            let list = format!("[{}]", bytes.join(", "));
            let ne = matches!(b.op, BinOp::Ne(_));
            return self.exprs(
                vec![(&*ix.expr, None), (&**lo, Some(Ty::U64)), (&**hi, Some(Ty::U64))],
                env,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                    if vs[1].ty != Ty::U64 || vs[2].ty != Ty::U64 {
                        return err(ix.span(), fx.file(), "`usize` bounds");
                    }
                    let st = fx.st(&env)?;
                    let op = format!("Rust.sliceEqBytes {st}.mem {} {} {} {list}", vs[0].p(), vs[1].p(), vs[2].p());
                    let k = k.clone();
                    fx.bind(
                        op,
                        Ty::Bool,
                        env,
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                            let t = if ne { format!("!{}", v.p()) } else { v.t };
                            k(fx, env, Val { t, ty: Ty::Bool })
                        }),
                    )
                }),
            );
        }
        match b.op {
            // A right operand that may leave the function (`?`, `return`;
            // in a unit of several files): `if l { r } else { false }`
            // (`if l { true } else { r }`), whose branches go on to the same
            // continuation.
            BinOp::And(_) | BinOp::Or(_) if self.cx.multi && early_exit(&b.right) => {
                let is_and = matches!(b.op, BinOp::And(_));
                let right = &*b.right;
                self.expr(
                    &b.left,
                    env,
                    Some(Ty::Bool),
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, l: Val| {
                        if l.ty != Ty::Bool {
                            return err(b.span(), fx.file(), "a `bool` operand");
                        }
                        fx.with_join(k.clone(), &|fx: &mut Fcx<'a>, k: K<'a>| {
                            let kr = k.clone();
                            let r = fx.expr(
                                right,
                                env.clone(),
                                Some(Ty::Bool),
                                Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                                    if v.ty != Ty::Bool {
                                        return err(right.span(), fx.file(), "a `bool` operand");
                                    }
                                    kr(fx, env, v)
                                }),
                            )?;
                            let short = k(fx, env.clone(), Val { t: (!is_and).to_string(), ty: Ty::Bool })?;
                            let (then, els) = if is_and { (r, short) } else { (short, r) };
                            Ok(format!("(if {} = true then\n{}\nelse\n{})", l.p(), indent(&then), indent(&els)))
                        })
                    }),
                )
            }
            BinOp::And(_) | BinOp::Or(_) => {
                let is_and = matches!(b.op, BinOp::And(_));
                let right = &*b.right;
                self.expr(
                    &b.left,
                    env,
                    Some(Ty::Bool),
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, l: Val| {
                        // The right operand runs only if needed.
                        let names: Vec<(String, bool)> = env.vars.iter().map(|v| (v.lean.clone(), v.owned)).collect();
                        let st = env.st.clone();
                        let changes_st = Rc::new(std::cell::Cell::new(false));
                        let changes_st2 = changes_st.clone();
                        let names2 = names.clone();
                        let saved = fx.save();
                        let r = fx.expr(
                            right,
                            env.clone(),
                            Some(Ty::Bool),
                            Rc::new(move |fx: &mut Fcx<'a>, env2: Env, v: Val| {
                                if env2.vars.iter().map(|v| (v.lean.clone(), v.owned)).collect::<Vec<_>>() != names2 {
                                    return err(right.span(), fx.file(), "a short-circuit operand may not change state");
                                }
                                if env2.st != st {
                                    changes_st2.set(true);
                                }
                                Ok(format!("\u{0}{}", v.t))
                            }),
                        )?;
                        if let Some(rv) = r.strip_prefix('\u{0}')
                            && !changes_st.get()
                        {
                            let op = if is_and { "&&" } else { "||" };
                            return k(fx, env, Val { t: format!("{} {op} {}", l.p(), paren(rv)), ty: Ty::Bool });
                        }
                        // A right operand that uses and changes the state (a
                        // call of a stateful function): `if l then r else
                        // false` on the value and the state.
                        if changes_st.get() {
                            fx.restore(saved);
                            let st0 = fx.st(&env)?;
                            let r = fx.expr(
                                right,
                                env.clone(),
                                Some(Ty::Bool),
                                Rc::new(move |fx: &mut Fcx<'a>, env2: Env, v: Val| {
                                    if env2.vars.iter().map(|v| (v.lean.clone(), v.owned)).collect::<Vec<_>>() != names {
                                        return err(right.span(), fx.file(), "a short-circuit operand may not change state");
                                    }
                                    Ok(format!(".ok ({}, {})", v.t, fx.st(&env2)?))
                                }),
                            )?;
                            let op = if is_and {
                                format!("if {} = true then\n{r}\nelse .ok (false, {st0})", l.p())
                            } else {
                                format!("if {} = true then .ok (true, {st0})\nelse\n{r}", l.p())
                            };
                            return fx.stateful_call(op, Ty::Bool, right.span(), env, k.clone());
                        }
                        // Effectful right operand: `if l then r else false`.
                        let names: Vec<String> = env.vars.iter().map(|v| v.lean.clone()).collect();
                        let r = fx.expr(
                            right,
                            env.clone(),
                            Some(Ty::Bool),
                            Rc::new(move |_fx: &mut Fcx<'a>, env2: Env, v: Val| {
                                debug_assert_eq!(env2.vars.iter().map(|v| v.lean.clone()).collect::<Vec<_>>(), names);
                                Ok(format!(".ok {}", v.p()))
                            }),
                        )?;
                        let op = if is_and {
                            format!("if {} = true then\n{r}\nelse .ok false", l.p())
                        } else {
                            format!("if {} = true then .ok true\nelse\n{r}", l.p())
                        };
                        fx.bind(op, Ty::Bool, env, k.clone())
                    }),
                )
            }
            _ => {
                let lt = self.ty_of(&b.left, &env);
                let rt = self.ty_of(&b.right, &env);
                let is_shift = matches!(b.op, BinOp::Shl(_) | BinOp::Shr(_));
                let is_cmp = matches!(b.op, BinOp::Eq(_) | BinOp::Ne(_) | BinOp::Lt(_) | BinOp::Le(_) | BinOp::Gt(_) | BinOp::Ge(_));
                // A `u32` context types literal operands (in a unit of several files).
                let multi = self.cx.multi;
                let int_exp = exp.clone().filter(|t| t.is_int() || (multi && *t == Ty::U32));
                let operand = if is_cmp { lt.clone().or(rt.clone()) } else { int_exp.clone().or(lt.clone()).or(rt.clone()) };
                let le = if is_shift { int_exp.or(lt) } else { operand.clone() };
                // A literal amount of a `u32` shift is a `u32` (Lean's
                // `<<<` takes the same type on both sides).
                let re = if is_shift {
                    rt.or(if multi && le == Some(Ty::U32) && int_lit(&b.right).is_some() { Some(Ty::U32) } else { Some(Ty::U64) })
                } else {
                    operand
                };
                let op = b.op;
                let right_lit = int_lit(&b.right);
                self.exprs(
                    vec![(&*b.left, le), (&*b.right, re)],
                    env,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                        let (l, r) = (&vs[0], &vs[1]);
                        fx.binop(op, l, r, right_lit, env, k.clone())
                    }),
                )
            }
        }
    }

    /// `l op r` on values.
    fn binop(&mut self, op: BinOp, l: &Val, r: &Val, right_lit: Option<u128>, env: Env, k: K<'a>) -> R<String> {
        let f = self.file();
        // `==` on references compares the values, not the addresses: no
        // operator applies to an object's reference or a closure.
        if has_ref(&l.ty) || has_ref(&r.ty) {
            return err(Span::call_site(), f, "an operator on a reference to an object or a closure");
        }
        let (a, b) = (l.p(), r.p());
        let pure = |t: String, ty: Ty| Ok((t, ty, false));
        let ty = l.ty.clone();
        // `x == E::V` (`!=`) on an enum of unit variants: a `match` (the
        // generated inductives derive no equality).
        if matches!(op, BinOp::Eq(_) | BinOp::Ne(_))
            && let Ty::Adt(n) = &ty
            && let Some(vs) = self.cx.enum_variants(n)
        {
            let variant = |t: &str| vs.iter().find(|v| t == format!("{n}.{}", lean_ident(v))).cloned();
            let (x, v) = match (variant(&r.t), variant(&l.t)) {
                (Some(v), _) => (a.clone(), v),
                (None, Some(v)) => (b.clone(), v),
                _ => return err(Span::call_site(), f, "`==` on an enum only against a variant"),
            };
            let (yes, no) = if matches!(op, BinOp::Eq(_)) { ("true", "false") } else { ("false", "true") };
            let t = format!("(match {x} with | .{} => {yes} | _ => {no})", lean_ident(&v));
            return k(self, env, Val { t, ty: Ty::Bool });
        }
        // `i64` comparisons are signed (`Rust.slt64`, `Rust.sle64` on the
        // bits); `==` and `!=` compare the bits.
        if (ty == Ty::I64 || r.ty == Ty::I64) && !matches!(op, BinOp::Eq(_) | BinOp::Ne(_)) {
            if ty != r.ty {
                return err(Span::call_site(), f, "an `i64` operand with another type");
            }
            let t = match op {
                BinOp::Lt(_) => format!("Rust.slt64 {a} {b}"),
                BinOp::Le(_) => format!("Rust.sle64 {a} {b}"),
                BinOp::Gt(_) => format!("Rust.slt64 {b} {a}"),
                BinOp::Ge(_) => format!("Rust.sle64 {b} {a}"),
                _ => return err(Span::call_site(), f, "only comparisons on `i64`"),
            };
            return k(self, env, Val { t, ty: Ty::Bool });
        }
        if matches!(ty, Ty::I32) && !matches!(op, BinOp::Eq(_) | BinOp::Ne(_)) {
            return err(Span::call_site(), f, "only `==` and `!=` on `i32`");
        }
        let res: R<(String, Ty, bool)> = match op {
            BinOp::Eq(_) => pure(format!("decide ({a} = {b})"), Ty::Bool),
            BinOp::Ne(_) => pure(format!("decide ({a} ≠ {b})"), Ty::Bool),
            BinOp::Lt(_) => pure(format!("decide ({a} < {b})"), Ty::Bool),
            BinOp::Le(_) => pure(format!("decide ({a} ≤ {b})"), Ty::Bool),
            BinOp::Gt(_) => pure(format!("decide ({b} < {a})"), Ty::Bool),
            BinOp::Ge(_) => pure(format!("decide ({b} ≤ {a})"), Ty::Bool),
            BinOp::BitAnd(_) if ty == Ty::Bool => pure(format!("({a} && {b})"), ty),
            BinOp::BitOr(_) if ty == Ty::Bool => pure(format!("({a} || {b})"), ty),
            BinOp::BitAnd(_) => pure(format!("({a} &&& {b})"), ty),
            BinOp::BitOr(_) => pure(format!("({a} ||| {b})"), ty),
            BinOp::BitXor(_) => pure(format!("({a} ^^^ {b})"), ty),
            // `x << n` for a `u8` `x` and a `usize` `n` (rustc's `Shl<usize> for u8`).
            BinOp::Shl(_) if ty == Ty::U8 && r.ty == Ty::U64 && self.cx.multi => Ok((format!("Rust.shl8 c.ov {a} {b}"), ty, true)),
            // `u32` `+` and `-` (in a unit of several files), checked as for `usize`.
            BinOp::Add(_) if ty == Ty::U32 && r.ty == Ty::U32 && self.cx.multi => Ok((format!("Rust.add32 c.ov {a} {b}"), ty, true)),
            BinOp::Sub(_) if ty == Ty::U32 && r.ty == Ty::U32 && self.cx.multi => Ok((format!("Rust.sub32 c.ov {a} {b}"), ty, true)),
            // `u32` `*` and shifts (in a unit of several files): checked as
            // for `usize`; a literal amount below 32 cannot overflow.
            BinOp::Mul(_) if ty == Ty::U32 && r.ty == Ty::U32 && self.cx.multi => Ok((format!("Rust.mul32 c.ov {a} {b}"), ty, true)),
            BinOp::Shl(_) if ty == Ty::U32 && self.cx.multi && right_lit.is_some_and(|v| v < 32) => pure(format!("({a} <<< {b})"), ty),
            BinOp::Shr(_) if ty == Ty::U32 && self.cx.multi && right_lit.is_some_and(|v| v < 32) => pure(format!("({a} >>> {b})"), ty),
            BinOp::Shl(_) if ty == Ty::U32 && r.ty == Ty::U32 && self.cx.multi => Ok((format!("Rust.shl32 c.ov {a} {b}"), ty, true)),
            _ if ty != Ty::U64 => err(Span::call_site(), f, "arithmetic is only supported on `usize`/`u64`"),
            BinOp::Add(_) => Ok((format!("Rust.add c.ov {a} {b}"), ty, true)),
            BinOp::Sub(_) => Ok((format!("Rust.sub c.ov {a} {b}"), ty, true)),
            BinOp::Mul(_) => Ok((format!("Rust.mul c.ov {a} {b}"), ty, true)),
            // A nonzero literal divisor cannot panic.
            BinOp::Div(_) if right_lit.is_some_and(|v| v != 0) => pure(format!("({a} / {b})"), ty),
            BinOp::Rem(_) if right_lit.is_some_and(|v| v != 0) => pure(format!("({a} % {b})"), ty),
            BinOp::Div(_) => Ok((format!("Rust.div {a} {b}"), ty, true)),
            BinOp::Rem(_) => Ok((format!("Rust.rem {a} {b}"), ty, true)),
            // A literal shift amount below 64 cannot overflow.
            BinOp::Shl(_) if right_lit.is_some_and(|v| v < 64) => pure(format!("({a} <<< {b})"), ty),
            BinOp::Shr(_) if right_lit.is_some_and(|v| v < 64) => pure(format!("({a} >>> {b})"), ty),
            BinOp::Shl(_) => Ok((format!("Rust.shl c.ov {a} {b}"), ty, true)),
            BinOp::Shr(_) => Ok((format!("Rust.shr c.ov {a} {b}"), ty, true)),
            _ => err(Span::call_site(), f, "unsupported operator"),
        };
        let (t, ty, effect) = res?;
        if effect { self.bind(t, ty, env, k) } else { k(self, env, Val { t, ty }) }
    }

    /// A pure translation of `e` (no effect, no change of the
    /// environment), if it has one; nothing is consumed otherwise.
    fn pure(&mut self, e: &'a Expr, env: &Env, exp: Option<Ty>) -> Option<Val> {
        let saved = (self.used.clone(), self.externs.clone());
        let njoins = self.joins.len();
        let names: Vec<(String, bool)> = env.vars.iter().map(|v| (v.lean.clone(), v.owned)).collect();
        let st = env.st.clone();
        let cell: Rc<std::cell::RefCell<Option<Ty>>> = Rc::new(std::cell::RefCell::new(None));
        let cell2 = cell.clone();
        let r = self.expr(
            e,
            env.clone(),
            exp,
            Rc::new(move |_fx: &mut Fcx<'a>, env2: Env, v: Val| {
                if env2.vars.iter().map(|v| (v.lean.clone(), v.owned)).collect::<Vec<_>>() != names || env2.st != st {
                    return Err("\u{0}impure".into());
                }
                *cell2.borrow_mut() = Some(v.ty.clone());
                Ok(format!("\u{0}{}", v.t))
            }),
        );
        match (r, cell.borrow().clone()) {
            (Ok(t), Some(ty)) if t.starts_with('\u{0}') => Some(Val { t: t[1..].to_string(), ty }),
            _ => {
                (self.used, self.externs) = saved;
                self.joins.truncate(njoins);
                None
            }
        }
    }

    fn if_(&mut self, i: &'a syn::ExprIf, env: Env, exp: Option<Ty>, k: K<'a>) -> R<String> {
        // `if let Some(h) = v.iter_mut().find(p) { h.f = e; .. }` (in a unit
        // of several files): the first element of the `Vec` `v` satisfying
        // the pure predicate `p` has its fields assigned (`Rust.updateFirst`).
        if self.cx.multi
            && let Expr::Let(l) = &*i.cond
            && let Expr::MethodCall(fm) = &*l.expr
            && fm.method == "find"
            && fm.args.len() == 1
            && let Expr::MethodCall(im) = &*fm.receiver
            && im.method == "iter_mut"
            && im.args.is_empty()
        {
            return self.update_first(i, l, fm, im, env, k);
        }
        // `if let PAT = e { a } else { b }`: a `match` of two arms.
        if let Expr::Let(l) = &*i.cond {
            let scrut_ty = self.ty_of(&l.expr, &env);
            return self.expr(
                &l.expr,
                env,
                scrut_ty,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, s: Val| {
                    let exp = exp.clone();
                    fx.with_join(k.clone(), &|fx: &mut Fcx<'a>, k: K<'a>| {
                    let mark = env.vars.len();
                    let mut env2 = env.clone();
                    fx.check_discard(&l.pat, &s.ty)?;
                    if owns(&s.ty) && !matches!(&*l.pat, Pat::TupleStruct(_)) {
                        return err(l.span(), fx.file(), "`if let` on an `Arc` must bind it (`Some(x)`)");
                    }
                    let pat = fx.pattern(&l.pat, &s.ty, &mut env2)?;
                    let k2 = k.clone();
                    let then = fx.block(
                        &i.then_branch,
                        env2,
                        exp.clone(),
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                            let k2 = k2.clone();
                            fx.drop_scope(env, mark, Box::new(move |fx, env| k2(fx, env, v)))
                        }),
                    )?;
                    let els = match &i.else_branch {
                        Some((_, e)) => fx.expr(e, env.clone(), exp.clone(), k.clone())?,
                        None => k(fx, env.clone(), Val::unit())?,
                    };
                    Ok(format!("(match {} with\n| {pat} =>\n{}\n| _ =>\n{})", s.p(), indent(&then), indent(&els)))
                    })
                }),
            );
        }
        // `if c { a } else { b }` with pure `c`, `a`, `b` (single
        // expressions) is a pure value: the continuation is not duplicated.
        if let Some((_, els)) = &i.else_branch
            && let [Stmt::Expr(then_e, None)] = i.then_branch.stmts.as_slice()
            && let Expr::Block(eb) = &**els
            && let [Stmt::Expr(else_e, None)] = eb.block.stmts.as_slice()
        {
            let saved = (self.used.clone(), self.externs.clone());
            if let Some(c) = self.pure(&i.cond, &env, Some(Ty::Bool))
                && let Some(a) = self.pure(then_e, &env, exp.clone())
                && let Some(b) = self.pure(else_e, &env, exp.clone().or(Some(a.ty.clone())))
            {
                let t = format!("(if {} = true then {} else {})", c.p(), a.p(), b.p());
                return k(self, env, Val { t, ty: a.ty });
            }
            (self.used, self.externs) = saved;
        }
        self.expr(
            &i.cond,
            env,
            Some(Ty::Bool),
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, c: Val| {
                let exp = exp.clone();
                fx.with_join(k.clone(), &|fx: &mut Fcx<'a>, k: K<'a>| {
                    let then = fx.block(&i.then_branch, env.clone(), exp.clone(), k.clone())?;
                    let els = match &i.else_branch {
                        Some((_, e)) => fx.expr(e, env.clone(), exp.clone(), k.clone())?,
                        None => k(fx, env.clone(), Val::unit())?,
                    };
                    Ok(format!("(if {} = true then\n{}\nelse\n{})", c.p(), indent(&then), indent(&els)))
                })
            }),
        )
    }

    /// `if let Some(h) = v.iter_mut().find(p) { h.f = e; .. }`.
    fn update_first(
        &mut self,
        i: &'a syn::ExprIf,
        l: &'a syn::ExprLet,
        fm: &'a syn::ExprMethodCall,
        im: &'a syn::ExprMethodCall,
        env: Env,
        k: K<'a>,
    ) -> R<String> {
        let f = self.file();
        let place = self.place(&im.receiver, &env)?;
        let Ty::Vec(elem) = place.ty.clone() else { return err(im.span(), f, "`iter_mut().find(..)` of a `Vec` only") };
        let elem = *elem;
        if has_ref(&elem) || owns(&elem) || !matches!(&elem, Ty::Adt(n) if self.cx.structs.contains_key(n)) {
            return err(im.span(), f, "`iter_mut().find(..)` of a `Vec` of structs of the unit only");
        }
        if i.else_branch.is_some() {
            return err(i.span(), f, "`if let Some(h) = v.iter_mut().find(..)` without `else` only");
        }
        let Pat::TupleStruct(ts) = &*l.pat else { return err(l.span(), f, "`Some(h)` only") };
        let [Pat::Ident(pi)] = ts.elems.iter().collect::<Vec<_>>()[..] else { return err(l.span(), f, "`Some(h)` only") };
        if !ts.path.is_ident("Some") || pi.by_ref.is_some() || pi.subpat.is_some() || pi.mutability.is_some() {
            return err(l.span(), f, "`Some(h)` only");
        }
        let Expr::Closure(cl) = &fm.args[0] else { return err(fm.span(), f, "`find` of a closure") };
        let (p, rty) = self.pure_closure(cl, &elem, &env)?;
        if rty != Ty::Bool {
            return err(fm.span(), f, "a predicate");
        }
        // The body: assignments `h.f = e;` with pure `e`, in order.
        let h = self.fresh(&pi.ident.to_string());
        let mut cur = h.clone();
        for st in &i.then_branch.stmts {
            let Stmt::Expr(Expr::Assign(a), Some(_)) = st else {
                return err(st.span(), f, "only assignments `h.f = e;` to the element's fields");
            };
            let Expr::Field(fe) = &*a.left else { return err(a.span(), f, "only assignments `h.f = e;` to the element's fields") };
            if path_string(&fe.base).as_deref() != Some(&pi.ident.to_string()) {
                return err(a.span(), f, "only assignments `h.f = e;` to the element's fields");
            }
            let Member::Named(id) = &fe.member else { return err(a.span(), f, "a named field") };
            let fty = self.field_ty(&elem, &fe.member).ok_or_else(|| format!("{f}:{}: unknown field", line_of(fe.span())))?;
            let mut env2 = env.clone();
            let mut v = Var::new(pi.ident.to_string(), paren(&cur), elem.clone());
            v.owned = false;
            env2.vars.push(v);
            let Some(val) = self.pure(&a.right, &env2, Some(fty.clone())) else {
                return err(a.right.span(), f, "the assigned value must be pure");
            };
            if val.ty != fty {
                return err(a.right.span(), f, "a value of another type");
            }
            cur = format!("{{ {} with {} := {} }}", paren(&cur), lean_ident(&id.to_string()), val.t);
        }
        let et = self.cx.lean_ty(&elem);
        let upd = format!("(fun ({h} : {et}) => {cur})");
        let list = self.read_place_pure(&place, &env)?;
        let new = format!("Rust.updateFirst {} {upd} {}", paren(&p), paren(&list));
        self.write_place(&place, new, env, k)
    }

    fn match_(&mut self, m: &'a syn::ExprMatch, env: Env, exp: Option<Ty>, k: K<'a>) -> R<String> {
        if let Some(r) = self.tuple_match(m, env.clone(), exp.clone(), k.clone()) {
            return r;
        }
        let scrut_ty = self.ty_of(&m.expr, &env);
        self.expr(
            &m.expr,
            env,
            scrut_ty,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, s: Val| {
                let exp = exp.clone();
                fx.with_join(k.clone(), &|fx: &mut Fcx<'a>, k: K<'a>| {
                if matches!(s.ty, Ty::U8 | Ty::U32 | Ty::U64) || (fx.os() && s.ty == Ty::I64) {
                    return fx.int_match(m, s.clone(), env.clone(), exp.clone(), k.clone());
                }
                if fx.os() && m.arms.iter().any(|a| matches!(a.pat, Pat::Guard(_))) {
                    return fx.guarded_match(&m.arms, s.clone(), env.clone(), exp.clone(), k.clone());
                }
                let mut arms = String::new();
                for arm in &m.arms {
                    let mark = env.vars.len();
                    let mut env2 = env.clone();
                    fx.check_discard(&arm.pat, &s.ty)?;
                    // `A | B => e` (patterns that bind nothing): one arm per
                    // alternative, each with the body.
                    if let Pat::Or(o) = &arm.pat {
                        let mut pats = Vec::new();
                        for case in &o.cases {
                            let mut env3 = env.clone();
                            pats.push(fx.pattern(case, &s.ty, &mut env3)?);
                            if env3.vars.len() != env.vars.len() {
                                return err(case.span(), fx.file(), "an alternative that binds a name");
                            }
                        }
                        let k2 = k.clone();
                        let body = fx.expr(
                            &arm.body,
                            env2,
                            exp.clone(),
                            Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                                let k2 = k2.clone();
                                fx.drop_scope(env, mark, Box::new(move |fx, env| k2(fx, env, v)))
                            }),
                        )?;
                        for pat in pats {
                            let _ = write!(arms, "\n| {pat} =>\n{}", indent(&body));
                        }
                        continue;
                    }
                    let pat = fx.pattern(&arm.pat, &s.ty, &mut env2)?;
                    let k2 = k.clone();
                    let body = fx.expr(
                        &arm.body,
                        env2,
                        exp.clone(),
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                            let k2 = k2.clone();
                            fx.drop_scope(env, mark, Box::new(move |fx, env| k2(fx, env, v)))
                        }),
                    )?;
                    let _ = write!(arms, "\n| {pat} =>\n{}", indent(&body));
                }
                Ok(format!("(match {} with{arms})", s.p()))
                })
            }),
        )
    }

    /// A pattern that would drop part of a value holding an `Arc` (`_`,
    /// `Some(_)`) is refused.
    fn check_discard(&self, p: &Pat, ty: &Ty) -> R<()> {
        if !owns(ty) {
            return Ok(());
        }
        // Conservatively, any `_` in the pattern (it may stand for an `Arc`).
        fn wild(p: &Pat) -> bool {
            match p {
                Pat::Wild(_) | Pat::Rest(_) => true,
                Pat::TupleStruct(ts) => ts.elems.iter().any(wild),
                Pat::Tuple(t) => t.elems.iter().any(wild),
                Pat::Paren(q) => wild(&q.pat),
                Pat::Reference(r) => wild(&r.pat),
                Pat::Struct(s) => s.rest.is_some() || s.fields.iter().any(|f| wild(&f.pat)),
                Pat::Or(o) => o.cases.iter().any(wild),
                Pat::Ident(i) => i.subpat.as_ref().is_some_and(|(_, q)| wild(q)),
                _ => false,
            }
        }
        if wild(p) { err(p.span(), self.file(), "a pattern that drops an `Arc`") } else { Ok(()) }
    }

    /// A `match` on an integer: literal, range (`a..=b`) and constant
    /// patterns, tried in order (an `if` chain); the last arm must be `_`
    /// or a name.
    fn int_match(&mut self, m: &'a syn::ExprMatch, s: Val, env: Env, exp: Option<Ty>, k: K<'a>) -> R<String> {
        let f = self.file();
        let Some((last, first)) = m.arms.split_last() else { return err(m.span(), f, "an empty `match`") };
        let mut conds = Vec::new();
        for arm in first {
            let (p, guard) = match &arm.pat {
                Pat::Guard(pg) if self.os() => (&*pg.pat, Some(&*pg.guard)),
                p => (p, None),
            };
            let c = self.int_pat(p, &s)?;
            // A guard (in the `os` crate): pure, so evaluating it with the
            // pattern's test is evaluating it after.
            match guard {
                None => conds.push(c),
                Some(g) if self.os() => {
                    let Some(gv) = self.pure(g, &env, Some(Ty::Bool)) else { return err(g.span(), f, "a match guard must be pure") };
                    if gv.ty != Ty::Bool {
                        return err(g.span(), f, "a `bool` guard");
                    }
                    conds.push(format!("({c}) && {}", gv.p()));
                }
                Some(_) => return err(arm.span(), f, "a match guard"),
            }
        }
        let mark = env.vars.len();
        let mut bodies = Vec::new();
        for arm in first {
            let k2 = k.clone();
            bodies.push(self.expr(
                &arm.body,
                env.clone(),
                exp.clone(),
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                    let k2 = k2.clone();
                    fx.drop_scope(env, mark, Box::new(move |fx, env| k2(fx, env, v)))
                }),
            )?);
        }
        let mut env2 = env.clone();
        match &last.pat {
            Pat::Wild(_) => {}
            Pat::Ident(pi)
                if pi.by_ref.is_none()
                    && pi.subpat.is_none()
                    && pi.mutability.is_none()
                    && !self.cx.consts.contains_key(&pi.ident.to_string()) =>
            {
                let l = self.fresh(&pi.ident.to_string());
                env2.vars.push(Var::new(pi.ident.to_string(), l.clone(), s.ty.clone()));
                let k2 = k.clone();
                let body = self.expr(
                    &last.body,
                    env2,
                    exp.clone(),
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                        let k2 = k2.clone();
                        fx.drop_scope(env, mark, Box::new(move |fx, env| k2(fx, env, v)))
                    }),
                )?;
                bodies.push(format!("let {l} := {}\n{body}", s.t));
                return Ok(if_chain(&conds, &bodies));
            }
            p => return err(p.span(), f, "the last arm of a `match` on an integer must be `_` or a name"),
        }
        let k2 = k.clone();
        bodies.push(self.expr(
            &last.body,
            env2,
            exp,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                let k2 = k2.clone();
                fx.drop_scope(env, mark, Box::new(move |fx, env| k2(fx, env, v)))
            }),
        )?);
        Ok(if_chain(&conds, &bodies))
    }

    /// The condition of an integer pattern on `s`.
    fn int_pat(&self, p: &Pat, s: &Val) -> R<String> {
        let f = self.file();
        let bound = |e: &Expr| -> R<String> {
            match e {
                Expr::Lit(l) => Ok(lit(&l.lit, Some(&s.ty), f)?.0),
                Expr::Path(_) => {
                    let n = path_string(e).unwrap_or_default();
                    match self.cx.consts.get(&n) {
                        Some(t) if *t == s.ty => Ok(format!("({} c)", lean_ident(&n))),
                        _ => err(e.span(), f, "a pattern constant of the scrutinee's type"),
                    }
                }
                _ => err(e.span(), f, "unsupported pattern bound"),
            }
        };
        // An `i64` scrutinee (in the `os` crate): signed literals and `a..`.
        if self.os() && s.ty == Ty::I64 {
            let signed = |e: &Expr| -> R<String> {
                let Expr::Lit(syn::ExprLit { lit: Lit::Int(i), .. }) = e else { return err(e.span(), f, "an integer literal") };
                let v: i128 = i.base10_digits().parse().map_err(|_| format!("{f}:{}: an `i64` literal", line_of(e.span())))?;
                if v < i64::MIN as i128 || v > i64::MAX as i128 {
                    return err(e.span(), f, "an `i64` literal out of range");
                }
                Ok(format!("({} : UInt64)", v as i64 as u64))
            };
            return match p {
                Pat::Lit(l) => Ok(format!("decide ({} = {})", s.p(), signed(&Expr::Lit(l.clone()))?)),
                Pat::Range(r) if r.end.is_none() && matches!(r.limits, syn::RangeLimits::HalfOpen(_)) => {
                    let a = r.start.as_ref().ok_or_else(|| format!("{f}:{}: a range `a..`", line_of(p.span())))?;
                    Ok(format!("!(Rust.slt64 {} {})", s.p(), signed(a)?))
                }
                _ => err(p.span(), f, "unsupported pattern on an `i64`"),
            };
        }
        match p {
            Pat::Lit(l) => Ok(format!("decide ({} = {})", s.p(), lit(&l.lit, Some(&s.ty), f)?.0)),
            Pat::Ident(pi) if pi.subpat.is_none() && pi.by_ref.is_none() && pi.mutability.is_none() => {
                let n = pi.ident.to_string();
                match self.cx.consts.get(&n) {
                    Some(t) if *t == s.ty => Ok(format!("decide ({} = ({} c))", s.p(), lean_ident(&n))),
                    _ => err(p.span(), f, "only the last arm may bind a name"),
                }
            }
            // `nr::EXIT`: a constant of an inline module (in the `os` crate).
            Pat::Path(pp)
                if pp.qself.is_none()
                    && let Some((t, ty)) = self.mod_const(&pp.path.segments.iter().map(|s| s.ident.to_string()).collect::<Vec<_>>(), &Env::default())
                    && ty == s.ty =>
            {
                Ok(format!("decide ({} = {t})", s.p()))
            }
            // `m::C`: a constant of a file of the unit.
            Pat::Path(pp) if pp.qself.is_none() && pp.path.segments.len() > 1 => {
                let path = pp.path.segments.iter().map(|s| s.ident.to_string()).collect::<Vec<_>>().join("::");
                let full = self.cx.resolve(&path);
                let Some((m, n)) = full.rsplit_once("::") else { return err(p.span(), f, "unsupported pattern on an integer") };
                let in_unit = m == self.cx.unit.rust_module || self.cx.unit.files.iter().any(|uf| uf.rust_module == m);
                match self.cx.consts.get(n) {
                    Some(t) if in_unit && self.cx.multi && *t == s.ty => Ok(format!("decide ({} = ({} c))", s.p(), lean_ident(n))),
                    _ => err(p.span(), f, "a pattern constant of the scrutinee's type, of a file of the unit"),
                }
            }
            Pat::Range(r) => {
                let (Some(a), Some(b), syn::RangeLimits::Closed(_)) = (&r.start, &r.end, &r.limits) else {
                    return err(p.span(), f, "only closed ranges `a..=b`");
                };
                Ok(format!("decide ({} ≤ {} ∧ {} ≤ {})", bound(a)?, s.p(), s.p(), bound(b)?))
            }
            Pat::Or(o) => {
                let cs: Vec<String> = o.cases.iter().map(|c| self.int_pat(c, s)).collect::<R<_>>()?;
                Ok(cs.iter().map(|c| format!("({c})")).collect::<Vec<_>>().join(" || "))
            }
            _ => err(p.span(), f, "unsupported pattern on an integer"),
        }
    }

    /// A refutable pattern of a `match` arm against a value of type `ty`;
    /// its bindings are added to `env`.
    fn pattern(&mut self, p: &Pat, ty: &Ty, env: &mut Env) -> R<String> {
        let f = self.file();
        match p {
            Pat::Wild(_) => Ok("_".into()),
            Pat::Tuple(t) if t.elems.is_empty() => Ok("_".into()),
            // `(a, b, ..)` of a tuple (in the `os` crate).
            Pat::Tuple(t) if self.os() && let Ty::Tuple(ts) = ty && ts.len() == t.elems.len() => {
                let mut parts = Vec::new();
                for (q, qt) in t.elems.iter().zip(ts) {
                    parts.push(self.pattern(q, qt, env)?);
                }
                Ok(format!("({})", parts.join(", ")))
            }
            Pat::Paren(pp) => self.pattern(&pp.pat, ty, env),
            Pat::Ident(pi) if pi.by_ref.is_none() && pi.subpat.is_none() && pi.mutability.is_none() => {
                let n = pi.ident.to_string();
                if n == "None" {
                    return Ok(".none".into());
                }
                let l = self.fresh(&n);
                env.vars.push(Var::new(n, l.clone(), ty.clone()));
                Ok(l)
            }
            Pat::Path(pp) => {
                let segs: Vec<String> = pp.path.segments.iter().map(|s| s.ident.to_string()).collect();
                match (segs.as_slice(), ty) {
                    ([n], Ty::Option(_)) if n == "None" => Ok(".none".into()),
                    ([en, v], Ty::Adt(t)) if en == t || en == "Self" || self.cx.enum_named(en).as_ref() == Some(t) => {
                        if !self.cx.enum_variants(t).is_some_and(|vs| vs.contains(v)) {
                            return err(pp.span(), f, format!("no variant `{v}`"));
                        }
                        Ok(format!(".{}", lean_ident(v)))
                    }
                    _ => err(pp.span(), f, "unsupported path pattern"),
                }
            }
            // `E::V { a, b: p, .. }` for a variant with named fields (in the
            // `os` crate): its fields by name, `_` for those `..` leaves out.
            Pat::Struct(ps) if self.os() && ps.qself.is_none() && ps.path.segments.len() == 2 => {
                let segs: Vec<String> = ps.path.segments.iter().map(|s| s.ident.to_string()).collect();
                let Ty::Adt(t) = ty else { return err(ps.span(), f, "unsupported struct pattern") };
                if segs[0] != *t {
                    return err(ps.span(), f, "unsupported struct pattern");
                }
                let key = format!("{t}::{}", segs[1]);
                let (Some(names), Some(tys)) = (self.cx.variant_names.get(&key).cloned(), self.cx.variant_fields.get(&key).cloned()) else {
                    return err(ps.span(), f, format!("no variant `{}` with named fields", segs[1]));
                };
                let mut parts: Vec<Option<String>> = vec![None; names.len()];
                for fp in &ps.fields {
                    let Member::Named(id) = &fp.member else { return err(fp.span(), f, "a field by name") };
                    let Some(j) = names.iter().position(|n| id == n) else { return err(fp.span(), f, format!("no field `{id}`")) };
                    if parts[j].is_some() {
                        return err(fp.span(), f, "a field named twice");
                    }
                    parts[j] = Some(paren(&self.pattern(&fp.pat, &tys[j], env)?));
                }
                if ps.rest.is_none() && parts.iter().any(|p| p.is_none()) {
                    return err(ps.span(), f, "a pattern missing fields");
                }
                let parts: Vec<String> = parts.into_iter().map(|p| p.unwrap_or_else(|| "_".into())).collect();
                Ok(format!(".{} {}", lean_ident(&segs[1]), parts.join(" ")))
            }
            // `E::V(p, ..)` for a variant with fields.
            Pat::TupleStruct(ts) if ts.path.segments.len() == 2 => {
                let segs: Vec<String> = ts.path.segments.iter().map(|s| s.ident.to_string()).collect();
                let Ty::Adt(t) = ty else { return err(ts.span(), f, "unsupported constructor pattern") };
                let en = if segs[0] == "Self" { self.self_ty.unwrap_or("Self").to_string() } else { segs[0].clone() };
                if en != *t {
                    return err(ts.span(), f, "unsupported constructor pattern");
                }
                let Some(tys) = self.cx.variant_fields.get(&format!("{t}::{}", segs[1])).cloned() else {
                    return err(ts.span(), f, format!("no variant `{}` with fields", segs[1]));
                };
                if tys.len() != ts.elems.len() {
                    return err(ts.span(), f, "a pattern of the wrong number of fields");
                }
                let mut parts = Vec::new();
                for (p, t) in ts.elems.iter().zip(&tys) {
                    parts.push(paren(&self.pattern(p, t, env)?));
                }
                Ok(format!(".{} {}", lean_ident(&segs[1]), parts.join(" ")))
            }
            Pat::TupleStruct(ts) if ts.elems.len() == 1 && ts.path.segments.len() == 1 => {
                let c = ts.path.segments[0].ident.to_string();
                let (ctor, inner_ty) = match (c.as_str(), ty) {
                    ("Ok", Ty::Result(a, _)) => (".ok", (**a).clone()),
                    ("Err", Ty::Result(_, b)) => (".err", (**b).clone()),
                    ("Some", Ty::Option(a)) => (".some", (**a).clone()),
                    _ => return err(ts.span(), f, "unsupported constructor pattern"),
                };
                let inner = self.pattern(&ts.elems[0], &inner_ty, env)?;
                Ok(format!("{ctor} {}", paren(&inner)))
            }
            _ => err(p.span(), f, "unsupported pattern"),
        }
    }

    fn mac(&mut self, m: &'a syn::Macro, env: Env, k: K<'a>) -> R<String> {
        let f = self.file();
        let name = m.path.segments.last().map(|s| s.ident.to_string()).unwrap_or_default();
        let macros = self.macros;
        let (args, outs, nomem): (&'a [Expr], &'a [Expr], bool) = match macros.get(&span_key(m.path.span())) {
            Some(Ok(a)) if a.pat.is_some() => {
                if name != "matches" || !self.os() {
                    return err(m.span(), f, "unsupported macro");
                }
                return self.os_matches(m, &a.args[0], a.pat.as_ref().expect("pattern"), env, k);
            }
            Some(Ok(a)) if a.repeat => {
                if name != "vec" || !self.os() {
                    return err(m.span(), f, "unsupported macro");
                }
                return self.os_vec_repeat(m, &a.args[0], &a.args[1], env, k);
            }
            Some(Ok(a)) => (&a.args, &a.outs, a.nomem),
            Some(Err(e)) => return Err(e.clone()),
            None => return err(m.span(), f, "macro not collected"),
        };
        // The message's arguments are only formatted on failure; formatting
        // an integer cannot panic. They must be plain names or literals so
        // that evaluating them has no effect either.
        let check_msg = |msg: &[Expr]| -> R<()> {
            if let Some((first, rest)) = msg.split_first() {
                if !matches!(first, Expr::Lit(l) if matches!(l.lit, Lit::Str(_))) {
                    return err(first.span(), f, "the message must be a string literal");
                }
                // A field of a name (`t.id`) is read without effect too
                // (a panic's message is formatted only once it panics).
                fn field_path(e: &Expr) -> bool {
                    match e {
                        Expr::Path(_) => true,
                        Expr::Field(fe) => field_path(&fe.base),
                        _ => false,
                    }
                }
                for a in rest {
                    if !matches!(a, Expr::Path(_) | Expr::Lit(_)) && !field_path(a) {
                        return err(a.span(), f, "message arguments must be names or literals");
                    }
                }
            }
            Ok(())
        };
        match name.as_str() {
            // `format!("..{}..", x, ..)` (in the `os` crate) of integers: the
            // text with each `{}` the argument in decimal (`Rust.decimal`).
            "format" if self.os() => self.os_format(m, args, env, k),
            // `write!`/`writeln!` into a writer of `Unit::fmt_writers`.
            "write" | "writeln" if !self.cx.unit.fmt_writers.is_empty() => self.write_macro(m, name == "writeln", args, env, k),
            "assert" => {
                let Some((cond, msg)) = args.split_first() else { return err(m.span(), f, "`assert!` without a condition") };
                check_msg(msg)?;
                self.expr(
                    cond,
                    env,
                    Some(Ty::Bool),
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, c: Val| {
                        let rest = k(fx, env, Val::unit())?;
                        Ok(format!("(if {} = true then\n{}\nelse .panic)", c.p(), indent(&rest)))
                    }),
                )
            }
            "panic" | "unreachable" => {
                check_msg(args)?;
                Ok(".panic".into())
            }
            // `debug_assert!` is checked in the builds with overflow checks
            // (rustc's `dev` defaults; pt-os's profiles set neither
            // `debug-assertions` nor `overflow-checks`), so it follows `c.ov`.
            "debug_assert" => {
                let Some((cond, msg)) = args.split_first() else { return err(m.span(), f, "`debug_assert!` without a condition") };
                check_msg(msg)?;
                if self.cx.multi {
                    return self.with_join(k, &|fx: &mut Fcx<'a>, k: K<'a>| {
                        let wrap = k(fx, env.clone(), Val::unit())?;
                        let k = k.clone();
                        let checked = fx.expr(
                            cond,
                            env.clone(),
                            Some(Ty::Bool),
                            Rc::new(move |fx: &mut Fcx<'a>, env: Env, c: Val| {
                                let rest = k(fx, env, Val::unit())?;
                                Ok(format!("(if {} = true then\n{}\nelse .panic)", c.p(), indent(&rest)))
                            }),
                        )?;
                        Ok(format!("(match c.ov with\n| .panic =>\n{}\n| .wrap =>\n{})", indent(&checked), indent(&wrap)))
                    });
                }
                let wrap = k(self, env.clone(), Val::unit())?;
                let checked = self.expr(
                    cond,
                    env,
                    Some(Ty::Bool),
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, c: Val| {
                        let rest = k(fx, env, Val::unit())?;
                        Ok(format!("(if {} = true then\n{}\nelse .panic)", c.p(), indent(&rest)))
                    }),
                )?;
                Ok(format!("(match c.ov with\n| .panic =>\n{}\n| .wrap =>\n{})", indent(&checked), indent(&wrap)))
            }
            "addr_of" | "addr_of_mut" if matches!(args, [Expr::Index(_)]) => {
                // `addr_of!(S.0[i])`: `S` a `static mut` of a `#[repr(C)]`
                // tuple struct with one field, an array.
                let [Expr::Index(ix)] = args else { unreachable!() };
                let bad = || err(m.span(), f, "`addr_of!` of a `static mut` or of `S.0[i]` only");
                let Expr::Field(fe) = &*ix.expr else { return bad() };
                let Member::Unnamed(idx) = &fe.member else { return bad() };
                if idx.index != 0 {
                    return bad();
                }
                let n = path_string(&fe.base).unwrap_or_default();
                let Some((_, ty, _)) = self.cx.static_muts.iter().find(|(s, _, _)| *s == n) else {
                    return err(m.span(), f, format!("`addr_of!({n}.0[..])`: not a `static mut`"));
                };
                let Type::Path(tp) = ty else { return bad() };
                let sname = tp.path.segments.last().map(|s| s.ident.to_string()).unwrap_or_default();
                let fields = self.cx.structs.get(&sname).cloned().unwrap_or_default();
                if !self.cx.repr_c.contains(&sname) || fields.len() != 1 {
                    return err(m.span(), f, format!("`{sname}` must be a `#[repr(C)]` struct of one field"));
                }
                let Ty::Array(elem, len) = &fields[0].1 else { return err(m.span(), f, "field `0` must be an array") };
                let Some(size) = size_of(elem) else { return err(m.span(), f, "an array of elements of unknown size") };
                let elem = (**elem).clone();
                let len = len.clone();
                let base = format!("c.{}", lean_ident(&n));
                self.expr(
                    &ix.index,
                    env,
                    Some(Ty::U64),
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, i: Val| {
                        if i.ty != Ty::U64 {
                            return err(m.span(), fx.file(), "a `usize` index");
                        }
                        let op = format!("Rust.elemAddr {}.toNat {size} {base} {}", paren(&len), i.p());
                        fx.bind(op, Ty::Ptr(Box::new(elem.clone())), env, k.clone())
                    }),
                )
            }
            "addr_of" | "addr_of_mut" => {
                let [Expr::Path(_)] = args else { return err(m.span(), f, "`addr_of!` of a `static mut` only") };
                let n = path_string(&args[0]).unwrap_or_default();
                let Some((_, ty, _)) = self.cx.static_muts.iter().find(|(s, _, _)| *s == n) else {
                    return err(m.span(), f, format!("`addr_of!({n})`: not a `static mut`"));
                };
                let pointee = self.cx.ty(ty, None).unwrap_or(Ty::Unit);
                k(self, env, Val { t: format!("c.{}", lean_ident(&n)), ty: Ty::Ptr(Box::new(pointee)) })
            }
            "asm" => {
                if !env.in_unsafe {
                    return err(m.span(), f, "`asm!` outside `unsafe`");
                }
                let ntempl = args.iter().take_while(|a| matches!(a, Expr::Lit(l) if matches!(l.lit, Lit::Str(_)))).count();
                let mut lines = Vec::new();
                for a in &args[..ntempl] {
                    let Expr::Lit(syn::ExprLit { lit: Lit::Str(l), .. }) = a else { unreachable!() };
                    for line in l.value().split('\n') {
                        let line = line.trim();
                        if !line.is_empty() {
                            lines.push(line.to_string());
                        }
                    }
                }
                if lines.first().is_some_and(|l| l == "mrs {}, daif") {
                    return self.asm_daif_read(m, &lines, &args[ntempl..], outs, nomem, env, k);
                }
                // `nomem` is admitted on a block that only writes the timer
                // registers (and `isb`): it touches no memory.
                let timer_only = lines.iter().all(|l| NOMEM_INSNS.contains(&l.as_str())) && lines.iter().any(|l| l.starts_with("msr cntp_"));
                if !outs.is_empty() || (nomem && !timer_only) {
                    return self.asm_read(m, &lines, &args[ntempl..], outs, env, k);
                }
                let ops: Vec<(&'a Expr, Option<Ty>)> = args[ntempl..].iter().map(|e| (e, Some(Ty::U64))).collect();
                let nops = ops.len();
                let mut insns = Vec::new();
                // The writes of `DAIF`, in order: `msr daifset/daifclr, #imm`
                // (with the immediate) and `msr daif, {}` (with the operand).
                let mut daif: Vec<DaifWrite> = Vec::new();
                let mut next = 0;
                for line in &lines {
                    if let Some(w) = daif_imm(line) {
                        let w = w.map_err(|e| format!("{f}:{}: `asm!`: {e}", line_of(m.span())))?;
                        insns.push((w.insn(), None));
                        daif.push(w);
                        continue;
                    }
                    if line == "msr daif, {}" {
                        next += 1;
                        insns.push(("Rust.Arm.Insn.msrDaif".to_string(), Some(next - 1)));
                        daif.push(DaifWrite::Msr(next - 1));
                        continue;
                    }
                    let Some((_, ctor, operand)) = ASM_INSNS.iter().find(|(t, _, _)| t == line) else {
                        return err(m.span(), f, format!("`asm!`: unsupported instruction `{line}`"));
                    };
                    let o = if *operand {
                        next += 1;
                        Some(next - 1)
                    } else {
                        None
                    };
                    insns.push((ctor.to_string(), o));
                }
                if next != nops {
                    return err(m.span(), f, "`asm!`: the operands do not match the template");
                }
                self.exprs(
                    ops,
                    env,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                        if vs.iter().any(|v| !matches!(v.ty, Ty::U64 | Ty::Ptr(_))) {
                            return err(m.span(), fx.file(), "`asm!`: a 64-bit register operand");
                        }
                        let st = fx.st(&env)?;
                        let list: Vec<String> = insns
                            .iter()
                            .map(|(c, o)| match o {
                                Some(i) => format!("{c} {}", vs[*i].p()),
                                None => c.clone(),
                            })
                            .collect();
                        let st2 = fx.fresh("st");
                        let mut env = env;
                        env.st = Some(st2.clone());
                        let rest = k(fx, env, Val::unit())?;
                        let mut d = format!("{st}.daif");
                        for w in &daif {
                            d = w.apply(&d, &vs);
                        }
                        let daif_upd = if daif.is_empty() { String::new() } else { format!(", daif := {d}") };
                        Ok(format!("let {st2} := {{ {st} with asm := {st}.asm ++ [{}]{daif_upd} }}\n{rest}", list.join(", ")))
                    }),
                )
            }
            _ => err(m.span(), f, format!("unsupported macro `{name}!`")),
        }
    }

    /// `asm!("mrs {}, daif", "msr daifset, #imm", .., out(reg) x)`: `x` is
    /// the value of `DAIF` (`St.daif`) before the writes that follow.
    #[allow(clippy::too_many_arguments)]
    fn asm_daif_read(
        &mut self,
        m: &'a syn::Macro,
        lines: &[String],
        ins: &'a [Expr],
        outs: &'a [Expr],
        nomem: bool,
        env: Env,
        k: K<'a>,
    ) -> R<String> {
        let f = self.file();
        // `nomem` only for a lone read: with writes, memory accesses could
        // move across the change of the interrupt mask.
        let ([], [out], false) = (ins, outs, nomem && lines.len() > 1) else {
            return err(m.span(), f, "`asm!`: `mrs {}, daif` takes one output and no input, and `nomem` only alone");
        };
        let mut writes = Vec::new();
        for line in &lines[1..] {
            match daif_imm(line) {
                Some(Ok(w)) => writes.push(w),
                Some(Err(e)) => return err(m.span(), f, format!("`asm!`: {e}")),
                None => return err(m.span(), f, format!("`asm!`: unsupported instruction `{line}` after `mrs {{}}, daif`")),
            }
        }
        if !env.loops.is_empty() {
            return err(m.span(), f, "`asm!` with an output operand inside a loop");
        }
        let place = self.place(out, &env)?;
        if !place.steps.is_empty() || place.ty != Ty::U64 {
            return err(out.span(), f, "`asm!`: the output must be a local of type `u64`/`usize`");
        }
        let st = self.st(&env)?;
        let read = format!("{st}.daif");
        self.write_place(
            &place,
            read,
            env,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, _v: Val| {
                if writes.is_empty() {
                    return k(fx, env, Val::unit());
                }
                let st = fx.st(&env)?;
                let list: Vec<String> = writes.iter().map(|w| w.insn()).collect();
                let mut d = format!("{st}.daif");
                for w in &writes {
                    d = w.apply(&d, &[]);
                }
                let st2 = fx.fresh("st");
                let mut env = env;
                env.st = Some(st2.clone());
                let rest = k(fx, env, Val::unit())?;
                Ok(format!("let {st2} := {{ {st} with asm := {st}.asm ++ [{}], daif := {d} }}\n{rest}", list.join(", ")))
            }),
        )
    }

    /// `asm!("mrs {}, <reg>", out(reg) x, options(nomem, ...))`: a read of a
    /// system register of the unit (`Unit::sys_regs`), whose value is the
    /// `Ctx` field; it has no other effect. Nothing else may have an
    /// output operand or `nomem`.
    fn asm_read(&mut self, m: &'a syn::Macro, lines: &[String], ins: &'a [Expr], outs: &'a [Expr], env: Env, k: K<'a>) -> R<String> {
        let f = self.file();
        // `isb` then the read: the barrier is logged.
        let (isb, lines) = match lines {
            [a, rest @ ..] if a == "isb" => (true, rest),
            _ => (false, lines),
        };
        // Several reads of fixed system registers, one output each, in order
        // (in a unit with a writer of `write!`: `ESR_EL1` and `FAR_EL1`).
        if !isb && lines.len() > 1 && !self.cx.unit.fmt_writers.is_empty() {
            if !ins.is_empty() || outs.len() != lines.len() {
                return err(m.span(), f, "`asm!`: one output per `mrs {}, <register>`, and no input");
            }
            if !env.loops.is_empty() {
                return err(m.span(), f, "`asm!` with an output operand inside a loop");
            }
            let mut writes = Vec::new();
            for (line, out) in lines.iter().zip(outs) {
                let Some(reg) = line.strip_prefix("mrs {}, ") else {
                    return err(m.span(), f, "`asm!`: several outputs only for `mrs {}, <register>` lines");
                };
                let Some(sr) = self.cx.unit.sys_regs.iter().find(|r| r.reg == reg) else {
                    return err(m.span(), f, format!("`asm!`: `{reg}` is not a system register of the unit"));
                };
                writes.push((out, sr.field));
            }
            return self.write_regs(writes, env, k);
        }
        let ([line], [], [out]) = (lines, ins, outs) else {
            return err(m.span(), f, "`asm!`: an output operand or `nomem` only on a lone `mrs {}, <register>` (after an `isb`)");
        };
        let Some(reg) = line.strip_prefix("mrs {}, ") else {
            return err(m.span(), f, "`asm!`: an output operand or `nomem` only on a lone `mrs {}, <register>`");
        };
        // A register read as a device: the next value of the run's input.
        if self.cx.unit.dev_regs.iter().any(|r| r.reg == reg) {
            if !env.loops.is_empty() {
                return err(m.span(), f, "`asm!` with an output operand inside a loop");
            }
            let place = self.place(out, &env)?;
            if !place.steps.is_empty() || place.ty != Ty::U64 {
                return err(out.span(), f, "`asm!`: the output must be a local of type `u64`/`usize`");
            }
            let st = self.st(&env)?;
            let r = self.fresh("r");
            let st2 = self.fresh("st");
            let mut env = env;
            env.st = Some(st2.clone());
            let log = if isb { format!(", asm := {st}.asm ++ [Rust.Arm.Insn.isb]") } else { String::new() };
            let rest = self.write_place(&place, format!("{r}.1"), env, k)?;
            return Ok(format!("let {r} := Rust.Dev.readReg {st}.dev\nlet {st2} := {{ {st} with dev := {r}.2{log} }}\n{rest}"));
        }
        let Some(sr) = self.cx.unit.sys_regs.iter().find(|r| r.reg == reg) else {
            return err(m.span(), f, format!("`asm!`: `{reg}` is not a system register of the unit"));
        };
        if !env.loops.is_empty() {
            return err(m.span(), f, "`asm!` with an output operand inside a loop");
        }
        let place = self.place(out, &env)?;
        if !place.steps.is_empty() || place.ty != Ty::U64 {
            return err(out.span(), f, "`asm!`: the output must be a local of type `u64`/`usize`");
        }
        if isb {
            let st = self.st(&env)?;
            let st2 = self.fresh("st");
            let mut env = env;
            env.st = Some(st2.clone());
            let rest = self.write_place(&place, format!("c.{}", sr.field), env, k)?;
            return Ok(format!("let {st2} := {{ {st} with asm := {st}.asm ++ [Rust.Arm.Insn.isb] }}\n{rest}"));
        }
        self.write_place(&place, format!("c.{}", sr.field), env, k)
    }

    /// The outputs of reads of fixed system registers (`asm_read`), in
    /// order: each a `u64` local set to the register's `Ctx` field.
    fn write_regs(&mut self, mut writes: Vec<(&'a Expr, &'static str)>, env: Env, k: K<'a>) -> R<String> {
        if writes.is_empty() {
            return k(self, env, Val::unit());
        }
        let (out, field) = writes.remove(0);
        let place = self.place(out, &env)?;
        if !place.steps.is_empty() || place.ty != Ty::U64 {
            return err(out.span(), self.file(), "`asm!`: the output must be a local of type `u64`/`usize`");
        }
        self.write_place(
            &place,
            format!("c.{field}"),
            env,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, _v: Val| fx.write_regs(writes.clone(), env, k.clone())),
        )
    }

    fn method_call(&mut self, m: &'a syn::ExprMethodCall, env: Env, exp: Option<Ty>, k: K<'a>) -> R<String> {
        let f = self.file();
        let method = m.method.to_string();
        if m.turbofish.is_some() {
            return err(m.span(), f, "turbofish");
        }
        if let Some(r) = self.list_call(m, env.clone(), exp.clone(), k.clone()) {
            return r;
        }
        if let Some(r) = self.os_method_call(m, env.clone(), exp.clone(), k.clone()) {
            return r;
        }
        // `x.into()` with an `impl From<A> for B` of the unit, `B` the type
        // the context expects.
        if method == "into"
            && m.args.is_empty()
            && let Some(a) = self.ty_of(&m.receiver, &env)
            && let Some(b) = &exp
            && let Some(l) = self.cx.conversion(&a, b)
        {
            let b = b.clone();
            return self.expr(
                &m.receiver,
                env,
                None,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| fx.bind(format!("{l} c {}", v.p()), b.clone(), env, k.clone())),
            );
        }
        // Raw-pointer primitives: `(e as *const usize).read()`,
        // `(e as *mut usize).write(v)`.
        if let Some((addr, mutable)) = raw_ptr(&m.receiver, "usize") {
            if !env.in_unsafe {
                return err(m.span(), f, "raw pointer access outside `unsafe`");
            }
            return match (method.as_str(), mutable, m.args.len()) {
                ("read", _, 0) => self.expr(
                    addr,
                    env,
                    Some(Ty::U64),
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, a: Val| {
                        let st = fx.st(&env)?;
                        fx.bind(format!("Rust.readUsize {st}.mem {}", a.p()), Ty::U64, env, k.clone())
                    }),
                ),
                ("write", true, 1) => self.exprs(
                    vec![(addr, Some(Ty::U64)), (&m.args[0], Some(Ty::U64))],
                    env,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                        let st = fx.st(&env)?;
                        let op = format!("Rust.writeUsize {st}.mem {} {}", vs[0].p(), vs[1].p());
                        fx.write_mem(op, env, k.clone())
                    }),
                ),
                _ => err(m.span(), f, "unsupported raw pointer method"),
            };
        }
        if method == "lock" {
            // `STATIC.lock()` as a temporary: a read of the guarded value
            // (it cannot be assigned through: `place` refuses it).
            if let Some(sname) = path_string(&m.receiver)
                && let Some(t) = self.cx.static_ty(&sname).cloned()
                && m.args.is_empty()
            {
                if env.vars.iter().any(|v| v.ty == Ty::Guard(sname.clone()) || v.ty == Ty::SGuard(sname.clone())) {
                    return err(m.span(), f, format!("`{sname}` is locked twice (a deadlock)"));
                }
                let st = self.st(&env)?;
                return k(self, env, Val { t: format!("{st}.{sname}"), ty: t });
            }
            // `x.f.lock()` as a temporary, for a lock field `f` of an object
            // `x` (in a unit with a `Mutex` type): a read of the field's value
            // (`St.T_f` at `x`), which the guard holds until the end of the
            // statement; it cannot be assigned through (`as_mut` below).
            if !self.cx.unit.mutex_type.is_empty()
                && m.args.is_empty()
                && let Expr::Field(fe) = &*m.receiver
                && let Some(Ty::Obj(o) | Ty::Arc(o)) = self.ty_of(&fe.base, &env)
                && let Ok((fname, Ty::Lock(inner))) = self.object_field(&o, &fe.member)
            {
                let field = format!("{o}_{fname}");
                let inner = *inner;
                return self.borrow(
                    &fe.base,
                    env,
                    None,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, b: Val| {
                        if env.vars.iter().any(|v| matches!(&v.ty, Ty::FGuard(x, g, _) if *x == b.t && *g == field)) {
                            return err(m.span(), fx.file(), "a lock taken twice (a deadlock)");
                        }
                        let st = fx.st(&env)?;
                        k(fx, env, Val { t: format!("({st}.{field} {})", b.p()), ty: inner.clone() })
                    }),
                );
            }
            return err(m.span(), f, "`lock()` of something other than a `static`");
        }
        // `(lo..hi).contains(&x)`.
        if method == "contains"
            && let Some(r) = range_of(&m.receiver)
            && let (Some(lo), Some(hi), syn::RangeLimits::HalfOpen(_)) = (&r.start, &r.end, &r.limits)
            && let [Expr::Reference(x)] = m.args.iter().collect::<Vec<_>>().as_slice()
            && x.mutability.is_none()
        {
            return self.exprs(
                vec![(&**lo, Some(Ty::U64)), (&**hi, Some(Ty::U64)), (&*x.expr, Some(Ty::U64))],
                env,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                    if vs.iter().any(|v| v.ty != Ty::U64) {
                        return err(m.span(), fx.file(), "a range of `usize`/`u64` only");
                    }
                    let t = format!("decide ({} ≤ {}) && decide ({} < {})", vs[0].p(), vs[2].p(), vs[2].p(), vs[1].p());
                    k(fx, env, Val { t, ty: Ty::Bool })
                }),
            );
        }
        // An atomic `static` (a field of the state): `S.load(o)`, `S.store(v, o)`,
        // `S.swap(v, o)`, `S.fetch_add(v, o)`, `S.fetch_sub(v, o)`, `S.fetch_or(v, o)`.
        if let Some(n) = path_string(&m.receiver)
            && env.find(&n).is_none()
            && let Some((_, inner)) = self.cx.atomic_statics.iter().find(|(s, _)| *s == n).cloned()
        {
            return self.atomic_op(m, &method, None, n.clone(), inner, env, k);
        }
        // `x.f.compare_exchange(old, new, o1, o2)` on an atomic field of an
        // object: `Ok(old)` and the field set to `new` if it held `old`,
        // `Err(v)` with `v` its value otherwise.
        if method == "compare_exchange"
            && let Expr::Field(fe) = &*m.receiver
            && let Some(Ty::Obj(o) | Ty::Arc(o)) = self.ty_of(&fe.base, &env)
            && let Ok((fname, Ty::Atomic(inner))) = self.object_field(&o, &fe.member)
        {
            if m.args.len() != 4 {
                return err(m.span(), f, "`compare_exchange` takes four arguments");
            }
            self.ordering(&m.args[2])?;
            self.ordering(&m.args[3])?;
            let inner = *inner;
            if !matches!(inner, Ty::U8 | Ty::U64 | Ty::U32 | Ty::Bool) {
                return err(m.span(), f, "`compare_exchange` of an unsupported atomic");
            }
            let field = format!("{o}_{fname}");
            let (a0, a1): (&'a Expr, &'a Expr) = (&m.args[0], &m.args[1]);
            return self.borrow(
                &fe.base,
                env,
                None,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, b: Val| {
                    let field = field.clone();
                    let inner = inner.clone();
                    let k = k.clone();
                    fx.exprs(
                        vec![(a0, Some(inner.clone())), (a1, Some(inner.clone()))],
                        env,
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                            if vs.iter().any(|v| v.ty != inner) {
                                return err(m.span(), fx.file(), "a value of another type");
                            }
                            let st = fx.st(&env)?;
                            let cur = format!("{st}.{field} {}", b.p());
                            let (field, inner, k, b) = (field.clone(), inner.clone(), k.clone(), b.clone());
                            fx.let_("old", &cur, move |fx, x| {
                                let hit = format!("decide ({x} = {})", vs[0].p());
                                let new_st = format!(
                                    "if {hit} = true then {{ {st} with {field} := Rust.Field.set {st}.{field} {} {} }} else {st}",
                                    b.p(),
                                    vs[1].p()
                                );
                                let res = format!("(if {hit} = true then Rust.Result.ok {x} else Rust.Result.err {x})");
                                let ty = Ty::Result(Box::new(inner.clone()), Box::new(inner.clone()));
                                fx.let_("st", &new_st, move |fx, st2| {
                                    let mut env = env;
                                    env.st = Some(st2);
                                    k(fx, env, Val { t: res, ty })
                                })
                            })
                        }),
                    )
                }),
            );
        }
        // An atomic field of an object: `x.f.load(o)`, `x.f.store(v, o)`,
        // `x.f.swap(v, o)`, `x.f.fetch_add(v, o)`, ...
        if let Expr::Field(fe) = &*m.receiver
            && let Some(Ty::Obj(o) | Ty::Arc(o)) = self.ty_of(&fe.base, &env)
            && matches!(&fe.member, Member::Named(_))
            && let Ok((fname, Ty::Atomic(inner))) = self.object_field(&o, &fe.member)
            && method != "load"
            && method != "store"
            && method != "swap"
        {
            return self.atomic_op(m, &method, Some(&fe.base), format!("{o}_{fname}"), *inner, env, k);
        }
        if let Expr::Field(fe) = &*m.receiver
            && let Some(Ty::Obj(o) | Ty::Arc(o)) = self.ty_of(&fe.base, &env)
            && !matches!(self.object_field(&o, &fe.member), Ok((_, Ty::Option(_) | Ty::Adt(_) | Ty::U64 | Ty::U8 | Ty::Bool)))
        {
            let (fname, fty) = self.object_field(&o, &fe.member)?;
            let Ty::Atomic(inner) = fty else { return err(m.span(), f, format!("`{method}` of a field that is not an atomic")) };
            let inner = *inner;
            let field = format!("{o}_{fname}");
            return match (method.as_str(), m.args.len()) {
                ("load", 1) => {
                    self.ordering(&m.args[0])?;
                    self.borrow(
                        &fe.base,
                        env,
                        None,
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, b: Val| {
                            let st = fx.st(&env)?;
                            k(fx, env, Val { t: format!("{st}.{field} {}", b.p()), ty: inner.clone() })
                        }),
                    )
                }
                ("store" | "swap", 2) => {
                    self.ordering(&m.args[1])?;
                    let swap = method == "swap";
                    let a0 = &m.args[0];
                    let inner0 = inner.clone();
                    self.borrow_then(
                        &fe.base,
                        a0,
                        Some(inner0),
                        env,
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                            if vs[1].ty != inner {
                                return err(m.span(), fx.file(), "a value of another type");
                            }
                            let st = fx.st(&env)?;
                            let old = Val { t: format!("{st}.{field} {}", vs[0].p()), ty: inner.clone() };
                            let new_st = format!("{{ {st} with {field} := Rust.Field.set {st}.{field} {} {} }}", vs[0].p(), vs[1].p());
                            let k = k.clone();
                            let go = move |fx: &mut Fcx<'a>, env: Env, res: Val| {
                                fx.let_("st", &new_st, move |fx, st2| {
                                    let mut env = env;
                                    env.st = Some(st2);
                                    k(fx, env, res)
                                })
                            };
                            if swap {
                                // The old value is read before the state changes.
                                let ty = old.ty.clone();
                                fx.let_("old", &old.t, move |fx, x| go(fx, env, Val { t: x, ty }))
                            } else {
                                go(fx, env, Val::unit())
                            }
                        }),
                    )
                }
                _ => err(m.span(), f, format!("unsupported atomic method `{method}`")),
            };
        }
        // `(*x.f.get()).as_ref()` for an `UnsafeCell<Option<Arc<T>>>` field
        // of an object: a reference to the `T`, if any.
        if method == "as_ref" && m.args.is_empty() {
            let mut r = &*m.receiver;
            while let Expr::Paren(p) = r {
                r = &p.expr;
            }
            if let Expr::Unary(u) = r
                && matches!(u.op, UnOp::Deref(_))
                && let Expr::MethodCall(g) = &*u.expr
                && g.method == "get"
                && g.args.is_empty()
                && let Expr::Field(fe) = &*g.receiver
                && let Some(Ty::Obj(o)) = self.ty_of(&fe.base, &env)
            {
                if !env.in_unsafe {
                    return err(m.span(), f, "dereferencing an `UnsafeCell` outside `unsafe`");
                }
                let (fname, fty) = self.object_field(&o, &fe.member)?;
                let Ty::Cell(inner) = fty else { return err(m.span(), f, "`get` of a field that is not an `UnsafeCell`") };
                let Ty::Option(a) = *inner else { unreachable!() };
                let Ty::Arc(t) = *a else { unreachable!() };
                let field = format!("{o}_{fname}");
                return self.expr(
                    &fe.base,
                    env,
                    None,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, b: Val| {
                        let st = fx.st(&env)?;
                        k(fx, env, Val { t: format!("{st}.{field} {}", b.p()), ty: Ty::Option(Box::new(Ty::Obj(t.clone()))) })
                    }),
                );
            }
        }
        if let Some(r) = self.cell_method(m, env.clone(), k.clone()) {
            return r;
        }
        // `x.clone()` for an `Arc` `x`: a new strong reference.
        if method == "clone"
            && m.args.is_empty()
            && let Some(Ty::Arc(o)) = self.ty_of(&m.receiver, &env)
        {
            // An `Arc` of a type with an opaque drop (in the `os` crate:
            // `Arc<File>`), whose counts are not modelled: a new reference to
            // the same object (its drop, `drop_T`, is the reference's).
            if !self.cx.unit.arcs.contains(&o.as_str()) && self.os() && self.cx.opaque_drop(&o) {
                return self.borrow(
                    &m.receiver,
                    env,
                    None,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, x: Val| k(fx, env, Val { t: x.t.clone(), ty: Ty::Arc(o.clone()) })),
                );
            }
            if !self.cx.unit.arcs.contains(&o.as_str()) {
                return err(m.span(), f, format!("`Arc<{o}>` is not counted (`Unit::arcs`)"));
            }
            return self.borrow(
                &m.receiver,
                env,
                None,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, x: Val| {
                    let st = fx.st(&env)?;
                    let op = format!("Rust.Arc.clone {st}.{o}_strong {}", x.p());
                    let c = fx.fresh("n");
                    let st2 = fx.fresh("st");
                    let mut env = env;
                    env.st = Some(st2.clone());
                    let body = k(fx, env, Val { t: x.t.clone(), ty: Ty::Arc(o.clone()) })?;
                    Ok(format!("Rust.bind ({op}) (fun {c} =>\nlet {st2} := {{ {st} with {o}_strong := {c} }}\n{body})"))
                }),
            );
        }
        // `s.iter().position(f)` for a byte slice `s` and a pure `f`: the
        // index of the first byte of the memory in `s` satisfying `f`.
        if method == "position"
            && self.cx.multi
            && let Expr::MethodCall(it) = &*m.receiver
            && it.method == "iter"
            && it.args.is_empty()
            && let Some(Ty::Slice(_)) = self.ty_of(&it.receiver, &env)
        {
            let [Expr::Closure(cl)] = m.args.iter().collect::<Vec<_>>()[..] else {
                return err(m.span(), f, "`position` takes a closure");
            };
            let (term, rty) = self.pure_closure(cl, &Ty::U8, &env)?;
            if rty != Ty::Bool {
                return err(m.span(), f, "a predicate");
            }
            return self.expr(
                &it.receiver,
                env,
                None,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, s: Val| {
                    let st = fx.st(&env)?;
                    let t = format!("Rust.slicePosition {st}.mem {} {}", s.p(), paren(&term));
                    k(fx, env, Val { t, ty: Ty::Option(Box::new(Ty::U64)) })
                }),
            );
        }
        // `v.iter().position(f)` for a `Vec`/`VecDeque` `v`.
        if method == "position"
            && let Expr::MethodCall(it) = &*m.receiver
            && it.method == "iter"
            && it.args.is_empty()
            && let Some(Ty::Vec(elem) | Ty::Deque(elem)) = self.ty_of(&it.receiver, &env).map(|t| self.deref(&t))
            && m.args.len() == 1
        {
            let elem = *elem;
            let pty = match &elem {
                Ty::Arc(o) => Ty::Obj(o.clone()),
                t => t.clone(),
            };
            let fterm = self.fn_arg(&m.args[0], &[pty], &env)?;
            return self.borrow(
                &it.receiver,
                env,
                None,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, l: Val| {
                    let st = fx.st(&env)?;
                    let op = format!("Rust.positionM {} {} {st}", paren(&fterm.0), l.p());
                    fx.stateful_call(op, Ty::Option(Box::new(Ty::U64)), m.span(), env, k.clone())
                }),
            );
        }
        if let Some(Ty::Vec(elem) | Ty::Deque(elem)) = self.ty_of(&m.receiver, &env).map(|t| self.deref(&t)) {
            return self.vec_method(m, &method, *elem, env, k);
        }
        // `s.get(lo..hi)` for a byte slice `s`: the subslice, if
        // `lo <= hi <= s.len()`.
        if let Some(Ty::Slice(_)) = self.ty_of(&m.receiver, &env)
            && method == "get"
        {
            let [a] = m.args.iter().collect::<Vec<_>>()[..] else { return err(m.span(), f, "`get` takes one argument") };
            let Some(r) = range_of(a) else { return err(m.span(), f, "`get` of a byte slice with a range only") };
            let (Some(lo), Some(hi), syn::RangeLimits::HalfOpen(_)) = (&r.start, &r.end, &r.limits) else {
                return err(r.span(), f, "a range `lo..hi`");
            };
            return self.exprs(
                vec![(&*m.receiver, None), (&**lo, Some(Ty::U64)), (&**hi, Some(Ty::U64))],
                env,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                    if vs[1].ty != Ty::U64 || vs[2].ty != Ty::U64 {
                        return err(m.span(), fx.file(), "`usize` bounds");
                    }
                    let t = format!("Rust.sliceGet {} {} {}", vs[0].p(), vs[1].p(), vs[2].p());
                    k(fx, env, Val { t, ty: Ty::Option(Box::new(Ty::Slice(false))) })
                }),
            );
        }
        // A byte slice: `len()`, `as_ptr()`, `as_mut_ptr()`.
        if let Some(Ty::Slice(mutable)) = self.ty_of(&m.receiver, &env) {
            let (proj, ty) = match (method.as_str(), m.args.len()) {
                ("len", 0) => ("len", Ty::U64),
                ("as_ptr", 0) => ("ptr", Ty::Ptr(Box::new(Ty::U8))),
                ("as_mut_ptr", 0) if mutable => ("ptr", Ty::Ptr(Box::new(Ty::U8))),
                _ => return err(m.span(), f, format!("unsupported method `{method}` of a slice")),
            };
            return self.borrow(
                &m.receiver,
                env,
                None,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| k(fx, env, Val { t: format!("{}.{proj}", v.p()), ty: ty.clone() })),
            );
        }
        let recv_ty = self.ty_of(&m.receiver, &env).map(|t| self.deref(&t));
        match recv_ty {
            Some(Ty::U64) => {
                let mut es: Vec<(&'a Expr, Option<Ty>)> = vec![(&*m.receiver, Some(Ty::U64))];
                for a in &m.args {
                    es.push((a, Some(Ty::U64)));
                }
                self.exprs(
                    es,
                    env,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                        let a: Vec<String> = vs.iter().map(|v| v.p()).collect();
                        let (t, ty, effect) = match (method.as_str(), a.as_slice()) {
                            ("is_multiple_of", [x, y]) => (format!("Rust.isMultipleOf {x} {y}"), Ty::Bool, false),
                            ("max", [x, y]) => (format!("Rust.max {x} {y}"), Ty::U64, false),
                            ("min", [x, y]) => (format!("Rust.min {x} {y}"), Ty::U64, false),
                            ("saturating_add", [x, y]) => (format!("Rust.satAdd {x} {y}"), Ty::U64, false),
                            ("saturating_sub", [x, y]) => (format!("Rust.satSub {x} {y}"), Ty::U64, false),
                            ("checked_add", [x, y]) => (format!("Rust.checkedAdd {x} {y}"), Ty::Option(Box::new(Ty::U64)), false),
                            ("checked_sub", [x, y]) => (format!("Rust.checkedSub {x} {y}"), Ty::Option(Box::new(Ty::U64)), false),
                            ("div_ceil", [x, y]) => (format!("Rust.divCeil {x} {y}"), Ty::U64, true),
                            ("next_multiple_of", [x, y]) => (format!("Rust.nextMultipleOf c.ov {x} {y}"), Ty::U64, true),
                            _ => return err(m.span(), fx.file(), format!("unsupported integer method `{method}`")),
                        };
                        if effect { fx.bind(t, ty, env, k.clone()) } else { k(fx, env, Val { t, ty }) }
                    }),
                )
            }
            Some(Ty::Array(elem, _)) if method == "fill" && m.args.len() == 1 => {
                let place = self.place(&m.receiver, &env)?;
                self.expr(
                    &m.args[0],
                    env,
                    Some(*elem),
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                        let new = format!("Rust.Arr.repeat {}", v.p());
                        fx.write_place(&place, new, env, k.clone())
                    }),
                )
            }
            Some(Ty::Adt(s) | Ty::Obj(s) | Ty::Arc(s) | Ty::Owned(s)) if self.cx.multi => {
                let key = format!("{s}::{method}");
                // A method of a dependency's type (`self.space.map(va, perms)`).
                if !self.cx.fns.contains_key(&key)
                    && let Some((sig, dpath)) = self.cx.dep_fns.get(&key).cloned()
                {
                    return self.dep_method(m, sig, dpath, env, k);
                }
                let Some(sig) = self.cx.fns.get(&key).cloned() else {
                    return err(m.span(), f, format!("unknown method `{key}`"));
                };
                if sig.unsafe_ && !env.in_unsafe {
                    return err(m.span(), f, format!("`{key}` called outside `unsafe`"));
                }
                if m.args.len() != sig.params.len() {
                    return err(m.span(), f, "wrong number of arguments");
                }
                for (n, t) in &sig.opaques {
                    if !self.opaques.iter().any(|(x, _)| x == n) {
                        self.opaques.push((n.clone(), t.clone()));
                        self.reserve(n);
                    }
                }
                let ops: Vec<String> = sig.opaques.iter().map(|(n, _)| n.clone()).collect();
                let args: Vec<&'a Expr> = m.args.iter().collect();
                let params = sig.params.clone();
                match sig.recv {
                    Recv::Ref => {
                        let recv: &'a Expr = &m.receiver;
                        // A temporary receiver that owns an `Arc` (in the
                        // `os` crate: `vfs::lookup(&p)?.kind()`) is dropped
                        // after the call, at the end of the statement.
                        let temp = self.os()
                            && !matches!(recv, Expr::Path(_) | Expr::Field(_) | Expr::Reference(_))
                            && self.ty_of(recv, &env).is_some_and(|t| owns(&t));
                        self.borrow(
                            recv,
                            env,
                            None,
                            Rc::new(move |fx: &mut Fcx<'a>, env: Env, r: Val| {
                                let sig = sig.clone();
                                let ops = ops.clone();
                                let k = if temp {
                                    let (rt, rty, k0) = (r.t.clone(), r.ty.clone(), k.clone());
                                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                                        let k0 = k0.clone();
                                        fx.drop_val(&rt, &rty, env, move |fx, env| k0(fx, env, v))
                                    }) as K<'a>
                                } else {
                                    k.clone()
                                };
                                fx.call_args(
                                    args.clone(),
                                    &params,
                                    env,
                                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                                        // An opaque method is its own parameter.
                                        let mut a = if sig.opaque { vec![] } else { ops.clone() };
                                        a.push(r.p());
                                        a.extend(vs.iter().map(|v| v.p()));
                                        if sig.stateful {
                                            a.push(fx.st(&env)?);
                                        }
                                        let op = if sig.opaque {
                                            format!("{} {}", sig.lean, a.join(" "))
                                        } else {
                                            format!("{} c {}", sig.lean, a.join(" "))
                                        };
                                        if sig.stateful {
                                            fx.stateful_call(op, sig.ret.clone(), m.span(), env, k.clone())
                                        } else {
                                            fx.bind(op, sig.ret.clone(), env, k.clone())
                                        }
                                    }),
                                )
                            }),
                        )
                    }
                    Recv::Mut => {
                        let place = self.place(&m.receiver, &env)?;
                        self.call_args(
                            args,
                            &params,
                            env,
                            Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                                let cur = fx.read_place_pure(&place, &env)?;
                                let mut a = if sig.opaque { vec![] } else { ops.clone() };
                                a.push(paren(&cur));
                                a.extend(vs.iter().map(|v| v.p()));
                                let stateful = sig.stateful;
                                if stateful {
                                    if env.vars.iter().any(|v| matches!(v.ty, Ty::Guard(_))) {
                                        return err(m.span(), fx.file(), "a function using the state called while a lock is held");
                                    }
                                    a.push(fx.st(&env)?);
                                }
                                let op = if sig.opaque { format!("{} {}", sig.lean, a.join(" ")) } else { format!("{} c {}", sig.lean, a.join(" ")) };
                                let place = place.clone();
                                let k = k.clone();
                                let ret = sig.ret.clone();
                                let tys = if stateful {
                                    vec![ret.clone(), place.ty.clone(), Ty::Infer]
                                } else {
                                    vec![ret.clone(), place.ty.clone()]
                                };
                                fx.bind(
                                    op,
                                    Ty::Tuple(tys),
                                    env,
                                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, r: Val| {
                                        let k = k.clone();
                                        let res = Val { t: format!("{}.1", r.t), ty: ret.clone() };
                                        let then: K<'a> = Rc::new(move |fx: &mut Fcx<'a>, env: Env, _| k(fx, env, res.clone()));
                                        if stateful {
                                            let place = place.clone();
                                            let new_self = format!("{}.2.1", r.t);
                                            fx.let_("st", &format!("{}.2.2", r.t), move |fx, st2| {
                                                let mut env = env;
                                                env.st = Some(st2);
                                                fx.write_place(&place, new_self, env, then)
                                            })
                                        } else {
                                            fx.write_place(&place, format!("{}.2", r.t), env, then)
                                        }
                                    }),
                                )
                            }),
                        )
                    }
                    Recv::None => err(m.span(), f, format!("`{key}` is not a method")),
                }
            }
            Some(Ty::Adt(s)) => {
                let key = format!("{s}::{method}");
                let Some(sig) = self.cx.fns.get(&key).cloned() else {
                    return err(m.span(), f, format!("unknown method `{key}`"));
                };
                let args: Vec<(&'a Expr, Option<Ty>)> = m.args.iter().map(|a| (a, self.ty_of(a, &env))).collect();
                if sig.unsafe_ && !env.in_unsafe {
                    return err(m.span(), f, format!("`{key}` called outside `unsafe`"));
                }
                match sig.recv {
                    Recv::Ref => {
                        let mut es = vec![(&*m.receiver, None)];
                        es.extend(args);
                        self.exprs(
                            es,
                            env,
                            Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                                let mut a: Vec<String> = vs.iter().map(|v| v.p()).collect();
                                if sig.stateful {
                                    a.push(fx.st(&env)?);
                                }
                                let op = format!("{} c {}", sig.lean, a.join(" "));
                                if sig.stateful {
                                    fx.stateful_call(op, sig.ret.clone(), m.span(), env, k.clone())
                                } else {
                                    fx.bind(op, sig.ret.clone(), env, k.clone())
                                }
                            }),
                        )
                    }
                    Recv::Mut => {
                        let place = self.place(&m.receiver, &env)?;
                        self.exprs(
                            args,
                            env,
                            Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                                let cur = fx.read_place_pure(&place, &env)?;
                                let mut a = vec![paren(&cur)];
                                a.extend(vs.iter().map(|v| v.p()));
                                let stateful = sig.stateful;
                                if stateful {
                                    if env.vars.iter().any(|v| matches!(v.ty, Ty::Guard(_))) {
                                        return err(m.span(), fx.file(), "a function using the state called while a lock is held");
                                    }
                                    a.push(fx.st(&env)?);
                                }
                                let op = format!("{} c {}", sig.lean, a.join(" "));
                                let place = place.clone();
                                let k = k.clone();
                                let ret = sig.ret.clone();
                                let tys = if stateful {
                                    vec![ret.clone(), place.ty.clone(), Ty::Infer]
                                } else {
                                    vec![ret.clone(), place.ty.clone()]
                                };
                                fx.bind(
                                    op,
                                    Ty::Tuple(tys),
                                    env,
                                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, r: Val| {
                                        let k = k.clone();
                                        let res = Val { t: format!("{}.1", r.t), ty: ret.clone() };
                                        let then: K<'a> = Rc::new(move |fx: &mut Fcx<'a>, env: Env, _| k(fx, env, res.clone()));
                                        if stateful {
                                            let place = place.clone();
                                            let new_self = format!("{}.2.1", r.t);
                                            fx.let_("st", &format!("{}.2.2", r.t), move |fx, st2| {
                                                let mut env = env;
                                                env.st = Some(st2);
                                                fx.write_place(&place, new_self, env, then)
                                            })
                                        } else {
                                            fx.write_place(&place, format!("{}.2", r.t), env, then)
                                        }
                                    }),
                                )
                            }),
                        )
                    }
                    Recv::None => err(m.span(), f, format!("`{key}` is not a method")),
                }
            }
            _ if self.os() && BORROWING.contains(&method.as_str()) => {
                // A method taking `&self` (in the `os` crate): the receiver is
                // borrowed, not moved.
                self.borrow(
                    &m.receiver,
                    env,
                    None,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, r: Val| {
                        fx.os_exp = exp.clone();
                        fx.value_method(m, r, env, k.clone())
                    }),
                )
            }
            _ => {
                // A method of a value: the receiver first, then the arguments
                // (the type the context expects, for a combinator's closure).
                self.expr(
                    &m.receiver,
                    env,
                    None,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, r: Val| {
                        fx.os_exp = exp.clone();
                        fx.value_method(m, r, env, k.clone())
                    }),
                )
            }
        }
    }

    /// A method of a type of a dependency, on a receiver of the unit: on
    /// the dependency's context and its part of the state; `&mut self` is
    /// state passing on the receiver's place.
    fn dep_method(&mut self, m: &'a syn::ExprMethodCall, sig: FnSig, dpath: String, env: Env, k: K<'a>) -> R<String> {
        let f = self.file();
        if sig.unsafe_ && !env.in_unsafe {
            return err(m.span(), f, format!("`{}` called outside `unsafe`", m.method));
        }
        if sig.has_externs || !sig.opaques.is_empty() || !sig.generics.is_empty() {
            return err(m.span(), f, "a method of another unit with extern inputs, opaque functions or type parameters");
        }
        if m.args.len() != sig.params.len() || sig.params.iter().any(|t| matches!(t, Ty::Fn(..))) {
            return err(m.span(), f, "wrong arguments");
        }
        let field = self.cx.deps.iter().find(|d| d.path == dpath).expect("dependency").field.clone();
        let dpath2 = dpath.clone();
        let es: Vec<(&'a Expr, Option<Ty>)> = m.args.iter().zip(&sig.params).map(|(a, t)| (a, Some(t.clone()))).collect();
        let lean = sig.lean.clone();
        let ret = sig.ret.clone();
        let stateful = sig.stateful;
        // The call `lean c.field self args (st)`, then `then` with its result.
        let call = move |fx: &mut Fcx<'a>, env: Env, recv: String, vs: Vec<Val>| -> R<(String, Env)> {
            let mut a = vec![paren(&recv)];
            a.extend(vs.iter().map(|v| v.p()));
            if stateful {
                if env.vars.iter().any(|v| matches!(v.ty, Ty::Guard(_))) {
                    return err(m.span(), fx.file(), "a function using the state called while a lock is held");
                }
                let st = fx.st(&env)?;
                let d = fx.cx.deps.iter().find(|d| d.path == dpath).expect("dependency");
                a.push(fx.cx.dep_state(d, &st));
            }
            Ok((format!("{lean} c.{field} {}", a.join(" ")), env))
        };
        let call = Rc::new(call);
        match sig.recv {
            Recv::Ref => {
                let recv: &'a Expr = &m.receiver;
                self.borrow(
                    recv,
                    env,
                    None,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, r: Val| {
                        let call = call.clone();
                        let (k, ret, dpath2) = (k.clone(), ret.clone(), dpath2.clone());
                        fx.exprs(
                            es.clone(),
                            env,
                            Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                                let (op, env) = call(fx, env, r.t.clone(), vs)?;
                                if !stateful {
                                    return fx.bind(op, ret.clone(), env, k.clone());
                                }
                                let (k, ret, dpath2) = (k.clone(), ret.clone(), dpath2.clone());
                                fx.bind(
                                    op,
                                    Ty::Tuple(vec![ret.clone(), Ty::Infer]),
                                    env,
                                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, t: Val| {
                                        let res = Val { t: format!("{}.1", t.t), ty: ret.clone() };
                                        let st = fx.st(&env)?;
                                        let d = fx.cx.deps.iter().find(|d| d.path == dpath2).expect("dependency");
                                        let wb = fx.cx.dep_writeback(d, &st, &format!("{}.2", t.t));
                                        let k = k.clone();
                                        fx.let_("st", &wb, move |fx, st2| {
                                            let mut env = env;
                                            env.st = Some(st2);
                                            k(fx, env, res)
                                        })
                                    }),
                                )
                            }),
                        )
                    }),
                )
            }
            Recv::Mut => {
                let place = self.place(&m.receiver, &env)?;
                self.exprs(
                    es,
                    env,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                        let cur = fx.read_place_pure(&place, &env)?;
                        let (op, env) = call(fx, env, cur, vs)?;
                        let (k, ret, dpath2, place) = (k.clone(), ret.clone(), dpath2.clone(), place.clone());
                        let tys = if stateful { vec![ret.clone(), place.ty.clone(), Ty::Infer] } else { vec![ret.clone(), place.ty.clone()] };
                        fx.bind(
                            op,
                            Ty::Tuple(tys),
                            env,
                            Rc::new(move |fx: &mut Fcx<'a>, env: Env, t: Val| {
                                let res = Val { t: format!("{}.1", t.t), ty: ret.clone() };
                                let k = k.clone();
                                let then: K<'a> = Rc::new(move |fx: &mut Fcx<'a>, env: Env, _| k(fx, env, res.clone()));
                                if !stateful {
                                    return fx.write_place(&place, format!("{}.2", t.t), env, then);
                                }
                                let st = fx.st(&env)?;
                                let d = fx.cx.deps.iter().find(|d| d.path == dpath2).expect("dependency");
                                let wb = fx.cx.dep_writeback(d, &st, &format!("{}.2.2", t.t));
                                let place = place.clone();
                                let new_self = format!("{}.2.1", t.t);
                                fx.let_("st", &wb, move |fx, st2| {
                                    let mut env = env;
                                    env.st = Some(st2);
                                    fx.write_place(&place, new_self, env, then)
                                })
                            }),
                        )
                    }),
                )
            }
            Recv::None => err(m.span(), f, format!("`{}` is not a method", m.method)),
        }
    }

    /// Calls of library functions (`alloc`, `core::ptr`, `Arc`), of named
    /// primitives (`Unit::prims`) and of functions of other modules left
    /// opaque (`Unit::extern_opaque`); `None` for any other call.
    fn lib_call(&mut self, c: &'a syn::ExprCall, path: &str, args: &[&'a Expr], env: Env, k: K<'a>) -> Option<R<String>> {
        let f = self.file();
        let full = if self.foreign.iter().any(|n| n == path) { format!("{}::{path}", self.cx.module) } else { self.cx.resolve(path) };
        if let Some(r) = self.os_call(c, &full, args, env.clone(), k.clone()) {
            return Some(r);
        }
        let unsafe_needed = |env: &Env| -> R<()> {
            if env.in_unsafe { Ok(()) } else { err(c.span(), f, format!("`{path}` called outside `unsafe`")) }
        };
        // A volatile 32-bit access: a device access, only in the unit's
        // device functions (`Unit::mmio`).
        match (full.as_str(), args) {
            ("core::ptr::read_volatile", [a]) if raw_ptr(a, "u64").is_none() => {
                return Some((|| {
                    unsafe_needed(&env)?;
                    if !self.mmio {
                        return err(c.span(), f, "a volatile 32-bit access outside the unit's device functions (`Unit::mmio`)");
                    }
                    // `a as *const u32` (a `usize` address), or a value of
                    // type `*mut u32`/`*const u32` (`self.reg(FR)`).
                    let (addr, exp) = match raw_ptr(a, "u32") {
                        Some((addr, _)) => (addr, Ty::U64),
                        None => (*a, Ty::Ptr(Box::new(Ty::U32))),
                    };
                    self.expr(
                        addr,
                        env,
                        Some(exp.clone()),
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, a: Val| {
                            if a.ty != exp {
                                return err(c.span(), fx.file(), "a device address must be a `usize` or a `*const u32`");
                            }
                            let st = fx.st(&env)?;
                            let op = format!("Rust.mmioRead32 {st}.dev {}", a.p());
                            let k = k.clone();
                            fx.bind(
                                op,
                                Ty::Tuple(vec![Ty::U32, Ty::Infer]),
                                env,
                                Rc::new(move |fx: &mut Fcx<'a>, env: Env, r: Val| {
                                    let st = fx.st(&env)?;
                                    let res = Val { t: format!("{}.1", r.t), ty: Ty::U32 };
                                    let k = k.clone();
                                    fx.let_("st", &format!("{{ {st} with dev := {}.2 }}", r.t), move |fx, st2| {
                                        let mut env = env;
                                        env.st = Some(st2);
                                        k(fx, env, res)
                                    })
                                }),
                            )
                        }),
                    )
                })());
            }
            ("core::ptr::write_volatile", [a, v]) if raw_ptr(a, "u64").is_none() => {
                return Some((|| {
                    unsafe_needed(&env)?;
                    if !self.mmio {
                        return err(c.span(), f, "a volatile 32-bit access outside the unit's device functions (`Unit::mmio`)");
                    }
                    // `a as *mut u32`, or a value of type `*mut u32` (rustc
                    // rejects a write through a `*const u32` value).
                    let (addr, exp) = match raw_ptr(a, "u32") {
                        Some((addr, true)) => (addr, Ty::U64),
                        Some((_, false)) => return err(c.span(), f, "`write_volatile` through a `*const` pointer"),
                        None => (*a, Ty::Ptr(Box::new(Ty::U32))),
                    };
                    self.exprs(
                        vec![(addr, Some(exp.clone())), (*v, Some(Ty::U32))],
                        env,
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                            if vs[0].ty != exp || vs[1].ty != Ty::U32 {
                                return err(c.span(), fx.file(), format!("`write_volatile(a as *mut u32, v)` with a `usize` address (or a `*mut u32`) and a `u32`: {:?} {:?}", vs[0].ty, vs[1].ty));
                            }
                            let st = fx.st(&env)?;
                            let op = format!("Rust.mmioWrite32 {st}.dev {} {}", vs[0].p(), vs[1].p());
                            let d = fx.fresh("d");
                            let st2 = fx.fresh("st");
                            let mut env = env;
                            env.st = Some(st2.clone());
                            let body = k(fx, env, Val::unit())?;
                            Ok(format!("Rust.bind ({op}) (fun {d} =>\nlet {st2} := {{ {st} with dev := {d} }}\n{body})"))
                        }),
                    )
                })());
            }
            _ => {}
        }
        match (full.as_str(), args) {
            // A hint to the core (`yield`) that does nothing else.
            ("core::hint::spin_loop", []) => Some(k(self, env, Val::unit())),
            ("alloc::alloc::Layout::from_size_align", [a, b]) => Some(self.exprs(
                vec![(a, Some(Ty::U64)), (b, Some(Ty::U64))],
                env,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                    let t = format!("Rust.Layout.fromSizeAlign {} {}", vs[0].p(), vs[1].p());
                    k(fx, env, Val { t, ty: Ty::Result(Box::new(Ty::Layout), Box::new(Ty::Unit)) })
                }),
            )),
            ("core::ptr::read_volatile", [a]) => Some((|| {
                unsafe_needed(&env)?;
                let Some((addr, _)) = raw_ptr(a, "u64") else { return err(c.span(), f, "`read_volatile` of `addr as *const u64` only") };
                self.expr(
                    addr,
                    env,
                    None,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, a: Val| {
                        if !matches!(a.ty, Ty::U64 | Ty::Ptr(_)) {
                            return err(c.span(), fx.file(), "an address");
                        }
                        let st = fx.st(&env)?;
                        fx.bind(format!("Rust.readUsize {st}.mem {}", a.p()), Ty::U64, env, k.clone())
                    }),
                )
            })()),
            ("alloc::alloc::dealloc", [p, l]) => Some((|| {
                unsafe_needed(&env)?;
                if !self.cx.unit.heap {
                    return err(c.span(), f, "`dealloc` in a unit without a heap (`Unit::heap`)");
                }
                self.exprs(
                    vec![(p, None), (l, Some(Ty::Layout))],
                    env,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                        if !matches!(vs[0].ty, Ty::Ptr(_)) || vs[1].ty != Ty::Layout {
                            return err(c.span(), fx.file(), "`dealloc(ptr, layout)`");
                        }
                        let st = fx.st(&env)?;
                        let op = format!("Rust.Heap.dealloc {st}.heap {} {}", vs[0].p(), vs[1].p());
                        let h = fx.fresh("h");
                        let st2 = fx.fresh("st");
                        let mut env = env;
                        env.st = Some(st2.clone());
                        let body = k(fx, env, Val::unit())?;
                        Ok(format!("Rust.bind ({op}) (fun {h} =>\nlet {st2} := {{ {st} with heap := {h} }}\n{body})"))
                    }),
                )
            })()),
            // `Arc::into_raw(a)`: the address; the count is kept.
            ("alloc::sync::Arc::into_raw", [a]) => Some(self.expr(
                a,
                env,
                None,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                    let Ty::Arc(o) = &v.ty else { return err(c.span(), fx.file(), "`Arc::into_raw` of an `Arc`") };
                    k(fx, env, Val { t: v.t.clone(), ty: Ty::Ptr(Box::new(Ty::Obj(o.clone()))) })
                }),
            )),
            // `Arc::from_raw(p)`: an `Arc` again (its count must be positive).
            ("alloc::sync::Arc::from_raw", [a]) => Some((|| {
                unsafe_needed(&env)?;
                self.expr(
                    a,
                    env,
                    None,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                        let Ty::Ptr(p) = &v.ty else { return err(c.span(), fx.file(), "`Arc::from_raw` of a pointer") };
                        let Ty::Obj(o) = &**p else { return err(c.span(), fx.file(), "`Arc::from_raw` of a pointer to an object") };
                        if !fx.cx.unit.arcs.contains(&o.as_str()) {
                            return err(c.span(), fx.file(), format!("`Arc<{o}>` is not counted (`Unit::arcs`)"));
                        }
                        let st = fx.st(&env)?;
                        fx.bind(format!("Rust.Arc.fromRaw {st}.{o}_strong {}", v.p()), Ty::Arc(o.clone()), env, k.clone())
                    }),
                )
            })()),
            ("alloc::sync::Arc::ptr_eq", [a, b]) => Some((|| {
                let (Expr::Reference(_) | Expr::Path(_), Expr::Reference(_) | Expr::Path(_)) = (a, b) else {
                    return err(c.span(), f, "`Arc::ptr_eq` of references");
                };
                let b2: &'a Expr = b;
                self.borrow(
                    a,
                    env,
                    None,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, x: Val| {
                        let k = k.clone();
                        fx.borrow(
                            b2,
                            env,
                            None,
                            Rc::new(move |fx: &mut Fcx<'a>, env: Env, y: Val| {
                                if !matches!(x.ty, Ty::Arc(_) | Ty::Obj(_)) || !matches!(y.ty, Ty::Arc(_) | Ty::Obj(_)) {
                                    return err(c.span(), fx.file(), "`Arc::ptr_eq` of `Arc`s");
                                }
                                k(fx, env, Val { t: format!("decide ({} = {})", x.p(), y.p()), ty: Ty::Bool })
                            }),
                        )
                    }),
                )
            })()),
            // `fence(o)` (in the `os` crate): a memory barrier between cores;
            // nothing in the translation's sequential model.
            ("core::sync::atomic::fence", [o]) if self.os() => Some((|| {
                self.ordering(o)?;
                k(self, env, Val::unit())
            })()),
            ("core::mem::drop" | "drop", [a]) => Some((|| {
                // Dropping a lock guard releases the lock.
                if let Expr::Path(_) = a
                    && let Some(i) = env.find(&path_string(a).unwrap_or_default())
                    && matches!(env.vars[i].ty, Ty::FGuard(..))
                {
                    let mut env = env;
                    env.vars[i].rust = String::new();
                    return k(self, env, Val::unit());
                }
                // The guard of a `static`'s lock: its contents are written
                // back now, and the variable is gone (nothing writes them
                // back again at the end of its scope).
                if let Expr::Path(_) = a
                    && let Some(i) = env.find(&path_string(a).unwrap_or_default())
                    && let Ty::SGuard(_) = env.vars[i].ty
                {
                    let mut env = env;
                    env.vars[i].rust = String::new();
                    env.vars[i].ty = Ty::Unit;
                    return k(self, env, Val::unit());
                }
                if let Expr::Path(_) = a
                    && let Some(i) = env.find(&path_string(a).unwrap_or_default())
                    && let Ty::Guard(sname) = env.vars[i].ty.clone()
                {
                    let st = self.st(&env)?;
                    let cur = env.vars[i].lean.clone();
                    let mut env = env;
                    env.vars[i].rust = String::new();
                    env.vars[i].ty = Ty::Unit;
                    return self.let_("st", &format!("{{ {st} with {sname} := {cur} }}"), move |fx, st2| {
                        let mut env = env;
                        env.st = Some(st2);
                        k(fx, env, Val::unit())
                    });
                }
                self.expr(
                    a,
                    env,
                    None,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                        if !owns(&v.ty) {
                            return err(c.span(), fx.file(), "`drop` of a lock guard or an `Arc` only");
                        }
                        let k = k.clone();
                        let ty = v.ty.clone();
                        fx.drop_val(&v.t, &ty, env, move |fx, env| k(fx, env, Val::unit()))
                    }),
                )
            })()),
            _ => {
                if let Some(p) = self.cx.unit.prims.iter().find(|p| p.path == full) {
                    return Some(self.prim_call(c, p, args, env, k));
                }
                if let Some(o) = self.cx.unit.extern_opaque.iter().find(|o| o.path == full) {
                    return Some(self.extern_opaque_call(c, o, args, env, k));
                }
                None
            }
        }
    }

    /// A call of a named primitive: `Rust.Out ret`, no effect on the state.
    fn prim_call(&mut self, c: &'a syn::ExprCall, p: &'a Prim, args: &[&'a Expr], env: Env, k: K<'a>) -> R<String> {
        let f = self.file();
        if args.len() != p.params.len() {
            return err(c.span(), f, "wrong number of arguments");
        }
        let mut es = Vec::new();
        for (a, t) in args.iter().zip(p.params) {
            es.push((*a, Some(self.cx.parse_ty_str(t)?)));
        }
        let ret = self.cx.parse_ty_str(p.ret)?;
        self.exprs(
            es,
            env,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                let a: Vec<String> = vs.iter().map(|v| v.p()).collect();
                let op = if a.is_empty() { p.lean.to_string() } else { format!("{} {}", p.lean, a.join(" ")) };
                fx.bind(op, ret.clone(), env, k.clone())
            }),
        )
    }

    /// A call of a function of another module left opaque: through the
    /// parameter named after it.
    fn extern_opaque_call(&mut self, c: &'a syn::ExprCall, o: &'a ExternOpaque, args: &[&'a Expr], env: Env, k: K<'a>) -> R<String> {
        let f = self.file();
        let sig: syn::Signature = syn::parse_str(o.sig).map_err(|e| format!("`{}`: {e}", o.sig))?;
        let unsafe_ = !matches!(sig.safety, syn::Safety::Default);
        if unsafe_ && !env.in_unsafe {
            return err(c.span(), f, format!("`{}` called outside `unsafe`", o.path));
        }
        // `fn g(x: &mut R) -> T` for a record `R` of the unit (in the `os`
        // crate; `run_user(&mut frame)`): the parameter `g : R → St → Rust.Out
        // ((T × R) × St)`, called with the local's value, which the call then
        // replaces with the record it gives back.
        if self.os()
            && let [FnArg::Typed(pt)] = sig.inputs.iter().collect::<Vec<_>>()[..]
            && let Type::Reference(r) = &*pt.ty
            && r.mutability.is_some()
        {
            return self.extern_opaque_mut_record(c, &sig, &r.elem, args, env, k);
        }
        let mut ps = Vec::new();
        for a in &sig.inputs {
            let FnArg::Typed(pt) = a else { return err(c.span(), f, "an opaque function with `self`") };
            ps.push(self.cx.ty(&pt.ty, None)?);
        }
        let ret = match &sig.output {
            ReturnType::Default => Ty::Unit,
            // `-> !`: the parameter's outcome is the call's (its result
            // type is `()`).
            ReturnType::Type(_, t) if matches!(&**t, Type::Never(_)) => Ty::Unit,
            ReturnType::Type(_, t) => self.cx.ty(t, None)?,
        };
        if args.len() != ps.len() {
            return err(c.span(), f, "wrong number of arguments");
        }
        let name = sig.ident.to_string();
        let mut lt: Vec<String> = ps.iter().map(|t| self.cx.lean_ty(t)).collect();
        lt.push("St".into());
        let lean_ty = format!("{} → Rust.Out ({} × St)", lt.join(" → "), self.cx.lean_ty(&ret));
        if !self.opaques.iter().any(|(n, _)| *n == name) {
            self.opaques.push((name.clone(), lean_ty));
            self.reserve(&name);
        }
        let es: Vec<(&'a Expr, Option<Ty>)> = args.iter().zip(&ps).map(|(a, t)| (*a, Some(t.clone()))).collect();
        self.exprs(
            es,
            env,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                for (v, t) in vs.iter().zip(&ps) {
                    let ok = v.ty == *t
                        || (matches!(t, Ty::Ptr(_)) && matches!(v.ty, Ty::Ptr(_) | Ty::FieldPtr(..)))
                        || (*t == Ty::U64 && matches!(v.ty, Ty::Ptr(_)));
                    if !ok {
                        return err(c.span(), fx.file(), "an argument of another type");
                    }
                }
                let st = fx.st(&env)?;
                let mut a: Vec<String> = vs.iter().map(|v| v.p()).collect();
                a.push(st);
                fx.stateful_call(format!("{name} {}", a.join(" ")), ret.clone(), c.span(), env, k.clone())
            }),
        )
    }

    /// An opaque function of another module whose one parameter is `&mut R`
    /// for a record `R` of the unit (`extern_opaque_call`).
    #[allow(clippy::too_many_arguments)]
    fn extern_opaque_mut_record(
        &mut self,
        c: &'a syn::ExprCall,
        sig: &syn::Signature,
        elem: &Type,
        args: &[&'a Expr],
        env: Env,
        k: K<'a>,
    ) -> R<String> {
        let f = self.file();
        let rt = self.cx.ty(elem, None)?;
        let Ty::Adt(rn) = &rt else { return err(c.span(), f, "`&mut` of a record of the unit only") };
        if !self.cx.unit.records.iter().any(|r| r.name == rn) {
            return err(c.span(), f, "`&mut` of a record of the unit only");
        }
        let [Expr::Reference(ar)] = args else { return err(c.span(), f, "`&mut x` of a local record") };
        if ar.mutability.is_none() || !matches!(&*ar.expr, Expr::Path(_)) {
            return err(c.span(), f, "`&mut x` of a local record");
        }
        let place = self.place(&ar.expr, &env)?;
        if !place.steps.is_empty() || env.vars[place.var].ty != rt {
            return err(c.span(), f, "`&mut x` of a local record");
        }
        let ret = match &sig.output {
            ReturnType::Default => Ty::Unit,
            ReturnType::Type(_, t) => self.cx.ty(t, None)?,
        };
        let name = sig.ident.to_string();
        let lt = self.cx.lean_ty(&rt);
        let lean_ty = format!("{lt} → St → Rust.Out (({} × {lt}) × St)", self.cx.lean_ty(&ret));
        if !self.opaques.iter().any(|(n, _)| *n == name) {
            self.opaques.push((name.clone(), lean_ty));
            self.reserve(&name);
        }
        let cur = self.var_term(&env, place.var)?;
        let st = self.st(&env)?;
        let op = format!("{name} {} {st}", paren(&cur));
        self.stateful_call(
            op,
            Ty::Tuple(vec![ret.clone(), rt.clone()]),
            c.span(),
            env,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                let res = Val { t: format!("{}.1", v.t), ty: ret.clone() };
                let k = k.clone();
                let then: K<'a> = Rc::new(move |fx: &mut Fcx<'a>, env: Env, _| k(fx, env, res.clone()));
                fx.write_place(&place, format!("{}.2", v.t), env, then)
            }),
        )
    }

    /// Call a stateful function `op` (whose last argument is the state):
    /// its result, and the new state.
    fn stateful_call(&mut self, op: String, ret: Ty, span: Span, env: Env, k: K<'a>) -> R<String> {
        if env.vars.iter().any(|v| matches!(v.ty, Ty::Guard(_))) {
            return err(span, self.file(), "a function using the state called while a lock is held");
        }
        self.bind(
            op,
            Ty::Tuple(vec![ret.clone(), Ty::Infer]),
            env,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, r: Val| {
                let res = Val { t: format!("{}.1", r.t), ty: ret.clone() };
                let k = k.clone();
                fx.let_("st", &format!("{}.2", r.t), move |fx, st2| {
                    let mut env = env;
                    env.st = Some(st2);
                    k(fx, env, res)
                })
            }),
        )
    }

    /// Methods of values that are not structs of the unit: raw pointers,
    /// `Option`, `Result`.
    fn value_method(&mut self, m: &'a syn::ExprMethodCall, r: Val, env: Env, k: K<'a>) -> R<String> {
        if let Some(res) = self.os_value_method(m, r.clone(), env.clone(), k.clone()) {
            return res;
        }
        let f = self.file();
        let method = m.method.to_string();
        let args: Vec<&'a Expr> = m.args.iter().collect();
        match (&r.ty, method.as_str(), args.as_slice()) {
            (Ty::Option(a), "expect", [msg]) => {
                if !matches!(msg, Expr::Lit(l) if matches!(l.lit, Lit::Str(_))) {
                    return err(msg.span(), f, "the message must be a string literal");
                }
                let a = (**a).clone();
                self.bind(format!("Rust.expect {}", r.p()), a, env, k)
            }
            (Ty::Ptr(elem), "add", [n]) => {
                if !env.in_unsafe {
                    return err(m.span(), f, "`add` outside `unsafe`");
                }
                let size = match **elem {
                    Ty::U64 => 8,
                    Ty::U8 => 1,
                    _ => return err(m.span(), f, "pointer arithmetic on an unsupported type"),
                };
                let elem = elem.clone();
                self.expr(
                    n,
                    env,
                    Some(Ty::U64),
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, n: Val| {
                        fx.bind(format!("Rust.ptrAdd {size} {} {}", r.p(), n.p()), Ty::Ptr(elem.clone()), env, k.clone())
                    }),
                )
            }
            (Ty::Ptr(elem), "read_volatile" | "read", []) if **elem == Ty::U64 => {
                if !env.in_unsafe {
                    return err(m.span(), f, "raw pointer access outside `unsafe`");
                }
                let st = self.st(&env)?;
                self.bind(format!("Rust.readUsize {st}.mem {}", r.p()), Ty::U64, env, k)
            }
            (Ty::Ptr(elem), "write_volatile" | "write", [v]) if **elem == Ty::U64 => {
                if !env.in_unsafe {
                    return err(m.span(), f, "raw pointer access outside `unsafe`");
                }
                self.expr(
                    v,
                    env,
                    Some(Ty::U64),
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                        let st = fx.st(&env)?;
                        let op = format!("Rust.writeUsize {st}.mem {} {}", r.p(), v.p());
                        fx.write_mem(op, env, k.clone())
                    }),
                )
            }
            // `o.is_none_or(f)`: `f` on the value, if any.
            (Ty::Option(a), "is_none_or", [cl]) => {
                let (term, rty) = self.fn_arg(cl, &[(**a).clone()], &env)?;
                if rty != Ty::Bool && rty != Ty::Infer {
                    return err(m.span(), f, "a predicate");
                }
                let st = self.st(&env)?;
                let op = format!("Rust.isNoneOrM {} {} {st}", paren(&term), r.p());
                self.stateful_call(op, Ty::Bool, m.span(), env, k)
            }
            (Ty::Result(..), "is_ok", []) => k(self, env, Val { t: format!("Rust.isOk {}", r.p()), ty: Ty::Bool }),
            // `o.as_ref()` (in a unit with a `Mutex` type), of an `Option` of
            // a value that owns no `Arc`: the value itself (a reference to a
            // value is the value, as for `&self`).
            (Ty::Option(a), "as_ref", []) if !self.cx.unit.mutex_type.is_empty() && !owns(a) => {
                let ty = r.ty.clone();
                k(self, env, Val { t: r.t.clone(), ty })
            }
            (Ty::I64, "unsigned_abs", []) => k(self, env, Val { t: format!("Rust.unsignedAbs64 {}", r.p()), ty: Ty::U64 }),
            // `o.map(|(x, _)| e)` with a pure closure that takes a tuple apart
            // (in a unit of several files): `Option.map`.
            (Ty::Option(a), "map", [Expr::Closure(cl)])
                if self.cx.multi && matches!(cl.inputs.iter().collect::<Vec<_>>()[..], [Pat::Tuple(_)]) =>
            {
                let (term, rty) = self.pure_closure(cl, a, &env)?;
                if rty == Ty::Infer || has_ref(&rty) {
                    return err(m.span(), f, "`map` to an unsupported type");
                }
                k(self, env, Val { t: format!("Option.map {} {}", paren(&term), r.p()), ty: Ty::Option(Box::new(rty)) })
            }
            // `o.map(f)`: `f` of the value, if any.
            (Ty::Option(a), "map", [cl]) => {
                let (term, rty) = self.fn_arg(cl, &[(**a).clone()], &env)?;
                // A type parameter (in the `os` crate: `with_mm<R>`'s `R`, a
                // value the caller's closure gives).
                if rty == Ty::Infer || has_ref(&rty) && !matches!(rty, Ty::Obj(_)) && !(self.os() && matches!(rty, Ty::Param(_))) {
                    return err(m.span(), f, "`map` to an unsupported type");
                }
                let st = self.st(&env)?;
                let op = format!("@Rust.mapOptM {} {} St {} {} {st}", self.cx.lean_ty(a), self.cx.lean_ty(&rty), paren(&term), r.p());
                self.stateful_call(op, Ty::Option(Box::new(rty)), m.span(), env, k)
            }
            // `o.unwrap_or(d)`.
            (Ty::Option(a), "unwrap_or", [d]) => {
                if owns(&r.ty) {
                    return err(m.span(), f, "`unwrap_or` of an `Option<Arc>`");
                }
                let a = (**a).clone();
                self.expr(
                    d,
                    env,
                    Some(a.clone()),
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, d: Val| {
                        if d.ty != a {
                            return err(m.span(), fx.file(), "a default of another type");
                        }
                        k(fx, env, Val { t: format!("Rust.unwrapOr {} {}", r.p(), d.p()), ty: a.clone() })
                    }),
                )
            }
            (Ty::Result(a, _), "unwrap", []) => {
                let a = (**a).clone();
                self.bind(format!("Rust.unwrapResult {}", r.p()), a, env, k)
            }
            (Ty::Option(a), "ok_or", [e]) => {
                let a = (**a).clone();
                self.expr(
                    e,
                    env,
                    None,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, e: Val| {
                        let t = format!("Rust.okOr {} {}", r.p(), e.p());
                        k(fx, env, Val { t, ty: Ty::Result(Box::new(a.clone()), Box::new(e.ty.clone())) })
                    }),
                )
            }
            (Ty::Result(a, _), "ok", []) => {
                let t = format!("Rust.resultOk {}", r.p());
                let ty = Ty::Option(a.clone());
                k(self, env, Val { t, ty })
            }
            _ => err(m.span(), f, format!("method `{method}` on an unsupported receiver")),
        }
    }

    /// Replace memory with the result of `op` (an `Out Mem`).
    fn write_mem(&mut self, op: String, env: Env, k: K<'a>) -> R<String> {
        let t = self.fresh("m");
        let st = self.st(&env)?;
        let st2 = self.fresh("st");
        let mut env = env;
        env.st = Some(st2.clone());
        let body = k(self, env, Val::unit())?;
        Ok(format!("Rust.bind {} (fun {t} =>\nlet {st2} := {{ {st} with mem := {t} }}\n{body})", paren(&op)))
    }

    fn call(&mut self, c: &'a syn::ExprCall, env: Env, exp: Option<Ty>, k: K<'a>) -> R<String> {
        let f = self.file();
        let Some(path) = path_string(&c.func) else { return err(c.span(), f, "call of a non-path") };
        let args: Vec<&'a Expr> = c.args.iter().collect();
        match path.as_str() {
            // `u64::from_le_bytes(b)` for an 8-byte array `b` on the stack:
            // its bytes in the memory, little endian.
            "u64::from_le_bytes" if self.cx.multi && args.len() == 1 && matches!(self.ty_of(args[0], &env), Some(Ty::Slice(_))) => {
                return self.expr(
                    args[0],
                    env,
                    None,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, b: Val| {
                        let st = fx.st(&env)?;
                        fx.bind(format!("Rust.readLe64 {st}.mem {}", b.p()), Ty::U64, env, k.clone())
                    }),
                );
            }
            "Some" | "Ok" | "Err" if args.len() == 1 => {
                let inner = match (&exp, path.as_str()) {
                    (Some(Ty::Option(t)), "Some") => Some((**t).clone()),
                    (Some(Ty::Result(a, _)), "Ok") => Some((**a).clone()),
                    (Some(Ty::Result(_, b)), "Err") => Some((**b).clone()),
                    _ => None,
                };
                return self.expr(
                    args[0],
                    env,
                    inner,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                        let (t, ty) = match path.as_str() {
                            "Some" => (format!("Option.some {}", v.p()), Ty::Option(Box::new(v.ty.clone()))),
                            "Ok" => (
                                format!("Rust.Result.ok {}", v.p()),
                                match &exp {
                                    Some(t @ Ty::Result(..)) => t.clone(),
                                    _ => Ty::Result(Box::new(v.ty.clone()), Box::new(Ty::Infer)),
                                },
                            ),
                            _ => (
                                format!("Rust.Result.err {}", v.p()),
                                match &exp {
                                    Some(t @ Ty::Result(..)) => t.clone(),
                                    _ => Ty::Result(Box::new(Ty::Infer), Box::new(v.ty.clone())),
                                },
                            ),
                        };
                        k(fx, env, Val { t, ty })
                    }),
                );
            }
            // `E::V(a, ..)`: a variant with fields.
            p if p.split_once("::").is_some_and(|(en, v)| {
                let en = if en == "Self" { self.self_ty.unwrap_or("Self") } else { en };
                self.cx.variant_fields.contains_key(&format!("{en}::{v}"))
            }) =>
            {
                let (en, v) = p.split_once("::").expect("path");
                let en = if en == "Self" { self.self_ty.unwrap_or("Self").to_string() } else { en.to_string() };
                let tys = self.cx.variant_fields[&format!("{en}::{v}")].clone();
                if tys.len() != args.len() {
                    return err(c.span(), f, "wrong number of fields");
                }
                let ctor = format!("{en}.{}", lean_ident(v));
                let es: Vec<(&'a Expr, Option<Ty>)> = args.iter().zip(&tys).map(|(a, t)| (*a, Some(t.clone()))).collect();
                return self.exprs(
                    es,
                    env,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                        for (v, t) in vs.iter().zip(&tys) {
                            if v.ty != *t {
                                return err(c.span(), fx.file(), "a field of another type");
                            }
                        }
                        let a: Vec<String> = vs.iter().map(|v| v.p()).collect();
                        k(fx, env, Val { t: format!("{ctor} {}", a.join(" ")), ty: Ty::Adt(en.clone()) })
                    }),
                );
            }
            // `Vec::new()` (in a unit of several files): the empty list; it
            // allocates nothing.
            "Vec::new" if args.is_empty() && self.cx.multi && self.cx.is_std("Vec", "alloc::vec::Vec") => {
                let ty = match &exp {
                    Some(t @ Ty::Vec(_)) => t.clone(),
                    _ => return err(c.span(), f, "`Vec::new()` where its element type is not known"),
                };
                return k(self, env, Val { t: "[]".into(), ty });
            }
            // `Vec::with_capacity(n)` (in the `os` crate): `n` is evaluated;
            // the vector is empty (whether reserving fails is not modelled: a
            // failed allocation aborts, and the theorems are about runs that
            // return).
            "Vec::with_capacity" if args.len() == 1 && self.os() && self.cx.is_std("Vec", "alloc::vec::Vec") => {
                let ty = match &exp {
                    Some(t @ Ty::Vec(_)) => t.clone(),
                    _ => return err(c.span(), f, "`Vec::with_capacity(n)` where its element type is not known"),
                };
                return self.expr(
                    args[0],
                    env,
                    Some(Ty::U64),
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, n: Val| {
                        if n.ty != Ty::U64 {
                            return err(c.span(), fx.file(), "a `usize` capacity");
                        }
                        k(fx, env, Val { t: format!("([] : {})", fx.cx.lean_ty(&ty)), ty: ty.clone() })
                    }),
                );
            }
            // `copy_nonoverlapping(src, dst, n)` of bytes (in a unit of
            // several files): `n` bytes of memory from `src` to `dst`.
            "core::ptr::copy_nonoverlapping" if args.len() == 3 && self.cx.multi => {
                if !env.in_unsafe {
                    return err(c.span(), f, "`copy_nonoverlapping` outside `unsafe`");
                }
                return self.exprs(
                    vec![(args[0], None), (args[1], None), (args[2], Some(Ty::U64))],
                    env,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                        let byte_ptr = |t: &Ty| matches!(t, Ty::Ptr(e) if **e == Ty::U8);
                        if !byte_ptr(&vs[0].ty) || !byte_ptr(&vs[1].ty) || vs[2].ty != Ty::U64 {
                            return err(c.span(), fx.file(), "`copy_nonoverlapping` of bytes (`*const u8`, `*mut u8`, a `usize` count)");
                        }
                        let st = fx.st(&env)?;
                        let op = format!("Rust.copyNonoverlapping {st}.mem {} {} {}", vs[0].p(), vs[1].p(), vs[2].p());
                        fx.write_mem(op, env, k.clone())
                    }),
                );
            }
            "core::ptr::write_bytes" | "ptr::write_bytes" if args.len() == 3 => {
                if !env.in_unsafe {
                    return err(c.span(), f, "`write_bytes` outside `unsafe`");
                }
                let Some((addr, true)) = raw_ptr(args[0], "u8") else {
                    return err(c.span(), f, "`write_bytes` needs `addr as *mut u8`");
                };
                return self.exprs(
                    vec![(addr, Some(Ty::U64)), (args[1], Some(Ty::U8)), (args[2], Some(Ty::U64))],
                    env,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                        let st = fx.st(&env)?;
                        let op = format!("Rust.writeBytes {st}.mem {} {} {}", vs[0].p(), vs[1].p(), vs[2].p());
                        fx.write_mem(op, env, k.clone())
                    }),
                );
            }
            _ => {}
        }
        if let Some(r) = self.lib_call(c, &path, &args, env.clone(), k.clone()) {
            return r;
        }
        if let Some((name, ty)) = self.cx.extern_fns.get(&path).cloned() {
            if !args.is_empty() {
                return err(c.span(), f, "extern functions take no arguments");
            }
            if self.externs.iter().any(|(p, _)| *p == path) {
                return err(c.span(), f, format!("`{path}` is called twice"));
            }
            self.externs.push((path.clone(), (name.clone(), ty.clone())));
            self.reserve(&name);
            return k(self, env, Val { t: name, ty });
        }
        // A closure parameter: `f(x)`.
        if let Some(i) = env.find(&path)
            && let Ty::Fn(ps, ret) = env.vars[i].ty.clone()
        {
            if ps.len() != args.len() {
                return err(c.span(), f, "wrong number of arguments");
            }
            let fname = env.vars[i].lean.clone();
            let es: Vec<(&'a Expr, Option<Ty>)> = args.iter().zip(&ps).map(|(a, t)| (*a, Some(t.clone()))).collect();
            return self.exprs(
                es,
                env,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                    let st = fx.st(&env)?;
                    let mut a: Vec<String> = vs.iter().map(|v| v.p()).collect();
                    a.push(st);
                    fx.stateful_call(format!("{fname} {}", a.join(" ")), (*ret).clone(), c.span(), env, k.clone())
                }),
            );
        }
        // A function of a dependency (`alias::f(..)`, or a path that
        // resolves into the dependency's module), on the dependency's
        // context and on its part of the state.
        // An associated function of a dependency's type (`AddressSpace::new()`).
        if let Some((tn, fname)) = path.rsplit_once("::")
            && let Some(q) = self.cx.dep_adt(tn)
            && let Some((sig, dpath)) = self.cx.dep_fns.get(&format!("{q}::{fname}")).cloned()
        {
            if sig.recv != Recv::None {
                return err(c.span(), f, "method called as a function");
            }
            return self.call_dep(c, &path, sig, dpath, args, env, k);
        }
        if let Some((d, fname)) = self.cx.dep_of(&path) {
            let alias = d.path.clone();
            let Some(sig) = d.fns.get(&fname).cloned() else { return err(c.span(), f, format!("unknown function `{path}`")) };
            return self.call_dep(c, &path, sig, alias, args, env, k);
        }
        let _ = exp;
        self.call_local(c, path, args, env, k)
    }

    /// A call of a function of a dependency (`alias::f(..)`, or an
    /// associated function of one of its types), on the dependency's
    /// context and on its part of the state.
    #[allow(clippy::too_many_arguments)]
    fn call_dep(&mut self, c: &'a syn::ExprCall, path: &str, sig: FnSig, alias: String, args: Vec<&'a Expr>, env: Env, k: K<'a>) -> R<String> {
        let f = self.file();
        let span = c.span();
        // Its extern inputs (`frame::init`'s `kernel_region()`, ...) are the
        // caller's too: each is called once in the run.
        for (p, (n, t)) in &sig.extern_ins {
            if self.externs.iter().any(|(q, _)| q == p) {
                return err(span, f, format!("`{p}` is called twice"));
            }
            self.externs.push((p.clone(), (n.clone(), t.clone())));
            self.reserve(n);
        }
        if !sig.generics.is_empty() {
            return err(span, f, "calls of generic functions of another unit are not supported");
        }
        if sig.unsafe_ && !env.in_unsafe {
            return err(span, f, format!("`{path}` called outside `unsafe`"));
        }
        for (n, t) in &sig.opaques {
            match self.opaques.iter().find(|(m, _)| m == n) {
                Some((_, u)) if u != t => return err(span, f, format!("two opaque functions named `{n}`")),
                Some(_) => {}
                None => {
                    self.opaques.push((n.clone(), t.clone()));
                    self.reserve(n);
                }
            }
        }
        let field = self.cx.deps.iter().find(|d| d.path == alias).expect("dependency").field.clone();
        let es: Vec<(&'a Expr, Option<Ty>)> = args.iter().map(|a| (*a, self.ty_of(a, &env))).collect();
        self.exprs(
            es,
            env,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                let mut a: Vec<String> = sig.opaques.iter().map(|(n, _)| n.clone()).collect();
                a.extend(sig.extern_ins.iter().map(|(_, (n, _))| n.clone()));
                a.extend(vs.iter().map(|v| v.p()));
                if !sig.stateful {
                    let op = format!("{} c.{field} {}", sig.lean, a.join(" "));
                    return fx.bind(op.trim_end().to_string(), sig.ret.clone(), env, k.clone());
                }
                if env.vars.iter().any(|v| matches!(v.ty, Ty::Guard(_))) {
                    return err(span, fx.file(), "a function using the state called while a lock is held");
                }
                let st = fx.st(&env)?;
                let d = fx.cx.deps.iter().find(|d| d.path == alias).expect("dependency");
                a.push(fx.cx.dep_state(d, &st));
                let op = format!("{} c.{field} {}", sig.lean, a.join(" "));
                let ret = sig.ret.clone();
                let k = k.clone();
                let alias = alias.clone();
                fx.bind(
                    op,
                    Ty::Tuple(vec![ret.clone(), Ty::Infer]),
                    env,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, r: Val| {
                        let res = Val { t: format!("{}.1", r.t), ty: ret.clone() };
                        let st = fx.st(&env)?;
                        let d = fx.cx.deps.iter().find(|d| d.path == alias).expect("dependency");
                        let wb = fx.cx.dep_writeback(d, &st, &format!("{}.2", r.t));
                        let k = k.clone();
                        fx.let_("st", &wb, move |fx, st2| {
                            let mut env = env;
                            env.st = Some(st2);
                            k(fx, env, res)
                        })
                    }),
                )
            }),
        )
    }

    /// A call of a function of the unit (or of an opaque function).
    fn call_local(&mut self, c: &'a syn::ExprCall, path: String, args: Vec<&'a Expr>, env: Env, k: K<'a>) -> R<String> {
        let f = self.file();
        let mut key = match path.strip_prefix("Self::") {
            Some(r) => format!("{}::{r}", self.self_ty.unwrap_or("")),
            None => path.clone(),
        };
        // A function of another file of the unit (`arch::irq_save`).
        if self.cx.multi
            && !self.cx.fns.contains_key(&key)
            && let Some((m, name)) = self.cx.resolve(&path).rsplit_once("::")
            && (m == self.cx.unit.rust_module || self.cx.unit.files.iter().any(|uf| uf.rust_module == m))
        {
            key = name.to_string();
        }
        let Some(sig) = self.cx.fns.get(&key).or_else(|| self.cx.opaques.get(&key)).cloned() else {
            if let Some(r) = self.cx.skipped(&key) {
                return err(c.span(), f, format!("`{path}` is not translated ({r})"));
            }
            return err(c.span(), f, format!("unknown function `{path}`"));
        };
        if sig.unsafe_ && !env.in_unsafe {
            return err(c.span(), f, format!("`{path}` called outside `unsafe`"));
        }
        if sig.recv == Recv::Mut && !key.contains("::") {
            if self.os() {
                return self.call_mut_first(c, sig, args, env, k);
            }
            return err(c.span(), f, "a call of a function with a `&mut` parameter");
        }
        if sig.recv != Recv::None {
            return err(c.span(), f, "method called as a function");
        }
        if sig.has_externs {
            return err(c.span(), f, "calls of functions with extern inputs are not supported");
        }
        for (n, t) in &sig.opaques {
            if !self.opaques.iter().any(|(m, _)| m == n) {
                self.opaques.push((n.clone(), t.clone()));
                self.reserve(n);
            }
        }
        if args.len() != sig.params.len() {
            return err(c.span(), f, "wrong number of arguments");
        }
        // Closures (arguments of closure parameters) first: creating one
        // has no effect. They fix the type parameters.
        let mut inst: HashMap<String, Ty> = HashMap::new();
        let mut closures: Vec<Option<String>> = Vec::new();
        for (a, t) in args.iter().zip(&sig.params) {
            if let Ty::Fn(ps, r) = t {
                let Expr::Closure(cl) = a else { return err(a.span(), f, "a closure parameter takes a closure expression") };
                let (term, rty) = self.closure(cl, ps, &env)?;
                if let Ty::Param(g) = &**r {
                    inst.insert(g.clone(), rty);
                } else if **r != rty && rty != Ty::Infer {
                    return err(a.span(), f, "the closure's result has another type");
                }
                closures.push(Some(term));
            } else {
                closures.push(None);
            }
        }
        let ret = subst(&sig.ret, &inst);
        let mut targs = Vec::new();
        for g in &sig.generics {
            let Some(t) = inst.get(g) else { return err(c.span(), f, format!("type parameter `{g}` not determined")) };
            targs.push(self.cx.lean_ty(t));
        }
        // In a unit of several files, a `u8`/`u32` parameter types the
        // argument (`wr(addr, 0)`: the literal is a `u32`).
        let multi = self.cx.multi;
        let es: Vec<(&'a Expr, Option<Ty>)> = args
            .iter()
            .zip(&sig.params)
            .filter(|(_, t)| !matches!(t, Ty::Fn(..)))
            .map(|(a, t)| {
                // A byte slice parameter (in the `os` crate) types its argument:
                // a byte list borrowed as one is placed in the memory.
                if self.os() && matches!(t, Ty::Slice(false)) {
                    return (*a, Some(t.clone()));
                }
                // An object parameter types `&x` of a local record of the
                // same type (`record_as_object`).
                if self.os()
                    && let Ty::Obj(o) = t
                    && let Expr::Reference(r) = a
                    && r.mutability.is_none()
                    && self.ty_of(&r.expr, &env) == Some(Ty::Adt(o.clone()))
                {
                    return (*a, Some(t.clone()));
                }
                (*a, self.ty_of(a, &env).or_else(|| (multi && matches!(t, Ty::U8 | Ty::U32)).then(|| t.clone())))
            })
            .collect();
        self.exprs(
            es,
            env,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                let mut vs = vs.into_iter();
                // An opaque function is its own parameter; a translated one
                // takes those of the opaque functions it calls.
                let mut a: Vec<String> = if sig.opaque { vec![] } else { sig.opaques.iter().map(|(n, _)| n.clone()).collect() };
                for cl in &closures {
                    match cl {
                        Some(t) => a.push(t.clone()),
                        None => a.push(vs.next().expect("argument").p()),
                    }
                }
                let head = if sig.generics.is_empty() { format!("{} c", sig.lean) } else { format!("@{} {} c", sig.lean, targs.join(" ")) };
                let head = if sig.opaque { sig.lean.clone() } else { head };
                if sig.stateful {
                    if env.vars.iter().any(|v| matches!(v.ty, Ty::Guard(_))) {
                        return err(c.span(), fx.file(), "a function using the state called while a lock is held");
                    }
                    let st = fx.st(&env)?;
                    a.push(st);
                    let op = format!("{head} {}", a.join(" "));
                    let ret = ret.clone();
                    let k = k.clone();
                    fx.bind(
                        op,
                        Ty::Tuple(vec![ret.clone(), Ty::Infer]),
                        env,
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, r: Val| {
                            let res = Val { t: format!("{}.1", r.t), ty: ret.clone() };
                            let k = k.clone();
                            fx.let_("st", &format!("{}.2", r.t), move |fx, st2| {
                                let mut env = env;
                                env.st = Some(st2);
                                k(fx, env, res)
                            })
                        }),
                    )
                } else {
                    let op = if a.is_empty() { head } else { format!("{head} {}", a.join(" ")) };
                    fx.bind(op, ret.clone(), env, k.clone())
                }
            }),
        )
    }

    /// A closure expression, as the argument of a closure parameter with
    /// parameter types `ps`: `fun x st => body` with the state as a
    /// parameter, and the type of its result. Its body may read the
    /// variables it captures but not assign them, and may not `return`,
    /// use `?`, loop, lock or define closures.
    fn closure(&mut self, cl: &'a syn::ExprClosure, ps: &[Ty], env: &Env) -> R<(String, Ty)> {
        let f = self.file();
        if cl.lifetimes.is_some() || cl.constness.is_some() || cl.asyncness.is_some() || !matches!(cl.output, ReturnType::Default) {
            return err(cl.span(), f, "unsupported closure");
        }
        if cl.inputs.len() != ps.len() {
            return err(cl.span(), f, "wrong number of closure parameters");
        }
        if env.vars.iter().any(|v| matches!(v.ty, Ty::Guard(_))) {
            return err(cl.span(), f, "a closure while a lock is held");
        }
        struct V(Option<Span>);
        impl<'ast> syn::visit::Visit<'ast> for V {
            fn visit_expr(&mut self, e: &'ast Expr) {
                match e {
                    Expr::Return(_) | Expr::Try(_) | Expr::ForLoop(_) | Expr::Loop(_) | Expr::While(_) | Expr::Closure(_)
                    | Expr::Assign(_) | Expr::Break(_) | Expr::Continue(_) => self.0 = Some(e.span()),
                    Expr::Binary(b) if is_compound_assign(&b.op) => self.0 = Some(e.span()),
                    Expr::MethodCall(m) if m.method == "lock" => self.0 = Some(e.span()),
                    _ => syn::visit::visit_expr(self, e),
                }
            }
        }
        let mut v = V(None);
        syn::visit::Visit::visit_expr(&mut v, &cl.body);
        if let Some(sp) = v.0 {
            return err(sp, f, "unsupported in a closure (`return`, `?`, loops, assignments, locks, closures)");
        }
        let mut env2 = env.clone();
        env2.loops = Vec::new();
        env2.loop_base = Vec::new();
        env2.in_closure = true;
        // A closure only borrows what it captures.
        for v in &mut env2.vars {
            v.owned = false;
        }
        let mut names = Vec::new();
        for (p, t) in cl.inputs.iter().zip(ps) {
            let p = match p {
                Pat::Type(pt) => {
                    if self.cx.ty(&pt.ty, self.self_ty)? != *t {
                        return err(p.span(), f, "a closure parameter of another type");
                    }
                    &*pt.pat
                }
                p => p,
            };
            let Pat::Ident(pi) = p else { return err(p.span(), f, "only identifier closure parameters") };
            if pi.by_ref.is_some() || pi.subpat.is_some() || pi.mutability.is_some() {
                return err(p.span(), f, "only plain identifier closure parameters");
            }
            let l = self.fresh(&pi.ident.to_string());
            env2.vars.push(Var::new(pi.ident.to_string(), l.clone(), t.clone()));
            names.push(l);
        }
        let st = self.fresh("st");
        env2.st = Some(st.clone());
        let rty: Rc<std::cell::RefCell<Option<Ty>>> = Rc::new(std::cell::RefCell::new(None));
        let rty2 = rty.clone();
        let fin: K<'a> = Rc::new(move |_fx: &mut Fcx<'a>, env: Env, v: Val| {
            let mut r = rty2.borrow_mut();
            if r.is_none() || *r == Some(Ty::Infer) {
                *r = Some(v.ty.clone());
            }
            Ok(format!(".ok ({}, {})", v.t, env.st.clone().expect("state")))
        });
        let body = self.expr(&cl.body, env2, None, fin)?;
        let t = rty.borrow().clone().unwrap_or(Ty::Infer);
        names.push(st);
        Ok((format!("(fun {} =>\n{})", names.join(" "), indent(&body)), t))
    }

    /// A place expression: a local followed by fields and indices with
    /// pure index expressions.
    fn place(&mut self, e: &'a Expr, env: &Env) -> R<Place> {
        let f = self.file();
        match e {
            Expr::Paren(p) => self.place(&p.expr, env),
            Expr::Path(_) => {
                let n = path_string(e).unwrap_or_default();
                let Some(i) = env.find(&n) else { return err(e.span(), f, format!("`{n}` is not a local")) };
                Ok(Place { var: i, steps: vec![], ty: self.deref(&env.vars[i].ty) })
            }
            Expr::Field(fe) => {
                let mut p = self.place(&fe.base, env)?;
                let Member::Named(id) = &fe.member else { return err(fe.span(), f, "tuple field place") };
                let ty = self.field_ty(&p.ty, &fe.member).ok_or_else(|| format!("{f}:{}: unknown field", line_of(fe.span())))?;
                p.steps.push(Step::Field(lean_ident(&id.to_string())));
                p.ty = ty;
                Ok(p)
            }
            Expr::Index(ix) => {
                let mut p = self.place(&ix.expr, env)?;
                let Ty::Array(elem, len) = p.ty.clone() else { return err(ix.span(), f, "indexing a non-array") };
                // The index must be pure.
                let r = self.expr(
                    &ix.index,
                    env.clone(),
                    Some(Ty::U64),
                    Rc::new(|_fx: &mut Fcx<'a>, _env: Env, v: Val| Ok(format!("\u{0}{}", v.t))),
                )?;
                let Some(t) = r.strip_prefix('\u{0}') else { return err(ix.span(), f, "an index in a place must be pure") };
                p.steps.push(Step::Index(Val { t: t.to_string(), ty: Ty::U64 }, len, (*elem).clone()));
                p.ty = *elem;
                Ok(p)
            }
            _ => err(e.span(), f, "unsupported place"),
        }
    }

    /// The current value of variable `i`: for the guard of an object's
    /// lock, the field of the state.
    fn var_term(&self, env: &Env, i: usize) -> R<String> {
        match &env.vars[i].ty {
            Ty::FGuard(a, field, _) => Ok(format!("({}.{field} {a})", self.st(env)?)),
            Ty::SGuard(sn) => Ok(format!("{}.{sn}", self.st(env)?)),
            _ => Ok(env.vars[i].lean.clone()),
        }
    }

    /// The current value of a place without indices.
    fn read_place_pure(&self, p: &Place, env: &Env) -> R<String> {
        let mut t = self.var_term(env, p.var)?;
        for s in &p.steps {
            match s {
                Step::Field(n) => t = format!("{}.{n}", paren(&t)),
                Step::Index(..) => return Err(format!("{}: an indexed place used as a receiver", self.file())),
            }
        }
        Ok(t)
    }

    /// Store `v` into a place: rebuild the variable's value with the
    /// field updates; an index (last step only) goes through `Rust.update`.
    fn write_place(&mut self, p: &Place, v: String, env: Env, k: K<'a>) -> R<String> {
        let var = env.vars[p.var].clone();
        // Values of the prefixes: root, root.f, root.f.g, ...
        let mut prefixes = vec![self.var_term(&env, p.var)?];
        for s in &p.steps {
            if let Step::Field(n) = s {
                let last = prefixes.last().expect("prefix").clone();
                prefixes.push(format!("{}.{n}", paren(&last)));
            }
        }
        let rebuild = move |fx: &mut Fcx<'a>, inner: String, env: Env, field_steps: Vec<String>| -> R<String> {
            // inner is the new value of the deepest field prefix.
            let mut val = inner;
            for (i, n) in field_steps.iter().enumerate().rev() {
                val = format!("{{ {} with {n} := {val} }}", prefixes[i]);
            }
            // The guard of a `static` held in the state: the `static`'s field.
            if let Ty::SGuard(sn) = &var.ty {
                let st = fx.st(&env)?;
                let new = format!("{{ {st} with {sn} := {} }}", paren(&val));
                return fx.let_("st", &new, move |fx, st2| {
                    let mut env = env;
                    env.st = Some(st2);
                    k(fx, env, Val::unit())
                });
            }
            // A lock guard of an object's field: the field of the state.
            if let Ty::FGuard(a, field, _) = &var.ty {
                let st = fx.st(&env)?;
                let new = format!("{{ {st} with {field} := Rust.Field.set {st}.{field} {a} {} }}", paren(&val));
                return fx.let_("st", &new, move |fx, st2| {
                    let mut env = env;
                    env.st = Some(st2);
                    k(fx, env, Val::unit())
                });
            }
            let base = var.rust.clone();
            fx.let_(&base, &val, move |fx, x| {
                let mut env = env;
                env.vars[p.var].lean = x;
                k(fx, env, Val::unit())
            })
        };
        let field_steps: Vec<String> = p
            .steps
            .iter()
            .filter_map(|s| match s {
                Step::Field(n) => Some(n.clone()),
                _ => None,
            })
            .collect();
        match p.steps.last() {
            Some(Step::Index(i, len, _)) => {
                if p.steps[..p.steps.len() - 1].iter().any(|s| matches!(s, Step::Index(..))) {
                    return Err(format!("{}: nested indexing in a place", self.file()));
                }
                let arr = prefix_term(&self.var_term(&env, p.var)?, &field_steps);
                let op = format!("Rust.update {}.toNat {} {} {}", paren(len), paren(&arr), paren(&i.t), paren(&v));
                let elem_arr = self.fresh("a");
                let body = rebuild(self, elem_arr.clone(), env, field_steps)?;
                Ok(format!("Rust.bind ({op}) (fun {elem_arr} =>\n{body})"))
            }
            _ => rebuild(self, v, env, field_steps),
        }
    }

    /// `place = rhs` or `place op= rhs`. For primitive operands Rust
    /// evaluates the right-hand side first, then the place.
    fn assign(&mut self, left: &'a Expr, op: Option<&'static str>, right: &'a Expr, env: Env, k: K<'a>) -> R<String> {
        if op.is_none()
            && let Some(r) = self.os_assign(left, right, env.clone(), k.clone())
        {
            return r;
        }
        // `*x.f.get() = v` for an object's `UnsafeCell` field: the old value
        // is dropped.
        if let Some((base, field, inner)) = self.deref_cell(left, &env) {
            if op.is_some() {
                return err(left.span(), self.file(), "compound assignment of an `UnsafeCell`");
            }
            if !env.in_unsafe {
                return err(left.span(), self.file(), "dereferencing an `UnsafeCell` outside `unsafe`");
            }
            return self.expr(
                right,
                env,
                Some(inner.clone()),
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                    let field = field.clone();
                    let inner = inner.clone();
                    let k = k.clone();
                    fx.borrow(
                        base,
                        env,
                        None,
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, b: Val| {
                            let st = fx.st(&env)?;
                            let old = format!("{st}.{field} {}", b.p());
                            let field = field.clone();
                            let v = v.clone();
                            let k = k.clone();
                            let inner = inner.clone();
                            fx.let_("old", &old, move |fx, x| {
                                let st = fx.st(&env)?;
                                let new_st = format!("{{ {st} with {field} := Rust.Field.set {st}.{field} {} {} }}", b.p(), v.p());
                                let k = k.clone();
                                let inner = inner.clone();
                                fx.let_("st", &new_st, move |fx, st2| {
                                    let mut env = env;
                                    env.st = Some(st2);
                                    fx.drop_val(&x, &inner, env, move |fx, env| k(fx, env, Val::unit()))
                                })
                            })
                        }),
                    )
                }),
            );
        }
        let place = self.place(left, &env)?;
        if env.vars[place.var].lean.is_empty() && !matches!(env.vars[place.var].ty, Ty::FGuard(..)) {
            return err(left.span(), self.file(), "a `let` without an initializer is set only by an `asm!` output");
        }
        let pty = place.ty.clone();
        self.expr(
            right,
            env,
            Some(pty),
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                let Some(op) = op else { return fx.write_place(&place, v.t.clone(), env, k.clone()) };
                // Read the old value.
                let field_steps: Vec<String> = place
                    .steps
                    .iter()
                    .filter_map(|s| match s {
                        Step::Field(n) => Some(n.clone()),
                        _ => None,
                    })
                    .collect();
                let base = prefix_term(&fx.var_term(&env, place.var)?, &field_steps);
                let place2 = place.clone();
                let k = k.clone();
                let combine: K<'a> = Rc::new(move |fx: &mut Fcx<'a>, env: Env, old: Val| {
                    let bop = match op {
                        "add" => BinOp::Add(Default::default()),
                        "sub" => BinOp::Sub(Default::default()),
                        "mul" => BinOp::Mul(Default::default()),
                        "div" => BinOp::Div(Default::default()),
                        "rem" => BinOp::Rem(Default::default()),
                        "and" => BinOp::BitAnd(Default::default()),
                        "or" => BinOp::BitOr(Default::default()),
                        "xor" => BinOp::BitXor(Default::default()),
                        "shl" => BinOp::Shl(Default::default()),
                        _ => BinOp::Shr(Default::default()),
                    };
                    let place3 = place2.clone();
                    let k = k.clone();
                    let lit = v.t.strip_prefix('(').and_then(|s| s.split_once(" : ")).and_then(|(n, _)| n.parse::<u128>().ok());
                    fx.binop(
                        bop,
                        &old,
                        &v,
                        lit,
                        env,
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, new: Val| fx.write_place(&place3, new.t.clone(), env, k.clone())),
                    )
                });
                match place.steps.last() {
                    Some(Step::Index(i, len, elem)) => {
                        let op = format!("Rust.index {}.toNat {} {}", paren(len), paren(&base), paren(&i.t));
                        fx.bind(op, elem.clone(), env, combine)
                    }
                    _ => combine(fx, env, Val { t: base, ty: place.ty.clone() }),
                }
            }),
        )
    }
}

/// `x.f.g` from a root and field names.
fn prefix_term(root: &str, fields: &[String]) -> String {
    let mut t = root.to_string();
    for n in fields {
        t = format!("{}.{n}", paren(&t));
    }
    t
}

/// `(e as *const T)` / `(e as *mut T)` with `e` of integer type: the
/// address and whether the pointer is `mut`.
fn raw_ptr<'e>(e: &'e Expr, pointee: &str) -> Option<(&'e Expr, bool)> {
    let e = match e {
        Expr::Paren(p) => &*p.expr,
        e => e,
    };
    let Expr::Cast(c) = e else { return None };
    let Type::Ptr(p) = &*c.ty else { return None };
    let Type::Path(tp) = &*p.elem else { return None };
    if !tp.path.is_ident(pointee) {
        return None;
    }
    Some((&c.expr, matches!(p.mutability, syn::PointerMutability::Mut(_))))
}

/// Whether `b` indexes with the variable `x` (`a[x]`).
fn indexes_with(b: &Block, x: &str) -> bool {
    struct V<'x>(&'x str, bool);
    impl<'ast> syn::visit::Visit<'ast> for V<'_> {
        fn visit_expr_index(&mut self, e: &'ast syn::ExprIndex) {
            if path_string(&e.index).as_deref() == Some(self.0) {
                self.1 = true;
            }
            syn::visit::visit_expr_index(self, e);
        }
        // The arguments of a macro (`writeln!(w, "..", a[x])`).
        fn visit_macro(&mut self, m: &'ast syn::Macro) {
            if let Ok(es) = m.parse_body_with(Punctuated::<Expr, syn::Token![,]>::parse_terminated) {
                for e in &es {
                    syn::visit::Visit::visit_expr(self, e);
                }
            }
        }
    }
    let mut v = V(x, false);
    syn::visit::Visit::visit_block(&mut v, b);
    v.1
}

/// A signature as tokens, for comparison.
fn quote_sig(s: &syn::Signature) -> String {
    use syn::__private::ToTokens;
    s.to_token_stream().to_string()
}

/// `lo..hi`, possibly in parentheses.
fn range_of(e: &Expr) -> Option<&syn::ExprRange> {
    match e {
        Expr::Range(r) => Some(r),
        Expr::Paren(p) => range_of(&p.expr),
        _ => None,
    }
}

/// Whether one of the statements calls `x.extend_from_slice(..)` (before a
/// `let` hiding `x`).
fn extends_bytes(x: &str, rest: &[Stmt]) -> bool {
    struct V<'x>(&'x str, bool);
    impl<'ast> syn::visit::Visit<'ast> for V<'_> {
        fn visit_expr_method_call(&mut self, m: &'ast syn::ExprMethodCall) {
            if m.method == "extend_from_slice" && path_string(&m.receiver).as_deref() == Some(self.0) {
                self.1 = true;
            }
            syn::visit::visit_expr_method_call(self, m);
        }
    }
    let mut v = V(x, false);
    for st in rest {
        if let Stmt::Local(l) = st
            && let Pat::Ident(pi) = &l.pat
            && pi.ident == x
        {
            break;
        }
        syn::visit::Visit::visit_stmt(&mut v, st);
    }
    v.1
}

/// Whether a loop body `break`s out of the loop (not of a loop or closure
/// inside it).
fn breaks(b: &Block) -> bool {
    struct V(bool);
    impl<'ast> syn::visit::Visit<'ast> for V {
        fn visit_expr_break(&mut self, _: &'ast syn::ExprBreak) {
            self.0 = true;
        }
        fn visit_expr_loop(&mut self, _: &'ast syn::ExprLoop) {}
        fn visit_expr_while(&mut self, _: &'ast syn::ExprWhile) {}
        fn visit_expr_for_loop(&mut self, _: &'ast syn::ExprForLoop) {}
        fn visit_expr_closure(&mut self, _: &'ast syn::ExprClosure) {}
    }
    let mut v = V(false);
    syn::visit::Visit::visit_block(&mut v, b);
    v.0
}

/// Whether a block has a byte array `[0u8; N]` (a stack buffer).
fn stack_buf_in(b: &Block) -> bool {
    struct V(bool);
    impl<'ast> syn::visit::Visit<'ast> for V {
        fn visit_expr_repeat(&mut self, r: &'ast syn::ExprRepeat) {
            if zero_u8(&r.expr) {
                self.0 = true;
            }
        }
    }
    let mut v = V(false);
    syn::visit::Visit::visit_block(&mut v, b);
    v.0
}

/// The literal `0u8`.
fn zero_u8(e: &Expr) -> bool {
    matches!(e, Expr::Lit(l) if matches!(&l.lit, Lit::Int(i) if i.suffix() == "u8" && i.base10_digits() == "0"))
}

/// Whether evaluating `e` may leave the function or the loop (`?`,
/// `return`, `break`, `continue`), outside the closures in it.
fn early_exit(e: &Expr) -> bool {
    struct V(bool);
    impl<'ast> syn::visit::Visit<'ast> for V {
        fn visit_expr_try(&mut self, _: &'ast syn::ExprTry) {
            self.0 = true;
        }
        fn visit_expr_return(&mut self, _: &'ast syn::ExprReturn) {
            self.0 = true;
        }
        fn visit_expr_break(&mut self, _: &'ast syn::ExprBreak) {
            self.0 = true;
        }
        fn visit_expr_continue(&mut self, _: &'ast syn::ExprContinue) {
            self.0 = true;
        }
        fn visit_expr_closure(&mut self, _: &'ast syn::ExprClosure) {}
    }
    let mut v = V(false);
    syn::visit::Visit::visit_expr(&mut v, e);
    v.0
}

/// An expression built from unsuffixed integer literals only (its type is
/// whatever rustc infers from the context).
fn literal_only(e: &Expr) -> bool {
    match e {
        Expr::Lit(l) => matches!(&l.lit, Lit::Int(i) if i.suffix().is_empty()),
        Expr::Paren(p) => literal_only(&p.expr),
        Expr::Unary(u) => literal_only(&u.expr),
        Expr::Binary(b) => literal_only(&b.left) && literal_only(&b.right),
        _ => false,
    }
}

/// The value of an unsuffixed or suffixed integer literal.
/// `if c1 then b1 else if .. else b_last`.
fn if_chain(conds: &[String], bodies: &[String]) -> String {
    match conds.split_first() {
        None => bodies[0].clone(),
        Some((c, rest)) => {
            format!("(if ({c}) = true then\n{}\nelse\n{})", indent(&bodies[0]), indent(&if_chain(rest, &bodies[1..])))
        }
    }
}

fn int_lit(e: &Expr) -> Option<u128> {
    match e {
        Expr::Lit(l) => match &l.lit {
            Lit::Int(i) => i.base10_parse().ok(),
            _ => None,
        },
        Expr::Paren(p) => int_lit(&p.expr),
        _ => None,
    }
}

/// `a < b` on keys of type `t` (Rust's `Ord`: integers by value, `false <
/// true`, pairs lexicographically), as a Lean function.
fn key_lt(t: &Ty) -> Option<String> {
    fn lt(t: &Ty, a: &str, b: &str) -> Option<String> {
        match t {
            Ty::U64 | Ty::U32 | Ty::U8 => Some(format!("decide ({a} < {b})")),
            Ty::Bool => Some(format!("(!{a} && {b})")),
            Ty::Tuple(ts) if ts.len() == 2 => {
                let (a1, b1, a2, b2) = (format!("{a}.1"), format!("{b}.1"), format!("{a}.2"), format!("{b}.2"));
                Some(format!("({} || (decide ({a1} = {b1}) && {}))", lt(&ts[0], &a1, &b1)?, lt(&ts[1], &a2, &b2)?))
            }
            _ => None,
        }
    }
    Some(format!("(fun a b => {})", lt(t, "a", "b")?))
}

/// `key_lt` with its parameters' type: `(fun (a b : T) => ..)`.
fn key_lt_typed(t: &Ty, lean: &str) -> Option<String> {
    key_lt(t).map(|f| f.replacen("(fun a b =>", &format!("(fun (a b : {lean}) =>"), 1))
}

/// `(a, b, c)` as nested pairs.
/// A type with a part not determined.
fn has_infer(t: &Ty) -> bool {
    match t {
        Ty::Infer => true,
        Ty::Option(a) | Ty::Vec(a) | Ty::Deque(a) | Ty::Array(a, _) => has_infer(a),
        Ty::Result(a, b) => has_infer(a) || has_infer(b),
        Ty::Tuple(ts) => ts.iter().any(has_infer),
        _ => false,
    }
}

/// A list of bytes, as a Lean term.
fn bytes_list(b: &[u8]) -> String {
    let v: Vec<String> = b.iter().map(|x| format!("({x} : UInt8)")).collect();
    format!("([{}] : List UInt8)", v.join(", "))
}

fn tuple_term(ts: &[String]) -> String {
    format!("({})", ts.join(", "))
}

/// Component `i` of an `n`-tuple (right-nested pairs).
fn proj(base: &str, i: usize, n: usize) -> String {
    let b = paren(base);
    let mut t = b;
    for _ in 0..i {
        t = format!("{t}.2");
    }
    if i + 1 < n { format!("{t}.1") } else { t }
}

fn indent(s: &str) -> String {
    s.lines().map(|l| if l.is_empty() { String::new() } else { format!("  {l}") }).collect::<Vec<_>>().join("\n")
}

/// The arguments of a macro call: comma-separated expressions, or for
/// `asm!` the template strings and `in(reg)` operands (`args`), the
/// `out(reg)` places (`outs`) and whether `options(nomem)` is given.
struct MacroArgs {
    args: Vec<Expr>,
    outs: Vec<Expr>,
    nomem: bool,
    /// `vec![x; n]`: `args` is `[x, n]`.
    repeat: bool,
    /// `matches!(e, p)`: `args` is `[e]`.
    pat: Option<Pat>,
}

/// Parsed macro arguments by macro position.
type Macros = HashMap<(usize, usize), R<MacroArgs>>;

/// The positions of the `loop`s and `while` loops of a function body, in
/// source order.
fn loop_spans(b: &Block) -> Vec<(usize, usize)> {
    struct V(Vec<(usize, usize)>);
    impl<'ast> syn::visit::Visit<'ast> for V {
        fn visit_expr(&mut self, e: &'ast Expr) {
            if matches!(e, Expr::While(_) | Expr::Loop(_)) {
                self.0.push(span_key(e.span()));
            }
            syn::visit::visit_expr(self, e);
        }
    }
    let mut v = V(Vec::new());
    syn::visit::Visit::visit_block(&mut v, b);
    v.0.sort_unstable();
    v.0
}

fn span_key(s: Span) -> (usize, usize) {
    let p = s.start();
    (p.line, p.column)
}

/// The arguments of `asm!`: its template strings (as string literal
/// expressions), then the expressions of its `in(reg)` operands; the
/// places of its `out(reg)` operands; whether it has `options(nomem)`. Any
/// other operand, and any option but `nomem`, `nostack` and
/// `preserves_flags`, is refused.
fn parse_asm(input: syn::parse::ParseStream) -> syn::Result<MacroArgs> {
    let mut templates = Vec::new();
    let mut operands = Vec::new();
    let mut outs = Vec::new();
    let mut nomem = false;
    while !input.is_empty() {
        if input.peek(syn::LitStr) {
            if !operands.is_empty() || !outs.is_empty() {
                return Err(input.error("a template string after an operand"));
            }
            let l: syn::LitStr = input.parse()?;
            templates.push(Expr::Lit(syn::ExprLit { attrs: vec![], lit: Lit::Str(l) }));
        } else if input.peek(syn::Token![in]) {
            let _: syn::Token![in] = input.parse()?;
            let content;
            syn::parenthesized!(content in input);
            let class: syn::Ident = content.parse()?;
            if class != "reg" || !content.is_empty() {
                return Err(syn::Error::new(class.span(), "only `in(reg)` operands"));
            }
            operands.push(input.parse::<Expr>()?);
        } else {
            let id: syn::Ident = input.parse()?;
            if id == "out" {
                let content;
                syn::parenthesized!(content in input);
                let class: syn::Ident = content.parse()?;
                if class != "reg" || !content.is_empty() {
                    return Err(syn::Error::new(class.span(), "only `out(reg)` outputs"));
                }
                outs.push(input.parse::<Expr>()?);
                if input.is_empty() {
                    break;
                }
                let _: syn::Token![,] = input.parse()?;
                continue;
            }
            if id != "options" {
                return Err(syn::Error::new(id.span(), "only `in(reg)` and `out(reg)` operands and `options(..)`"));
            }
            let content;
            syn::parenthesized!(content in input);
            let opts = Punctuated::<syn::Ident, syn::Token![,]>::parse_terminated(&content)?;
            for o in opts {
                if o == "nomem" {
                    nomem = true;
                } else if o != "nostack" && o != "preserves_flags" {
                    return Err(syn::Error::new(o.span(), "only the options `nomem`, `nostack` and `preserves_flags`"));
                }
            }
        }
        if input.is_empty() {
            break;
        }
        let _: syn::Token![,] = input.parse()?;
    }
    templates.extend(operands);
    Ok(MacroArgs { args: templates, outs, nomem, repeat: false, pat: None })
}

/// The instructions an `asm!` template may contain, as `Rust.Arm.Insn`
/// constructors; `true` if the instruction takes the next `in(reg)`
/// operand (`{}`).
const ASM_INSNS: &[(&str, &str, bool)] = &[
    ("dsb ishst", "Rust.Arm.Insn.dsbIshst", false),
    ("dsb ish", "Rust.Arm.Insn.dsbIsh", false),
    ("isb", "Rust.Arm.Insn.isb", false),
    ("tlbi vae1is, {}", "Rust.Arm.Insn.tlbiVae1is", true),
    ("tlbi aside1is, {}", "Rust.Arm.Insn.tlbiAside1is", true),
    ("tlbi vmalle1is", "Rust.Arm.Insn.tlbiVmalle1is", false),
    ("msr ttbr0_el1, {}", "Rust.Arm.Insn.msrTtbr0", true),
    ("dc cvau, {}", "Rust.Arm.Insn.dcCvau", true),
    ("ic ialluis", "Rust.Arm.Insn.icIalluis", false),
    ("msr cntp_cval_el0, {}", "Rust.Arm.Insn.msrCntpCval", true),
    ("msr cntp_ctl_el0, {}", "Rust.Arm.Insn.msrCntpCtl", true),
    ("msr tpidr_el1, {}", "Rust.Arm.Insn.msrTpidr", true),
];

/// The instructions an `asm!` block with `options(nomem)` may consist of
/// (without an output): the EL1 physical timer's comparator and control
/// registers, and `isb`.
const NOMEM_INSNS: &[&str] = &["msr cntp_cval_el0, {}", "msr cntp_ctl_el0, {}", "isb"];

/// Parse the arguments of every macro call in a block (as comma-separated
/// expressions) ahead of translation.
fn collect_macros(b: &Block, file: &str) -> Macros {
    struct V<'f> {
        file: &'f str,
        out: Macros,
    }
    impl<'ast> syn::visit::Visit<'ast> for V<'_> {
        fn visit_macro(&mut self, m: &'ast syn::Macro) {
            let is_asm = m.path.segments.last().is_some_and(|s| s.ident == "asm");
            let is_vec = m.path.segments.last().is_some_and(|s| s.ident == "vec");
            let r = if m.path.is_ident("matches")
                && let Ok((e, p)) = m.parse_body_with(|input: syn::parse::ParseStream| {
                    let e: Expr = input.parse()?;
                    input.parse::<syn::Token![,]>()?;
                    let p = Pat::parse_multi(input)?;
                    Ok((e, p))
                }) {
                Ok(MacroArgs { args: vec![e], outs: Vec::new(), nomem: false, repeat: false, pat: Some(p) })
            } else if is_vec && let Ok((x, n)) = m.parse_body_with(|input: syn::parse::ParseStream| {
                let x: Expr = input.parse()?;
                input.parse::<syn::Token![;]>()?;
                let n: Expr = input.parse()?;
                Ok((x, n))
            }) {
                Ok(MacroArgs { args: vec![x, n], outs: Vec::new(), nomem: false, repeat: true, pat: None })
            } else if is_asm {
                m.parse_body_with(parse_asm).map_err(|e| format!("{}:{}: `asm!`: {e}", self.file, line_of(m.span())))
            } else {
                m.parse_body_with(Punctuated::<Expr, syn::Token![,]>::parse_terminated)
                    .map(|p| MacroArgs { args: p.into_iter().collect(), outs: Vec::new(), nomem: false, repeat: false, pat: None })
                    .map_err(|e| format!("{}:{}: {e}", self.file, line_of(m.span())))
            };
            self.out.insert(span_key(m.path.span()), r);
        }
    }
    let mut v = V { file, out: HashMap::new() };
    syn::visit::Visit::visit_block(&mut v, b);
    v.out
}
