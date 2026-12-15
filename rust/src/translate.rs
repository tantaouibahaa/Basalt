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
    /// The revision of the source the checked-in translation was made
    /// from (e.g. `pt-os 057160f`).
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
    for (d, text) in &deps {
        let _ = writeln!(header, "* `{}`: SHA-256 `{}`", d.unit.file, sha256_hex(text.as_bytes()));
    }
    for (b, text) in &boards {
        let _ = writeln!(header, "* `{}`: SHA-256 `{}`", b.file, sha256_hex(text.as_bytes()));
    }
    if !unit.only.is_empty() {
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
    if !unit.opaque.is_empty() {
        header.push_str("\nNot translated, and called by translated code through a parameter of the same name:\n");
        for o in unit.opaque {
            let _ = writeln!(header, "* `{}`: {}", o.name, o.reason);
        }
    }
    header.push_str("-/\n\n");
    let body = translate_source(unit, &src, &boards, &deps)?;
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
    /// Its objects and theirs: name → modelled fields.
    objects: HashMap<String, Vec<(String, Ty)>>,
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
        objects: cx.all_objects.clone(),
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
    /// An `Arc<T>` held in an object's field (only borrowed, with `as_ref`).
    Arc(String),
    /// A type parameter of a generic function.
    Param(String),
    /// `impl FnOnce(A, ..) -> B` (also `Fn`, `FnMut`): a closure, which
    /// may use the state.
    Fn(Vec<Ty>, Box<Ty>),
    /// Not determined (`None` without context); only for values whose type
    /// Lean infers.
    Infer,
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
    /// The type parameters of the function being translated.
    generics: Vec<String>,
    /// Structs with `#[repr(C)]` (field `0` of a tuple struct at offset 0).
    repr_c: Vec<String>,
    /// The items of `Unit::only` met so far.
    seen: Vec<String>,
    /// The modules the file declares (`mod m;`).
    child_mods: Vec<String>,
}

/// The standard library items the subset models (`rust/README.md`): any
/// unit may import them.
const STD_IMPORTS: &[&str] = &[
    "core::sync::atomic::AtomicBool",
    "core::sync::atomic::AtomicU8",
    "core::sync::atomic::AtomicU64",
    "core::sync::atomic::AtomicUsize",
    "core::sync::atomic::Ordering",
    "core::cell::UnsafeCell",
    "alloc::sync::Arc",
];

const NEEDS_STATE: &str = "\u{0}needs state";

impl<'s> Cx<'s> {
    fn new(unit: &'s Unit, src: &'s str) -> Self {
        Cx {
            unit,
            src,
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
            state_emitted: false,
            pending: String::new(),
            imports: HashMap::new(),
            objects: HashMap::new(),
            all_objects: HashMap::new(),
            object_order: Vec::new(),
            aliases: HashMap::new(),
            opaques: HashMap::new(),
            uses_daif: false,
            generics: Vec::new(),
            repr_c: Vec::new(),
            seen: Vec::new(),
            child_mods: Vec::new(),
        }
    }

    fn set_deps(&mut self, infos: Vec<DepInfo>) {
        for d in &infos {
            for (k, v) in &d.objects {
                self.all_objects.insert(k.clone(), v.clone());
            }
        }
        self.deps = infos;
    }

    /// Whether the item named `name` is translated (`Unit::only`).
    fn selected(&self, name: &str) -> bool {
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

    /// The fields of `St` other than `mem`, `asm`, `daif`: name, Lean type.
    fn state_fields(&self) -> Vec<(String, String)> {
        let mut v: Vec<(String, String)> = self.statics.iter().map(|(n, t)| (n.clone(), self.lean_ty(t))).collect();
        for o in &self.object_order {
            for (f, t) in &self.objects[o] {
                v.push((format!("{o}_{f}"), format!("(Rust.Field {})", self.lean_ty(t))));
            }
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
                    return err(t.span(), f, "an `UnsafeCell` field must hold an `Option<Arc<T>>`");
                }
                _ => {}
            }
        }
        let ty = self.ty(t, None)?;
        match &ty {
            Ty::U64 | Ty::U8 | Ty::Bool => Ok(ty),
            Ty::Option(a) if matches!(**a, Ty::U64 | Ty::U8 | Ty::Bool) => Ok(ty),
            _ => err(t.span(), f, "unsupported type for an object field"),
        }
    }

    /// Whether an `asm!` of a translated function names `daif`.
    fn scan_daif(&mut self, file: &syn::File) {
        struct V(bool);
        impl<'ast> syn::visit::Visit<'ast> for V {
            fn visit_macro(&mut self, m: &'ast syn::Macro) {
                if m.path.segments.last().is_some_and(|s| s.ident == "asm") && m.tokens.to_string().contains("daif") {
                    self.0 = true;
                }
            }
        }
        let mut v = V(false);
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
    }

    /// `static mut`s are raw memory at an address that is a field of
    /// `Ctx`; their initializers are not translated.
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
            let e: Expr = syn::parse_str(h.measure).map_err(|e| format!("loop hint `{}`: {e}", h.measure))?;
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
        self.unit.file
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
        let module = self.unit.rust_module;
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
            Type::Path(p) if p.qself.is_none() && p.path.segments.len() == 1 => {
                let seg = &p.path.segments[0];
                let name = seg.ident.to_string();
                let args: Vec<&Type> = match &seg.arguments {
                    syn::PathArguments::None => vec![],
                    syn::PathArguments::AngleBracketed(a) => a
                        .args
                        .iter()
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
                    ("bool", []) => Ok(Ty::Bool),
                    ("Option", [a]) => Ok(Ty::Option(Box::new(self.ty(a, self_ty)?))),
                    ("Result", [a, b]) => Ok(Ty::Result(Box::new(self.ty(a, self_ty)?), Box::new(self.ty(b, self_ty)?))),
                    ("Self", []) => match self_ty {
                        Some(s) => Ok(Ty::Adt(s.to_string())),
                        None => err(t.span(), self.file(), "`Self` outside an impl"),
                    },
                    (n, []) if self.structs.contains_key(n) || self.enums.contains_key(n) => Ok(Ty::Adt(n.to_string())),
                    (n, []) if self.aliases.contains_key(n) => Ok(self.aliases[n].clone()),
                    (n, []) if self.generics.iter().any(|g| g == n) => Ok(Ty::Param(n.to_string())),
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
            // `&T`, `&'static T` and `&Arc<T>` for an object `T`.
            Type::Reference(r) if r.mutability.is_none() => {
                if let Some(o) = self.object_name(&r.elem) {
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
            Ty::Bool => "Bool".into(),
            Ty::Unit => "Unit".into(),
            Ty::Tuple(ts) => format!("({})", ts.iter().map(|t| self.lean_ty(t)).collect::<Vec<_>>().join(" × ")),
            Ty::Adt(n) => n.clone(),
            Ty::Option(t) => format!("(Option {})", self.lean_ty(t)),
            Ty::Result(a, b) => format!("(Rust.Result {} {})", self.lean_ty(a), self.lean_ty(b)),
            Ty::Array(t, _) => format!("(Rust.Arr {})", self.lean_ty(t)),
            Ty::Guard(s) => self.static_ty(s).map(|t| self.lean_ty(t)).unwrap_or_else(|| "?".into()),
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
            Expr::Lit(l) => lit(&l.lit, exp, f),
            Expr::Paren(p) => self.const_val_self(&p.expr, exp, self_ty),
            Expr::Group(g) => self.const_val_self(&g.expr, exp, self_ty),
            Expr::Cast(c) => {
                let to = self.ty(&c.ty, self_ty)?;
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
                    _ => return err(e.span(), f, "unsupported array element"),
                };
                Ok((format!("(Rust.Arr.ofList {d} [{}])", vs.join(", ")), Ty::Array(Box::new(ety), format!("({} : UInt64)", a.elems.len()))))
            }
            Expr::Path(p) if p.qself.is_none() && p.path.segments.len() == 1 => {
                let n = p.path.segments[0].ident.to_string();
                if let Some(t) = self.consts.get(&n) {
                    Ok((format!("({} c)", lean_ident(&n)), t.clone()))
                } else if let Some(t) = self.extern_consts.get(&n) {
                    Ok((format!("c.{}", lean_ident(&n)), t.clone()))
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
        if !self.unit.only.is_empty() {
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
                // Register the name first: a field may not mention it, but
                // `ty` needs to know it is a struct.
                self.structs.insert(name.clone(), vec![]);
                let mut fields = Vec::new();
                for fld in &fs.named {
                    let id = fld.ident.as_ref().expect("named").to_string();
                    fields.push((id, self.ty(&fld.ty, None)?));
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
                check_attrs(&e.attrs, &f)?;
                let name = e.ident.to_string();
                let mut vs = Vec::new();
                for v in &e.variants {
                    if !matches!(v.fields, Fields::Unit) || v.discriminant.is_some() {
                        return err(v.span(), &f, "only enums of unit variants");
                    }
                    vs.push(v.ident.to_string());
                }
                let (a, b) = (line_of(e.enum_token.span), line_of(e.brace_token.span.close()));
                let _ = writeln!(out, "/-- {}: `enum {name}`. -/", self.lines(a, b));
                let _ = writeln!(out, "inductive {name} where");
                for v in &vs {
                    let _ = writeln!(out, "  | {}", lean_ident(v));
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
        out.push('\n');
        // The initial state is defined when it is determined by the
        // `static`s' initializers.
        if self.all_objects.is_empty() && !daif {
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
        if !generics.is_empty() && self_ty.is_some() {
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
        for (n, a) in sig.inputs.iter().enumerate() {
            match a {
                FnArg::Receiver(r) => {
                    if n != 0 || self_ty.is_none() {
                        return err(r.span(), &f, "unexpected `self`");
                    }
                    recv = match &r.kind {
                        syn::ReceiverKind::Reference(_, _, None) => Recv::Ref,
                        syn::ReceiverKind::Reference(_, _, Some(_)) => Recv::Mut,
                        _ => return err(r.span(), &f, "only `&self` and `&mut self`"),
                    };
                }
                FnArg::Typed(pt) => {
                    let Pat::Ident(pi) = &*pt.pat else { return err(pt.span(), &f, "only identifier parameters") };
                    if pi.by_ref.is_some() || pi.subpat.is_some() || pi.mutability.is_some() {
                        return err(pt.span(), &f, "only plain identifier parameters");
                    }
                    let ty = self.ty(&pt.ty, self_ty)?;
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
        let no_macros = Macros::new();
        {
            let mut fx = Fcx::new(self, &no_macros, self_ty, false, recv.clone(), ret.clone());
            fx.used = used;
            for (p, _) in &params {
                param_names.push(fx.fresh(p));
            }
            used = fx.used;
        }
        let macros = collect_macros(block, &f);
        let mut result = None;
        let rust_key = match self_ty {
            Some(t) => format!("{t}::{name}"),
            None => name.clone(),
        };
        for stateful in [false, true] {
            let out_ty = self.out_ty(&ret, &recv, self_ty, stateful);
            let mut fx = Fcx::new(self, &macros, self_ty, stateful, recv.clone(), ret.clone());
            fx.used = used.clone();
            fx.out_ty = out_ty;
            fx.hint = self.hints.get(&rust_key);
            let mut env = Env { in_unsafe: unsafe_, ..Env::default() };
            if stateful {
                env.st = Some("st".into());
            }
            if recv != Recv::None {
                let t = Ty::Adt(self_ty.expect("method").to_string());
                env.vars.push(Var { rust: "self".into(), lean: "self".into(), ty: t });
            }
            for ((p, t), l) in params.iter().zip(&param_names) {
                env.vars.push(Var { rust: p.clone(), lean: l.clone(), ty: t.clone() });
            }
            let finish: K<'_> = Rc::new(|fx: &mut Fcx<'_>, env: Env, v: Val| fx.finish(&env, &v));
            // A closure parameter uses the state: so does the function.
            if !stateful && params.iter().any(|(_, t)| matches!(t, Ty::Fn(..))) {
                continue;
            }
            match fx.block(block, env, Some(ret.clone()), finish) {
                Ok(body) => {
                    result = Some((body, stateful, fx.externs.clone(), fx.opaques.clone()));
                    break;
                }
                Err(e) if e == NEEDS_STATE && !stateful => continue,
                Err(e) => return Err(e),
            }
        }
        let Some((body, stateful, externs, opaques)) = result else {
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
        if recv != Recv::None {
            let _ = write!(header, " (self : {})", self_ty.expect("method"));
        }
        for ((_, t), l) in params.iter().zip(&param_names) {
            let _ = write!(header, " ({l} : {})", self.lean_ty(t));
        }
        if stateful {
            header.push_str(" (st : St)");
        }
        let out_ty = self.out_ty(&ret, &recv, self_ty, stateful);
        let text = format!("{doc}{header} :\n    Rust.Out {out_ty} :=\n{body}\n\n");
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

    /// The payload type of a function's `Rust.Out`.
    fn out_ty(&self, ret: &Ty, recv: &Recv, self_ty: Option<&str>, stateful: bool) -> String {
        match (recv, stateful) {
            (Recv::Mut, false) => format!("({} × {})", self.lean_ty(ret), self_ty.expect("method")),
            (Recv::Mut, true) => format!("({} × {} × St)", self.lean_ty(ret), self_ty.expect("method")),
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
        return err(a.span(), file, "unsupported attribute");
    }
    Ok(())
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
                "" => match exp {
                    Some(Ty::U8) => Ty::U8,
                    _ => Ty::U64,
                },
                s => return err(i.span(), file, format!("unsupported literal suffix `{s}`")),
            };
            let v: u128 = i.base10_parse().map_err(|e| format!("{file}: {e}"))?;
            let max: u128 = if ty == Ty::U8 { 0xff } else { u64::MAX as u128 };
            if v > max {
                return err(i.span(), file, "literal out of range");
            }
            let lean_t = if ty == Ty::U8 { "UInt8" } else { "UInt64" };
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

#[derive(Clone, Debug)]
struct Var {
    rust: String,
    lean: String,
    ty: Ty,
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
}

impl Env {
    fn find(&self, rust: &str) -> Option<usize> {
        self.vars.iter().rposition(|v| v.rust == rust)
    }
}

type K<'a> = Rc<dyn Fn(&mut Fcx<'a>, Env, Val) -> R<String> + 'a>;
type KVals<'a> = Rc<dyn Fn(&mut Fcx<'a>, Env, Vec<Val>) -> R<String> + 'a>;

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
        }
    }

    fn file(&self) -> &'a str {
        self.cx.unit.file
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
        if let Expr::Path(p) = e
            && p.qself.is_none()
            && p.path.segments.len() == 2
            && self.cx.is_std(&p.path.segments[0].ident.to_string(), "core::sync::atomic::Ordering")
            && ["Relaxed", "Acquire", "Release", "AcqRel", "SeqCst"].contains(&p.path.segments[1].ident.to_string().as_str())
        {
            return Ok(());
        }
        err(e.span(), f, "expected an `Ordering`")
    }

    fn st(&self, env: &Env) -> R<String> {
        env.st.clone().ok_or_else(|| NEEDS_STATE.to_string())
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
            let s = env.find("self").map(|i| env.vars[i].lean.clone()).expect("self");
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
    /// back the lock guards among them.
    fn drop_scope(&mut self, mut env: Env, mark: usize) -> (String, Env) {
        let mut pre = String::new();
        while env.vars.len() > mark {
            let var = env.vars.pop().expect("var");
            if let Ty::Guard(s) = &var.ty {
                let cur = env.st.clone().expect("guard without state");
                let n = self.fresh("st");
                let _ = writeln!(pre, "let {n} := {{ {cur} with {s} := {} }}", var.lean);
                env.st = Some(n);
            }
        }
        (pre, env)
    }

    fn block(&mut self, b: &'a Block, env: Env, exp: Option<Ty>, k: K<'a>) -> R<String> {
        let mark = env.vars.len();
        let k2: K<'a> = Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
            let (pre, env) = fx.drop_scope(env, mark);
            Ok(pre + &k(fx, env, v)?)
        });
        self.stmts(&b.stmts, env, exp, k2)
    }

    fn stmts(&mut self, ss: &'a [Stmt], env: Env, exp: Option<Ty>, k: K<'a>) -> R<String> {
        let Some((s, rest)) = ss.split_first() else { return k(self, env, Val::unit()) };
        let f = self.file();
        let next: K<'a> = {
            let k = k.clone();
            let exp = exp.clone();
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, _v: Val| fx.stmts(rest, env, exp.clone(), k.clone()))
        };
        match s {
            Stmt::Local(l) => self.local(l, env, next),
            Stmt::Expr(e, None) if rest.is_empty() => self.expr(e, env, exp, k),
            Stmt::Expr(e, _) => self.expr(e, env, None, next),
            Stmt::Macro(m) => {
                check_attrs(&m.attrs, f)?;
                self.mac(&m.mac, env, next)
            }
            Stmt::Item(i) => err(i.span(), f, "items inside functions"),
        }
    }

    fn local(&mut self, l: &'a syn::Local, env: Env, k: K<'a>) -> R<String> {
        let f = self.file();
        check_attrs(&l.attrs, f)?;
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
                    env.vars.push(Var { rust: pi.ident.to_string(), lean: String::new(), ty: Ty::U64 });
                    k(self, env, Val::unit())
                }
                _ => err(l.span(), f, "`let` without an initializer (only `let x: u64;` set by an `asm!` output)"),
            };
        };
        // rustc infers the type of an unsuffixed integer literal from later
        // uses (`let mut shift = 30;` may be an `i32`); the translator does
        // not, so it refuses such a `let`.
        if ascribed.is_none() && literal_only(&init.expr) {
            return err(l.span(), f, "the type of this `let` is inferred from an unsuffixed literal: add a suffix or a type");
        }
        if let Some((_, els)) = &init.diverge {
            return self.let_else(pat, &init.expr, els, ascribed, env, k);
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
            if env.vars.iter().any(|v| v.ty == Ty::Guard(s.clone())) {
                return err(l.span(), f, format!("`{s}` is locked twice (a deadlock)"));
            }
            let name = pi.ident.to_string();
            let v = format!("{st}.{s}");
            let base = name.clone();
            return self.let_(&base, &v, move |fx, x| {
                let mut env = env;
                env.vars.push(Var { rust: name.clone(), lean: x, ty: Ty::Guard(s.clone()) });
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

    /// `let PAT = e else { els };`: `els` must diverge (`return`, a panic,
    /// `continue` or `break`).
    fn let_else(&mut self, pat: &'a Pat, e: &'a Expr, els: &'a Expr, ascribed: Option<Ty>, env: Env, k: K<'a>) -> R<String> {
        self.expr(
            e,
            env,
            ascribed,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                fx.check_no_drop(&v.ty, pat.span())?;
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
        self.check_no_drop(&v.ty, pat.span())?;
        match pat {
            Pat::Wild(_) => k(self, env, Val::unit()),
            Pat::Ident(pi) if pi.by_ref.is_none() && pi.subpat.is_none() => {
                let name = pi.ident.to_string();
                let ty = v.ty.clone();
                let base = name.clone();
                self.let_(&base, &v.t, move |fx, x| {
                    let mut env = env;
                    env.vars.push(Var { rust: name.clone(), lean: x, ty });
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
                Lit::Int(i) if !i.suffix().is_empty() => Some(Ty::U64),
                Lit::Bool(_) => Some(Ty::Bool),
                _ => None,
            },
            Expr::Path(p) => {
                let n = path_string(e)?;
                if p.path.segments.len() != 1 {
                    return None;
                }
                if let Some(i) = env.find(&n) {
                    return Some(self.deref(&env.vars[i].ty));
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
                _ => None,
            },
            Expr::Index(ix) => match self.ty_of(&ix.expr, env)? {
                Ty::Array(t, _) => Some(*t),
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
                let r = self.deref(&self.ty_of(&m.receiver, env)?);
                match (r, m.method.to_string().as_str()) {
                    (Ty::U64, "is_multiple_of") => Some(Ty::Bool),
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
                    _ => None,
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
            Expr::Macro(m) if m.mac.path.segments.last().is_some_and(|s| s.ident == "addr_of" || s.ident == "addr_of_mut") => {
                Some(Ty::Ptr(Box::new(Ty::Unit)))
            }
            Expr::Call(c) => {
                let p = path_string(&c.func)?;
                if let Some(i) = env.find(&p)
                    && let Ty::Fn(_, r) = &env.vars[i].ty
                {
                    return Some((**r).clone());
                }
                if let Some((d, fname)) = self.cx.dep_of(&p) {
                    return d.fns.get(&fname).map(|s| s.ret.clone());
                }
                let key = p.strip_prefix("Self::").map(|r| format!("{}::{r}", self.self_ty.unwrap_or(""))).unwrap_or(p.clone());
                if let Some(s) = self.cx.fns.get(&key).or_else(|| self.cx.opaques.get(&key)) {
                    if !s.generics.is_empty() {
                        return None;
                    }
                    return Some(s.ret.clone());
                }
                self.cx.extern_fns.get(&p).map(|(_, t)| t.clone())
            }
            _ => None,
        }
    }

    /// A guard is used as the value it guards.
    fn deref(&self, t: &Ty) -> Ty {
        match t {
            Ty::Guard(s) => self.cx.static_ty(s).cloned().unwrap_or(Ty::Infer),
            t => t.clone(),
        }
    }

    fn field_ty(&self, base: &Ty, m: &Member) -> Option<Ty> {
        match (self.deref(base), m) {
            (Ty::Adt(s), Member::Named(id)) => {
                self.cx.structs.get(&s)?.iter().find(|(n, _)| id == n).map(|(_, t)| t.clone())
            }
            (Ty::Tuple(ts), Member::Unnamed(i)) => ts.get(i.index as usize).cloned(),
            _ => None,
        }
    }

    fn field(&self, base: &Val, m: &Member) -> R<Val> {
        let f = self.file();
        let ty = self.field_ty(&base.ty, m).ok_or_else(|| format!("{f}:{}: unknown field", line_of(m.span())))?;
        let t = match (self.deref(&base.ty), m) {
            (Ty::Tuple(ts), Member::Unnamed(i)) => proj(&base.p(), i.index as usize, ts.len()),
            (_, Member::Named(id)) => format!("{}.{}", base.p(), lean_ident(&id.to_string())),
            _ => return err(m.span(), f, "unsupported field"),
        };
        Ok(Val { t, ty })
    }

    fn expr(&mut self, e: &'a Expr, env: Env, exp: Option<Ty>, k: K<'a>) -> R<String> {
        let f = self.file();
        match e {
            Expr::Lit(l) => {
                let (t, ty) = lit(&l.lit, exp.as_ref(), f)?;
                k(self, env, Val { t, ty })
            }
            Expr::Paren(p) => self.expr(&p.expr, env, exp, k),
            Expr::Group(g) => self.expr(&g.expr, env, exp, k),
            Expr::Path(_) => {
                let v = self.path_val(e, &env, exp.as_ref())?;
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
                _ => err(u.span(), f, "unsupported unary operator"),
            },
            Expr::Cast(c) => {
                // Between `usize`/`u64` and raw pointers (all addresses
                // here), `u8` to `u64`, `u64` to `u8` (truncation).
                let to = self.cx.ty(&c.ty, self.self_ty)?;
                let from = self.ty_of(&c.expr, &env);
                match (&from, &to) {
                    (Some(Ty::U64) | None, Ty::U64) => self.expr(&c.expr, env, Some(Ty::U64), k),
                    (Some(Ty::Ptr(_)), Ty::U64 | Ty::Ptr(_)) | (Some(Ty::U64) | None, Ty::Ptr(_)) => {
                        let exp = if from.is_none() { Some(Ty::U64) } else { None };
                        self.expr(
                            &c.expr,
                            env,
                            exp,
                            Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                                if !matches!(v.ty, Ty::U64 | Ty::Ptr(_)) {
                                    return err(c.span(), fx.file(), "unsupported cast");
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
                    _ => err(c.span(), f, "unsupported cast"),
                }
            }
            Expr::Try(t) => self.try_(t, env, k),
            Expr::ForLoop(fl) => self.for_loop(fl, env, k),
            Expr::Loop(l) => self.loop_(l, env, k),
            Expr::While(w) => self.while_(w, env, k),
            Expr::Continue(c) => {
                if c.label.is_some() {
                    return err(c.span(), f, "labelled `continue`");
                }
                self.jump("next", &env, c.span())
            }
            Expr::Break(b) => {
                if b.label.is_some() || b.expr.is_some() {
                    return err(b.span(), f, "`break` with a label or a value");
                }
                self.jump("brk", &env, b.span())
            }
            Expr::Field(fe) => self.expr(
                &fe.base,
                env,
                None,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, b: Val| {
                    // A plain field of an object: a read of the state.
                    if let Ty::Obj(o) = &b.ty {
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
            ),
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
                if s.rest.is_some() || s.qself.is_some() || s.path.segments.len() != 1 {
                    return err(s.span(), f, "unsupported struct expression");
                }
                let mut name = s.path.segments[0].ident.to_string();
                if name == "Self"
                    && let Some(t) = self.self_ty
                {
                    name = t.to_string();
                }
                let fields = self.cx.structs.get(&name).ok_or_else(|| format!("{f}: unknown struct `{name}`"))?;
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
        let fret = self.ret.clone();
        self.expr(
            &t.expr,
            env,
            None,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                let f = fx.file();
                let (ok_pat, ty, err_val) = match (&v.ty, &fret) {
                    (Ty::Result(a, e), Ty::Result(_, e2)) => {
                        if **e != Ty::Infer && **e2 != Ty::Infer && e != e2 {
                            return err(t.span(), f, "`?` would need a `From` conversion");
                        }
                        ("ok", (**a).clone(), Some((**e).clone()))
                    }
                    (Ty::Option(a), Ty::Option(_)) => ("some", (**a).clone(), None),
                    _ => return err(t.span(), f, "`?` on an unsupported type"),
                };
                let x = fx.fresh("x");
                let okb = k(fx, env.clone(), Val { t: x.clone(), ty })?;
                let (err_pat, errb) = match err_val {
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
                            || self.cx.fns.iter().any(|(k, f)| f.recv == Recv::Mut && k.ends_with(&format!("::{}", m.method))) =>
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
        let (t, _) = self.loop_state(env, carried);
        Ok(format!(".ok (Rust.Ctl.{ctor} {})", paren(&t)))
    }

    /// The variables of `env` a loop body assigns.
    fn carried(&self, body: &Block, env: &Env) -> Vec<usize> {
        let names = self.assigned_in(body);
        let mut c: Vec<usize> = names.iter().filter_map(|n| env.find(n)).collect();
        c.sort_unstable();
        c.dedup();
        c
    }

    /// Translate a loop body: `fun i s => …` (`idx` names the index), and
    /// after the loop `Rust.loopThen`.
    fn loop_common(
        &mut self,
        body: &'a Block,
        cond: Option<&'a Expr>,
        env: Env,
        idx: Option<(String, Ty)>,
        op: impl FnOnce(&mut Self, String, String, String, String) -> R<String>,
        k: K<'a>,
    ) -> R<String> {
        let carried = self.carried(body, &env);
        let (init, sty) = self.loop_state(&env, &carried);
        let s = self.fresh("s");
        let mut benv = env.clone();
        let pre = self.unpack(&s, &mut benv, &carried);
        let mut binder = String::new();
        if let Some((name, ty)) = idx {
            let i = self.fresh(&name);
            binder = format!("{i} ");
            benv.vars.push(Var { rust: name, lean: i, ty });
        }
        benv.loops.push(carried.clone());
        let carried2 = carried.clone();
        let end: K<'a> = Rc::new(move |fx: &mut Fcx<'a>, env: Env, _v: Val| {
            let (t, _) = fx.loop_state(&env, &carried2);
            Ok(format!(".ok (Rust.Ctl.next {})", paren(&t)))
        });
        let b = match cond {
            None => self.block(body, benv, Some(Ty::Unit), end)?,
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
        Ok(format!("Rust.bind ({call}) (fun {t} =>\nRust.loopThen {t} (fun {s2} =>\n{pre2}{after}) {ret})"))
    }

    /// `for i in lo..hi { body }` (`Rust.forRange`: the measure `hi - lo`
    /// is derived, the recursion structural on it).
    fn for_loop(&mut self, fl: &'a syn::ExprForLoop, env: Env, k: K<'a>) -> R<String> {
        let f = self.file();
        if fl.label.is_some() {
            return err(fl.span(), f, "labelled loop");
        }
        let name = match &*fl.pat {
            Pat::Ident(pi) if pi.by_ref.is_none() && pi.subpat.is_none() && pi.mutability.is_none() => pi.ident.to_string(),
            Pat::Wild(_) => "_".to_string(),
            _ => return err(fl.pat.span(), f, "only `for i in lo..hi`"),
        };
        let range = match &*fl.expr {
            Expr::Range(r) => r,
            Expr::Paren(p) => match &*p.expr {
                Expr::Range(r) => r,
                _ => return err(fl.expr.span(), f, "only `for i in lo..hi`"),
            },
            _ => return err(fl.expr.span(), f, "only `for i in lo..hi`"),
        };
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
                    move |_fx, sty, rty, init, lam| Ok(format!("@Rust.forRange {} {} {lo} {hi} {} {lam}", paren(&sty), paren(&rty), paren(&init))),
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
        self.measured_loop(&l.body, None, l.span(), env, k)
    }

    /// `while c { body }` as `loop { if !c { break; } body }`, with the
    /// unit's measure for the function (`Rust.loopDec`).
    fn while_(&mut self, w: &'a syn::ExprWhile, env: Env, k: K<'a>) -> R<String> {
        let f = self.file();
        if w.label.is_some() {
            return err(w.span(), f, "labelled loop");
        }
        if matches!(&*w.cond, Expr::Let(_)) {
            return err(w.span(), f, "`while let`");
        }
        self.measured_loop(&w.body, Some(&w.cond), w.span(), env, k)
    }

    fn measured_loop(&mut self, body: &'a Block, cond: Option<&'a Expr>, span: Span, env: Env, k: K<'a>) -> R<String> {
        let f = self.file();
        let Some(hint) = self.hint else { return err(span, f, "a loop without a measure (a `LoopHint` of the unit)") };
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
        let segs: Vec<String> = p.path.segments.iter().map(|s| s.ident.to_string()).collect();
        match segs.as_slice() {
            [n] => {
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
            [en, v] => {
                let en = if en == "Self" { self.self_ty.unwrap_or("Self").to_string() } else { en.clone() };
                if let Some(t) = self.cx.assoc_consts.get(&format!("{en}::{v}")) {
                    return Ok(Val { t: format!("({en}.{} c)", lean_ident(v)), ty: t.clone() });
                }
                match self.cx.enums.get(&en) {
                    Some(vs) if vs.contains(v) => Ok(Val { t: format!("{en}.{}", lean_ident(v)), ty: Ty::Adt(en) }),
                    _ => err(e.span(), f, format!("unknown path `{en}::{v}`")),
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
        match b.op {
            BinOp::And(_) | BinOp::Or(_) => {
                let is_and = matches!(b.op, BinOp::And(_));
                let right = &*b.right;
                self.expr(
                    &b.left,
                    env,
                    Some(Ty::Bool),
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, l: Val| {
                        // The right operand runs only if needed.
                        let names: Vec<String> = env.vars.iter().map(|v| v.lean.clone()).collect();
                        let st = env.st.clone();
                        let r = fx.expr(
                            right,
                            env.clone(),
                            Some(Ty::Bool),
                            Rc::new(move |fx: &mut Fcx<'a>, env2: Env, v: Val| {
                                if env2.vars.iter().map(|v| v.lean.clone()).collect::<Vec<_>>() != names || env2.st != st {
                                    return err(right.span(), fx.file(), "a short-circuit operand may not change state");
                                }
                                Ok(format!("\u{0}{}", v.t))
                            }),
                        )?;
                        if let Some(rv) = r.strip_prefix('\u{0}') {
                            let op = if is_and { "&&" } else { "||" };
                            return k(fx, env, Val { t: format!("{} {op} {}", l.p(), paren(rv)), ty: Ty::Bool });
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
                let operand = if is_cmp { lt.clone().or(rt.clone()) } else { exp.clone().filter(|t| t.is_int()).or(lt.clone()).or(rt.clone()) };
                let le = if is_shift { exp.clone().filter(|t| t.is_int()).or(lt) } else { operand.clone() };
                let re = if is_shift { rt.or(Some(Ty::U64)) } else { operand };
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
        let names: Vec<String> = env.vars.iter().map(|v| v.lean.clone()).collect();
        let st = env.st.clone();
        let cell: Rc<std::cell::RefCell<Option<Ty>>> = Rc::new(std::cell::RefCell::new(None));
        let cell2 = cell.clone();
        let r = self.expr(
            e,
            env.clone(),
            exp,
            Rc::new(move |_fx: &mut Fcx<'a>, env2: Env, v: Val| {
                if env2.vars.iter().map(|v| v.lean.clone()).collect::<Vec<_>>() != names || env2.st != st {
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
                None
            }
        }
    }

    fn if_(&mut self, i: &'a syn::ExprIf, env: Env, exp: Option<Ty>, k: K<'a>) -> R<String> {
        if matches!(&*i.cond, Expr::Let(_)) {
            return err(i.span(), self.file(), "`if let`");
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
                let then = fx.block(&i.then_branch, env.clone(), exp.clone(), k.clone())?;
                let els = match &i.else_branch {
                    Some((_, e)) => fx.expr(e, env.clone(), exp.clone(), k.clone())?,
                    None => k(fx, env, Val::unit())?,
                };
                Ok(format!("(if {} = true then\n{}\nelse\n{})", c.p(), indent(&then), indent(&els)))
            }),
        )
    }

    fn match_(&mut self, m: &'a syn::ExprMatch, env: Env, exp: Option<Ty>, k: K<'a>) -> R<String> {
        let scrut_ty = self.ty_of(&m.expr, &env);
        self.expr(
            &m.expr,
            env,
            scrut_ty,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, s: Val| {
                let mut arms = String::new();
                for arm in &m.arms {
                    let mark = env.vars.len();
                    let mut env2 = env.clone();
                    let pat = fx.pattern(&arm.pat, &s.ty, &mut env2)?;
                    let k2 = k.clone();
                    let body = fx.expr(
                        &arm.body,
                        env2,
                        exp.clone(),
                        Rc::new(move |fx: &mut Fcx<'a>, mut env: Env, v: Val| {
                            env.vars.truncate(mark);
                            k2(fx, env, v)
                        }),
                    )?;
                    let _ = write!(arms, "\n| {pat} =>\n{}", indent(&body));
                }
                Ok(format!("(match {} with{arms})", s.p()))
            }),
        )
    }

    /// A refutable pattern of a `match` arm against a value of type `ty`;
    /// its bindings are added to `env`.
    fn pattern(&mut self, p: &Pat, ty: &Ty, env: &mut Env) -> R<String> {
        let f = self.file();
        match p {
            Pat::Wild(_) => Ok("_".into()),
            Pat::Tuple(t) if t.elems.is_empty() => Ok("_".into()),
            Pat::Paren(pp) => self.pattern(&pp.pat, ty, env),
            Pat::Ident(pi) if pi.by_ref.is_none() && pi.subpat.is_none() && pi.mutability.is_none() => {
                let n = pi.ident.to_string();
                if n == "None" {
                    return Ok(".none".into());
                }
                let l = self.fresh(&n);
                env.vars.push(Var { rust: n, lean: l.clone(), ty: ty.clone() });
                Ok(l)
            }
            Pat::Path(pp) => {
                let segs: Vec<String> = pp.path.segments.iter().map(|s| s.ident.to_string()).collect();
                match (segs.as_slice(), ty) {
                    ([n], Ty::Option(_)) if n == "None" => Ok(".none".into()),
                    ([en, v], Ty::Adt(t)) if en == t || en == "Self" => {
                        if !self.cx.enums.get(t).is_some_and(|vs| vs.contains(v)) {
                            return err(pp.span(), f, format!("no variant `{v}`"));
                        }
                        Ok(format!(".{}", lean_ident(v)))
                    }
                    _ => err(pp.span(), f, "unsupported path pattern"),
                }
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
                for a in rest {
                    if !matches!(a, Expr::Path(_) | Expr::Lit(_)) {
                        return err(a.span(), f, "message arguments must be names or literals");
                    }
                }
            }
            Ok(())
        };
        match name.as_str() {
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
                if !outs.is_empty() || nomem {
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
        let ([], [out], false) = (ins, outs, nomem) else {
            return err(m.span(), f, "`asm!`: `mrs {}, daif` takes one output and no input, without `nomem`");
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
        let ([line], [], [out]) = (lines, ins, outs) else {
            return err(m.span(), f, "`asm!`: an output operand or `nomem` only on a lone `mrs {}, <register>`");
        };
        let Some(reg) = line.strip_prefix("mrs {}, ") else {
            return err(m.span(), f, "`asm!`: an output operand or `nomem` only on a lone `mrs {}, <register>`");
        };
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
        self.write_place(&place, format!("c.{}", sr.field), env, k)
    }

    fn method_call(&mut self, m: &'a syn::ExprMethodCall, env: Env, exp: Option<Ty>, k: K<'a>) -> R<String> {
        let f = self.file();
        let method = m.method.to_string();
        if m.turbofish.is_some() {
            return err(m.span(), f, "turbofish");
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
                if env.vars.iter().any(|v| v.ty == Ty::Guard(sname.clone())) {
                    return err(m.span(), f, format!("`{sname}` is locked twice (a deadlock)"));
                }
                let st = self.st(&env)?;
                return k(self, env, Val { t: format!("{st}.{sname}"), ty: t });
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
        // An atomic field of an object: `x.f.load(o)`, `x.f.store(v, o)`,
        // `x.f.swap(v, o)`.
        if let Expr::Field(fe) = &*m.receiver
            && let Some(Ty::Obj(o)) = self.ty_of(&fe.base, &env)
        {
            let (fname, fty) = self.object_field(&o, &fe.member)?;
            let Ty::Atomic(inner) = fty else { return err(m.span(), f, format!("`{method}` of a field that is not an atomic")) };
            let inner = *inner;
            let field = format!("{o}_{fname}");
            return match (method.as_str(), m.args.len()) {
                ("load", 1) => {
                    self.ordering(&m.args[0])?;
                    self.expr(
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
                    self.exprs(
                        vec![(&*fe.base, None), (&m.args[0], Some(inner.clone()))],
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
            _ => {
                let _ = exp;
                // A method of a value: the receiver first, then the arguments.
                self.expr(
                    &m.receiver,
                    env,
                    None,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, r: Val| fx.value_method(m, r, env, k.clone())),
                )
            }
        }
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
        if let Some((d, fname)) = self.cx.dep_of(&path) {
            let alias = d.path.clone();
            let Some(sig) = d.fns.get(&fname).cloned() else { return err(c.span(), f, format!("unknown function `{path}`")) };
            if sig.has_externs {
                return err(c.span(), f, "calls of functions with extern inputs are not supported");
            }
            if !sig.generics.is_empty() {
                return err(c.span(), f, "calls of generic functions of another unit are not supported");
            }
            if sig.unsafe_ && !env.in_unsafe {
                return err(c.span(), f, format!("`{path}` called outside `unsafe`"));
            }
            for (n, t) in &sig.opaques {
                match self.opaques.iter().find(|(m, _)| m == n) {
                    Some((_, u)) if u != t => return err(c.span(), f, format!("two opaque functions named `{n}`")),
                    Some(_) => {}
                    None => {
                        self.opaques.push((n.clone(), t.clone()));
                        self.reserve(n);
                    }
                }
            }
            let field = d.field.clone();
            let es: Vec<(&'a Expr, Option<Ty>)> = args.iter().map(|a| (*a, self.ty_of(a, &env))).collect();
            return self.exprs(
                es,
                env,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                    let mut a: Vec<String> = sig.opaques.iter().map(|(n, _)| n.clone()).collect();
                    a.extend(vs.iter().map(|v| v.p()));
                    if !sig.stateful {
                        let op = format!("{} c.{field} {}", sig.lean, a.join(" "));
                        return fx.bind(op.trim_end().to_string(), sig.ret.clone(), env, k.clone());
                    }
                    if env.vars.iter().any(|v| matches!(v.ty, Ty::Guard(_))) {
                        return err(c.span(), fx.file(), "a function using the state called while a lock is held");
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
            );
        }
        let key = match path.strip_prefix("Self::") {
            Some(r) => format!("{}::{r}", self.self_ty.unwrap_or("")),
            None => path.clone(),
        };
        let Some(sig) = self.cx.fns.get(&key).or_else(|| self.cx.opaques.get(&key)).cloned() else {
            if let Some(r) = self.cx.skipped(&key) {
                return err(c.span(), f, format!("`{path}` is not translated ({r})"));
            }
            return err(c.span(), f, format!("unknown function `{path}`"));
        };
        if sig.unsafe_ && !env.in_unsafe {
            return err(c.span(), f, format!("`{path}` called outside `unsafe`"));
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
        let es: Vec<(&'a Expr, Option<Ty>)> = args
            .iter()
            .zip(&sig.params)
            .filter(|(_, t)| !matches!(t, Ty::Fn(..)))
            .map(|(a, _)| (*a, self.ty_of(a, &env)))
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
        let mut names = Vec::new();
        for (p, t) in cl.inputs.iter().zip(ps) {
            let Pat::Ident(pi) = p else { return err(p.span(), f, "only identifier closure parameters") };
            if pi.by_ref.is_some() || pi.subpat.is_some() || pi.mutability.is_some() {
                return err(p.span(), f, "only plain identifier closure parameters");
            }
            let l = self.fresh(&pi.ident.to_string());
            env2.vars.push(Var { rust: pi.ident.to_string(), lean: l.clone(), ty: t.clone() });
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

    /// The current value of a place without indices.
    fn read_place_pure(&self, p: &Place, env: &Env) -> R<String> {
        let mut t = env.vars[p.var].lean.clone();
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
        let mut prefixes = vec![var.lean.clone()];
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
                let arr = prefix_term(&env.vars[p.var].lean, &field_steps);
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
        let place = self.place(left, &env)?;
        if env.vars[place.var].lean.is_empty() {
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
                let base = prefix_term(&env.vars[place.var].lean, &field_steps);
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

/// `lo..hi`, possibly in parentheses.
fn range_of(e: &Expr) -> Option<&syn::ExprRange> {
    match e {
        Expr::Range(r) => Some(r),
        Expr::Paren(p) => range_of(&p.expr),
        _ => None,
    }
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

/// `(a, b, c)` as nested pairs.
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
}

/// Parsed macro arguments by macro position.
type Macros = HashMap<(usize, usize), R<MacroArgs>>;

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
    Ok(MacroArgs { args: templates, outs, nomem })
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
];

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
            let r = if is_asm {
                m.parse_body_with(parse_asm).map_err(|e| format!("{}:{}: `asm!`: {e}", self.file, line_of(m.span())))
            } else {
                m.parse_body_with(Punctuated::<Expr, syn::Token![,]>::parse_terminated)
                    .map(|p| MacroArgs { args: p.into_iter().collect(), outs: Vec::new(), nomem: false })
                    .map_err(|e| format!("{}:{}: {e}", self.file, line_of(m.span())))
            };
            self.out.insert(span_key(m.path.span()), r);
        }
    }
    let mut v = V { file, out: HashMap::new() };
    syn::visit::Visit::visit_block(&mut v, b);
    v.out
}
