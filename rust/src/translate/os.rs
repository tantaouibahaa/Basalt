//! The system call layer's constructs (`rust/README.md`, "The system call
//! layer's constructs"): what a unit with a `Mutex` type (`Unit::mutex_type`,
//! pt-os's `os` crate) may use besides the rest of the subset.

use super::*;

impl<'a> Fcx<'a> {
    /// The unit is the `os` crate's: the constructs of this module apply.
    pub(super) fn os(&self) -> bool {
        !self.cx.unit.mutex_type.is_empty()
    }

    /// `&str` values and string literals: in the `os` crate, and in a unit
    /// with a writer of `write!` (`Unit::fmt_writers`), where they are only
    /// constants, results and arguments of `write!`.
    pub(super) fn strs(&self) -> bool {
        self.os() || !self.cx.unit.fmt_writers.is_empty()
    }

    /// Library calls of the system call layer; `None` for any other call.
    pub(super) fn os_call(&mut self, c: &'a syn::ExprCall, full: &str, args: &[&'a Expr], env: Env, k: K<'a>) -> Option<R<String>> {
        if !self.os() {
            return None;
        }
        match (full, args) {
            // `core::str::from_utf8(&v)` of a `Vec<u8>`: the bytes, if they
            // are UTF-8 (`Rust.fromUtf8`).
            ("core::str::from_utf8", [a]) => Some(self.expr(
                a,
                env,
                None,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                    if fx.deref(&v.ty) != Ty::Vec(Box::new(Ty::U8)) {
                        return err(c.span(), fx.file(), "`from_utf8` of a `Vec<u8>` only");
                    }
                    let ty = Ty::Result(Box::new(Ty::Str), Box::new(Ty::Unit));
                    k(fx, env, Val { t: format!("Rust.fromUtf8 {}", v.p()), ty })
                }),
            )),
            // `Vec::from(b)` of a byte list (`s.as_bytes()`): a copy.
            ("alloc::vec::Vec::from", [a]) => Some(self.expr(
                a,
                env,
                None,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                    if fx.deref(&v.ty) != Ty::Vec(Box::new(Ty::U8)) {
                        return err(c.span(), fx.file(), "`Vec::from` of a byte list only");
                    }
                    k(fx, env, Val { t: v.t.clone(), ty: Ty::Vec(Box::new(Ty::U8)) })
                }),
            )),
            // `u32::from_le_bytes(s.try_into().unwrap())` for a byte slice `s` of
            // the memory: its 4 bytes, a panic if it has another length.
            ("u32::from_le_bytes", [a]) => {
                let Expr::MethodCall(u) = a else { return None };
                let Expr::MethodCall(ti) = &*u.receiver else { return None };
                if u.method != "unwrap" || ti.method != "try_into" || !u.args.is_empty() || !ti.args.is_empty() {
                    return None;
                }
                let sl: &'a Expr = &ti.receiver;
                Some(self.expr(
                    sl,
                    env,
                    None,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                        if !matches!(v.ty, Ty::Slice(_)) {
                            return err(c.span(), fx.file(), "`u32::from_le_bytes` of a byte slice only");
                        }
                        let st = fx.st(&env)?;
                        fx.bind(format!("Rust.readLe32 {st}.mem {}", v.p()), Ty::U32, env, k.clone())
                    }),
                ))
            }
            // `Duration::from_nanos(n)`: `n` nanoseconds.
            ("preemptive_threads::Duration::from_nanos", [a]) => Some(self.expr(
                a,
                env,
                Some(Ty::U64),
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                    if v.ty != Ty::U64 {
                        return err(c.span(), fx.file(), "`Duration::from_nanos` of a `u64`");
                    }
                    k(fx, env, Val { t: format!("UInt64.toNat {}", v.p()), ty: Ty::Ext("Duration") })
                }),
            )),
            // `T::f()` for a record `T` and a `const fn` of it whose body is a
            // struct expression (`TrapFrame::zeroed()`): its listed fields.
            (_, []) if let Some(r) = self.record_ctor(c, full, env.clone(), k.clone()) => Some(r),
            // `Arc::new(T { .. })` of a counted object.
            ("alloc::sync::Arc::new" | "Arc::new", _) => Some(self.arc_new(c, args, env, k)),
            // `String::from(s)` of a string: its bytes (a copy).
            ("alloc::string::String::from" | "String::from", [a]) => Some(self.expr(
                a,
                env,
                Some(Ty::Str),
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                    if fx.deref(&v.ty) != Ty::Str {
                        return err(c.span(), fx.file(), "`String::from` of a string only");
                    }
                    k(fx, env, Val { t: v.t.clone(), ty: Ty::Str })
                }),
            )),
            // `usize::try_from(x)` of a `u64`: always `Ok` (64-bit).
            ("usize::try_from", [a]) => Some(self.expr(
                a,
                env,
                Some(Ty::U64),
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                    if v.ty != Ty::U64 {
                        return err(c.span(), fx.file(), "`usize::try_from` of a `u64` only");
                    }
                    let ty = Ty::Result(Box::new(Ty::U64), Box::new(Ty::Unit));
                    k(fx, env, Val { t: format!("(Rust.Result.ok {} : Rust.Result UInt64 Unit)", v.p()), ty })
                }),
            )),
            // `u32::try_from(x)` of a `u64`: `Ok` below `2^32`.
            ("u32::try_from", [a]) => Some(self.expr(
                a,
                env,
                Some(Ty::U64),
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                    if v.ty != Ty::U64 {
                        return err(c.span(), fx.file(), "`u32::try_from` of a `u64` only");
                    }
                    let ty = Ty::Result(Box::new(Ty::U32), Box::new(Ty::Unit));
                    k(fx, env, Val { t: format!("Rust.tryU32 {}", v.p()), ty })
                }),
            )),
            _ => None,
        }
    }

    /// The type of a library call of the system call layer.
    pub(super) fn os_call_ty(&self, full: &str) -> Option<Ty> {
        if !self.os() {
            return None;
        }
        match full {
            "usize::try_from" => Some(Ty::Result(Box::new(Ty::U64), Box::new(Ty::Unit))),
            "core::str::from_utf8" => Some(Ty::Result(Box::new(Ty::Str), Box::new(Ty::Unit))),
            "alloc::vec::Vec::from" => Some(Ty::Vec(Box::new(Ty::U8))),
            "preemptive_threads::Duration::from_nanos" => Some(Ty::Ext("Duration")),
            "u32::try_from" => Some(Ty::Result(Box::new(Ty::U32), Box::new(Ty::Unit))),
            "u32::from_le_bytes" => Some(Ty::U32),
            "alloc::string::String::from" | "String::from" => Some(Ty::Str),
            // An opaque function of another module: its result type.
            _ => {
                let o = self.cx.unit.extern_opaque.iter().find(|o| o.path == full)?;
                let sig = syn::parse_str::<syn::Signature>(o.sig).ok()?;
                match &sig.output {
                    ReturnType::Default => Some(Ty::Unit),
                    ReturnType::Type(_, t) => self.cx.ty(t, None).ok(),
                }
            }
        }
    }

    /// Methods of values of the system call layer (on an `Option` or a
    /// `Result`, ...); `None` for any other.
    pub(super) fn os_value_method(&mut self, m: &'a syn::ExprMethodCall, r: Val, env: Env, k: K<'a>) -> Option<R<String>> {
        if !self.os() {
            return None;
        }
        if let Some(res) = self.proc_value_method(m, r.clone(), env.clone(), k.clone()) {
            return Some(res);
        }
        let f = self.file();
        let method = m.method.to_string();
        let args: Vec<&'a Expr> = m.args.iter().collect();
        match (&r.ty, method.as_str(), args.as_slice()) {
            // `o.filter(p)` with a pure `p`.
            (Ty::Option(a), "filter", [Expr::Closure(cl)]) => Some((|| {
                let (term, rty) = self.pure_closure(cl, a, &env)?;
                if rty != Ty::Bool {
                    return err(m.span(), f, "a predicate");
                }
                if owns(&r.ty) {
                    return err(m.span(), f, "`filter` of an `Option` holding an `Arc`");
                }
                let ty = r.ty.clone();
                k(self, env, Val { t: format!("Rust.optFilter {} {}", paren(&term), r.p()), ty })
            })()),
            // A string's bytes, length, and whether it ends with an ASCII
            // character.
            (Ty::Str, "as_bytes", []) => Some(k(self, env, Val { t: r.t.clone(), ty: Ty::Vec(Box::new(Ty::U8)) })),
            (Ty::Str, "len", []) => Some(k(self, env, Val { t: format!("Rust.len {}", r.p()), ty: Ty::U64 })),
            (Ty::Str, "ends_with", [a]) => Some((|| {
                let b = ascii_char(a, f)?;
                k(self, env, Val { t: format!("Rust.strEndsWith {} {b}", r.p()), ty: Ty::Bool })
            })()),
            (Ty::Str, "contains", [a]) => Some((|| {
                let b = ascii_char(a, f)?;
                k(self, env, Val { t: format!("Rust.strContains {} {b}", r.p()), ty: Ty::Bool })
            })()),
            // `r.as_ref()` of a `Result`, `o.as_ref()` of an `Option<Arc<T>>`:
            // the same value, borrowed.
            (Ty::Result(..), "as_ref", []) | (Ty::Option(_), "as_ref", []) if owns(&r.ty) || matches!(r.ty, Ty::Result(..)) => {
                let ty = borrowed(&r.ty);
                Some(k(self, env, Val { t: r.t.clone(), ty }))
            }
            (Ty::Result(..) | Ty::Option(_), "map" | "and_then" | "is_some_and" | "is_ok_and", [Expr::Closure(_)]) => {
                self.os_combinator(m, r, env, k)
            }
            (Ty::Result(..), "is_err", []) => Some(k(self, env, Val { t: format!("!(Rust.isOk {})", r.p()), ty: Ty::Bool })),
            (Ty::Option(_), "is_some", []) => Some(k(self, env, Val { t: format!("Option.isSome {}", r.p()), ty: Ty::Bool })),
            (Ty::Option(_), "is_none", []) => Some(k(self, env, Val { t: format!("Option.isNone {}", r.p()), ty: Ty::Bool })),
            // `s.clone()` of a string: the same bytes.
            (Ty::Str, "clone", []) => Some(k(self, env, Val { t: r.t.clone(), ty: Ty::Str })),
            // `o.map_or(d, f)` with a list value `d` (`[0; 5]`) and a pure `f`
            // making one (`|f| [1, f.arm_base, ..]`): `Rust.optMapOr`.
            (Ty::Option(a), "map_or", [d, Expr::Closure(cl)]) if !owns(&r.ty) => Some((|| {
                let (term, rty) = self.pure_closure(cl, a, &env)?;
                let Ty::Vec(_) = &rty else { return err(m.span(), f, "`map_or` to a list") };
                let rty2 = rty.clone();
                let d: &'a Expr = d;
                let rt = r.p();
                self.os_list_expr(
                    d,
                    env,
                    Some(rty.clone()),
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, dv: Val| {
                        if dv.ty != rty2 {
                            return err(m.span(), fx.file(), "a default of another type");
                        }
                        let t = format!("Rust.optMapOr {rt} {} {}", dv.p(), paren(&term));
                        k(fx, env, Val { t, ty: rty2.clone() })
                    }),
                )
            })()),
            // `r.map_err(f)` with a pure `f` (`|_| Errno::EINVAL`).
            (Ty::Result(a, e), "map_err", [Expr::Closure(cl)]) => Some((|| {
                if owns(e) {
                    return err(m.span(), f, "`map_err` of an error holding an `Arc`");
                }
                let (term, rty) = self.pure_closure(cl, e, &env)?;
                let ty = Ty::Result(a.clone(), Box::new(rty));
                k(self, env, Val { t: format!("Rust.mapErr {} {}", paren(&term), r.p()), ty })
            })()),
            _ => None,
        }
    }

    /// The type of a method of a value of the system call layer.
    pub(super) fn os_method_ty(&self, recv: &Ty, m: &syn::ExprMethodCall, env: &Env) -> Option<Ty> {
        if !self.os() {
            return None;
        }
        match (recv, m.method.to_string().as_str()) {
            (Ty::Option(_), "filter") => Some(recv.clone()),
            (Ty::Result(..), "as_ref") => Some(borrowed(recv)),
            (Ty::Option(_), "as_ref") if owns(recv) => Some(borrowed(recv)),
            (Ty::Option(_), "is_some_and") | (Ty::Result(..), "is_ok_and") => Some(Ty::Bool),
            (Ty::Result(_, e), "map") => {
                let Some(Expr::Closure(cl)) = m.args.first() else { return None };
                let t = self.ty_of(&cl.body, env).unwrap_or(Ty::Infer);
                Some(Ty::Result(Box::new(t), e.clone()))
            }
            (Ty::Result(_, e), "and_then") => {
                let Some(Expr::Closure(cl)) = m.args.first() else { return None };
                match self.ty_of(&cl.body, env) {
                    Some(Ty::Result(b, _)) => Some(Ty::Result(b, e.clone())),
                    _ => None,
                }
            }
            (Ty::Str, "as_bytes") => Some(Ty::Vec(Box::new(Ty::U8))),
            (Ty::Vec(_) | Ty::Deque(_), "len") => Some(Ty::U64),
            (Ty::Str, "clone") => Some(Ty::Str),
            (Ty::Result(..), "is_err") | (Ty::Option(_), "is_some" | "is_none") => Some(Ty::Bool),
            (Ty::Option(a), "unwrap_or") => Some((**a).clone()),
            (Ty::Obj(s) | Ty::Arc(s) | Ty::Owned(s), mn) => {
                let sig = self.cx.fns.get(&format!("{s}::{mn}"))?;
                if sig.generics.is_empty() {
                    return Some(sig.ret.clone());
                }
                // A generic method: its closure's result fixes the type
                // parameter.
                let mut inst = HashMap::new();
                for (a, t) in m.args.iter().zip(&sig.params) {
                    if let (Expr::Closure(cl), Ty::Fn(ps, r)) = (a, t)
                        && let Ty::Param(g) = &**r
                    {
                        let mut env2 = env.clone();
                        for (p, pt) in cl.inputs.iter().zip(ps) {
                            if let Pat::Ident(pi) = p {
                                env2.vars.push(Var::new(pi.ident.to_string(), "_", pt.clone()));
                            }
                        }
                        inst.insert(g.clone(), self.ty_of(&cl.body, &env2)?);
                    }
                }
                Some(subst(&sig.ret, &inst))
            }
            (Ty::Str, "len") => Some(Ty::U64),
            (Ty::Str, "ends_with" | "contains") => Some(Ty::Bool),
            (Ty::Result(a, e), "map_err") => {
                let Some(Expr::Closure(cl)) = m.args.first() else { return None };
                let _ = e;
                let t = self.ty_of(&cl.body, env)?;
                Some(Ty::Result(a.clone(), Box::new(t)))
            }
            _ => None,
        }
    }
}

impl<'a> Fcx<'a> {
    /// Make the opaque function `name` of Lean type `t` a parameter of the
    /// function being translated.
    pub(super) fn use_opaque(&mut self, name: &str, t: String) {
        if !self.opaques.iter().any(|(n, _)| n == name) {
            self.opaques.push((name.to_string(), t));
            self.reserve(name);
        }
    }

    /// The drop of a value of a type with an opaque drop
    /// (`Unit::opaque_drops`: `Arc<T>`, `T`, or an `Option` of one): a call
    /// of `drop_T`; the text before and after the continuation, and its
    /// environment. `None` for any other type.
    pub(super) fn opaque_drop_val(&mut self, x: &str, t: &Ty, env: Env) -> Option<R<(String, Env, String)>> {
        // 0: the value; 1: an `Option`'s; 2: a `Result`'s `Ok` value.
        let (n, opt) = match t {
            Ty::Arc(o) | Ty::Owned(o) if self.cx.opaque_drop(o) => (o.clone(), 0),
            Ty::Option(a) => match &**a {
                Ty::Arc(o) | Ty::Owned(o) if self.cx.opaque_drop(o) => (o.clone(), 1),
                _ => return None,
            },
            Ty::Result(a, e) if !owns(e) => match &**a {
                Ty::Arc(o) | Ty::Owned(o) if self.cx.opaque_drop(o) => (o.clone(), 2),
                _ => return None,
            },
            Ty::Vec(a) => match &**a {
                Ty::Arc(o) | Ty::Owned(o) if self.cx.opaque_drop(o) => (o.clone(), 3),
                _ => return None,
            },
            _ => return None,
        };
        Some((|| {
            let lt = match t {
                Ty::Option(a) | Ty::Result(a, _) | Ty::Vec(a) => self.cx.lean_ty(a),
                _ => self.cx.lean_ty(t),
            };
            let pname = format!("drop_{n}");
            self.use_opaque(&pname, format!("{lt} → St → Rust.Out (Unit × St)"));
            let st = self.st(&env)?;
            let op = match opt {
                0 => format!("{pname} {} {st}", paren(x)),
                1 => format!("Rust.dropOptM {pname} {} {st}", paren(x)),
                3 => format!("Rust.dropListM {pname} {} {st}", paren(x)),
                _ => format!("Rust.dropResM {pname} {} {st}", paren(x)),
            };
            let r = self.fresh("r");
            let st2 = self.fresh("st");
            let mut env = env;
            env.st = Some(st2.clone());
            Ok((format!("Rust.bind ({op}) (fun {r} =>\nlet {st2} := {r}.2\n"), env, ")".to_string()))
        })())
    }
}

impl<'s> Cx<'s> {
    /// A method of the `os` crate that is not translated (`Unit::opaque`
    /// names it `Type::method`): callers take it as a parameter
    /// `Type_method`, of type `Self → params → St → Rust.Out (ret × St)`
    /// for `&self` (`Self` the receiver's value, an address for an object or
    /// a type behind an `Arc`), `Self → params → St → Rust.Out (ret × Self ×
    /// St)` for `&mut self` (state passing on the receiver).
    pub(super) fn opaque_method(&mut self, o: &Opaque, tname: &str, sig: &syn::Signature, block: &Block, out: &mut String) -> R<()> {
        let f = self.file().to_string();
        if self.unit.mutex_type.is_empty() {
            return err(sig.span(), &f, "an opaque method outside the `os` crate");
        }
        if let Some(r) = self.closure_method(o, tname, sig, block, out) {
            return r;
        }
        if !sig.generics.params.is_empty() || sig.asyncness.is_some() || sig.variadic.is_some() {
            return err(sig.span(), &f, "unsupported signature for an opaque method");
        }
        let self_ty = if self.unit.records.iter().any(|r| r.name == tname) {
            Ty::Adt(tname.to_string())
        } else if self.objects.contains_key(tname) {
            Ty::Obj(tname.to_string())
        } else if self.opaque_drop(tname) && (self.structs.contains_key(tname) || self.enums.contains_key(tname)) {
            // A struct or an enum of the unit (`Output`): its value.
            Ty::Owned(tname.to_string())
        } else if self.opaque_drop(tname) {
            Ty::Obj(tname.to_string())
        } else {
            return err(sig.span(), &f, format!("an opaque method of `{tname}`, not an object or a type with an opaque drop"));
        };
        let mut recv = Recv::None;
        let mut params = Vec::new();
        for (i, a) in sig.inputs.iter().enumerate() {
            match a {
                FnArg::Receiver(r) if i == 0 => {
                    recv = match &r.kind {
                        syn::ReceiverKind::Reference(_, _, None) => Recv::Ref,
                        syn::ReceiverKind::Reference(_, _, Some(_)) if matches!(self_ty, Ty::Owned(_)) => Recv::Mut,
                        _ => return err(r.span(), &f, "an opaque method takes `&self` (or `&mut self` of a struct)"),
                    };
                }
                FnArg::Typed(pt) => {
                    let t = self.ty(&pt.ty, Some(tname))?;
                    if matches!(t, Ty::Fn(..) | Ty::Param(_)) {
                        return err(pt.span(), &f, "unsupported parameter for an opaque method");
                    }
                    params.push(t);
                }
                _ => return err(a.span(), &f, "unexpected `self`"),
            }
        }

        let ret = match &sig.output {
            ReturnType::Default => Ty::Unit,
            ReturnType::Type(_, t) => self.ty(t, Some(tname))?,
        };
        let mname = sig.ident.to_string();
        let lean = format!("{tname}_{mname}");
        let mut lt = if recv == Recv::None { vec![] } else { vec![self.lean_ty(&self_ty)] };
        lt.extend(params.iter().map(|t| self.lean_ty(t)));
        lt.push("St".into());
        let res = if recv == Recv::Mut {
            format!("{} × {} × St", self.lean_ty(&ret), self.lean_ty(&self_ty))
        } else {
            format!("{} × St", self.lean_ty(&ret))
        };
        let lean_t = if lt.len() == 1 { format!("St → Rust.Out ({res})") } else { format!("{} → Rust.Out ({res})", lt.join(" → ")) };
        let (a, b) = (line_of(sig.fn_token.span), line_of(block.brace_token.span.close()));
        let _ = writeln!(
            out,
            "/-! {}: `{tname}::{mname}` is not translated ({}); the functions calling it take it as\na parameter `{lean} : {lean_t}`. -/\n",
            self.lines(a, b),
            o.reason
        );
        self.fns.insert(
            format!("{tname}::{mname}"),
            FnSig {
                lean: lean.clone(),
                ret,
                recv,
                stateful: true,
                has_externs: false,
                extern_ins: Vec::new(),
                opaques: vec![(lean, lean_t)],
                unsafe_: false,
                params,
                generics: vec![],
                opaque: true,
            },
        );
        self.opaques.insert(format!("{tname}::{mname}"), self.fns[&format!("{tname}::{mname}")].clone());
        Ok(())
    }
}

/// An ASCII character literal (`'/'`): its byte.
fn ascii_char(e: &Expr, f: &str) -> R<String> {
    match e {
        Expr::Lit(syn::ExprLit { lit: Lit::Char(c), .. }) if c.value().is_ascii() => Ok(format!("({} : UInt8)", c.value() as u32)),
        _ => err(e.span(), f, "an ASCII character literal"),
    }
}

impl<'a> Fcx<'a> {
    /// Binary operators of the system call layer: `==`/`!=` of strings.
    pub(super) fn os_binary(&mut self, b: &'a syn::ExprBinary, env: Env, k: K<'a>) -> Option<R<String>> {
        if !self.os() || !matches!(b.op, BinOp::Eq(_) | BinOp::Ne(_)) {
            return None;
        }
        let (Some(Ty::Str), Some(Ty::Str)) = (self.ty_of(&b.left, &env), self.ty_of(&b.right, &env)) else { return None };
        let ne = matches!(b.op, BinOp::Ne(_));
        Some(self.exprs(
            vec![(&*b.left, Some(Ty::Str)), (&*b.right, Some(Ty::Str))],
            env,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                let t = format!("Rust.strEq {} {}", vs[0].p(), vs[1].p());
                let t = if ne { format!("!{}", paren(&t)) } else { t };
                k(fx, env, Val { t, ty: Ty::Bool })
            }),
        ))
    }

    /// Method chains of the system call layer, recognized before their
    /// receiver is translated; `None` for any other method call.
    pub(super) fn os_method_call(&mut self, m: &'a syn::ExprMethodCall, env: Env, _exp: Option<Ty>, k: K<'a>) -> Option<R<String>> {
        if !self.os() {
            return None;
        }
        let f = self.file();
        let method = m.method.to_string();
        if let Some(r) = self.map_method(m, env.clone(), k.clone()) {
            return Some(r);
        }
        if let Some(r) = self.closure_method_call(m, env.clone(), k.clone()) {
            return Some(r);
        }
        if let Some(r) = self.builder_spawn(m, env.clone(), k.clone()) {
            return Some(r);
        }
        if let Some(r) = self.wait_call(m, env.clone(), k.clone()) {
            return Some(r);
        }
        if let Some(r) = self.lock_temp_method(m, env.clone(), k.clone()) {
            return Some(r);
        }
        if let Some(r) = self.lock_as_mut(m, env.clone(), k.clone()) {
            return Some(r);
        }
        if let Some(r) = self.generic_method(m, env.clone(), k.clone()) {
            return Some(r);
        }
        // `v.iter().map(|a| a.as_slice()).collect()` for a list of byte lists:
        // each placed in the memory (`Rust.placeAll`), a list of byte slices.
        if method == "collect"
            && m.args.is_empty()
            && let Expr::MethodCall(mp) = &*m.receiver
            && mp.method == "map"
            && let [Expr::Closure(cl)] = mp.args.iter().collect::<Vec<_>>()[..]
            && let Expr::MethodCall(it) = &*mp.receiver
            && it.method == "iter"
            && it.args.is_empty()
            && let [Pat::Ident(pi)] = cl.inputs.iter().collect::<Vec<_>>()[..]
            && let Expr::MethodCall(asl) = &*cl.body
            && asl.method == "as_slice"
            && asl.args.is_empty()
            && matches!(&*asl.receiver, Expr::Path(rp) if rp.path.is_ident(&pi.ident))
            && self.ty_of(&it.receiver, &env).map(|t| self.deref(&t)) == Some(Ty::Vec(Box::new(Ty::Vec(Box::new(Ty::U8)))))
        {
            let recv: &'a Expr = &it.receiver;
            return Some(self.borrow(
                recv,
                env,
                None,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, l: Val| {
                    let st = fx.st(&env)?;
                    let op = format!("Rust.placeAll {st}.mem {st}.bufs {}", l.p());
                    let k = k.clone();
                    fx.bind(
                        op,
                        Ty::Infer,
                        env,
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, t: Val| {
                            let k = k.clone();
                            let st = fx.st(&env)?;
                            fx.let_("st", &format!("{{ {st} with mem := {}.2.1, bufs := {}.2.2 }}", t.t, t.t), move |fx, st2| {
                                let mut env = env;
                                env.st = Some(st2);
                                k(fx, env, Val { t: format!("{}.1", t.t), ty: Ty::Vec(Box::new(Ty::Slice(false))) })
                            })
                        }),
                    )
                }),
            ));
        }
        // `d.as_nanos()` of a `Duration`: its nanoseconds (a `u128`).
        if method == "as_nanos" && m.args.is_empty() && self.ty_of(&m.receiver, &env) == Some(Ty::Ext("Duration")) {
            return Some(self.expr(
                &m.receiver,
                env,
                None,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| k(fx, env, Val { t: v.t.clone(), ty: Ty::Ext("U128") })),
            ));
        }
        // A method of a value of the core crate (`Instant::checked_add`): an
        // opaque function of the unit (`Unit::extern_opaque`, by the type's
        // path and the method's name), the receiver its first argument.
        if let Some(Ty::Ext(tn)) = self.ty_of(&m.receiver, &env)
            && tn != "U128"
            && let Some(o) = self.cx.unit.extern_opaque.iter().find(|o| o.path == format!("preemptive_threads::{tn}::{method}"))
        {
            return Some(self.extern_opaque_method(m, o, env, k));
        }
        // `x.to_le_bytes()` of an integer: its bytes, least significant
        // first.
        if method == "to_le_bytes"
            && m.args.is_empty()
            && let Some(t) = self.ty_of(&m.receiver, &env).map(|t| self.deref(&t))
            && matches!(t, Ty::U64 | Ty::I64 | Ty::U32 | Ty::I32)
        {
            return Some(self.expr(
                &m.receiver,
                env,
                Some(t),
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                    // The width of the value's type, as translated.
                    let w = match v.ty {
                        Ty::U64 | Ty::I64 => 64,
                        Ty::U32 | Ty::I32 => 32,
                        _ => return err(m.span(), fx.file(), "`to_le_bytes` of a `u64`, `i64`, `u32` or `i32`"),
                    };
                    k(fx, env, Val { t: format!("Rust.leBytes{w} {}", v.p()), ty: Ty::Vec(Box::new(Ty::U8)) })
                }),
            ));
        }
        // `d.copy_from_slice(b)` for a mutable byte slice `d` of the memory
        // and a byte list `b`: `b`'s bytes written at `d` (a panic unless the
        // lengths are equal).
        if method == "copy_from_slice"
            && let [a] = m.args.iter().collect::<Vec<_>>()[..]
            && matches!(self.ty_of(&m.receiver, &env), Some(Ty::Slice(true)))
        {
            let recv: &'a Expr = &m.receiver;
            return Some(self.expr(
                recv,
                env,
                None,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, d: Val| {
                    let k = k.clone();
                    let d = d.clone();
                    fx.expr(
                        a,
                        env,
                        None,
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, b: Val| {
                            if fx.deref(&b.ty) != Ty::Vec(Box::new(Ty::U8)) {
                                return err(m.span(), fx.file(), "`copy_from_slice` of a byte list only");
                            }
                            let st = fx.st(&env)?;
                            let op = format!("Rust.copyFromList {st}.mem {} {}", d.p(), b.p());
                            fx.write_mem(op, env, k.clone())
                        }),
                    )
                }),
            ));
        }
        // `s.rsplit(c).next()` for a string `s` and an ASCII `c`: the part
        // after the last `c` (all of `s` without one); never `None`.
        if method == "next"
            && m.args.is_empty()
            && let Expr::MethodCall(rs) = &*m.receiver
            && rs.method == "rsplit"
            && let [a] = rs.args.iter().collect::<Vec<_>>()[..]
            && self.ty_of(&rs.receiver, &env) == Some(Ty::Str)
        {
            return Some((|| {
                let c = ascii_char(a, f)?;
                self.expr(
                    &rs.receiver,
                    env,
                    None,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, s: Val| {
                        let t = format!("Option.some (Rust.strAfterLast {} {c})", s.p());
                        k(fx, env, Val { t, ty: Ty::Option(Box::new(Ty::Str)) })
                    }),
                )
            })());
        }
        None
    }

    /// The type of a method chain of `os_method_call`.
    pub(super) fn os_chain_ty(&self, m: &syn::ExprMethodCall, env: &Env) -> Option<Ty> {
        if !self.os() {
            return None;
        }
        if m.method == "to_le_bytes" && m.args.is_empty() {
            return Some(Ty::Vec(Box::new(Ty::U8)));
        }
        if m.method == "as_nanos" && m.args.is_empty() {
            return Some(Ty::Ext("U128"));
        }
        if let Some(Ty::Ext(tn)) = self.ty_of(&m.receiver, env)
            && let Some(o) = self.cx.unit.extern_opaque.iter().find(|o| o.path == format!("preemptive_threads::{tn}::{}", m.method))
            && let Ok(sig) = syn::parse_str::<syn::Signature>(o.sig)
            && let ReturnType::Type(_, t) = &sig.output
        {
            return self.cx.ty(t, None).ok();
        }
        if m.method == "next"
            && let Expr::MethodCall(rs) = &*m.receiver
            && rs.method == "rsplit"
            && self.ty_of(&rs.receiver, env) == Some(Ty::Str)
        {
            return Some(Ty::Option(Box::new(Ty::Str)));
        }
        None
    }
}

/// A value type a shared reference to which is the value (in the `os`
/// crate).
fn ref_value(t: &Ty) -> bool {
    match t {
        Ty::Str | Ty::Adt(_) | Ty::Owned(_) | Ty::U64 | Ty::U32 | Ty::U8 | Ty::I64 | Ty::I32 | Ty::Bool => true,
        Ty::Vec(e) => !has_arc(e),
        Ty::Tuple(ts) => ts.iter().all(ref_value),
        Ty::Option(a) => ref_value(a),
        _ => false,
    }
}

impl<'a> Fcx<'a> {
    /// `&e` of a value: `None` unless `e` is a variable or a temporary of a
    /// value type (`ref_value`).
    pub(super) fn os_ref(&mut self, r: &'a syn::ExprReference, env: Env, exp: Option<Ty>, k: K<'a>) -> Option<R<String>> {
        if !self.os() {
            return None;
        }
        // `&[a, b, ..]` where a `&[u8]` is expected: the bytes placed in the
        // memory, as a byte list borrowed as a slice is.
        if let Expr::Array(_) = &*r.expr
            && matches!(exp, Some(Ty::Slice(false)))
            && r.mutability.is_none()
        {
            return Some(self.os_list_expr(
                &r.expr,
                env,
                Some(Ty::Vec(Box::new(Ty::U8))),
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                    if v.ty != Ty::Vec(Box::new(Ty::U8)) {
                        return err(r.span(), fx.file(), "an array of bytes where a byte slice is expected");
                    }
                    fx.place_bytes(v, env, k.clone())
                }),
            ));
        }
        // `&g` for the guard of a locked `static` (`alloc_pid(&t)`): its
        // contents, borrowed.
        if let Expr::Path(_) = &*r.expr
            && r.mutability.is_none()
            && let Some(i) = env.find(&path_string(&r.expr).unwrap_or_default())
            && let Ty::SGuard(sn) = &env.vars[i].ty
        {
            let ty = self.deref(&env.vars[i].ty);
            let sn = sn.clone();
            return Some((|| {
                let st = self.st(&env)?;
                k(self, env, Val { t: format!("{st}.{sn}"), ty })
            })());
        }
        let t = self.ty_of(&r.expr, &env)?;
        if !ref_value(&self.deref(&t)) {
            return None;
        }
        match &*r.expr {
            Expr::Path(_) => Some(self.borrow(&r.expr, env, exp, k)),
            Expr::Index(_) => Some(self.expr(&r.expr, env, exp, k)),
            Expr::MethodCall(_) | Expr::Call(_) if !owns(&t) => Some(self.expr(&r.expr, env, exp, k)),
            _ => None,
        }
    }
}

/// The value a closure parameter of type `t` borrows: an `Arc` is its
/// object's address.
fn borrowed(t: &Ty) -> Ty {
    match t {
        Ty::Arc(o) => Ty::Obj(o.clone()),
        Ty::Option(a) => match &**a {
            Ty::Arc(o) => Ty::Option(Box::new(Ty::Obj(o.clone()))),
            _ => t.clone(),
        },
        Ty::Result(a, e) => Ty::Result(Box::new(borrowed(a)), e.clone()),
        t => t.clone(),
    }
}

impl<'a> Fcx<'a> {
    /// A closure of one parameter of type `t`, called once at most, right
    /// away (the argument of an `Option`/`Result` combinator): `fun x st =>
    /// body`, with the state as a parameter. Its parameter is a name or
    /// `_`; a value it owns (`t` with an opaque drop) is dropped when the
    /// body ends, as Rust drops a closure's parameter. The body may read
    /// what the closure captures, not assign it, and may not `return`, use
    /// `?`, loop, lock or define a closure.
    pub(super) fn os_closure(&mut self, cl: &'a syn::ExprClosure, t: &Ty, env: &Env, exp: Option<Ty>) -> R<(String, Ty)> {
        let f = self.file();
        if cl.lifetimes.is_some() || cl.constness.is_some() || cl.asyncness.is_some() || !matches!(cl.output, ReturnType::Default) {
            return err(cl.span(), f, "unsupported closure");
        }
        let [p] = cl.inputs.iter().collect::<Vec<_>>()[..] else { return err(cl.span(), f, "a closure of one parameter") };
        if env.vars.iter().any(|v| matches!(v.ty, Ty::Guard(_) | Ty::FGuard(..))) {
            return err(cl.span(), f, "a closure while a lock is held");
        }
        struct V(Option<Span>);
        impl<'ast> syn::visit::Visit<'ast> for V {
            fn visit_expr(&mut self, e: &'ast Expr) {
                match e {
                    Expr::Return(_) | Expr::Try(_) | Expr::ForLoop(_) | Expr::Loop(_) | Expr::While(_) | Expr::Closure(_)
                    | Expr::Assign(_) | Expr::Break(_) | Expr::Continue(_) => self.0 = Some(e.span()),
                    Expr::Binary(b) if is_compound_assign(&b.op) => self.0 = Some(e.span()),
                    Expr::MethodCall(m) if m.method == "lock" && !matches!(&*m.receiver, Expr::Field(_)) => self.0 = Some(e.span()),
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
        for v in &mut env2.vars {
            v.owned = false;
        }
        let x = self.fresh("x");
        match p {
            Pat::Wild(_) => {}
            Pat::Ident(pi) if pi.by_ref.is_none() && pi.subpat.is_none() && pi.mutability.is_none() => {
                let mut v = Var::new(pi.ident.to_string(), x.clone(), borrowed(t));
                v.owned = false;
                env2.vars.push(v);
            }
            _ => return err(p.span(), f, "a closure parameter must be a name or `_`"),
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
        let body = self.expr(&cl.body, env2.clone(), exp, fin)?;
        let rt = rty.borrow().clone().unwrap_or(Ty::Infer);
        if has_arc(&rt) && !matches!(rt, Ty::Arc(_) | Ty::Result(..)) {
            return err(cl.span(), f, "a closure returning a value that owns an `Arc`");
        }
        // The parameter's value, if owned, is dropped after the body.
        let body = if owns(t) {
            let r = self.fresh("r");
            let mut denv = env2;
            denv.st = Some(format!("{r}.2"));
            let d = match self.glue_drop_val(&x, t, denv.clone()) {
                Some(d) => Some(d),
                None => self.opaque_drop_val(&x, t, denv),
            };
            match d {
                Some(d) => {
                    let (pre, denv, post) = d?;
                    let st2 = denv.st.clone().expect("state");
                    format!("Rust.bind ({body}) (fun {r} =>\n{pre}.ok ({r}.1, {st2}){post})")
                }
                None => return err(p.span(), f, "a closure parameter that owns a value without an opaque drop"),
            }
        } else {
            body
        };
        Ok((format!("(fun ({x} : {}) ({st} : St) =>\n{})", self.cx.lean_ty(t), indent(&body)), rt))
    }

    /// `Option`/`Result` combinators with a closure that may use the state.
    pub(super) fn os_combinator(&mut self, m: &'a syn::ExprMethodCall, r: Val, env: Env, k: K<'a>) -> Option<R<String>> {
        let f = self.file();
        let method = m.method.to_string();
        let args: Vec<&'a Expr> = m.args.iter().collect();
        let (helper, ty): (&str, Ty) = match (&r.ty, method.as_str(), args.as_slice()) {
            (Ty::Result(a, e), "map", [Expr::Closure(cl)]) => {
                return Some((|| {
                    // A pure closure (a tuple pattern: `|(abs, _)| abs`).
                    if !owns(a)
                        && matches!(cl.inputs.iter().collect::<Vec<_>>()[..], [Pat::Tuple(_)])
                    {
                        let (term, rty) = self.pure_closure(cl, a, &env)?;
                        if rty == Ty::Infer || has_arc(&rty) {
                            return err(m.span(), f, "`map` to an unsupported type");
                        }
                        let t = format!("Rust.mapRes {} {}", paren(&term), r.p());
                        return k(self, env, Val { t, ty: Ty::Result(Box::new(rty), e.clone()) });
                    }
                    let want = match self.os_exp.take() {
                        Some(Ty::Result(b, _)) => Some(*b),
                        _ => None,
                    };
                    let (term, rty) = self.os_closure(cl, a, &env, want)?;
                    if rty == Ty::Infer {
                        return err(m.span(), f, "`map` to an unsupported type");
                    }
                    let st = self.st(&env)?;
                    let op = format!("Rust.mapResM {} {} {st}", paren(&term), r.p());
                    self.stateful_call(op, Ty::Result(Box::new(rty), e.clone()), m.span(), env, k)
                })());
            }
            (Ty::Result(a, e), "and_then", [Expr::Closure(cl)]) => {
                return Some((|| {
                    let (term, rty) = self.os_closure(cl, a, &env, None)?;
                    let Ty::Result(b, e2) = &rty else { return err(m.span(), f, "`and_then` with a closure returning a `Result`") };
                    if **e2 != **e {
                        return err(m.span(), f, "`and_then` with another error type");
                    }
                    let ty = Ty::Result(b.clone(), e.clone());
                    let st = self.st(&env)?;
                    let op = format!("Rust.andThenM {} {} {st}", paren(&term), r.p());
                    self.stateful_call(op, ty, m.span(), env, k)
                })());
            }
            (Ty::Option(a), "is_some_and", [Expr::Closure(_)]) => ("Rust.isSomeAndM", Ty::Fn(vec![(**a).clone()], Box::new(Ty::Bool))),
            (Ty::Result(a, _), "is_ok_and", [Expr::Closure(cl)]) if !owns(a) => {
                let _ = cl;
                ("Rust.isOkAndM", Ty::Fn(vec![(**a).clone()], Box::new(Ty::Bool)))
            }
            _ => return None,
        };
        let Expr::Closure(cl) = args[0] else { unreachable!() };
        let Ty::Fn(ps, _) = ty else { unreachable!() };
        Some((|| {
            if matches!(r.ty, Ty::Result(_, ref e) if owns(e)) {
                return err(m.span(), f, "an error that owns an `Arc`");
            }
            let (term, rty) = self.os_closure(cl, &ps[0], &env, Some(Ty::Bool))?;
            if rty != Ty::Bool {
                return err(m.span(), f, "a predicate");
            }
            let st = self.st(&env)?;
            let op = format!("{helper} {} {} {st}", paren(&term), r.p());
            self.stateful_call(op, Ty::Bool, m.span(), env, k)
        })())
    }
}

/// `None`.
fn is_none_pat(p: &Pat) -> bool {
    match p {
        Pat::Ident(pi) => pi.ident == "None" && pi.subpat.is_none() && pi.by_ref.is_none(),
        Pat::Path(pp) => pp.path.is_ident("None"),
        _ => false,
    }
}

/// `Ok(p)`, `Err(p)` or `Some(p)` with `p` a name or `_`: the constructor
/// and `p`.
fn ctor_pat(p: &Pat) -> Option<(String, &Pat)> {
    let Pat::TupleStruct(ts) = p else { return None };
    if ts.path.segments.len() != 1 || ts.elems.len() != 1 {
        return None;
    }
    let c = ts.path.segments[0].ident.to_string();
    let inner = &ts.elems[0];
    let simple = match inner {
        Pat::Wild(_) => true,
        Pat::Ident(pi) => pi.by_ref.is_none() && pi.subpat.is_none() && pi.mutability.is_none(),
        _ => false,
    };
    (simple && matches!(c.as_str(), "Ok" | "Err" | "Some")).then_some((c, inner))
}

impl<'a> Fcx<'a> {
    /// A `match` on an `Option` or a `Result` with guards (in the `os`
    /// crate). A guarded arm `C(x) if g => a` must be followed by an arm
    /// `C(y) => b` of the same constructor (`x`, `y` names or `_`), which
    /// takes every value the guard refuses: together they are one arm `C v
    /// => if g then a else b`, `x` and `y` both standing for `v`. The guard
    /// must be pure; it reads `x` by reference, so nothing is moved when it
    /// fails.
    pub(super) fn guarded_match(&mut self, arms: &'a [syn::Arm], s: Val, env: Env, exp: Option<Ty>, k: K<'a>) -> R<String> {
        let f = self.file();
        let mark = env.vars.len();
        let mut out = String::new();
        let mut i = 0;
        let arm_k = |k: K<'a>| -> K<'a> {
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                let k = k.clone();
                fx.drop_scope(env, mark, Box::new(move |fx, env| k(fx, env, v)))
            })
        };
        while i < arms.len() {
            let arm = &arms[i];
            let Pat::Guard(pg) = &arm.pat else {
                let mut env2 = env.clone();
                self.check_discard(&arm.pat, &s.ty)?;
                let pat = self.pattern(&arm.pat, &s.ty, &mut env2)?;
                let body = self.expr(&arm.body, env2, exp.clone(), arm_k(k.clone()))?;
                let _ = write!(out, "\n| {pat} =>\n{}", indent(&body));
                i += 1;
                continue;
            };
            // `None if g => a` followed by `None => b`: one arm `.none => if g
            // then a else b` (process creation's `wait_child`).
            if is_none_pat(&pg.pat) && matches!(s.ty, Ty::Option(_)) {
                let Some(next) = arms.get(i + 1).filter(|a| is_none_pat(&a.pat)) else {
                    return err(arm.span(), f, "a guarded arm must be followed by an arm of the same constructor");
                };
                let mut genv = env.clone();
                for x in genv.vars.iter_mut().skip(mark) {
                    x.owned = false;
                }
                let Some(gv) = self.pure(&pg.guard, &genv, Some(Ty::Bool)) else {
                    return err(pg.guard.span(), f, "a match guard must be pure");
                };
                if gv.ty != Ty::Bool {
                    return err(pg.guard.span(), f, "a `bool` guard");
                }
                let a = self.expr(&arm.body, env.clone(), exp.clone(), arm_k(k.clone()))?;
                let b = self.expr(&next.body, env.clone(), exp.clone(), arm_k(k.clone()))?;
                let _ = write!(
                    out,
                    "\n| .none =>\n{}",
                    indent(&format!("(if {} = true then\n{}\nelse\n{})", paren(&gv.t), indent(&a), indent(&b)))
                );
                i += 2;
                continue;
            }
            let Some((c, p1)) = ctor_pat(&pg.pat) else {
                return err(arm.pat.span(), f, "a guarded arm `Ok(x)`, `Err(x)` or `Some(x)` (`x` a name or `_`)");
            };
            let next = arms.get(i + 1).and_then(|a| ctor_pat(&a.pat).map(|(c2, p2)| (a, c2, p2)));
            let Some((next, c2, p2)) = next else {
                return err(arm.span(), f, "a guarded arm must be followed by an arm of the same constructor");
            };
            if c2 != c {
                return err(next.span(), f, "a guarded arm must be followed by an arm of the same constructor");
            }
            let (ctor, inner_ty) = match (c.as_str(), &s.ty) {
                ("Ok", Ty::Result(a, _)) => (".ok", (**a).clone()),
                ("Err", Ty::Result(_, b)) => (".err", (**b).clone()),
                ("Some", Ty::Option(a)) => (".some", (**a).clone()),
                _ => return err(arm.span(), f, "a constructor of another type"),
            };
            let v = self.fresh("v");
            let bind = |p: &Pat, env: &Env| -> Env {
                let mut e = env.clone();
                if let Pat::Ident(pi) = p {
                    e.vars.push(Var::new(pi.ident.to_string(), v.clone(), inner_ty.clone()));
                }
                e
            };
            for p in [p1, p2] {
                if matches!(p, Pat::Wild(_)) && owns(&inner_ty) {
                    return err(p.span(), f, "a pattern that drops an `Arc`");
                }
            }
            let env_a = bind(p1, &env);
            let mut genv = env_a.clone();
            for x in genv.vars.iter_mut().skip(mark) {
                x.owned = false;
            }
            let Some(gv) = self.pure(&pg.guard, &genv, Some(Ty::Bool)) else {
                return err(pg.guard.span(), f, "a match guard must be pure");
            };
            if gv.ty != Ty::Bool {
                return err(pg.guard.span(), f, "a `bool` guard");
            }
            let a = self.expr(&arm.body, env_a, exp.clone(), arm_k(k.clone()))?;
            let b = self.expr(&next.body, bind(p2, &env), exp.clone(), arm_k(k.clone()))?;
            let _ = write!(
                out,
                "\n| {ctor} {v} =>\n{}",
                indent(&format!("(if {} = true then\n{}\nelse\n{})", paren(&gv.t), indent(&a), indent(&b)))
            );
            i += 2;
        }
        Ok(format!("(match {} with{out})", s.p()))
    }
}

impl<'a> Fcx<'a> {
    /// `vec![0u8; n]`: a byte buffer on the heap (`Rust.heapBuf`), `n`
    /// zero bytes of the memory at an address the run gives (`St.bufs`):
    /// a mutable byte slice. Any other `vec![x; n]` is refused.
    pub(super) fn os_vec_repeat(&mut self, m: &'a syn::Macro, x: &'a Expr, n: &'a Expr, env: Env, k: K<'a>) -> R<String> {
        let f = self.file();
        if !zero_u8(x) {
            return err(m.span(), f, "`vec![x; n]` other than `vec![0u8; n]`");
        }
        self.expr(
            n,
            env,
            Some(Ty::U64),
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, n: Val| {
                if n.ty != Ty::U64 {
                    return err(m.span(), fx.file(), "a `usize` length");
                }
                let st = fx.st(&env)?;
                let op = format!("Rust.heapBuf {st}.mem {st}.bufs {}", n.p());
                let k = k.clone();
                fx.bind(
                    op,
                    Ty::Infer,
                    env,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, t: Val| {
                        let k = k.clone();
                        let st = fx.st(&env)?;
                        fx.let_("st", &format!("{{ {st} with mem := {}.2.1, bufs := {}.2.2 }}", t.t, t.t), move |fx, st2| {
                            let mut env = env;
                            env.st = Some(st2);
                            k(fx, env, Val { t: format!("{}.1", t.t), ty: Ty::Slice(true) })
                        })
                    }),
                )
            }),
        )
    }
}

impl<'a> Fcx<'a> {
    /// A byte list (`Vec<u8>`, a string) where a `&[u8]` is expected: its
    /// bytes placed in the memory at the address the run gives the next
    /// buffer (`Rust.placeBytes`, `St.bufs`: a `Vec`'s heap buffer, or a
    /// temporary array on the stack), as a byte slice.
    pub(super) fn os_place(&mut self, e: &'a Expr, env: &Env, exp: &Option<Ty>, k: K<'a>) -> Option<R<String>> {
        if !self.os() || !matches!(exp, Some(Ty::Slice(false))) {
            return None;
        }
        let t = self.ty_of(e, env).map(|t| self.deref(&t));
        if !matches!(t, Some(Ty::Str)) && t != Some(Ty::Vec(Box::new(Ty::U8))) {
            return None;
        }
        Some(self.expr(e, env.clone(), None, Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| fx.place_bytes(v, env, k.clone()))))
    }

    /// The byte list `v` placed in the memory at the address the run gives
    /// the next buffer (`Rust.placeBytes`), as a byte slice.
    fn place_bytes(&mut self, v: Val, env: Env, k: K<'a>) -> R<String> {
        let st = self.st(&env)?;
        let op = format!("Rust.placeBytes {st}.mem {st}.bufs {}", v.p());
        self.bind(
            op,
            Ty::Infer,
            env,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, t: Val| {
                let k = k.clone();
                let st = fx.st(&env)?;
                fx.let_("st", &format!("{{ {st} with mem := {}.2.1, bufs := {}.2.2 }}", t.t, t.t), move |fx, st2| {
                    let mut env = env;
                    env.st = Some(st2);
                    k(fx, env, Val { t: format!("{}.1", t.t), ty: Ty::Slice(false) })
                })
            }),
        )
    }

    /// Casts of the system call layer: between the integer types, of a
    /// `bool`, and of an enum with explicit discriminants.
    pub(super) fn os_cast(&mut self, c: &'a syn::ExprCast, env: Env, k: K<'a>) -> Option<R<String>> {
        if !self.os() {
            return None;
        }
        let to = self.cx.ty(&c.ty, self.self_ty).ok()?;
        let from = self.ty_of(&c.expr, &env).map(|t| self.deref(&t))?;
        // An enum of unit variants with discriminants: a `match`.
        if let Ty::Adt(en) = &from
            && let Some(vs) = self.cx.enums.get(en)
            && matches!(to, Ty::U8 | Ty::U32 | Ty::U64)
        {
            let vs = vs.clone();
            let en = en.clone();
            return Some((|| {
                let lt = self.cx.lean_ty(&to);
                let mut arms = Vec::new();
                for v in &vs {
                    let Some(d) = self.cx.discr.get(&format!("{en}::{v}")) else {
                        return err(c.span(), self.file(), "a cast of an enum without explicit discriminants");
                    };
                    arms.push(format!("| .{} => ({d} : {lt})", lean_ident(v)));
                }
                self.expr(
                    &c.expr,
                    env,
                    None,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                        k(fx, env, Val { t: format!("(match {} with {})", v.p(), arms.join(" ")), ty: to.clone() })
                    }),
                )
            })());
        }
        let f = match (&from, &to) {
            (Ty::U64 | Ty::I64, Ty::I32 | Ty::U32) => "Rust.trunc32",
            (Ty::U32, Ty::I64) => "UInt32.toUInt64",
            (Ty::U32, Ty::I32) | (Ty::I32, Ty::U32) | (Ty::I32, Ty::I32) => "",
            (Ty::I32, Ty::U64) => "Rust.sext32",
            (Ty::U32, Ty::U8) => "Rust.trunc8of32",
            (Ty::U8, Ty::U32) => "Rust.u8ToU32",
            (Ty::Bool, Ty::U32) => "Rust.boolToU32",
            (Ty::Bool, Ty::U64 | Ty::I64) => "Rust.boolToU64",
            (Ty::Ext("U128"), Ty::U64 | Ty::I64) => "UInt64.ofNat",
            _ => return None,
        };
        let from2 = from.clone();
        Some(self.expr(
            &c.expr,
            env,
            Some(from2),
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                if fx.deref(&v.ty) != from {
                    return err(c.span(), fx.file(), "unsupported cast");
                }
                let t = if f.is_empty() { v.t.clone() } else { format!("{f} {}", v.p()) };
                k(fx, env, Val { t, ty: to.clone() })
            }),
        ))
    }
}

impl<'a> Fcx<'a> {
    /// `x.f.lock()` for a lock field `f` of an object `x`: `x`, the
    /// state's field, the guarded type.
    fn lock_temp(&self, e: &'a Expr, env: &Env) -> Option<(&'a Expr, String, Ty)> {
        let Expr::MethodCall(l) = e else { return None };
        if l.method != "lock" || !l.args.is_empty() {
            return None;
        }
        let Expr::Field(fe) = &*l.receiver else { return None };
        let Some(Ty::Obj(o) | Ty::Arc(o)) = self.ty_of(&fe.base, env) else { return None };
        let Ok((fname, Ty::Lock(inner))) = self.object_field(&o, &fe.member) else { return None };
        Some((&fe.base, format!("{o}_{fname}"), *inner))
    }

    /// A method called on a lock guard that is a temporary (`p.files.lock()
    /// .insert(f)`): with `&mut self`, on the field's value, which is written
    /// back (the guard writes it back at the end of the statement); `clone`
    /// of a struct with an opaque drop, through `clone_T`.
    fn lock_temp_method(&mut self, m: &'a syn::ExprMethodCall, env: Env, k: K<'a>) -> Option<R<String>> {
        let (base, field, inner) = self.lock_temp(&m.receiver, &env)?;
        let f = self.file();
        let method = m.method.to_string();
        if method == "clone" && m.args.is_empty() {
            let Ty::Owned(n) = &inner else { return None };
            let n = n.clone();
            return Some(self.borrow(
                base,
                env,
                None,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, b: Val| {
                    let pname = format!("clone_{n}");
                    fx.use_opaque(&pname, format!("{n} → St → Rust.Out ({n} × St)"));
                    let st = fx.st(&env)?;
                    let op = format!("{pname} ({st}.{field} {}) {st}", b.p());
                    fx.stateful_call(op, Ty::Owned(n.clone()), m.span(), env, k.clone())
                }),
            ));
        }
        // `x.f.lock().take()` of an `Option` field holding a struct with drop
        // glue (`p.mm.lock().take()`): the value, owned (dropped through its
        // glue), and the field left `None`.
        if method == "take"
            && m.args.is_empty()
            && let Ty::Option(a) = &inner
            && let Ty::Adt(n) = &**a
            && self.cx.glues.contains_key(n)
        {
            let n = n.clone();
            return Some(self.borrow(
                base,
                env,
                None,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, b: Val| {
                    let st = fx.st(&env)?;
                    let old = format!("({st}.{field} {})", b.p());
                    let new = format!("{{ {st} with {field} := Rust.Field.set {st}.{field} {} Option.none }}", b.p());
                    let k = k.clone();
                    let ty = Ty::Option(Box::new(Ty::Glue(n.clone())));
                    fx.let_("v", &old, move |fx, v| {
                        let k = k.clone();
                        let ty = ty.clone();
                        fx.let_("st", &new, move |fx, st2| {
                            let mut env = env;
                            env.st = Some(st2);
                            k(fx, env, Val { t: v, ty })
                        })
                    })
                }),
            ));
        }
        let (Ty::Adt(s) | Ty::Owned(s)) = &inner else { return None };
        let key = format!("{s}::{method}");
        let sig = self.cx.fns.get(&key).cloned()?;
        if sig.recv != Recv::Mut {
            return None;
        }
        Some((|| {
            if !sig.opaque {
                return err(m.span(), f, "a translated `&mut self` method on a lock guard");
            }
            if m.args.len() != sig.params.len() {
                return err(m.span(), f, "wrong number of arguments");
            }
            for (n, t) in &sig.opaques {
                self.use_opaque(n, t.clone());
            }
            let args: Vec<&'a Expr> = m.args.iter().collect();
            let params = sig.params.clone();
            self.borrow(
                base,
                env,
                None,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, b: Val| {
                    let sig = sig.clone();
                    let field = field.clone();
                    let k = k.clone();
                    fx.call_args(
                        args.clone(),
                        &params,
                        env,
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                            let st = fx.st(&env)?;
                            let mut a = vec![format!("({st}.{field} {})", b.p())];
                            a.extend(vs.iter().map(|v| v.p()));
                            a.push(st.clone());
                            let op = format!("{} {}", sig.lean, a.join(" "));
                            let field = field.clone();
                            let b = b.clone();
                            let k = k.clone();
                            let ret = sig.ret.clone();
                            fx.bind(
                                op,
                                Ty::Infer,
                                env,
                                Rc::new(move |fx: &mut Fcx<'a>, env: Env, r: Val| {
                                    let st = fx.st(&env)?;
                                    let new = format!("{{ {}.2.2 with {field} := Rust.Field.set {}.2.2.{field} {} {}.2.1 }}", r.t, r.t, b.p(), r.t);
                                    let res = Val { t: format!("{}.1", r.t), ty: ret.clone() };
                                    let _ = st;
                                    let k = k.clone();
                                    fx.let_("st", &new, move |fx, st2| {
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
        })())
    }
}

impl<'s> Cx<'s> {
    /// An inline module of constants (`pub mod nr { pub const EXIT: u64 =
    /// 0; .. }`, in the `os` crate): each constant `m.C`, named by its path.
    pub(super) fn inline_mod(&mut self, md: &syn::ItemMod, out: &mut String) -> R<()> {
        let f = self.file().to_string();
        check_attrs(&md.attrs, &f)?;
        let Some((_, items)) = &md.content else { return err(md.span(), &f, "a module without a body") };
        let mname = md.ident.to_string();
        for it in items {
            let Item::Const(c) = it else { return err(it.span(), &f, "an inline module of constants only") };
            check_attrs(&c.attrs, &f)?;
            let ty = self.ty(&c.ty, None)?;
            let v = self.const_val(&c.expr, Some(&ty))?.0;
            let name = c.ident.to_string();
            let lean = format!("{mname}.{}", lean_ident(&name));
            let (a, b) = (line_of(c.const_token.span), line_of(c.semi_token.span));
            let _ = writeln!(out, "/-- {}: `const {mname}::{name}`. -/", self.lines(a, b));
            let _ = writeln!(out, "def {lean} (c : Ctx) : {} := {v}\n", self.lean_ty(&ty));
            // Named in full: a local may have the module's name (`flags`).
            self.mod_consts.insert(format!("{}::{mname}::{name}", self.module), (format!("({}.{lean} c)", self.unit.namespace), ty));
        }
        Ok(())
    }
}

impl<'a> Fcx<'a> {
    /// A constant of an inline module named by `segs` (`nr::EXIT`, or a
    /// name a `use` in the function imports): its term and type.
    pub(super) fn mod_const(&self, segs: &[String], env: &Env) -> Option<(String, Ty)> {
        if !self.os() || segs.is_empty() || (segs.len() == 1 && env.find(&segs[0]).is_some()) {
            return None;
        }
        let path = segs.join("::");
        let full = match self.local_imports.get(&segs[0]) {
            Some(fp) if segs.len() == 1 => fp.clone(),
            _ => self.cx.resolve(&path),
        };
        self.cx.mod_consts.get(&full).cloned()
    }
}

impl<'a> Fcx<'a> {
    /// `*x.f.lock() = v` for a lock field `f` of an object `x` holding a
    /// value that owns nothing (a `String`): the field set to `v`.
    pub(super) fn os_assign(&mut self, left: &'a Expr, right: &'a Expr, env: Env, k: K<'a>) -> Option<R<String>> {
        if !self.os() {
            return None;
        }
        // `x = v` for a local `x` that owns a value with an opaque drop: the
        // old value, if `x` still owns it, is dropped (after `v` is
        // evaluated, as Rust does); `x` owns `v` then.
        if let Expr::Path(_) = left
            && let Some(i) = env.find(&path_string(left).unwrap_or_default())
            && owns(&env.vars[i].ty)
            && (self.drops_opaquely(&env.vars[i].ty) || self.drops_with_glue(&env.vars[i].ty))
        {
            let ty = env.vars[i].ty.clone();
            return Some(self.expr(
                right,
                env,
                Some(ty.clone()),
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                    if fx.deref(&v.ty) != ty {
                        return err(right.span(), fx.file(), "a value of another type");
                    }
                    let k = k.clone();
                    let set = move |fx: &mut Fcx<'a>, env: Env| -> R<String> {
                        let base = env.vars[i].rust.clone();
                        fx.let_(&base, &v.t, move |fx, x| {
                            let mut env = env;
                            env.vars[i].lean = x;
                            env.vars[i].owned = true;
                            k(fx, env, Val::unit())
                        })
                    };
                    if env.vars[i].owned {
                        let old = env.vars[i].lean.clone();
                        let ty = env.vars[i].ty.clone();
                        fx.drop_val(&old, &ty, env, set)
                    } else {
                        set(fx, env)
                    }
                }),
            ));
        }
        let Expr::Unary(u) = left else { return None };
        if !matches!(u.op, UnOp::Deref(_)) {
            return None;
        }
        // `*g = v` for the guard `g` of an object field's lock or a
        // `static`'s: the guarded value set (the old one owns nothing).
        if let Expr::Path(_) = &*u.expr
            && let Some(i) = env.find(&path_string(&u.expr).unwrap_or_default())
            && matches!(env.vars[i].ty, Ty::FGuard(..) | Ty::SGuard(_))
        {
            let inner = self.deref(&env.vars[i].ty);
            return Some((|| {
                if has_arc(&inner) || self.drops_opaquely(&inner) {
                    return err(left.span(), self.file(), "an assignment through a lock guard of a value that owns something");
                }
                let inner2 = inner.clone();
                self.expr(
                    right,
                    env,
                    Some(inner.clone()),
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                        if fx.deref(&v.ty) != inner2 {
                            return err(right.span(), fx.file(), "a value of another type");
                        }
                        let place = Place { var: i, steps: vec![], ty: inner2.clone() };
                        fx.write_place(&place, v.t.clone(), env, k.clone())
                    }),
                )
            })());
        }
        let (base, field, inner) = self.lock_temp(&u.expr, &env)?;
        Some((|| {
            if has_arc(&inner) {
                return err(left.span(), self.file(), "an assignment through a lock guard of a value that owns an `Arc`");
            }
            let inner2 = inner.clone();
            self.expr(
                right,
                env,
                Some(inner.clone()),
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                    if fx.deref(&v.ty) != inner2 {
                        return err(right.span(), fx.file(), "a value of another type");
                    }
                    let field = field.clone();
                    let k = k.clone();
                    fx.borrow(
                        base,
                        env,
                        None,
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, b: Val| {
                            let st = fx.st(&env)?;
                            let new = format!("{{ {st} with {field} := Rust.Field.set {st}.{field} {} {} }}", b.p(), v.p());
                            let k = k.clone();
                            fx.let_("st", &new, move |fx, st2| {
                                let mut env = env;
                                env.st = Some(st2);
                                k(fx, env, Val::unit())
                            })
                        }),
                    )
                }),
            )
        })())
    }
}

impl<'a> Fcx<'a> {
    /// `matches!(e, p)` for a pattern that binds no name: whether `e`'s
    /// value (borrowed) matches `p`.
    pub(super) fn os_matches(&mut self, m: &'a syn::Macro, e: &'a Expr, p: &'a Pat, env: Env, k: K<'a>) -> R<String> {
        self.borrow(
            e,
            env,
            None,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                let mut env2 = env.clone();
                let pat = fx.pattern(p, &v.ty, &mut env2)?;
                if env2.vars.len() != env.vars.len() {
                    return err(m.span(), fx.file(), "a `matches!` pattern that binds a name");
                }
                let t = if irrefutable_pat(p) {
                    "true".to_string()
                } else {
                    format!("(match {} with | {pat} => true | _ => false)", v.p())
                };
                k(fx, env, Val { t, ty: Ty::Bool })
            }),
        )
    }
}

/// `_` (a `matches!` that always holds).
fn irrefutable_pat(p: &Pat) -> bool {
    matches!(p, Pat::Wild(_))
}

impl<'a> Fcx<'a> {
    /// A method of a value of the core crate that is an opaque function of
    /// the unit: its signature names the receiver as its first parameter.
    fn extern_opaque_method(&mut self, m: &'a syn::ExprMethodCall, o: &'a ExternOpaque, env: Env, k: K<'a>) -> R<String> {
        let f = self.file();
        let sig: syn::Signature = syn::parse_str(o.sig).map_err(|e| format!("`{}`: {e}", o.sig))?;
        let mut ps = Vec::new();
        for a in &sig.inputs {
            let FnArg::Typed(pt) = a else { return err(m.span(), f, "an opaque function with `self`") };
            ps.push(self.cx.ty(&pt.ty, None)?);
        }
        let ret = match &sig.output {
            ReturnType::Default => Ty::Unit,
            ReturnType::Type(_, t) => self.cx.ty(t, None)?,
        };
        if m.args.len() + 1 != ps.len() {
            return err(m.span(), f, "wrong number of arguments");
        }
        let name = sig.ident.to_string();
        let mut lt: Vec<String> = ps.iter().map(|t| self.cx.lean_ty(t)).collect();
        lt.push("St".into());
        self.use_opaque(&name, format!("{} → Rust.Out ({} × St)", lt.join(" → "), self.cx.lean_ty(&ret)));
        let mut es: Vec<(&'a Expr, Option<Ty>)> = vec![(&*m.receiver, Some(ps[0].clone()))];
        es.extend(m.args.iter().zip(&ps[1..]).map(|(a, t)| (a, Some(t.clone()))));
        self.exprs(
            es,
            env,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                for (v, t) in vs.iter().zip(&ps) {
                    if fx.deref(&v.ty) != *t {
                        return err(m.span(), fx.file(), "an argument of another type");
                    }
                }
                let st = fx.st(&env)?;
                let mut a: Vec<String> = vs.iter().map(|v| v.p()).collect();
                a.push(st);
                fx.stateful_call(format!("{name} {}", a.join(" ")), ret.clone(), m.span(), env, k.clone())
            }),
        )
    }
}

impl<'a> Fcx<'a> {
    /// `x.f.lock().as_mut().ok_or(e).and_then(|v| v.m(args))` for a lock
    /// field `f` of an object `x` holding an `Option<S>` and a translated
    /// `&mut self` method `m` of `S` (`p.mm.lock()...sbrk(..)`): `e` if the
    /// field is `None`, else `m` on its value (the arguments evaluated then),
    /// which is written back into the field.
    fn lock_as_mut(&mut self, m: &'a syn::ExprMethodCall, env: Env, k: K<'a>) -> Option<R<String>> {
        if m.method != "and_then" {
            return None;
        }
        let [Expr::Closure(cl)] = m.args.iter().collect::<Vec<_>>()[..] else { return None };
        let Expr::MethodCall(okor) = &*m.receiver else { return None };
        if okor.method != "ok_or" || okor.args.len() != 1 {
            return None;
        }
        let Expr::MethodCall(asm) = &*okor.receiver else { return None };
        if asm.method != "as_mut" || !asm.args.is_empty() {
            return None;
        }
        let (base, field, inner) = self.lock_temp(&asm.receiver, &env)?;
        let Ty::Option(s) = &inner else { return None };
        let Ty::Adt(sn) = &**s else { return None };
        let f = self.file();
        let sn = sn.clone();
        Some((|| {
            let [Pat::Ident(pi)] = cl.inputs.iter().collect::<Vec<_>>()[..] else {
                return err(cl.span(), f, "a closure `|v| v.m(..)`");
            };
            let Expr::MethodCall(call) = &*cl.body else { return err(cl.body.span(), f, "a closure `|v| v.m(..)`") };
            if !matches!(&*call.receiver, Expr::Path(rp) if rp.path.is_ident(&pi.ident)) {
                return err(cl.body.span(), f, "a closure `|v| v.m(..)`");
            }
            let key = format!("{sn}::{}", call.method);
            let Some(sig) = self.cx.fns.get(&key).cloned() else { return err(call.span(), f, format!("unknown method `{key}`")) };
            if sig.recv != Recv::Mut || !sig.stateful || sig.opaque || call.args.len() != sig.params.len() {
                return err(call.span(), f, "a translated `&mut self` method using the state");
            }
            for (n, t) in &sig.opaques {
                self.use_opaque(n, t.clone());
            }
            let Some(ev) = self.pure(&okor.args[0], &env, None) else { return err(okor.args[0].span(), f, "a pure error value") };
            let ret = sig.ret.clone();
            let Ty::Result(ok, e) = &ret else { return err(call.span(), f, "a method returning a `Result`") };
            if **e != ev.ty {
                return err(okor.span(), f, "an error of another type");
            }
            let args: Vec<&'a Expr> = call.args.iter().collect();
            let params = sig.params.clone();
            let ret2 = Ty::Result(ok.clone(), e.clone());
            self.borrow(
                base,
                env,
                None,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, b: Val| {
                    let st = fx.st(&env)?;
                    let v = fx.fresh("v");
                    let sig = sig.clone();
                    let field2 = field.clone();
                    let b2 = b.clone();
                    let v2 = v.clone();
                    // The `Some` branch: the arguments, the call, the write back.
                    let some = fx.call_args(
                        args.clone(),
                        &params,
                        env.clone(),
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                            let st = fx.st(&env)?;
                            let mut a: Vec<String> = sig.opaques.iter().map(|(n, _)| n.clone()).collect();
                            a.push(v2.clone());
                            a.extend(vs.iter().map(|x| x.p()));
                            a.push(st);
                            let r = fx.fresh("r");
                            Ok(format!(
                                "Rust.bind ({} c {}) (fun {r} =>\n.ok ({r}.1, {{ {r}.2.2 with {field2} := Rust.Field.set {r}.2.2.{field2} {} (Option.some {r}.2.1) }}))",
                                sig.lean,
                                a.join(" "),
                                b2.p()
                            ))
                        }),
                    )?;
                    let op = format!(
                        "(match {st}.{field} {} with\n| .none => .ok (Rust.Result.err {}, {st})\n| .some {v} =>\n{})",
                        b.p(),
                        ev.p(),
                        indent(&some)
                    );
                    fx.stateful_call(op, ret2.clone(), m.span(), env, k.clone())
                }),
            )
        })())
    }
}

impl<'s> Cx<'s> {
    /// The records of the unit (`Unit::records`): each a structure of its
    /// listed fields, which translated code reads (values come from opaque
    /// functions; no translated code builds one).
    pub(super) fn records(&mut self, parsed: &[syn::File], out: &mut String) -> R<()> {
        let cur = self.cur;
        for r in self.unit.records {
            let found = parsed.iter().enumerate().find_map(|(fi, f)| {
                f.items.iter().find_map(|i| match i {
                    Item::Struct(s) if s.ident == r.name => Some((fi, s)),
                    _ => None,
                })
            });
            let Some((fi, s)) = found else { return Err(format!("{}: no struct `{}` for the record", self.unit.file, r.name)) };
            self.enter(fi);
            let Fields::Named(fs) = &s.fields else { return err(s.span(), self.file(), "a record must have named fields") };
            if !s.generics.params.is_empty() {
                return err(s.span(), self.file(), "a generic record");
            }
            let mut fields = Vec::new();
            for name in r.fields {
                let fld = fs
                    .named
                    .iter()
                    .find(|f| f.ident.as_ref().is_some_and(|i| i == name))
                    .ok_or_else(|| format!("{}: record `{}` has no field `{name}`", self.file(), r.name))?;
                fields.push((name.to_string(), self.record_field_ty(&fld.ty)?));
            }
            let (a, b) = (line_of(s.struct_token.span), line_of(fs.brace_token.span.close()));
            let _ = writeln!(
                out,
                "/-- {}: `struct {}`, the fields translated code reads (a record: its values come from\nfunctions that are not translated). -/",
                self.lines(a, b),
                r.name
            );
            let _ = writeln!(out, "structure {} where", r.name);
            for (n, t) in &fields {
                let _ = writeln!(out, "  {} : {}", lean_ident(n), self.lean_ty(t));
            }
            out.push('\n');
            self.structs.insert(r.name.to_string(), fields);
        }
        self.enter(cur);
        Ok(())
    }

    /// The type of a record's field: a type of the subset, a record (by
    /// the last segment of its path), an `Option` or an array of one.
    fn record_field_ty(&self, t: &Type) -> R<Ty> {
        let rec = |t: &Type| -> Option<String> {
            let Type::Path(p) = t else { return None };
            let last = p.path.segments.last()?;
            (last.arguments.is_none() && self.unit.records.iter().any(|r| last.ident == r.name)).then(|| last.ident.to_string())
        };
        if let Some(n) = rec(t) {
            return Ok(Ty::Adt(n));
        }
        if let Type::Path(p) = t
            && p.path.segments.len() == 1
            && p.path.segments[0].ident == "Option"
            && let syn::PathArguments::AngleBracketed(a) = &p.path.segments[0].arguments
            && let Some(syn::GenericArgument::Type(inner)) = a.args.first()
            && let Some(n) = rec(inner)
        {
            return Ok(Ty::Option(Box::new(Ty::Adt(n))));
        }
        if let Type::Array(a) = t
            && let Some(n) = rec(&a.elem)
        {
            return Ok(Ty::Array(Box::new(Ty::Adt(n)), self.const_expr(&a.len)?));
        }
        // `&'static str`.
        if let Type::Reference(r) = t
            && r.mutability.is_none()
            && matches!(&*r.elem, Type::Path(p) if p.path.is_ident("str"))
        {
            return Ok(Ty::Str);
        }
        self.ty(t, None)
    }
}

impl<'a> Fcx<'a> {
    /// `l[lo..hi]` (`l[..hi]`, `l[lo..]`) of a byte list (in the `os` crate):
    /// the sublist, a panic unless `lo <= hi <= l.len()` (`Rust.listSlice`).
    pub(super) fn os_list_index(&mut self, ix: &'a syn::ExprIndex, env: Env, k: K<'a>) -> Option<R<String>> {
        if !self.os() {
            return None;
        }
        let t = self.ty_of(&ix.expr, &env).map(|t| self.deref(&t))?;
        if t != Ty::Vec(Box::new(Ty::U8)) && t != Ty::Str {
            return None;
        }
        let r = range_of(&ix.index)?;
        if !matches!(r.limits, syn::RangeLimits::HalfOpen(_)) {
            return Some(err(r.span(), self.file(), "a range `lo..hi`"));
        }
        let (lo, hi): (Option<&'a Expr>, Option<&'a Expr>) = (r.start.as_deref(), r.end.as_deref());
        Some(self.borrow(
            &ix.expr,
            env,
            None,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, l: Val| {
                let mut es: Vec<(&'a Expr, Option<Ty>)> = Vec::new();
                if let Some(a) = lo {
                    es.push((a, Some(Ty::U64)));
                }
                if let Some(b) = hi {
                    es.push((b, Some(Ty::U64)));
                }
                let k = k.clone();
                let l = l.clone();
                fx.exprs(
                    es,
                    env,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                        let mut it = vs.iter();
                        let a = if lo.is_some() { it.next().expect("lo").p() } else { "(0 : UInt64)".into() };
                        let b = if hi.is_some() { it.next().expect("hi").p() } else { format!("(Rust.len {})", l.p()) };
                        fx.bind(format!("Rust.listSlice {} {a} {b}", l.p()), Ty::Vec(Box::new(Ty::U8)), env, k.clone())
                    }),
                )
            }),
        ))
    }

    /// `for x in v.iter()`, `for x in &v` and `for x in v.iter().take(n)`
    /// for a list `v` (borrowed: each element by reference, an `Arc` as its
    /// address); `for i in lo..=hi` for `usize` (`Rust.forRangeIncl`).
    pub(super) fn os_for(&mut self, fl: &'a syn::ExprForLoop, env: Env, k: K<'a>) -> Option<R<String>> {
        if !self.os() {
            return None;
        }
        let f = self.file();
        // `lo..=hi`.
        if let Some(r) = range_of(&fl.expr)
            && matches!(r.limits, syn::RangeLimits::Closed(_))
        {
            let (Some(lo), Some(hi)) = (&r.start, &r.end) else { return Some(err(r.span(), f, "a range `lo..=hi`")) };
            let body = &fl.body;
            let pat: &'a Pat = &fl.pat;
            return Some(self.exprs(
                vec![(&**lo, Some(Ty::U64)), (&**hi, Some(Ty::U64))],
                env,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                    if vs[0].ty != Ty::U64 || vs[1].ty != Ty::U64 {
                        return err(fl.span(), fx.file(), "a `usize` range");
                    }
                    let (a, b) = (vs[0].p(), vs[1].p());
                    fx.loop_common(
                        body,
                        None,
                        env,
                        None,
                        Some((pat, Ty::U64)),
                        move |_fx, sty, rty, init, lam| {
                            Ok(format!("@Rust.forRangeIncl {} {} {a} {b} {} {lam}", paren(&sty), paren(&rty), paren(&init)))
                        },
                        k.clone(),
                    )
                }),
            ));
        }
        // `for x in [a, b, ..]`, `for x in v.into_iter().chain([a, ..])` (a
        // list of values), `for x in a.iter()` for an array `a` (a field of a
        // record): `Rust.forList` over the values.
        let listy = match &*fl.expr {
            Expr::Array(_) => true,
            Expr::MethodCall(c) if c.method == "chain" => true,
            Expr::MethodCall(it) if it.method == "iter" && matches!(self.ty_of(&it.receiver, &env), Some(Ty::Array(..))) => true,
            _ => false,
        };
        if listy {
            let body = &fl.body;
            let pat: &'a Pat = &fl.pat;
            let le: &'a Expr = &fl.expr;
            return Some(self.os_list_expr(
                le,
                env,
                None,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, l: Val| {
                    let Ty::Vec(elem) = l.ty.clone() else { return err(fl.span(), fx.file(), "a list") };
                    let elem = *elem;
                    let ety = fx.cx.lean_ty(&elem);
                    let lt = l.t.clone();
                    fx.loop_common(
                        body,
                        None,
                        env,
                        None,
                        Some((pat, elem)),
                        move |_fx, sty, rty, init, lam| {
                            Ok(format!("@Rust.forList {} {} {ety} {} {} {lam}", paren(&sty), paren(&rty), paren(&lt), paren(&init)))
                        },
                        k.clone(),
                    )
                }),
            ));
        }
        // `m.iter()` for a map held by a locked `static`: its pairs, keys
        // ascending, borrowed (an `Arc` value as its object's address);
        // `m.values()`: its values in key order (`Rust.mapValues`).
        if let Expr::MethodCall(it) = &*fl.expr
            && it.method == "values"
            && it.args.is_empty()
            && let Some((sname, _kt, vt)) = self.map_static(&it.receiver, &env)
        {
            let elem = borrowed(&vt);
            let body = &fl.body;
            let pat: &'a Pat = &fl.pat;
            return Some((|| {
                let st = self.st(&env)?;
                let list = format!("Rust.mapValues {st}.{sname}");
                let ety = self.cx.lean_ty(&elem);
                self.loop_common(
                    body,
                    None,
                    env,
                    None,
                    Some((pat, elem)),
                    move |_fx, sty, rty, init, lam| {
                        Ok(format!("@Rust.forList {} {} {ety} {} {} {lam}", paren(&sty), paren(&rty), paren(&list), paren(&init)))
                    },
                    k,
                )
            })());
        }
        // `m.iter()` for a map held by a locked `static`: its pairs, keys
        // ascending, borrowed (an `Arc` value as its object's address).
        if let Expr::MethodCall(it) = &*fl.expr
            && it.method == "iter"
            && it.args.is_empty()
            && let Some((sname, kt, vt)) = self.map_static(&it.receiver, &env)
        {
            let elem = Ty::Tuple(vec![kt, borrowed(&vt)]);
            let body = &fl.body;
            let pat: &'a Pat = &fl.pat;
            return Some((|| {
                let st = self.st(&env)?;
                let list = format!("{st}.{sname}");
                let ety = self.cx.lean_ty(&elem);
                self.loop_common(
                    body,
                    None,
                    env,
                    None,
                    Some((pat, elem)),
                    move |_fx, sty, rty, init, lam| {
                        Ok(format!("@Rust.forList {} {} {ety} {} {} {lam}", paren(&sty), paren(&rty), paren(&list), paren(&init)))
                    },
                    k,
                )
            })());
        }
        // `v.iter()`, `v.iter().take(n)`, `&v` (the same as `v.iter()`).
        let (recv, take): (&'a Expr, Option<&'a Expr>) = match &*fl.expr {
            Expr::MethodCall(t) if t.method == "take" && t.args.len() == 1 => match &*t.receiver {
                Expr::MethodCall(it) if it.method == "iter" && it.args.is_empty() => (&it.receiver, Some(&t.args[0])),
                _ => return None,
            },
            Expr::MethodCall(it) if it.method == "iter" && it.args.is_empty() => (&it.receiver, None),
            Expr::Reference(r) if r.mutability.is_none() && matches!(&*r.expr, Expr::Path(_)) => (&r.expr, None),
            _ => return None,
        };
        let Some(Ty::Vec(elem)) = self.ty_of(recv, &env).map(|t| self.deref(&t)) else { return None };
        let elem = match *elem {
            Ty::Arc(o) => Ty::Obj(o),
            t if !has_arc(&t) => t,
            _ => return Some(err(fl.span(), f, "a list of values that own `Arc`s")),
        };
        let body = &fl.body;
        let pat: &'a Pat = &fl.pat;
        Some(self.borrow(
            recv,
            env,
            None,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, l: Val| {
                let elem = elem.clone();
                let k = k.clone();
                let go = move |fx: &mut Fcx<'a>, env: Env, list: String| {
                    let ety = fx.cx.lean_ty(&elem);
                    fx.loop_common(
                        body,
                        None,
                        env,
                        None,
                        Some((pat, elem.clone())),
                        move |_fx, sty, rty, init, lam| {
                            Ok(format!("@Rust.forList {} {} {ety} {} {} {lam}", paren(&sty), paren(&rty), paren(&list), paren(&init)))
                        },
                        k.clone(),
                    )
                };
                match take {
                    None => go(fx, env, l.t.clone()),
                    Some(n) => {
                        let l = l.clone();
                        fx.expr(
                            n,
                            env,
                            Some(Ty::U64),
                            Rc::new(move |fx: &mut Fcx<'a>, env: Env, n: Val| {
                                if n.ty != Ty::U64 {
                                    return err(fl.span(), fx.file(), "a `usize` count");
                                }
                                go(fx, env, format!("List.take {}.toNat {}", n.p(), l.p()))
                            }),
                        )
                    }
                }
            }),
        ))
    }
}

impl<'a> Fcx<'a> {
    /// A call of a generic `&self` method of an object (`q.with_mm(|m|
    /// m.mapped_pages())`): its closures fix its type parameters, as for a
    /// generic function (`@f τ c ..`).
    fn generic_method(&mut self, m: &'a syn::ExprMethodCall, env: Env, k: K<'a>) -> Option<R<String>> {
        let Some(Ty::Obj(o) | Ty::Arc(o)) = self.ty_of(&m.receiver, &env).map(|t| self.deref(&t)) else { return None };
        let key = format!("{o}::{}", m.method);
        let sig = self.cx.fns.get(&key).cloned()?;
        if sig.generics.is_empty() || sig.opaque || sig.recv != Recv::Ref {
            return None;
        }
        let f = self.file();
        Some((|| {
            if m.args.len() != sig.params.len() {
                return err(m.span(), f, "wrong number of arguments");
            }
            for (n, t) in &sig.opaques {
                self.use_opaque(n, t.clone());
            }
            let mut inst: HashMap<String, Ty> = HashMap::new();
            let mut closures: Vec<Option<String>> = Vec::new();
            let mut es: Vec<(&'a Expr, Option<Ty>)> = Vec::new();
            for (a, t) in m.args.iter().zip(&sig.params) {
                if let Ty::Fn(ps, r) = t {
                    let Expr::Closure(cl) = a else { return err(a.span(), f, "a closure parameter takes a closure expression") };
                    let (term, rty) = self.closure(cl, ps, &env)?;
                    if let Ty::Param(g) = &**r {
                        inst.insert(g.clone(), rty);
                    }
                    closures.push(Some(term));
                } else {
                    closures.push(None);
                    es.push((a, Some(t.clone())));
                }
            }
            let mut targs = Vec::new();
            for g in &sig.generics {
                let Some(t) = inst.get(g) else { return err(m.span(), f, format!("type parameter `{g}` not determined")) };
                targs.push(self.cx.lean_ty(t));
            }
            let ret = subst(&sig.ret, &inst);
            let recv: &'a Expr = &m.receiver;
            self.borrow(
                recv,
                env,
                None,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, r: Val| {
                    let (sig, closures, targs, ret, k) = (sig.clone(), closures.clone(), targs.clone(), ret.clone(), k.clone());
                    fx.exprs(
                        es.clone(),
                        env,
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                            let mut vs = vs.into_iter();
                            let mut a: Vec<String> = sig.opaques.iter().map(|(n, _)| n.clone()).collect();
                            a.push(r.p());
                            for cl in &closures {
                                match cl {
                                    Some(t) => a.push(paren(t)),
                                    None => a.push(vs.next().expect("argument").p()),
                                }
                            }
                            a.push(fx.st(&env)?);
                            let op = format!("@{} {} c {}", sig.lean, targs.join(" "), a.join(" "));
                            fx.stateful_call(op, ret.clone(), m.span(), env, k.clone())
                        }),
                    )
                }),
            )
        })())
    }
}

impl<'a> Fcx<'a> {
    /// A list of values (in the `os` crate): an array literal `[a, b, ..]`
    /// (`exp` an array or a list type gives the elements' type, else the
    /// first element whose type is known), `[x; n]` with `n` a literal, an
    /// array's elements (`a.iter()`, `a.into_iter()`), `l.chain(m)`.
    pub(super) fn os_list_expr(&mut self, e: &'a Expr, env: Env, exp: Option<Ty>, k: K<'a>) -> R<String> {
        let f = self.file();
        let elem_exp = match &exp {
            Some(Ty::Vec(t)) | Some(Ty::Array(t, _)) => Some((**t).clone()),
            _ => None,
        };
        match e {
            Expr::Array(a) => {
                let et = elem_exp.or_else(|| a.elems.iter().find_map(|x| self.ty_of(x, &env).map(|t| self.deref(&t))));
                let Some(et) = et else { return err(e.span(), f, "an array whose elements' type is not known") };
                if has_arc(&et) {
                    return err(e.span(), f, "an array of values that own `Arc`s");
                }
                let es: Vec<(&'a Expr, Option<Ty>)> = a.elems.iter().map(|x| (x, Some(et.clone()))).collect();
                self.exprs(
                    es,
                    env,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                        for v in &vs {
                            if fx.deref(&v.ty) != et {
                                return err(e.span(), fx.file(), "an array element of another type");
                            }
                        }
                        let items: Vec<String> = vs.iter().map(|v| v.t.clone()).collect();
                        let t = format!("([{}] : List {})", items.join(", "), fx.cx.lean_ty(&et));
                        k(fx, env, Val { t, ty: Ty::Vec(Box::new(et.clone())) })
                    }),
                )
            }
            Expr::Repeat(r) => {
                let Some(n) = int_lit(&r.len) else { return err(r.len.span(), f, "an array length that is a literal") };
                let Some(et) = elem_exp.or_else(|| self.ty_of(&r.expr, &env)) else {
                    return err(e.span(), f, "an array whose elements' type is not known");
                };
                let Some(v) = self.pure(&r.expr, &env, Some(et.clone())) else { return err(r.expr.span(), f, "a pure element") };
                let t = format!("Rust.replicate {n} {}", v.p());
                k(self, env, Val { t, ty: Ty::Vec(Box::new(et)) })
            }
            Expr::MethodCall(c) if c.method == "chain" && c.args.len() == 1 => {
                let Expr::MethodCall(ii) = &*c.receiver else { return err(c.span(), f, "`l.into_iter().chain(m)`") };
                if ii.method != "into_iter" || !ii.args.is_empty() {
                    return err(c.span(), f, "`l.into_iter().chain(m)`");
                }
                let first: &'a Expr = &ii.receiver;
                let second: &'a Expr = &c.args[0];
                self.os_list_expr(
                    first,
                    env,
                    exp,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, l: Val| {
                        let k = k.clone();
                        let lt = l.ty.clone();
                        fx.os_list_expr(
                            second,
                            env,
                            Some(lt.clone()),
                            Rc::new(move |fx: &mut Fcx<'a>, env: Env, m: Val| {
                                if m.ty != lt {
                                    return err(c.span(), fx.file(), "a list of another type");
                                }
                                k(fx, env, Val { t: format!("{} ++ {}", l.p(), m.p()), ty: lt.clone() })
                            }),
                        )
                    }),
                )
            }
            Expr::MethodCall(it) if (it.method == "iter" || it.method == "into_iter") && it.args.is_empty() => {
                let recv: &'a Expr = &it.receiver;
                self.borrow(
                    recv,
                    env,
                    None,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, a: Val| match fx.deref(&a.ty) {
                        Ty::Array(et, n) if !has_arc(&et) => {
                            k(fx, env, Val { t: format!("Rust.Arr.toList {} {}.toNat", a.p(), paren(&n)), ty: Ty::Vec(et) })
                        }
                        Ty::Vec(et) if !has_arc(&et) => k(fx, env, Val { t: a.t.clone(), ty: Ty::Vec(et) }),
                        _ => err(it.span(), fx.file(), "the elements of an array or a list of values"),
                    }),
                )
            }
            _ => self.expr(
                e,
                env,
                exp,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| match fx.deref(&v.ty) {
                    Ty::Vec(et) if !has_arc(&et) => k(fx, env, Val { t: v.t.clone(), ty: Ty::Vec(et) }),
                    _ => err(e.span(), fx.file(), "a list of values"),
                }),
            ),
        }
    }
}

impl<'a> Fcx<'a> {
    /// The type of `let x = e;` without one (in the `os` crate): a
    /// `Unit::type_hints` entry for the function, or for `Vec::new()` and
    /// `Vec::with_capacity(n)` the type of a later `x.push(v)`'s `v`.
    pub(super) fn os_let_ty(&self, x: &str, e: &Expr, env: &Env) -> Option<Ty> {
        if !self.os() {
            return None;
        }
        if let Some(h) = self.cx.unit.type_hints.iter().find(|h| h.func == self.lean && h.var == x) {
            return self.cx.parse_ty_str(h.ty).ok();
        }
        let Expr::Call(c) = e else { return None };
        let ctor_ok = match path_string(&c.func).as_deref() {
            Some("Vec::new") => c.args.is_empty(),
            Some("Vec::with_capacity") => c.args.len() == 1,
            _ => false,
        };
        if !ctor_ok {
            return None;
        }
        struct V<'v, 'b> {
            fx: &'v Fcx<'b>,
            env: &'v Env,
            x: &'v str,
            t: Option<Ty>,
        }
        impl<'ast> syn::visit::Visit<'ast> for V<'_, '_> {
            fn visit_expr_method_call(&mut self, m: &'ast syn::ExprMethodCall) {
                if self.t.is_none()
                    && m.method == "push"
                    && path_string(&m.receiver).as_deref() == Some(self.x)
                    && let [a] = m.args.iter().collect::<Vec<_>>()[..]
                {
                    self.t = self.fx.ty_of(a, self.env).filter(|t| !has_infer(t));
                }
                syn::visit::visit_expr_method_call(self, m);
            }
        }
        let mut v = V { fx: self, env, x, t: None };
        for st in self.rest {
            syn::visit::Visit::visit_stmt(&mut v, st);
        }
        v.t.map(|t| Ty::Vec(Box::new(t)))
    }

    /// A struct expression (in the `os` crate) of a struct with an opaque
    /// drop (its value is owned), or with `..Default::default()` for a struct
    /// that derives `Default`: the fields not given are their types'
    /// defaults (`None`, `false`, `0`, an enum's `#[default]` variant).
    pub(super) fn os_struct(&mut self, s: &'a syn::ExprStruct, name: &str, env: Env, k: K<'a>) -> Option<R<String>> {
        if !self.os() || s.qself.is_some() || s.path.segments.len() != 1 {
            return None;
        }
        let owned = self.cx.opaque_drop(name);
        if !owned && s.rest.is_none() {
            return None;
        }
        let f = self.file();
        let name = name.to_string();
        Some((|| {
            let Some(fields) = self.cx.structs.get(&name).cloned() else { return err(s.span(), f, format!("unknown struct `{name}`")) };
            if let Some(rest) = &s.rest {
                let ok = matches!(&**rest, Expr::Call(c) if c.args.is_empty() && path_string(&c.func).as_deref() == Some("Default::default"));
                if !ok || !self.cx.default_structs.contains(&name) {
                    return err(rest.span(), f, "`..Default::default()` of a struct that derives `Default` only");
                }
            } else if fields.len() != s.fields.len() {
                return err(s.span(), f, "every field must be given");
            }
            let mut es = Vec::new();
            let mut given = Vec::new();
            for fv in &s.fields {
                let Member::Named(id) = &fv.member else { return err(fv.span(), f, "unnamed field") };
                let Some((_, fty)) = fields.iter().find(|(n, _)| id == n) else { return err(fv.span(), f, "unknown field") };
                es.push((&fv.expr, Some(fty.clone())));
                given.push(id.to_string());
            }
            let mut defaults = Vec::new();
            for (n, t) in &fields {
                if given.contains(n) {
                    continue;
                }
                let d = match t {
                    Ty::Option(_) => "Option.none".to_string(),
                    Ty::Bool => "false".to_string(),
                    Ty::U64 | Ty::U32 | Ty::U8 | Ty::I64 | Ty::I32 => format!("(0 : {})", self.cx.lean_ty(t)),
                    Ty::Str => "([] : List UInt8)".to_string(),
                    Ty::Adt(e) | Ty::Owned(e) if self.cx.enum_defaults.contains_key(e) => format!("{e}.{}", lean_ident(&self.cx.enum_defaults[e])),
                    _ => return err(s.span(), f, format!("no default for the field `{n}`")),
                };
                defaults.push((n.clone(), d));
            }
            let order: Vec<String> = fields.iter().map(|(n, _)| n.clone()).collect();
            let ty = if owned { Ty::Owned(name.clone()) } else { Ty::Adt(name.clone()) };
            self.exprs(
                es,
                env,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                    let mut parts = Vec::new();
                    for n in &order {
                        if let Some(i) = given.iter().position(|g| g == n) {
                            parts.push(format!("{} := {}", lean_ident(n), vs[i].t));
                        } else if let Some((_, d)) = defaults.iter().find(|(m, _)| m == n) {
                            parts.push(format!("{} := {d}", lean_ident(n)));
                        }
                    }
                    let t = format!("({{ {} }} : {name})", parts.join(", "));
                    k(fx, env, Val { t, ty: ty.clone() })
                }),
            )
        })())
    }
}

impl<'a> Fcx<'a> {
    /// Whether dropping a value of type `t` is a call of an opaque drop.
    pub(super) fn drops_opaquely(&self, t: &Ty) -> bool {
        match t {
            Ty::Arc(o) | Ty::Owned(o) => self.cx.opaque_drop(o),
            Ty::Option(a) | Ty::Vec(a) => matches!(&**a, Ty::Arc(o) | Ty::Owned(o) if self.cx.opaque_drop(o)),
            Ty::Result(a, e) => !owns(e) && matches!(&**a, Ty::Arc(o) | Ty::Owned(o) if self.cx.opaque_drop(o)),
            _ => false,
        }
    }
}
