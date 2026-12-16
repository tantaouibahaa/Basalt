//! Process creation and reaping (`rust/README.md`, "Process creation and
//! reaping"): what `process::spawn`, `Mm::setup_stack` and `wait_child` of
//! pt-os's `os` crate use besides the system call layer's constructs (in a
//! unit with a `Mutex` type).

use super::*;

impl<'s> Cx<'s> {
    /// The dependency a qualified type (`PtOs.Mmu.AddressSpace`) is of.
    fn dep_of_type(&self, n: &str) -> Option<&DepInfo> {
        self.deps.iter().find(|d| n.strip_prefix(&d.namespace).is_some_and(|r| r.starts_with('.')))
    }

    /// The drop of the value `x` of type `t` in the state `st`, if dropping
    /// it does something: a Lean term of type `Rust.Out (Unit × St)`. The
    /// opaque drops it calls are added to `ops`.
    pub(super) fn glue_term(&self, t: &Ty, x: &str, st: &str, ops: &mut Vec<(String, String)>) -> Option<String> {
        match t {
            Ty::Adt(n) | Ty::Glue(n) if self.drops.contains(n) => {
                // A dependency's type with `Drop`: its translated `drop`
                // (`&mut self`), on the dependency's part of the state.
                if let Some(d) = self.dep_of_type(n) {
                    let (_, sig) = d.methods.iter().find(|(k, _)| *k == format!("{n}::drop"))?;
                    let call = format!("{} c.{} {} {}", sig.lean, d.field, paren(x), self.dep_state(d, st));
                    let back = self.dep_writeback(d, st, "r_g.2.2");
                    return Some(format!("Rust.bind ({call}) (fun r_g =>\n.ok ((), {back}))"));
                }
                let (lean, os) = self.glues.get(n)?;
                ops.extend(os.iter().cloned());
                let args: Vec<String> = os.iter().map(|(p, _)| p.clone()).collect();
                Some(format!("{lean} c {}{} {st}", args.iter().map(|a| format!("{a} ")).collect::<String>(), paren(x)))
            }
            Ty::Owned(n) if self.opaque_drop(n) => {
                let p = format!("drop_{n}");
                ops.push((p.clone(), format!("{n} → St → Rust.Out (Unit × St)")));
                Some(format!("{p} {} {st}", paren(x)))
            }
            Ty::Option(a) => {
                let inner = self.glue_fun(a, ops)?;
                Some(format!("Rust.dropOptM {inner} {} {st}", paren(x)))
            }
            _ => None,
        }
    }

    /// The drop of a value of type `t` as a function `fun x st => ..`.
    fn glue_fun(&self, t: &Ty, ops: &mut Vec<(String, String)>) -> Option<String> {
        let body = self.glue_term(t, "x_g", "st_g", ops)?;
        Some(format!("(fun (x_g : {}) (st_g : St) =>\n{})", self.lean_ty(t), indent(&body)))
    }

    /// The drop glue definitions of a unit with a `Mutex` type: `S.drop` for
    /// each struct `S` of the unit with drop glue (its fields' drops, in
    /// declaration order), and `T.dropArc` for each object `T` whose `Arc`s
    /// are counted (`Unit::arcs`) and which has fields with drops.
    pub(super) fn emit_glue(&mut self, out: &mut String) {
        if self.unit.mutex_type.is_empty() {
            return;
        }
        let mut names: Vec<String> = self.drops.iter().filter(|n| !n.contains('.') && self.structs.contains_key(*n)).cloned().collect();
        names.sort();
        for n in names {
            let fields = self.structs[&n].clone();
            let mut ops = Vec::new();
            let mut steps = Vec::new();
            for (f, t) in &fields {
                if let Some(g) = self.glue_term(t, &format!("self.{}", lean_ident(f)), "st_0", &mut ops) {
                    steps.push((f.clone(), g));
                }
            }
            let mut uniq: Vec<(String, String)> = Vec::new();
            for o in ops {
                if !uniq.iter().any(|(m, _)| *m == o.0) {
                    uniq.push(o);
                }
            }
            let params: String = uniq.iter().map(|(p, t)| format!(" ({p} : {t})")).collect();
            let names_f: Vec<String> = steps.iter().map(|(f, _)| format!("`{f}`")).collect();
            let _ = writeln!(
                out,
                "/-- The drop glue of `{n}`: its fields' drops, in declaration order ({}). -/",
                names_f.join(", ")
            );
            let _ = writeln!(out, "def {n}.drop (c : Ctx){params} (self : {n}) (st : St) :\n    Rust.Out (Unit × St) :=");
            // Each step's term uses `st_0` for its state: chain them.
            let mut body = ".ok ((), st_0)".to_string();
            for (i, (_, g)) in steps.iter().enumerate().rev() {
                body = format!("Rust.bind ({}) (fun r_{i} =>\nlet st_0 := r_{i}.2\n{body})", g);
            }
            let _ = writeln!(out, "let st_0 := st\n{body}\n");
            self.glues.insert(n.clone(), (format!("{n}.drop"), uniq));
        }
        for &o in self.unit.arcs {
            let Some(fields) = self.objects.get(o).cloned() else { continue };
            let mut ops = Vec::new();
            let mut steps = Vec::new();
            for (f, t) in &fields {
                let inner = match t {
                    Ty::Lock(i) => (**i).clone(),
                    t => t.clone(),
                };
                let field = format!("{o}_{f}");
                // The value is read from the state before the field is reset
                // (`st_v`); the drop runs in the current state (`st_0`).
                if let Some(g) = self.glue_term(&inner, &format!("(st_v.{field} a)"), "st_0", &mut ops) {
                    // An `Option` field is left `None`: its value is dropped.
                    let reset = matches!(inner, Ty::Option(_)).then(|| field.clone());
                    steps.push((f.clone(), g, reset));
                }
            }
            if steps.is_empty() {
                continue;
            }
            let mut uniq: Vec<(String, String)> = Vec::new();
            for o in ops {
                if !uniq.iter().any(|(m, _)| *m == o.0) {
                    uniq.push(o);
                }
            }
            let params: String = uniq.iter().map(|(p, t)| format!(" ({p} : {t})")).collect();
            let names_f: Vec<String> = steps.iter().map(|(f, _, _)| format!("`{f}`")).collect();
            let _ = writeln!(
                out,
                "/-- The drop of an `Arc<{o}>` at `a`: its strong count goes down (`.ub` if it is 0: a\nuse after free); at the last reference the object's fields with drops are dropped, in\ndeclaration order ({}), an `Option` field left `None`, and then the object is freed\n(its address logged in `heap.frees`), as `Arc`'s `drop_slow` does. -/",
                names_f.join(", ")
            );
            let _ = writeln!(out, "def {o}.dropArc (c : Ctx){params} (a : UInt64) (st : St) :\n    Rust.Out (Unit × St) :=");
            let s = format!("{o}_strong");
            let mut body = format!(
                ".ok ((), {{ st_0 with {s} := Rust.Field.set st_0.{s} a 0, heap := {{ st_0.heap with frees := st_0.heap.frees ++ [a] }} }})"
            );
            for (i, (_, g, reset)) in steps.iter().enumerate().rev() {
                let next = match reset {
                    Some(fl) => format!("{{ st_0 with {fl} := Rust.Field.set st_0.{fl} a Option.none }}"),
                    None => "st_0".into(),
                };
                body = format!("let st_v := st_0\nlet st_0 := {next}\nRust.bind ({g}) (fun r_{i} =>\nlet st_0 := r_{i}.2\n{body})");
            }
            let _ = writeln!(
                out,
                "(if st.{s} a = 0 then .ub\nelse if st.{s} a = 1 then\n{}\nelse .ok ((), {{ st with {s} := Rust.Field.set st.{s} a (st.{s} a - 1) }}))\n",
                indent(&format!("let st_0 := st\n{body}"))
            );
            self.glues.insert(o.to_string(), (format!("{o}.dropArc"), uniq));
        }
    }
}

impl<'a> Fcx<'a> {
    /// Whether dropping a value of type `t` runs drop glue (in the `os`
    /// crate: an `Arc` of a counted object with glue, in an `Option`, a
    /// `Result` or a `Vec`, or a local struct with glue).
    pub(super) fn drops_with_glue(&self, t: &Ty) -> bool {
        let has = |o: &str| self.cx.unit.arcs.contains(&o) && self.cx.glues.contains_key(o);
        match t {
            Ty::Glue(_) => true,
            Ty::Arc(o) => has(o),
            Ty::Option(a) | Ty::Vec(a) => matches!(&**a, Ty::Arc(o) if has(o)),
            Ty::Result(a, e) => !owns(e) && matches!(&**a, Ty::Arc(o) if has(o)),
            _ => false,
        }
    }

    /// The drop of a value with drop glue (in the `os` crate): a struct of
    /// the unit with glue (`S.drop`), or an `Arc<T>` (an `Option`, a
    /// `Result`'s `Ok` value, a `Vec` of them) of a counted object with
    /// fields that have drops (`T.dropArc`): the text before and after the
    /// continuation, and its environment. `None` for any other type.
    pub(super) fn glue_drop_val(&mut self, x: &str, t: &Ty, env: Env) -> Option<R<(String, Env, String)>> {
        if !self.os() {
            return None;
        }
        let (name, wrap) = match t {
            Ty::Glue(n) => (n.clone(), 0),
            Ty::Arc(o) if self.cx.unit.arcs.contains(&o.as_str()) => (o.clone(), 0),
            Ty::Option(a) => match &**a {
                Ty::Arc(o) if self.cx.unit.arcs.contains(&o.as_str()) => (o.clone(), 1),
                Ty::Glue(n) => (n.clone(), 1),
                _ => return None,
            },
            Ty::Result(a, e) if !owns(e) => match &**a {
                Ty::Arc(o) if self.cx.unit.arcs.contains(&o.as_str()) => (o.clone(), 2),
                _ => return None,
            },
            Ty::Vec(a) => match &**a {
                Ty::Arc(o) if self.cx.unit.arcs.contains(&o.as_str()) => (o.clone(), 3),
                _ => return None,
            },
            _ => return None,
        };
        let (lean, ops) = self.cx.glues.get(&name)?.clone();
        Some((|| {
            for (n, ty) in &ops {
                self.use_opaque(n, ty.clone());
            }
            let mut head = format!("{lean} c");
            for (n, _) in &ops {
                head.push(' ');
                head.push_str(n);
            }
            let st = self.st(&env)?;
            let op = match wrap {
                0 => format!("{head} {} {st}", paren(x)),
                1 => format!("Rust.dropOptM ({head}) {} {st}", paren(x)),
                2 => format!("Rust.dropResM ({head}) {} {st}", paren(x)),
                _ => format!("Rust.dropListM ({head}) {} {st}", paren(x)),
            };
            let r = self.fresh("r");
            let st2 = self.fresh("st");
            let mut env = env;
            env.st = Some(st2.clone());
            Ok((format!("Rust.bind ({op}) (fun {r} =>\nlet {st2} := {r}.2\n"), env, ")".to_string()))
        })())
    }
}

impl<'a> Fcx<'a> {
    /// The `static` a map expression stands for while it is locked (in the
    /// `os` crate): a guard of it (`let t = TABLE.lock();`), or `S.lock()`
    /// as a temporary. Its contents are `St.S`.
    pub(super) fn map_static(&self, e: &Expr, env: &Env) -> Option<(String, Ty, Ty)> {
        let s = match e {
            Expr::Path(_) => {
                let i = env.find(&path_string(e)?)?;
                match &env.vars[i].ty {
                    Ty::SGuard(s) => s.clone(),
                    _ => return None,
                }
            }
            Expr::MethodCall(l) if l.method == "lock" && l.args.is_empty() => {
                let s = path_string(&l.receiver)?;
                self.cx.static_ty(&s)?;
                s
            }
            Expr::Paren(p) => return self.map_static(&p.expr, env),
            _ => return None,
        };
        match self.cx.static_ty(&s)? {
            Ty::Map(k, v) => Some((s, (**k).clone(), (**v).clone())),
            _ => None,
        }
    }

    /// The key argument `&k` of a map method.
    fn map_key(&mut self, a: &'a Expr, kt: Ty, env: Env, k: K<'a>) -> R<String> {
        let inner: &'a Expr = match a {
            Expr::Reference(r) if r.mutability.is_none() => &r.expr,
            _ => return err(a.span(), self.file(), "a map key passed by reference (`&k`)"),
        };
        let kt2 = kt.clone();
        self.expr(
            inner,
            env,
            Some(kt),
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                if fx.deref(&v.ty) != kt2 {
                    return err(a.span(), fx.file(), "a key of another type");
                }
                k(fx, env, v)
            }),
        )
    }

    /// Methods of a `BTreeMap` held by a locked `static` (in the `os`
    /// crate): `len()`, `get(&k).cloned()`, `insert(k, v)`, `remove(&k)`,
    /// `values().filter(f).count()` and `values().any(f)` (`f` may use the
    /// state, called in order). The map is a list of pairs, keys ascending
    /// (`Rust.mapGet`, `mapInsert`, `mapRemove`). `None` for anything else.
    pub(super) fn map_method(&mut self, m: &'a syn::ExprMethodCall, env: Env, k: K<'a>) -> Option<R<String>> {
        if !self.os() {
            return None;
        }
        let f = self.file();
        let method = m.method.to_string();
        let args: Vec<&'a Expr> = m.args.iter().collect();
        // `values().filter(f).count()`, `values().any(f)`.
        fn values_of(e: &Expr) -> Option<&Expr> {
            match e {
                Expr::MethodCall(v) if v.method == "values" && v.args.is_empty() => Some(&*v.receiver),
                _ => None,
            }
        }
        if method == "count"
            && args.is_empty()
            && let Expr::MethodCall(fl) = &*m.receiver
            && fl.method == "filter"
            && let [Expr::Closure(cl)] = fl.args.iter().collect::<Vec<_>>()[..]
            && let Some(r) = values_of(&fl.receiver)
            && let Some((s, _, vt)) = self.map_static(r, &env)
        {
            return Some((|| {
                let et = borrowed_elem(&vt);
                let (term, rty) = self.os_closure(cl, &et, &env, Some(Ty::Bool))?;
                if rty != Ty::Bool {
                    return err(fl.span(), f, "a predicate");
                }
                let st = self.st(&env)?;
                let op = format!("Rust.filterCountM {} (Rust.mapValues {st}.{s}) {st}", paren(&term));
                self.stateful_call(op, Ty::U64, m.span(), env, k)
            })());
        }
        // `values().filter(f).map(g).collect()` (into a `Vec`): `Rust.filterMapM`,
        // then the new `Vec`'s buffer (one block, none if it is empty).
        if method == "collect"
            && args.is_empty()
            && let Expr::MethodCall(mp) = &*m.receiver
            && mp.method == "map"
            && let [Expr::Closure(gl)] = mp.args.iter().collect::<Vec<_>>()[..]
            && let Expr::MethodCall(fl) = &*mp.receiver
            && fl.method == "filter"
            && let [Expr::Closure(cl)] = fl.args.iter().collect::<Vec<_>>()[..]
            && let Some(r) = values_of(&fl.receiver)
            && let Some((s, _, vt)) = self.map_static(r, &env)
        {
            return Some((|| {
                let et = borrowed_elem(&vt);
                let (term, rty) = self.os_closure(cl, &et, &env, Some(Ty::Bool))?;
                if rty != Ty::Bool {
                    return err(fl.span(), f, "a predicate");
                }
                let (gterm, gty) = self.os_closure(gl, &et, &env, None)?;
                if has_arc(&gty) || matches!(gty, Ty::Infer | Ty::Glue(_)) {
                    return err(gl.span(), f, "a `map` to values that own nothing");
                }
                let st = self.st(&env)?;
                let lt = self.cx.lean_ty(&et);
                let (r1, h1) = (self.fresh("r"), self.fresh("h"));
                let op = format!(
                    "Rust.bind (@Rust.filterMapM {lt} _ St {} {} (Rust.mapValues {st}.{s}) {st}) (fun {r1} =>\nRust.bind (Rust.Heap.collect {r1}.2.heap (UInt64.ofNat {r1}.1.length)) (fun {h1} =>\n.ok ({r1}.1, {{ {r1}.2 with heap := {h1} }})))",
                    paren(&term),
                    paren(&gterm)
                );
                self.stateful_call(op, Ty::Vec(Box::new(gty)), m.span(), env, k)
            })());
        }
        if method == "any"
            && let [Expr::Closure(cl)] = args[..]
            && let Some(r) = values_of(&m.receiver)
            && let Some((s, _, vt)) = self.map_static(r, &env)
        {
            return Some((|| {
                let et = borrowed_elem(&vt);
                let (term, rty) = self.os_closure(cl, &et, &env, Some(Ty::Bool))?;
                if rty != Ty::Bool {
                    return err(m.span(), f, "a predicate");
                }
                let st = self.st(&env)?;
                let lt = self.cx.lean_ty(&et);
                let op = format!("@Rust.anyM {lt} St {} (Rust.mapValues {st}.{s}) {st}", paren(&term));
                self.stateful_call(op, Ty::Bool, m.span(), env, k)
            })());
        }
        // `get(&k).cloned()`: a new reference to the value, if any.
        if method == "cloned"
            && args.is_empty()
            && let Expr::MethodCall(g) = &*m.receiver
            && g.method == "get"
            && let [key] = g.args.iter().collect::<Vec<_>>()[..]
            && let Some((s, kt, vt)) = self.map_static(&g.receiver, &env)
        {
            return Some((|| {
                let Ty::Arc(o) = &vt else { return err(m.span(), f, "`get(..).cloned()` of a map of `Arc`s only") };
                if !self.cx.unit.arcs.contains(&o.as_str()) {
                    return err(m.span(), f, format!("`Arc<{o}>` is not counted (`Unit::arcs`)"));
                }
                let o = o.clone();
                self.map_key(
                    key,
                    kt,
                    env,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, kv: Val| {
                        let st = fx.st(&env)?;
                        let v = format!("Rust.mapGet {} {st}.{s}", kv.p());
                        let op = format!("Rust.Arc.cloneOpt {st}.{o}_strong ({v})");
                        let r = fx.fresh("n");
                        let st2 = fx.fresh("st");
                        let mut env = env;
                        env.st = Some(st2.clone());
                        let body = k(fx, env, Val { t: format!("({v})"), ty: Ty::Option(Box::new(Ty::Arc(o.clone()))) })?;
                        Ok(format!("Rust.bind ({op}) (fun {r} =>\nlet {st2} := {{ {st} with {o}_strong := {r} }}\n{body})"))
                    }),
                )
            })());
        }
        let (s, kt, vt) = self.map_static(&m.receiver, &env)?;
        match (method.as_str(), &args[..]) {
            ("len", []) => Some((|| {
                let st = self.st(&env)?;
                k(self, env, Val { t: format!("Rust.len {st}.{s}"), ty: Ty::U64 })
            })()),
            // `remove(&k)`: the value, if any (owned), the map without it.
            ("remove", [key]) => Some(self.map_key(
                key,
                kt,
                env,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, kv: Val| {
                    let st = fx.st(&env)?;
                    let r = fx.fresh("m");
                    let st2 = fx.fresh("st");
                    let mut env = env;
                    env.st = Some(st2.clone());
                    let body = k(fx, env, Val { t: format!("{r}.1"), ty: Ty::Option(Box::new(vt.clone())) })?;
                    Ok(format!(
                        "let {r} := Rust.mapRemove {} {st}.{s}\nlet {st2} := {{ {st} with {s} := {r}.2 }}\n{body}",
                        kv.p()
                    ))
                }),
            )),
            // `insert(k, v)`: the value moved into the map; the old one, if
            // any (owned).
            ("insert", [key, val]) => Some((|| {
                let Some(lt) = key_lt_typed(&kt, &self.cx.lean_ty(&kt)) else { return err(m.span(), f, "a key of an unsupported type") };
                let (kt2, vt2) = (kt.clone(), vt.clone());
                self.exprs(
                    vec![(*key, Some(kt.clone())), (*val, Some(vt.clone()))],
                    env,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                        if fx.deref(&vs[0].ty) != kt2 || fx.deref(&vs[1].ty) != vt2 {
                            return err(m.span(), fx.file(), "a key or a value of another type");
                        }
                        let st = fx.st(&env)?;
                        let r = fx.fresh("m");
                        let st2 = fx.fresh("st");
                        let mut env = env;
                        env.st = Some(st2.clone());
                        let body = k(fx, env, Val { t: format!("{r}.1"), ty: Ty::Option(Box::new(vt2.clone())) })?;
                        Ok(format!(
                            "let {r} := Rust.mapInsert {lt} {} {} {st}.{s}\nlet {st2} := {{ {st} with {s} := {r}.2 }}\n{body}",
                            vs[0].p(),
                            vs[1].p()
                        ))
                    }),
                )
            })()),
            _ => Some(err(m.span(), f, format!("unsupported method `{method}` of a map"))),
        }
    }
}

/// The type of a borrowed element of a collection: an `Arc` is its
/// object's address.
fn borrowed_elem(t: &Ty) -> Ty {
    match t {
        Ty::Arc(o) => Ty::Obj(o.clone()),
        t => t.clone(),
    }
}

/// Whether an expression has `return`, `?` or a closure in it (not
/// allowed in a closure translated in place).
fn leaves(e: &Expr) -> Option<Span> {
    struct V(Option<Span>);
    impl<'ast> syn::visit::Visit<'ast> for V {
        fn visit_expr(&mut self, e: &'ast Expr) {
            match e {
                Expr::Return(_) | Expr::Try(_) | Expr::Closure(_) => self.0 = Some(e.span()),
                _ => syn::visit::visit_expr(self, e),
            }
        }
    }
    let mut v = V(None);
    syn::visit::Visit::visit_expr(&mut v, e);
    v.0
}

/// Whether an expression has `return` or `?` in it outside the closures in
/// it (which are translated on their own).
fn returns(e: &Expr) -> Option<Span> {
    struct V(Option<Span>);
    impl<'ast> syn::visit::Visit<'ast> for V {
        fn visit_expr(&mut self, e: &'ast Expr) {
            match e {
                Expr::Return(_) | Expr::Try(_) => self.0 = Some(e.span()),
                Expr::Closure(_) => {}
                _ => syn::visit::visit_expr(self, e),
            }
        }
    }
    let mut v = V(None);
    syn::visit::Visit::visit_expr(&mut v, e);
    v.0
}

impl<'a> Fcx<'a> {
    /// Methods of `Option` values of process creation (in the `os` crate):
    /// `o.clone()` (of a value that owns nothing: the same value; of a struct
    /// with an opaque drop: `clone_T` of the value, if any), and
    /// `o.unwrap_or_else(|| e)`: the value, or `e` translated in place (the
    /// closure is called at most once, right away; it may not `return`, use
    /// `?` or define a closure).
    pub(super) fn proc_value_method(&mut self, m: &'a syn::ExprMethodCall, r: Val, env: Env, k: K<'a>) -> Option<R<String>> {
        if !self.os() {
            return None;
        }
        let f = self.file();
        let args: Vec<&'a Expr> = m.args.iter().collect();
        match (&r.ty, m.method.to_string().as_str(), &args[..]) {
            (Ty::Option(a), "clone", []) if !owns(a) && !has_arc(a) => Some(k(self, env, r.clone())),
            // A value of the core crate (`Thread`): the same opaque value (a
            // `Thread`'s reference count is the scheduler's state, not this
            // unit's).
            (Ty::Ext(_), "clone", []) => Some(k(self, env, r.clone())),
            (Ty::Option(a), "clone", []) if matches!(&**a, Ty::Owned(n) if self.cx.opaque_drop(n)) => {
                let Ty::Owned(n) = &**a else { unreachable!() };
                let pname = format!("clone_{n}");
                self.use_opaque(&pname, format!("{n} → St → Rust.Out ({n} × St)"));
                Some((|| {
                    let st = self.st(&env)?;
                    let op = format!("@Rust.mapOptM {n} {n} St {pname} {} {st}", r.p());
                    self.stateful_call(op, r.ty.clone(), m.span(), env, k)
                })())
            }
            // `o.map_or(d, f)` of an `Option` of an object reference, `f`
            // reading the object's fields (the state): `Rust.mapOrM`.
            (Ty::Option(a), "map_or", [d, Expr::Closure(cl)]) if matches!(&**a, Ty::Obj(_)) => {
                let a = (**a).clone();
                Some((|| {
                    let (term, rty) = self.os_closure(cl, &a, &env, None)?;
                    if rty == Ty::Infer || has_arc(&rty) {
                        return err(m.span(), f, "`map_or` to an unsupported type");
                    }
                    let d: &'a Expr = d;
                    let rt = r.p();
                    self.expr(
                        d,
                        env,
                        Some(rty.clone()),
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, dv: Val| {
                            if fx.deref(&dv.ty) != rty {
                                return err(m.span(), fx.file(), "a default of another type");
                            }
                            let st = fx.st(&env)?;
                            let op = format!("Rust.mapOrM {} {} {rt} {st}", dv.p(), paren(&term));
                            fx.stateful_call(op, rty.clone(), m.span(), env, k.clone())
                        }),
                    )
                })())
            }
            (Ty::Option(a), "unwrap_or_else", [Expr::Closure(cl)]) if cl.inputs.is_empty() => {
                let a = (**a).clone();
                Some((|| {
                    if cl.lifetimes.is_some() || cl.constness.is_some() || cl.asyncness.is_some() || cl.capture.is_some() {
                        return err(cl.span(), f, "unsupported closure");
                    }
                    if let Some(sp) = leaves(&cl.body) {
                        return err(sp, f, "`return`, `?` or a closure in a closure translated in place");
                    }
                    let v = self.fresh("v");
                    let body: &'a Expr = &cl.body;
                    let rt = r.p();
                    self.with_join(k, &|fx: &mut Fcx<'a>, k: K<'a>| {
                        let mut env2 = env.clone();
                        env2.vars.push(Var::new("", v.clone(), a.clone()));
                        let kv = k.clone();
                        let a2 = a.clone();
                        let v2 = v.clone();
                        let some = {
                            let env3 = env.clone();
                            kv(fx, env3, Val { t: v2.clone(), ty: a2.clone() })?
                        };
                        let a3 = a.clone();
                        let kn: K<'a> = Rc::new(move |fx: &mut Fcx<'a>, env: Env, x: Val| {
                            if fx.deref(&x.ty) != a3 && x.ty != Ty::Infer {
                                return err(body.span(), fx.file(), "a closure result of another type");
                            }
                            k(fx, env, Val { t: x.t, ty: a3.clone() })
                        });
                        let none = fx.expr(body, env.clone(), Some(a.clone()), kn)?;
                        Ok(format!("(match {rt} with\n| .some {v2} =>\n{}\n| .none =>\n{})", indent(&some), indent(&none)))
                    })
                })())
            }
            _ => None,
        }
    }
}

impl<'s> Cx<'s> {
    /// An opaque method that calls a closure at most once, right away
    /// (`fn with_data<R>(&self, f: impl FnOnce(&[u8]) -> R) -> Result<R,
    /// E>`, in the `os` crate): the parameter `T_m : Self → St → Rust.Out
    /// (Rust.Result A E × St)` gives what the closure is called with, or the
    /// error; a call is `T_m`, then the closure's body on `Ok` (wrapped in
    /// `Ok`). `None` if the method does not have that form.
    pub(super) fn closure_method(&mut self, o: &Opaque, tname: &str, sig: &syn::Signature, block: &Block, out: &mut String) -> Option<R<()>> {
        let f = self.file().to_string();
        let [syn::GenericParam::Type(tp)] = sig.generics.params.iter().collect::<Vec<_>>()[..] else { return None };
        if !tp.bounds.is_empty() || tp.default.is_some() || sig.generics.where_clause.is_some() {
            return None;
        }
        let g = tp.ident.to_string();
        let ins: Vec<&FnArg> = sig.inputs.iter().collect();
        let [FnArg::Receiver(rc), FnArg::Typed(pt)] = ins[..] else { return None };
        if !matches!(rc.kind, syn::ReceiverKind::Reference(_, _, None)) {
            return None;
        }
        Some((|| {
            let self_ty = if self.objects.contains_key(tname) || (self.opaque_drop(tname) && !self.structs.contains_key(tname)) {
                Ty::Obj(tname.to_string())
            } else {
                return err(sig.span(), &f, format!("a closure method of `{tname}`, not an object or a type behind an `Arc`"));
            };
            self.generics = vec![g.clone()];
            let pty = self.ty(&pt.ty, Some(tname));
            let ret = match &sig.output {
                ReturnType::Type(_, t) => self.ty(t, Some(tname)),
                ReturnType::Default => Ok(Ty::Unit),
            };
            self.generics = vec![];
            let (pty, ret) = (pty?, ret?);
            let Ty::Fn(ps, r) = &pty else { return err(pt.span(), &f, "a closure parameter") };
            let [a] = &ps[..] else { return err(pt.span(), &f, "a closure of one parameter") };
            if **r != Ty::Param(g.clone()) {
                return err(pt.span(), &f, "a closure returning the type parameter");
            }
            let Ty::Result(ok, e) = &ret else { return err(sig.span(), &f, "a closure method returning a `Result`") };
            if **ok != Ty::Param(g.clone()) || has_arc(e) || has_arc(a) {
                return err(sig.span(), &f, "a closure method returning `Result<R, E>`");
            }
            let mname = sig.ident.to_string();
            let lean = format!("{tname}_{mname}");
            let lean_t = format!(
                "{} → St → Rust.Out ((Rust.Result {} {}) × St)",
                self.lean_ty(&self_ty),
                self.lean_ty(a),
                self.lean_ty(e)
            );
            let (l1, l2) = (line_of(sig.fn_token.span), line_of(block.brace_token.span.close()));
            let _ = writeln!(
                out,
                "/-! {}: `{tname}::{mname}` is not translated ({}); it calls its closure at most once, right\naway: the functions calling it take a parameter `{lean} : {lean_t}`, what the\nclosure is called with (or the error), and run the closure's body on it. -/\n",
                self.lines(l1, l2),
                o.reason
            );
            let fsig = FnSig {
                lean: lean.clone(),
                ret,
                recv: Recv::Ref,
                stateful: true,
                has_externs: false,
                extern_ins: Vec::new(),
                opaques: vec![(lean, lean_t)],
                unsafe_: false,
                params: vec![pty.clone()],
                generics: vec![g],
                opaque: true,
            };
            self.fns.insert(format!("{tname}::{mname}"), fsig.clone());
            self.opaques.insert(format!("{tname}::{mname}"), fsig);
            Ok(())
        })())
    }
}

impl<'a> Fcx<'a> {
    /// A call `f(&mut x, args..)` of a translated function whose first
    /// parameter is `&mut T` (in the `os` crate: `elf::load(&mut mm, d)`),
    /// for a local `x`: state passing, as for a `&mut self` method; `x` is
    /// the value the call leaves.
    pub(super) fn call_mut_first(&mut self, c: &'a syn::ExprCall, sig: FnSig, args: Vec<&'a Expr>, env: Env, k: K<'a>) -> R<String> {
        let f = self.file();
        if sig.opaque || !sig.generics.is_empty() || sig.has_externs {
            return err(c.span(), f, "a call of a function with a `&mut` parameter");
        }
        let Some((first, rest)) = args.split_first() else { return err(c.span(), f, "a `&mut` argument first") };
        let Expr::Reference(r) = first else { return err(first.span(), f, "a `&mut x` argument for the `&mut` parameter") };
        if r.mutability.is_none() || !matches!(&*r.expr, Expr::Path(_)) {
            return err(first.span(), f, "a `&mut x` argument for the `&mut` parameter, `x` a local");
        }
        if rest.len() != sig.params.len() || sig.params.iter().any(|t| matches!(t, Ty::Fn(..))) {
            return err(c.span(), f, "wrong arguments");
        }
        let place = self.place(&r.expr, &env)?;
        if !place.steps.is_empty() {
            return err(first.span(), f, "a `&mut x` argument for the `&mut` parameter, `x` a local");
        }
        for (n, t) in &sig.opaques {
            self.use_opaque(n, t.clone());
        }
        let x = self.var_term(&env, place.var)?;
        let es: Vec<(&'a Expr, Option<Ty>)> = rest
            .iter()
            .zip(&sig.params)
            .map(|(a, t)| (*a, if matches!(t, Ty::Slice(false)) { Some(t.clone()) } else { self.ty_of(a, &env) }))
            .collect();
        self.exprs(
            es,
            env,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                let mut a: Vec<String> = sig.opaques.iter().map(|(n, _)| n.clone()).collect();
                a.push(paren(&x));
                a.extend(vs.iter().map(|v| v.p()));
                if !sig.stateful {
                    return err(c.span(), fx.file(), "a `&mut` function that does not use the state");
                }
                a.push(fx.st(&env)?);
                let op = format!("{} c {}", sig.lean, a.join(" "));
                let place = place.clone();
                let ret = sig.ret.clone();
                let k = k.clone();
                fx.bind(
                    op,
                    Ty::Infer,
                    env,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, t: Val| {
                        let res = Val { t: format!("{}.1", t.t), ty: ret.clone() };
                        let k = k.clone();
                        let t2 = t.t.clone();
                        let place = place.clone();
                        fx.let_("st", &format!("{}.2.2", t.t), move |fx, st2| {
                            let mut env = env;
                            env.st = Some(st2);
                            let res = res.clone();
                            let k = k.clone();
                            fx.write_place(&place, format!("{t2}.2.1"), env, Rc::new(move |fx: &mut Fcx<'a>, env: Env, _| k(fx, env, res.clone())))
                        })
                    }),
                )
            }),
        )
    }

    /// A call `x.m(|a| body)` of an opaque method that calls its closure at
    /// most once, right away (`Cx::closure_method`: `node.with_data(|d|
    /// elf::load(&mut mm, d))`): `T_m x` gives the closure's argument or an
    /// error; on `Ok(a)` the body runs in place (it may not `return`, use
    /// `?` or define a closure), its value wrapped in `Ok`.
    pub(super) fn closure_method_call(&mut self, m: &'a syn::ExprMethodCall, env: Env, k: K<'a>) -> Option<R<String>> {
        if !self.os() {
            return None;
        }
        let Some(Ty::Obj(o) | Ty::Arc(o)) = self.ty_of(&m.receiver, &env).map(|t| self.deref(&t)) else { return None };
        let sig = self.cx.fns.get(&format!("{o}::{}", m.method)).cloned()?;
        if !sig.opaque || sig.generics.len() != 1 {
            return None;
        }
        let f = self.file();
        Some((|| {
            let [Expr::Closure(cl)] = m.args.iter().collect::<Vec<_>>()[..] else { return err(m.span(), f, "a closure argument") };
            let [Ty::Fn(ps, _)] = &sig.params[..] else { return err(m.span(), f, "a closure method") };
            let Ty::Result(_, e) = sig.ret.clone() else { return err(m.span(), f, "a closure method") };
            let [Pat::Ident(pi)] = cl.inputs.iter().collect::<Vec<_>>()[..] else { return err(cl.span(), f, "a closure `|x| ..`") };
            if pi.by_ref.is_some() || pi.subpat.is_some() || cl.capture.is_some() || cl.asyncness.is_some() {
                return err(cl.span(), f, "a closure `|x| ..`");
            }
            if let Some(sp) = leaves(&cl.body) {
                return err(sp, f, "`return`, `?` or a closure in a closure translated in place");
            }
            for (n, t) in &sig.opaques {
                self.use_opaque(n, t.clone());
            }
            let a = ps[0].clone();
            let pname = pi.ident.to_string();
            let body: &'a Expr = &cl.body;
            let lean = sig.lean.clone();
            self.borrow(
                &m.receiver,
                env,
                None,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, b: Val| {
                    let st = fx.st(&env)?;
                    let op = format!("{lean} {} {st}", b.p());
                    let (a, e, pname, k) = (a.clone(), e.clone(), pname.clone(), k.clone());
                    fx.stateful_call(
                        op,
                        Ty::Result(Box::new(a.clone()), e.clone()),
                        m.span(),
                        env,
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, r: Val| {
                            let (a, e, pname, k) = (a.clone(), e.clone(), pname.clone(), k.clone());
                            // The body's type, for the error branch.
                            let mut envb = env.clone();
                            let mut pv = Var::new(pname.clone(), "_", a.clone());
                            pv.owned = false;
                            envb.vars.push(pv);
                            let Some(rt) = fx.ty_of(body, &envb).filter(|t| !has_infer(t)) else {
                                return err(body.span(), fx.file(), "a closure body whose type is not known");
                            };
                            let rty = Ty::Result(Box::new(rt.clone()), e.clone());
                            fx.with_join(k, &|fx: &mut Fcx<'a>, k: K<'a>| {
                                let x = fx.fresh("x");
                                let mut env2 = env.clone();
                                let mut v = Var::new(pname.clone(), x.clone(), a.clone());
                                v.owned = false;
                                env2.vars.push(v);
                                let mark = env.vars.len();
                                let (rty2, rt2) = (rty.clone(), rt.clone());
                                let k2 = k.clone();
                                let kok: K<'a> = Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                                    if fx.deref(&v.ty) != rt2 {
                                        return err(body.span(), fx.file(), "a closure body of another type");
                                    }
                                    let mut env = env;
                                    env.vars.truncate(mark);
                                    k2(fx, env, Val { t: format!("(Rust.Result.ok {} : {})", v.t, fx.cx.lean_ty(&rty2)), ty: rty2.clone() })
                                });
                                let okb = fx.expr(body, env2, Some(rt.clone()), kok)?;
                                let ev = fx.fresh("e");
                                let errb = k(fx, env.clone(), Val { t: format!("(Rust.Result.err {ev} : {})", fx.cx.lean_ty(&rty)), ty: rty.clone() })?;
                                Ok(format!("(match {} with\n| .ok {x} =>\n{}\n| .err {ev} =>\n{})", r.t, indent(&okb), indent(&errb)))
                            })
                        }),
                    )
                }),
            )
        })())
    }
}

/// A row of a tuple match being compiled: the patterns left, the arm, and
/// the names bound so far (Rust name, Lean term, type).
#[derive(Clone)]
struct Row<'p> {
    /// `None`: `_` (a pattern the row no longer tests).
    pats: Vec<Option<&'p Pat>>,
    arm: usize,
    binds: Vec<(String, String, Ty)>,
}

/// `p` with its `|` alternatives spread: every tuple of alternatives.
fn spread<'p>(ps: &[&'p Pat]) -> Vec<Vec<&'p Pat>> {
    let Some((first, rest)) = ps.split_first() else { return vec![vec![]] };
    let heads: Vec<&'p Pat> = match first {
        Pat::Or(o) => o.cases.iter().collect(),
        p => vec![*p],
    };
    let tails = spread(rest);
    let mut out = Vec::new();
    for h in heads {
        for t in &tails {
            let mut v = vec![h];
            v.extend(t.iter().copied());
            out.push(v);
        }
    }
    out
}

/// A pattern that matches everything: `_` or a name.
fn irrefutable(p: Option<&Pat>) -> bool {
    match p {
        None | Some(Pat::Wild(_)) => true,
        Some(Pat::Ident(pi)) => pi.subpat.is_none() && pi.by_ref.is_none() && pi.ident != "None",
        _ => false,
    }
}

impl<'a> Fcx<'a> {
    /// `match (a, b, ..) { .. }` (in the `os` crate): the components are
    /// values that own nothing (a `&x` of an `Option<Arc<T>>` is borrowed);
    /// arms without guards whose patterns are `_`, names, `Some(p)`, `None`
    /// and integer literals, with `|` alternatives. Compiled to nested
    /// `match`es and `if`s column by column, in Rust's arm order (each arm's
    /// body translated on each path reaching it).
    pub(super) fn tuple_match(&mut self, m: &'a syn::ExprMatch, env: Env, exp: Option<Ty>, k: K<'a>) -> Option<R<String>> {
        if !self.os() {
            return None;
        }
        // A match on one value with an integer literal inside a variant's
        // pattern (`UserTrap::Syscall(0)`): compiled as a match of one column.
        fn nested_lit(p: &Pat) -> bool {
            match p {
                Pat::Or(o) => o.cases.iter().any(nested_lit),
                Pat::TupleStruct(ts) => ts.elems.iter().any(|q| matches!(q, Pat::Lit(_)) || nested_lit(q)),
                _ => false,
            }
        }
        if !matches!(&*m.expr, Expr::Tuple(_)) && m.arms.iter().any(|a| nested_lit(&a.pat)) {
            let f = self.file();
            let e: &'a Expr = &m.expr;
            return Some((|| {
                if m.arms.iter().any(|a| matches!(a.pat, Pat::Guard(_))) {
                    return err(m.span(), f, "a match with guards");
                }
                self.expr(
                    e,
                    env,
                    None,
                    Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                        if has_arc(&v.ty) {
                            return err(e.span(), fx.file(), "a match on a value that owns a value");
                        }
                        let mut rows = Vec::new();
                        for (i, arm) in m.arms.iter().enumerate() {
                            for alt in spread(&[&arm.pat]) {
                                rows.push(Row { pats: alt.into_iter().map(Some).collect(), arm: i, binds: vec![] });
                            }
                        }
                        let cols = vec![(v.p(), fx.deref(&v.ty))];
                        let (exp, k) = (exp.clone(), k.clone());
                        fx.with_join(k, &|fx: &mut Fcx<'a>, k: K<'a>| fx.compile_rows(cols.clone(), rows.clone(), m, env.clone(), exp.clone(), k))
                    }),
                )
            })());
        }
        let Expr::Tuple(tu) = &*m.expr else { return None };
        let f = self.file();
        Some((|| {
            if m.arms.iter().any(|a| matches!(a.pat, Pat::Guard(_))) {
                return err(m.span(), f, "a tuple match with guards");
            }
            let comps: Vec<&'a Expr> = tu.elems.iter().collect();
            self.tuple_comps(comps, Vec::new(), m, env, exp, k)
        })())
    }

    fn tuple_comps(&mut self, comps: Vec<&'a Expr>, done: Vec<Val>, m: &'a syn::ExprMatch, env: Env, exp: Option<Ty>, k: K<'a>) -> R<String> {
        let Some((first, rest)) = comps.split_first() else {
            return self.tuple_rows(done, m, env, exp, k);
        };
        let rest = rest.to_vec();
        let (e, by_ref): (&'a Expr, bool) = match first {
            Expr::Reference(r) if r.mutability.is_none() => (&r.expr, true),
            e => (*e, false),
        };
        let cont: K<'a> = Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
            let ty = if by_ref { borrowed_ref(&v.ty) } else { v.ty.clone() };
            if has_arc(&ty) {
                return err(e.span(), fx.file(), "a tuple match component that owns a value");
            }
            let mut done = done.clone();
            done.push(Val { t: v.t.clone(), ty });
            fx.tuple_comps(rest.clone(), done, m, env, exp.clone(), k.clone())
        });
        if by_ref { self.borrow(e, env, None, cont) } else { self.expr(e, env, None, cont) }
    }

    fn tuple_rows(&mut self, cols: Vec<Val>, m: &'a syn::ExprMatch, env: Env, exp: Option<Ty>, k: K<'a>) -> R<String> {
        let f = self.file();
        let mut rows = Vec::new();
        for (i, arm) in m.arms.iter().enumerate() {
            let tops: Vec<&'a Pat> = match &arm.pat {
                Pat::Or(o) => o.cases.iter().collect(),
                p => vec![p],
            };
            for t in tops {
                let Pat::Tuple(pt) = t else { return err(t.span(), f, "a tuple pattern") };
                if pt.elems.len() != cols.len() {
                    return err(t.span(), f, "a tuple pattern of the wrong length");
                }
                let ps: Vec<&'a Pat> = pt.elems.iter().collect();
                for alt in spread(&ps) {
                    rows.push(Row { pats: alt.into_iter().map(Some).collect(), arm: i, binds: vec![] });
                }
            }
        }
        // Each column: its term and type (columns leave as they are tested).
        let cols: Vec<(String, Ty)> = cols.into_iter().map(|v| (v.p(), self.deref(&v.ty))).collect();
        self.with_join(k, &|fx: &mut Fcx<'a>, k: K<'a>| fx.compile_rows(cols.clone(), rows.clone(), m, env.clone(), exp.clone(), k))
    }

    fn compile_rows(&mut self, cols: Vec<(String, Ty)>, rows: Vec<Row<'a>>, m: &'a syn::ExprMatch, env: Env, exp: Option<Ty>, k: K<'a>) -> R<String> {
        let f = self.file();
        let Some(r0) = rows.first() else { return Ok(".ub".into()) };
        // Bind the names of irrefutable patterns as their columns' values.
        if r0.pats.iter().all(|p| irrefutable(*p)) {
            let mut r = r0.clone();
            for j in 0..r0.pats.len() {
                r = bind_col(&r, j, &cols);
            }
            let mark = env.vars.len();
            let mut env2 = env.clone();
            for (n, t, ty) in &r.binds {
                let mut v = Var::new(n.clone(), t.clone(), ty.clone());
                v.owned = false;
                env2.vars.push(v);
            }
            let arm = &m.arms[r.arm];
            return self.expr(
                &arm.body,
                env2,
                exp,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                    let k = k.clone();
                    fx.drop_scope(env, mark, Box::new(move |fx, env| k(fx, env, v)))
                }),
            );
        }
        let j = r0.pats.iter().position(|p| !irrefutable(*p)).expect("refutable");
        let (term, ty) = cols[j].clone();
        let Some(p0) = r0.pats[j] else { unreachable!() };
        match (&ty, p0) {
            (Ty::Option(a), _) => {
                let v = self.fresh("v");
                let mut some_rows = Vec::new();
                let mut none_rows = Vec::new();
                for row in &rows {
                    let row = bind_col(row, j, &cols);
                    match row.pats[j] {
                        None | Some(Pat::Wild(_)) => {
                            let mut s = row.clone();
                            s.pats[j] = None;
                            some_rows.push(s);
                            let mut n = row.clone();
                            n.pats.remove(j);
                            none_rows.push(n);
                        }
                        Some(Pat::TupleStruct(ts)) if ts.path.is_ident("Some") && ts.elems.len() == 1 => {
                            let mut s = row.clone();
                            s.pats[j] = Some(&ts.elems[0]);
                            some_rows.push(s);
                        }
                        Some(Pat::Ident(pi)) if pi.ident == "None" && pi.subpat.is_none() => {
                            let mut n = row.clone();
                            n.pats.remove(j);
                            none_rows.push(n);
                        }
                        Some(Pat::Path(pp)) if pp.path.is_ident("None") => {
                            let mut n = row.clone();
                            n.pats.remove(j);
                            none_rows.push(n);
                        }
                        Some(p) => return err(p.span(), f, "a pattern of an `Option`: `Some(p)`, `None`, `_` or a name"),
                    }
                }
                let mut some_cols = cols.clone();
                some_cols[j] = (v.clone(), (**a).clone());
                let mut none_cols = cols.clone();
                none_cols.remove(j);
                let s = self.compile_rows(some_cols, some_rows, m, env.clone(), exp.clone(), k.clone())?;
                let n = self.compile_rows(none_cols, none_rows, m, env, exp, k)?;
                Ok(format!("(match {term} with\n| .some {v} =>\n{}\n| .none =>\n{})", indent(&s), indent(&n)))
            }
            // An enum of the unit: a `match` on its constructors, each row's
            // pattern for this column replaced by the constructor's fields'.
            (Ty::Adt(e), _) if self.cx.enum_variants(e).is_some() => {
                let vs = self.cx.enum_variants(e).cloned().unwrap_or_default();
                let mut arms_out = Vec::new();
                for vn in &vs {
                    let key = format!("{e}::{vn}");
                    let tys = self.cx.variant_fields.get(&key).cloned().unwrap_or_default();
                    let names = self.cx.variant_names.get(&key).cloned();
                    let xs: Vec<String> = tys.iter().map(|_| self.fresh("x")).collect();
                    let mut vrows = Vec::new();
                    for row in &rows {
                        let row = bind_col(row, j, &cols);
                        let subs: Option<Vec<Option<&'a Pat>>> = match row.pats[j] {
                            None | Some(Pat::Wild(_)) => Some(vec![None; tys.len()]),
                            Some(Pat::Path(pp)) if pp.path.segments.len() == 2 && pp.path.segments[0].ident == e.as_str() => {
                                (pp.path.segments[1].ident == vn.as_str()).then(Vec::new)
                            }
                            Some(Pat::TupleStruct(ts)) if ts.path.segments.len() == 2 && ts.path.segments[0].ident == e.as_str() => {
                                if ts.path.segments[1].ident != vn.as_str() {
                                    None
                                } else if ts.elems.len() != tys.len() || names.is_some() {
                                    return err(ts.span(), f, "a pattern of the wrong number of fields");
                                } else {
                                    Some(ts.elems.iter().map(Some).collect())
                                }
                            }
                            Some(Pat::Struct(ps)) if ps.path.segments.len() == 2 && ps.path.segments[0].ident == e.as_str() => {
                                if ps.path.segments[1].ident != vn.as_str() {
                                    None
                                } else {
                                    let Some(ns) = &names else { return err(ps.span(), f, "no variant with named fields") };
                                    let mut sub: Vec<Option<&'a Pat>> = vec![None; ns.len()];
                                    for fp in &ps.fields {
                                        let Member::Named(id) = &fp.member else { return err(fp.span(), f, "a field by name") };
                                        let Some(i) = ns.iter().position(|n| id == n) else { return err(fp.span(), f, format!("no field `{id}`")) };
                                        sub[i] = Some(&fp.pat);
                                    }
                                    if ps.rest.is_none() && sub.iter().any(|q| q.is_none()) {
                                        return err(ps.span(), f, "a pattern missing fields");
                                    }
                                    Some(sub)
                                }
                            }
                            Some(p) => return err(p.span(), f, "a constructor pattern of the enum, `_` or a name"),
                        };
                        if let Some(sub) = subs {
                            let mut r = row.clone();
                            r.pats.splice(j..j + 1, sub);
                            vrows.push(r);
                        }
                    }
                    let mut vcols = cols.clone();
                    vcols.splice(j..j + 1, xs.iter().cloned().zip(tys.iter().cloned()));
                    let body = self.compile_rows(vcols, vrows, m, env.clone(), exp.clone(), k.clone())?;
                    let args: String = xs.iter().map(|x| format!(" {x}")).collect();
                    arms_out.push(format!("| .{}{args} =>\n{}", lean_ident(vn), indent(&body)));
                }
                Ok(format!("(match {term} with\n{})", arms_out.join("\n")))
            }
            (Ty::U64 | Ty::U32 | Ty::U16 | Ty::U8, Pat::Lit(pl)) => {
                let (lv, _) = lit(&pl.lit, Some(&ty), f)?;
                let mut yes = Vec::new();
                let mut no = Vec::new();
                for row in &rows {
                    let row = bind_col(row, j, &cols);
                    match row.pats[j] {
                        None | Some(Pat::Wild(_)) => {
                            let mut y = row.clone();
                            y.pats.remove(j);
                            yes.push(y);
                            no.push(row.clone());
                        }
                        Some(Pat::Lit(l2)) => {
                            let (v2, _) = lit(&l2.lit, Some(&ty), f)?;
                            if v2 == lv {
                                let mut y = row.clone();
                                y.pats.remove(j);
                                yes.push(y);
                            } else {
                                no.push(row.clone());
                            }
                        }
                        Some(p) => return err(p.span(), f, "an integer pattern: a literal, `_` or a name"),
                    }
                }
                let mut yes_cols = cols.clone();
                yes_cols.remove(j);
                let a = self.compile_rows(yes_cols, yes, m, env.clone(), exp.clone(), k.clone())?;
                let b = self.compile_rows(cols, no, m, env, exp, k)?;
                Ok(format!("(if {term} = {lv} then\n{}\nelse\n{})", indent(&a), indent(&b)))
            }
            (_, p) => err(p.span(), f, "an unsupported pattern in a tuple match"),
        }
    }
}

/// A row whose pattern in column `j` is a name: the name bound to the
/// column's value, the pattern `_`.
fn bind_col<'p>(row: &Row<'p>, j: usize, cols: &[(String, Ty)]) -> Row<'p> {
    let mut r = row.clone();
    if let Some(Pat::Ident(pi)) = row.pats[j]
        && irrefutable(row.pats[j])
    {
        r.binds.push((pi.ident.to_string(), cols[j].0.clone(), cols[j].1.clone()));
        r.pats[j] = None;
    }
    r
}

/// The type of `&x` for `x` of type `t`: an `Arc` (in an `Option`) is its
/// object's address.
fn borrowed_ref(t: &Ty) -> Ty {
    match t {
        Ty::Arc(o) => Ty::Obj(o.clone()),
        Ty::Option(a) => Ty::Option(Box::new(borrowed_ref(a))),
        t => t.clone(),
    }
}

/// Whether a block calls `T::f(..)` (by its last two path segments).
pub(super) fn calls_in(b: &Block, f: &str, t: &str) -> bool {
    struct V<'x>(bool, &'x str, &'x str);
    impl<'ast> syn::visit::Visit<'ast> for V<'_> {
        fn visit_expr_call(&mut self, c: &'ast syn::ExprCall) {
            if let Expr::Path(p) = &*c.func {
                let segs: Vec<String> = p.path.segments.iter().map(|s| s.ident.to_string()).collect();
                if segs.len() >= 2 && segs[segs.len() - 1] == self.1 && segs[segs.len() - 2] == self.2 {
                    self.0 = true;
                }
            }
            syn::visit::visit_expr_call(self, c);
        }
    }
    let mut v = V(false, f, t);
    syn::visit::Visit::visit_block(&mut v, b);
    v.0
}

/// Whether a block calls a method of one of these names.
pub(super) fn methods_in(b: &Block, names: &[&str]) -> bool {
    struct V<'x>(bool, &'x [&'x str]);
    impl<'ast> syn::visit::Visit<'ast> for V<'_> {
        fn visit_expr_method_call(&mut self, m: &'ast syn::ExprMethodCall) {
            if self.1.iter().any(|n| m.method == n) {
                self.0 = true;
            }
            syn::visit::visit_expr_method_call(self, m);
        }
    }
    let mut v = V(false, names);
    syn::visit::Visit::visit_block(&mut v, b);
    v.0
}

/// An object field's initializer that has no effect and owns nothing the
/// translation drops: a literal, `None`, a path, a field of a path, or a
/// constructor `W::new(e)` of one.
fn inert_init(e: &Expr) -> bool {
    match e {
        Expr::Lit(_) | Expr::Path(_) => true,
        Expr::Field(fe) => matches!(&*fe.base, Expr::Path(_)),
        Expr::Call(c) => {
            matches!(&*c.func, Expr::Path(p) if p.path.segments.last().is_some_and(|s| s.ident == "new"))
                && c.args.len() == 1
                && inert_init(&c.args[0])
        }
        _ => false,
    }
}

/// `W::new(e)` (a lock, an atomic, a `Mutex` around a field's value): `e`.
fn unwrap_new(e: &Expr) -> &Expr {
    match e {
        Expr::Call(c)
            if c.args.len() == 1
                && matches!(&*c.func, Expr::Path(p) if p.path.segments.len() == 2 && p.path.segments[1].ident == "new") =>
        {
            &c.args[0]
        }
        _ => e,
    }
}

/// `t` with the structs with drop glue held by locals (`Glue`) as plain
/// values.
fn plain(t: &Ty) -> Ty {
    match t {
        Ty::Glue(n) => Ty::Adt(n.clone()),
        Ty::Option(a) => Ty::Option(Box::new(plain(a))),
        t => t.clone(),
    }
}

impl<'a> Fcx<'a> {
    /// `Arc::new(T { .. })` for an object `T` whose `Arc`s are counted (in
    /// the `os` crate): the fields' values in order; an allocation
    /// (`Rust.Heap.grow`, which may fail) at the next address of the run
    /// (`Rust.Arc.new`: count 1; `.ub` if that address is null or an object's
    /// that is alive); the modelled fields set at that address (a lock's or
    /// an atomic's `new(e)` gives `e`). The fields the unit does not model
    /// must have initializers without effect that own nothing.
    pub(super) fn arc_new(&mut self, c: &'a syn::ExprCall, args: &[&'a Expr], env: Env, k: K<'a>) -> R<String> {
        let f = self.file();
        let [Expr::Struct(se)] = args else { return err(c.span(), f, "`Arc::new` of a struct expression of an object") };
        let Some(o) = path_string(&Expr::Path(syn::ExprPath { attrs: vec![], qself: None, path: se.path.clone() })) else {
            return err(c.span(), f, "`Arc::new` of a struct expression of an object");
        };
        if !self.cx.unit.arcs.contains(&o.as_str()) {
            return err(c.span(), f, format!("`Arc::new` of `{o}`, not a counted object (`Unit::arcs`)"));
        }
        if se.rest.is_some() || se.qself.is_some() {
            return err(se.span(), f, "every field must be given");
        }
        let fields = self.cx.objects[&o].clone();
        let mut es: Vec<(&'a Expr, Option<Ty>)> = Vec::new();
        let mut names: Vec<(String, Ty)> = Vec::new();
        for fv in &se.fields {
            let Member::Named(id) = &fv.member else { return err(fv.span(), f, "unnamed field") };
            let n = id.to_string();
            match fields.iter().find(|(m, _)| *m == n) {
                Some((_, t)) => {
                    let inner = match t {
                        Ty::Lock(i) | Ty::Atomic(i) => (**i).clone(),
                        t => t.clone(),
                    };
                    let e: &'a Expr = match t {
                        Ty::Lock(_) | Ty::Atomic(_) => unwrap_new(&fv.expr),
                        _ => &fv.expr,
                    };
                    es.push((e, Some(inner.clone())));
                    names.push((n, inner));
                }
                None => {
                    if !inert_init(&fv.expr) {
                        return err(fv.expr.span(), f, format!("the initializer of `{o}::{n}` (not modelled) must have no effect"));
                    }
                    if let Expr::Path(_) = &fv.expr
                        && let Some(i) = env.find(&path_string(&fv.expr).unwrap_or_default())
                        && (owns(&env.vars[i].ty) || has_arc(&env.vars[i].ty))
                    {
                        return err(fv.expr.span(), f, format!("`{o}::{n}` (not modelled) takes a value that owns something"));
                    }
                }
            }
        }
        for (n, _) in &fields {
            if !se.fields.iter().any(|fv| matches!(&fv.member, Member::Named(id) if id == n)) {
                return err(se.span(), f, format!("the field `{n}` of `{o}` is not given"));
            }
        }
        if !self.cx.uses_objs || !self.cx.unit.heap {
            return err(c.span(), f, "`Arc::new` in a unit without objects' addresses or a heap");
        }
        self.exprs(
            es,
            env,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                for ((n, t), v) in names.iter().zip(&vs) {
                    if plain(&fx.deref(&v.ty)) != *t && v.ty != Ty::Infer {
                        return err(se.span(), fx.file(), format!("the field `{n}` of another type"));
                    }
                }
                let st = fx.st(&env)?;
                let h = fx.fresh("h");
                let r = fx.fresh("a");
                let st2 = fx.fresh("st");
                let mut sets = vec![
                    format!("{o}_strong := {r}.2.1"),
                    format!("objs := {r}.2.2"),
                    format!("heap := {h}"),
                ];
                for ((n, _), v) in names.iter().zip(&vs) {
                    sets.push(format!("{o}_{n} := Rust.Field.set {st}.{o}_{n} {r}.1 {}", v.p()));
                }
                let mut env = env;
                env.st = Some(st2.clone());
                let body = k(fx, env, Val { t: format!("{r}.1"), ty: Ty::Arc(o.clone()) })?;
                Ok(format!(
                    "Rust.bind (Rust.Heap.grow {st}.heap) (fun {h} =>\nRust.bind (Rust.Arc.new {st}.{o}_strong {st}.objs) (fun {r} =>\nlet {st2} := {{ {st} with {} }}\n{body}))",
                    sets.join(", ")
                ))
            }),
        )
    }
}

impl<'a> Fcx<'a> {
    /// `T::f()` for a record `T` (`Unit::records`) and a `const fn f` of it
    /// with no parameters whose body is a struct expression
    /// (`TrapFrame::zeroed()`): the record of the listed fields' values,
    /// constants (the other fields are not part of the record).
    pub(super) fn record_ctor(&mut self, c: &'a syn::ExprCall, full: &str, env: Env, k: K<'a>) -> Option<R<String>> {
        let mut segs = full.rsplitn(3, "::");
        let fname = segs.next()?;
        let tname = segs.next()?;
        let rec = self.cx.unit.records.iter().find(|r| r.name == tname)?;
        let (ps, se) = self.cx.const_ctors.get(&format!("{tname}::{fname}"))?.clone();
        if !ps.is_empty() {
            return None;
        }
        let f = self.file();
        Some((|| {
            let fields = self.cx.structs.get(tname).cloned().unwrap_or_default();
            let mut parts = Vec::new();
            for n in rec.fields {
                let Some((_, t)) = fields.iter().find(|(m, _)| m == n) else { return err(c.span(), f, "a record field") };
                let Some(fv) = se.fields.iter().find(|fv| matches!(&fv.member, Member::Named(id) if id == n)) else {
                    return err(c.span(), f, format!("`{tname}::{fname}` does not give the field `{n}`"));
                };
                let (v, _) = self.cx.const_val(&fv.expr, Some(t))?;
                parts.push(format!("{} := {v}", lean_ident(n)));
            }
            k(self, env, Val { t: format!("({{ {} }} : {tname})", parts.join(", ")), ty: Ty::Adt(tname.to_string()) })
        })())
    }
}

impl<'a> Fcx<'a> {
    /// `format!("..{}..", x, ..)` (in the `os` crate): a string literal whose
    /// only placeholders are `{}`, and integer arguments: the text with each
    /// `{}` the next argument in decimal (`Rust.decimal`).
    pub(super) fn os_format(&mut self, m: &'a syn::Macro, args: &'a [Expr], env: Env, k: K<'a>) -> R<String> {
        let f = self.file();
        let Some((fmt, rest)) = args.split_first() else { return err(m.span(), f, "`format!` without a format string") };
        let Expr::Lit(syn::ExprLit { lit: Lit::Str(ls), .. }) = fmt else { return err(fmt.span(), f, "a format string literal") };
        let text = ls.value();
        // The pieces between the placeholders, and the placeholders: `{}`
        // (`false`) or `{:#x}` (`true`, hexadecimal with `0x`).
        let mut pieces: Vec<String> = vec![String::new()];
        let mut holes: Vec<bool> = Vec::new();
        let mut t: &str = &text;
        while !t.is_empty() {
            if let Some(r) = t.strip_prefix("{}") {
                holes.push(false);
                pieces.push(String::new());
                t = r;
            } else if let Some(r) = t.strip_prefix("{:#x}") {
                holes.push(true);
                pieces.push(String::new());
                t = r;
            } else {
                let ch = t.chars().next().expect("char");
                if ch == '{' || ch == '}' {
                    return err(fmt.span(), f, "a format string whose only placeholders are `{}` and `{:#x}`, one per argument");
                }
                pieces.last_mut().expect("piece").push(ch);
                t = &t[ch.len_utf8()..];
            }
        }
        if holes.len() != rest.len() {
            return err(fmt.span(), f, "a format string whose only placeholders are `{}` and `{:#x}`, one per argument");
        }
        let pieces: Vec<String> = pieces.iter().map(|p| bytes_list(p.as_bytes())).collect();
        let es: Vec<(&'a Expr, Option<Ty>)> = rest.iter().map(|a| (a, None)).collect();
        self.exprs(
            es,
            env,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                // `{}` of an enum of the unit: its `Display`, the parameter of
                // the unit's `extern_opaque` entry `<module>::E::fmt` (a
                // function of the state, called in order).
                let mut displays: Vec<(usize, String)> = Vec::new();
                for (i, (v, hex)) in vs.iter().zip(&holes).enumerate() {
                    if let Ty::Adt(e) = fx.deref(&v.ty)
                        && !*hex
                    {
                        let Some(o) = fx.cx.unit.extern_opaque.iter().find(|o| o.path.ends_with(&format!("::{e}::fmt"))) else {
                            return err(m.span(), fx.file(), format!("`format!` of a `{e}` without its `Display` (`{e}::fmt` in `Unit::extern_opaque`)"));
                        };
                        let sig: syn::Signature = syn::parse_str(o.sig).map_err(|x| format!("`{}`: {x}", o.sig))?;
                        let name = sig.ident.to_string();
                        fx.use_opaque(&name, format!("{e} → St → Rust.Out ((List UInt8) × St)"));
                        displays.push((i, name));
                    }
                }
                let (pieces, holes, k, vs2, holes2) = (pieces.clone(), holes.clone(), k.clone(), vs.clone(), holes.clone());
                let build = move |fx: &mut Fcx<'a>, env: Env, shown: Vec<String>| -> R<String> {
                    let mut parts = vec![pieces[0].clone()];
                    let mut d = 0;
                    for (i, ((v, p), hex)) in vs.iter().zip(&pieces[1..]).zip(&holes).enumerate() {
                        let s = match (fx.deref(&v.ty), hex) {
                            (Ty::U32 | Ty::U64, false) => format!("Rust.decimal {}.toNat", v.p()),
                            (Ty::U32 | Ty::U64, true) => format!("Rust.hexAlt {}.toNat", v.p()),
                            (Ty::Adt(_), false) if displays.get(d).is_some_and(|(j, _)| *j == i) => {
                                d += 1;
                                shown[d - 1].clone()
                            }
                            _ => return err(m.span(), fx.file(), "`format!` of integers (`{}`, `{:#x}`) and enums with a `Display` only"),
                        };
                        parts.push(format!("({s})"));
                        parts.push(p.clone());
                    }
                    k(fx, env, Val { t: format!("({})", parts.join(" ++ ")), ty: Ty::Str })
                };
                fx.format_displays(&vs2, &holes2, env, Vec::new(), Rc::new(build))
            }),
        )
    }

    /// The `Display`s `format!` calls, in order: each a stateful call of the
    /// parameter `E_fmt` of an enum argument (`os_format`).
    #[allow(clippy::type_complexity)]
    fn format_displays(
        &mut self,
        vs: &[Val],
        holes: &[bool],
        env: Env,
        done: Vec<String>,
        k: Rc<dyn Fn(&mut Fcx<'a>, Env, Vec<String>) -> R<String> + 'a>,
    ) -> R<String> {
        let i = done.len();
        let pending: Vec<(usize, String)> = vs
            .iter()
            .zip(holes)
            .enumerate()
            .filter_map(|(j, (v, hex))| match self.deref(&v.ty) {
                Ty::Adt(e) if !*hex => Some((j, e)),
                _ => None,
            })
            .collect();
        let Some((j, e)) = pending.get(i).cloned() else { return k(self, env, done) };
        let o = self
            .cx
            .unit
            .extern_opaque
            .iter()
            .find(|o| o.path.ends_with(&format!("::{e}::fmt")))
            .ok_or_else(|| format!("{}: no `Display` of `{e}`", self.file()))?;
        let sig: syn::Signature = syn::parse_str(o.sig).map_err(|x| format!("`{}`: {x}", o.sig))?;
        let name = sig.ident.to_string();
        let st = self.st(&env)?;
        let op = format!("{name} {} {st}", vs[j].p());
        let vs2 = vs.to_vec();
        let holes2 = holes.to_vec();
        self.stateful_call(
            op,
            Ty::Str,
            Span::call_site(),
            env,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, s: Val| {
                let mut done = done.clone();
                done.push(s.t);
                fx.format_displays(&vs2, &holes2, env, done, k.clone())
            }),
        )
    }

    /// `b.spawn(move || f(x, ..))` for a `Builder` `b` of the core crate (in
    /// the `os` crate), `f` a function of the unit and `x, ..` locals: the
    /// parameter `Builder_spawn_f : Builder → τ.. → St → Rust.Out ((Rust.Result
    /// JoinHandle Unit) × St)` makes a thread that will run `f(x, ..)`. The
    /// locals are moved into the closure: on `Ok` the new thread owns them;
    /// on `Err` `Builder::spawn` dropped the closure, and with it them (here,
    /// right after the call).
    pub(super) fn builder_spawn(&mut self, m: &'a syn::ExprMethodCall, env: Env, k: K<'a>) -> Option<R<String>> {
        if !self.os() || m.method != "spawn" || self.ty_of(&m.receiver, &env) != Some(Ty::Ext("Builder")) {
            return None;
        }
        let f = self.file();
        Some((|| {
            let [Expr::Closure(cl)] = m.args.iter().collect::<Vec<_>>()[..] else { return err(m.span(), f, "a closure argument") };
            if cl.capture.is_none() || !cl.inputs.is_empty() {
                return err(cl.span(), f, "a `move ||` closure");
            }
            let Expr::Call(call) = &*cl.body else { return err(cl.body.span(), f, "a closure `move || f(x, ..)`") };
            let Some(fname) = path_string(&call.func) else { return err(call.span(), f, "a closure `move || f(x, ..)`") };
            if fname.contains("::") {
                return err(call.span(), f, "a function of the file");
            }
            let mut idx = Vec::new();
            for a in &call.args {
                let Some(i) = env.find(&path_string(a).unwrap_or_default()) else {
                    return err(a.span(), f, "the arguments of the thread's function must be locals");
                };
                if idx.contains(&i) {
                    return err(a.span(), f, "a local passed twice");
                }
                idx.push(i);
            }
            let pname = format!("Builder_spawn_{fname}");
            let mut lt = vec!["Nat".to_string()];
            for &i in &idx {
                lt.push(self.cx.lean_ty(&plain(&env.vars[i].ty)));
            }
            lt.push("St".into());
            self.use_opaque(&pname, format!("{} → Rust.Out ((Rust.Result Nat Unit) × St)", lt.join(" → ")));
            self.expr(
                &m.receiver,
                env,
                None,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, b: Val| {
                    let mut env = env;
                    let mut a = vec![b.p()];
                    // Moved into the closure; owned values dropped on `Err`.
                    let mut moved = Vec::new();
                    for &i in &idx {
                        if owns(&env.vars[i].ty) {
                            if !env.vars[i].owned {
                                return err(cl.span(), fx.file(), format!("`{}` moved twice", env.vars[i].rust));
                            }
                            env.vars[i].owned = false;
                            moved.push((env.vars[i].lean.clone(), env.vars[i].ty.clone()));
                        }
                        a.push(env.vars[i].lean.clone());
                    }
                    let st = fx.st(&env)?;
                    a.push(st);
                    let op = format!("{} {}", pname, a.join(" "));
                    let ty = Ty::Result(Box::new(Ty::Ext("JoinHandle")), Box::new(Ty::Unit));
                    let (k, moved) = (k.clone(), moved.clone());
                    fx.stateful_call(
                        op,
                        ty.clone(),
                        m.span(),
                        env,
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, r: Val| {
                            let (k, moved, ty) = (k.clone(), moved.clone(), ty.clone());
                            fx.with_join(k, &|fx: &mut Fcx<'a>, k: K<'a>| {
                                let h = fx.fresh("h");
                                let okb = k(fx, env.clone(), Val { t: format!("(Rust.Result.ok {h} : Rust.Result Nat Unit)"), ty: ty.clone() })?;
                                // Drop what the closure held, in order, then `k`.
                                fn drops<'a>(fx: &mut Fcx<'a>, ms: &[(String, Ty)], env: Env, k: K<'a>, ty: Ty) -> R<String> {
                                    let Some(((x, t), rest)) = ms.split_first() else {
                                        return k(fx, env, Val { t: "(Rust.Result.err () : Rust.Result Nat Unit)".into(), ty });
                                    };
                                    let rest = rest.to_vec();
                                    fx.drop_val(x, t, env, move |fx, env| drops(fx, &rest, env, k, ty))
                                }
                                let errb = drops(fx, &moved, env.clone(), k.clone(), ty.clone())?;
                                Ok(format!("(match {} with\n| .ok {h} =>\n{}\n| .err _ =>\n{})", r.t, indent(&okb), indent(&errb)))
                            })
                        }),
                    )
                }),
            )
        })())
    }
}

impl<'a> Fcx<'a> {
    /// The drop of a value of type `t` as a Lean function (`T → St →
    /// Rust.Out (Unit × St)`), for types with `Arc`s or drop glue nested in
    /// `Option`s, `Result`s (whose error owns nothing) and `Vec`s (in the
    /// `os` crate); `None` if `t` has none or is not such a type.
    pub(super) fn drop_fun(&mut self, t: &Ty) -> Option<String> {
        match t {
            Ty::Arc(o) | Ty::Owned(o) if self.cx.opaque_drop(o) => {
                let pname = format!("drop_{o}");
                let lt = self.cx.lean_ty(t);
                self.use_opaque(&pname, format!("{lt} → St → Rust.Out (Unit × St)"));
                Some(pname)
            }
            Ty::Arc(o) | Ty::Glue(o) if self.cx.glues.contains_key(o) => {
                let (lean, ops) = self.cx.glues[o].clone();
                let mut head = format!("{lean} c");
                for (n, ty) in &ops {
                    self.use_opaque(n, ty.clone());
                    head.push(' ');
                    head.push_str(n);
                }
                Some(format!("({head})"))
            }
            Ty::Option(a) => Some(format!("(Rust.dropOptM {})", self.drop_fun(a)?)),
            Ty::Result(a, e) if !has_arc(e) => Some(format!("(Rust.dropResM {})", self.drop_fun(a)?)),
            Ty::Vec(a) => Some(format!("(Rust.dropListM {})", self.drop_fun(a)?)),
            _ => None,
        }
    }

    /// The drop of a value of a type `drop_fun` covers: the text before and
    /// after the continuation, and its environment.
    pub(super) fn nested_drop_val(&mut self, x: &str, t: &Ty, env: Env) -> Option<R<(String, Env, String)>> {
        if !self.os() || !has_arc(t) {
            return None;
        }
        Some((|| {
            let Some(d) = self.drop_fun(t) else {
                return Err(format!("{}: a value of a type holding `Arc`s whose drop is not modelled is dropped", self.file()));
            };
            let st = self.st(&env)?;
            let r = self.fresh("r");
            let st2 = self.fresh("st");
            let mut env = env;
            env.st = Some(st2.clone());
            Ok((format!("Rust.bind ({d} {} {st}) (fun {r} =>\nlet {st2} := {r}.2\n", paren(x)), env, ")".to_string()))
        })())
    }
}

impl<'a> Fcx<'a> {
    /// The function's early return of the error `e` of type `ety` (`?`),
    /// converted with `From` if the function's error type is another.
    fn return_err(&mut self, span: Span, env: &Env, e: &str, ety: &Ty) -> R<String> {
        let f = self.file();
        let Ty::Result(_, e2) = self.ret.clone() else { return err(span, f, "`?` on a `Result` in a function returning another type") };
        if *e2 != *ety && *e2 != Ty::Infer && *ety != Ty::Infer {
            let Some(l) = self.cx.conversion(ety, e2.as_ref()) else { return err(span, f, "`?` would need a `From` conversion") };
            let e3 = self.fresh("e");
            let r = self.finish(env, &Val { t: format!("Rust.Result.err {e3}"), ty: Ty::Result(Box::new(Ty::Infer), e2.clone()) })?;
            return Ok(format!("Rust.bind ({l} c {e}) (fun {e3} =>\n{r})"));
        }
        self.finish(env, &Val { t: format!("Rust.Result.err {e}"), ty: Ty::Result(Box::new(Ty::Infer), e2) })
    }

    /// `x.m(|a| body)?` and `x.m(|a| body)??` for an opaque method that
    /// calls its closure at most once (`Cx::closure_method`): as
    /// `closure_method_call`, the method's error returned at once and, for
    /// `??`, the body's `Result` tested by the second `?`.
    pub(super) fn closure_try(&mut self, t: &'a syn::ExprTry, env: Env, k: K<'a>) -> Option<R<String>> {
        if !self.os() {
            return None;
        }
        let (call, twice) = match &*t.expr {
            Expr::Try(t2) => match &*t2.expr {
                Expr::MethodCall(m) => (m, true),
                _ => return None,
            },
            Expr::MethodCall(m) => (m, false),
            _ => return None,
        };
        let Some(Ty::Obj(o) | Ty::Arc(o)) = self.ty_of(&call.receiver, &env).map(|t| self.deref(&t)) else { return None };
        let sig = self.cx.fns.get(&format!("{o}::{}", call.method)).cloned()?;
        if !sig.opaque || sig.generics.len() != 1 {
            return None;
        }
        let f = self.file();
        Some((|| {
            let [Expr::Closure(cl)] = call.args.iter().collect::<Vec<_>>()[..] else { return err(call.span(), f, "a closure argument") };
            let [Ty::Fn(ps, _)] = &sig.params[..] else { return err(call.span(), f, "a closure method") };
            let Ty::Result(_, e) = sig.ret.clone() else { return err(call.span(), f, "a closure method") };
            let [Pat::Ident(pi)] = cl.inputs.iter().collect::<Vec<_>>()[..] else { return err(cl.span(), f, "a closure `|x| ..`") };
            if pi.by_ref.is_some() || pi.subpat.is_some() || cl.capture.is_some() || cl.asyncness.is_some() {
                return err(cl.span(), f, "a closure `|x| ..`");
            }
            if let Some(sp) = leaves(&cl.body) {
                return err(sp, f, "`return`, `?` or a closure in a closure translated in place");
            }
            for (n, ty) in &sig.opaques {
                self.use_opaque(n, ty.clone());
            }
            let a = ps[0].clone();
            let pname = pi.ident.to_string();
            let body: &'a Expr = &cl.body;
            let lean = sig.lean.clone();
            let e = *e;
            self.borrow(
                &call.receiver,
                env,
                None,
                Rc::new(move |fx: &mut Fcx<'a>, env: Env, b: Val| {
                    let st = fx.st(&env)?;
                    let op = format!("{lean} {} {st}", b.p());
                    let (a, e, pname, k) = (a.clone(), e.clone(), pname.clone(), k.clone());
                    fx.stateful_call(
                        op,
                        Ty::Result(Box::new(a.clone()), Box::new(e.clone())),
                        call.span(),
                        env,
                        Rc::new(move |fx: &mut Fcx<'a>, env: Env, r: Val| {
                            let x = fx.fresh("x");
                            let ev = fx.fresh("e");
                            let errb = fx.return_err(t.span(), &env, &ev, &e)?;
                            let mut env2 = env.clone();
                            let mut v = Var::new(pname.clone(), x.clone(), a.clone());
                            v.owned = false;
                            env2.vars.push(v);
                            let mark = env.vars.len();
                            let k2 = k.clone();
                            let kb: K<'a> = Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                                let mut env = env;
                                env.vars.truncate(mark);
                                if !twice {
                                    return k2(fx, env, v);
                                }
                                // The second `?`, on the body's `Result`.
                                let Ty::Result(okt, et) = fx.deref(&v.ty) else {
                                    return err(t.span(), fx.file(), "`??` on a closure whose body is not a `Result`");
                                };
                                let y = fx.fresh("x");
                                let e2 = fx.fresh("e");
                                let okb = k2(fx, env.clone(), Val { t: y.clone(), ty: *okt })?;
                                let errb = fx.return_err(t.span(), &env, &e2, &et)?;
                                Ok(format!("(match {} with\n| .ok {y} =>\n{}\n| .err {e2} =>\n{})", v.p(), indent(&okb), indent(&errb)))
                            });
                            let okb = fx.expr(body, env2, None, kb)?;
                            Ok(format!("(match {} with\n| .ok {x} =>\n{}\n| .err {ev} =>\n{})", r.t, indent(&okb), indent(&errb)))
                        }),
                    )
                }),
            )
        })())
    }
}

impl<'s> Cx<'s> {
    /// `static NAME: WaitQueue = WaitQueue::new();` of the core crate (in the
    /// `os` crate): a wait queue. Waiting on it (`wait_until`) is
    /// `Rust.waitUntil` with the parameter `NAME_block` (what the rest of the
    /// system does while the thread is blocked on it, as the thread sees it);
    /// `wait_until_interruptible` also takes `NAME_interrupted` (whether the
    /// thread was interrupted, checked before it blocks).
    pub(super) fn wait_queue_static(&mut self, s: &syn::ItemStatic, out: &mut String) -> Option<R<()>> {
        if self.unit.mutex_type.is_empty() {
            return None;
        }
        let Type::Path(p) = &*s.ty else { return None };
        if !p.path.is_ident("WaitQueue") || self.resolve("WaitQueue") != "preemptive_threads::sync::WaitQueue" {
            return None;
        }
        let f = self.file().to_string();
        Some((|| {
            let ok = matches!(&*s.expr, Expr::Call(c) if c.args.is_empty() && path_string(&c.func).as_deref() == Some("WaitQueue::new"));
            if !ok {
                return err(s.expr.span(), &f, "a wait queue made by `WaitQueue::new()`");
            }
            let name = s.ident.to_string();
            let (a, b) = (line_of(s.static_token.span), line_of(s.semi_token.span));
            let _ = writeln!(
                out,
                "/-! {}: `static {name}` is a wait queue: a wait on it (`wait_until`) is\n`Rust.waitUntil {name}_block`, `wait_until_interruptible` `Rust.waitUntilI {name}_interrupted\n{name}_block`, `wake_all` `{name}_wake_all`, with these as parameters. -/\n",
                self.lines(a, b)
            );
            self.wait_queues.push(name);
            Ok(())
        })())
    }
}

impl<'a> Fcx<'a> {
    /// `let mut f = || body;` (in the `os` crate): a closure kept by name,
    /// translated where a wait queue calls it (`q.wait_until(&mut f)`). It
    /// takes no parameter; its body may not `return`, use `?` or define a
    /// closure, and the variables it captures and assigns are the state it
    /// passes along.
    pub(super) fn local_closure(&mut self, l: &'a syn::Local, env: Env, k: K<'a>) -> Option<R<String>> {
        if !self.os() {
            return None;
        }
        let init = l.init.as_ref()?;
        let Expr::Closure(cl) = &*init.expr else { return None };
        let Pat::Ident(pi) = &l.pat else { return None };
        // Only `let mut f = || ..;` (an `FnMut` without parameters); other
        // closures bound to names are the subset's (`sys_spawn`'s `word`).
        if pi.mutability.is_none() || !cl.inputs.is_empty() {
            return None;
        }
        let f = self.file();
        Some((|| {
            if cl.capture.is_some() || cl.asyncness.is_some() || !matches!(cl.output, ReturnType::Default) {
                return err(cl.span(), f, "a local closure `|| ..`");
            }
            if let Some(sp) = returns(&cl.body) {
                return err(sp, f, "`return` or `?` in a local closure");
            }
            let name = pi.ident.to_string();
            self.local_closures.insert(name.clone(), cl);
            let mut env = env;
            let mut v = Var::new(name, String::new(), Ty::Unit);
            v.owned = false;
            env.vars.push(v);
            k(self, env, Val::unit())
        })())
    }

    /// `Q.wait_until(&mut f)` and `Q.wait_until_interruptible(&mut f)` for a
    /// wait queue `Q` and a local closure `f` (in the `os` crate): `f`'s body
    /// as a function of the variables it assigns (`S → St → Rust.Out (Bool ×
    /// S × St)`), called until it returns `true` (`Rust.waitUntil`,
    /// `Rust.waitUntilI`: at most `st.waits` blocks; the interruptible wait
    /// gives `Err(())` if the thread is interrupted before it blocks). The
    /// variables take the values the last call leaves.
    pub(super) fn wait_call(&mut self, m: &'a syn::ExprMethodCall, env: Env, k: K<'a>) -> Option<R<String>> {
        if !self.os() {
            return None;
        }
        let q = path_string(&m.receiver)?;
        if !self.cx.wait_queues.contains(&q) {
            return None;
        }
        let f = self.file();
        let method = m.method.to_string();
        // `Q.wake_all()`: the parameter `Q_wake_all` (it makes the threads
        // blocked on `Q` runnable: their steps, as `Q_block` is theirs).
        if method == "wake_all" {
            return Some((|| {
                if !m.args.is_empty() {
                    return err(m.span(), f, "`wake_all()` takes no arguments");
                }
                let p = format!("{q}_wake_all");
                self.use_opaque(&p, "St → Rust.Out (Unit × St)".into());
                let st = self.st(&env)?;
                self.stateful_call(format!("{p} {st}"), Ty::Unit, m.span(), env, k)
            })());
        }
        Some((|| {
            let intr = match method.as_str() {
                "wait_until" => false,
                "wait_until_interruptible" => true,
                _ => return err(m.span(), f, "a wait queue's `wait_until` or `wait_until_interruptible`"),
            };
            let [Expr::Reference(r)] = m.args.iter().collect::<Vec<_>>()[..] else { return err(m.span(), f, "`&mut f` of a local closure") };
            let Some(cname) = path_string(&r.expr) else { return err(m.span(), f, "`&mut f` of a local closure") };
            let Some(cl) = self.local_closures.get(&cname).copied() else { return err(m.span(), f, "`&mut f` of a local closure") };
            if r.mutability.is_none() {
                return err(m.span(), f, "`&mut f` of a local closure");
            }
            // The variables the body assigns that it captures.
            let block = syn::Block { brace_token: Default::default(), stmts: vec![Stmt::Expr((*cl.body).clone(), None)] };
            let mut assigned: Vec<usize> = Vec::new();
            for n in self.assigned_in(&block) {
                if let Some(i) = env.find(&n)
                    && !assigned.contains(&i)
                {
                    assigned.push(i);
                }
            }
            assigned.sort();
            for &i in &assigned {
                if matches!(env.vars[i].ty, Ty::Guard(_) | Ty::SGuard(_) | Ty::FGuard(..)) {
                    return err(cl.span(), f, "a local closure assigning a lock guard");
                }
            }
            let tys: Vec<Ty> = assigned.iter().map(|&i| env.vars[i].ty.clone()).collect();
            let sty = if tys.len() == 1 { self.cx.lean_ty(&tys[0]) } else { format!("({})", tys.iter().map(|t| self.cx.lean_ty(t)).collect::<Vec<_>>().join(" × ")) };
            let s = self.fresh("s");
            let st = self.fresh("st");
            let mut env2 = env.clone();
            env2.st = Some(st.clone());
            env2.loops = Vec::new();
            env2.loop_base = Vec::new();
            let n = assigned.len();
            for (j, &i) in assigned.iter().enumerate() {
                env2.vars[i].lean = if n == 1 { s.clone() } else { proj(&s, j, n) };
            }
            // Variables not assigned are only read (borrowed): not dropped.
            for (i, v) in env2.vars.iter_mut().enumerate() {
                if !assigned.contains(&i) {
                    v.owned = false;
                }
            }
            let mark = env.vars.len();
            let assigned2 = assigned.clone();
            let fin: K<'a> = Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                if v.ty != Ty::Bool {
                    return err(cl.span(), fx.file(), "a closure returning a `bool`");
                }
                let mut env = env;
                // The closure's own variables are dropped when it returns.
                let vals: Vec<String> = assigned2.iter().map(|&i| env.vars[i].lean.clone()).collect();
                let _ = &mut env;
                let tup = if vals.len() == 1 { vals[0].clone() } else { tuple_term(&vals) };
                Ok(format!(".ok ({}, {tup}, {})", v.t, env.st.clone().expect("state")))
            });
            let fin2 = fin.clone();
            let fin_scoped: K<'a> = Rc::new(move |fx: &mut Fcx<'a>, env: Env, v: Val| {
                let fin = fin2.clone();
                fx.drop_scope(env, mark, Box::new(move |fx, env| fin(fx, env, v)))
            });
            // A loop in the body leaves the closure, not the function: its
            // outcome is the closure's.
            let saved = std::mem::replace(&mut self.out_ty, format!("(Bool × {sty} × St)"));
            let body = self.expr(&cl.body, env2, Some(Ty::Bool), fin_scoped);
            self.out_ty = saved;
            let body = body?;
            let fun = format!("(fun ({s} : {sty}) ({st} : St) =>\n{})", indent(&body));
            let block_p = format!("{q}_block");
            self.use_opaque(&block_p, "St → Rust.Out (Unit × St)".into());
            let cur: Vec<String> = assigned.iter().map(|&i| env.vars[i].lean.clone()).collect();
            let init = if cur.len() == 1 { cur[0].clone() } else { tuple_term(&cur) };
            let stv = self.st(&env)?;
            let (op, rty) = if intr {
                let ip = format!("{q}_interrupted");
                self.use_opaque(&ip, "St → Rust.Out (Bool × St)".into());
                (format!("Rust.waitUntilI {ip} {block_p} {fun} {stv}.waits {init} {stv}"), true)
            } else {
                (format!("Rust.waitUntil {block_p} {fun} {stv}.waits {init} {stv}"), false)
            };
            let r = self.fresh("w");
            let st2 = self.fresh("st");
            let mut env = env;
            env.st = Some(st2.clone());
            let base = if rty { format!("{r}.1.2") } else { format!("{r}.1") };
            for (j, &i) in assigned.iter().enumerate() {
                env.vars[i].lean = if n == 1 { base.clone() } else { proj(&base, j, n) };
            }
            let res = if rty {
                Val { t: format!("{r}.1.1"), ty: Ty::Result(Box::new(Ty::Unit), Box::new(Ty::Unit)) }
            } else {
                Val::unit()
            };
            let rest = k(self, env, res)?;
            Ok(format!("Rust.bind ({op}) (fun {r} =>\nlet {st2} := {r}.2\n{rest})"))
        })())
    }
}

/// The locals a block passes by `&mut x` (a thread's run loop carries them).
pub(super) fn mut_refs_in(b: &Block) -> Vec<String> {
    struct V(Vec<String>);
    impl<'ast> syn::visit::Visit<'ast> for V {
        fn visit_expr_reference(&mut self, r: &'ast syn::ExprReference) {
            if r.mutability.is_some()
                && let Some(n) = path_string(&r.expr).filter(|p| !p.contains("::"))
            {
                self.0.push(n);
            }
            syn::visit::visit_expr_reference(self, r);
        }
    }
    let mut v = V(Vec::new());
    syn::visit::Visit::visit_block(&mut v, b);
    v.0
}

/// The parts of a loop's combinator call (`loop_parts`' `op`): the state's
/// type, the result's, the initial state and the body.
type LoopCell = Rc<std::cell::RefCell<Option<(String, String, String, String)>>>;

/// Where a thread's run loop is in the translation of its function's body.
const THREAD_MARK: &str = "\u{1}thread loop\u{1}";

impl<'a> Fcx<'a> {
    /// A thread's run loop (`THREAD_MEASURE`): `loop { body }` (or `let x =
    /// loop { .. break v .. }`) in the function's body, outside any loop,
    /// closure or lock. Its body and what follows it are kept as the parts
    /// of `ThreadParts` (the definitions `f.loop_1` and `f.post`), the loop
    /// itself marked in the body (what precedes it is `f.pre`). The value of
    /// `break v` is carried in the loop state (`THREAD_BRK`, initially a
    /// value no run observes: the loop is only left by `break v`).
    pub(super) fn thread_loop_(&mut self, l: &'a syn::ExprLoop, env: Env, exp: Option<Ty>, k: K<'a>) -> R<String> {
        let f = self.file();
        if l.label.is_some() {
            return err(l.span(), f, "labelled loop");
        }
        if !env.loops.is_empty()
            || env.in_closure
            || env.vars.iter().any(|v| matches!(v.ty, Ty::Guard(_) | Ty::SGuard(_) | Ty::FGuard(..)))
        {
            return err(l.span(), f, "a thread's run loop inside a loop, a closure or a lock");
        }
        if self.thread.is_some() || self.in_thread_loop {
            return err(l.span(), f, "a second run loop in a thread's function");
        }
        if env.st.is_none() {
            return Err(NEEDS_STATE.to_string());
        }
        let bt = exp.unwrap_or(Ty::Unit);
        let init_v = match &bt {
            Ty::I32 | Ty::U32 => "(0 : UInt32)",
            Ty::I64 | Ty::U64 => "(0 : UInt64)",
            Ty::Bool => "false",
            Ty::Unit => "()",
            _ => return err(l.span(), f, "a run loop's value must be an integer, a `bool` or `()`"),
        };
        // The locals of what precedes the loop (other than the function's
        // parameters): the loop and what follows it may not use them, as
        // they are definitions of their own.
        let forbidden: Vec<String> =
            env.vars.iter().filter(|v| !v.lean.is_empty() && !self.fn_params.contains(&v.lean)).map(|v| v.lean.clone()).collect();
        let mut env = env;
        env.vars.push(Var::new(THREAD_BRK, init_v, bt.clone()));
        let cell: LoopCell = Rc::new(std::cell::RefCell::new(None));
        let cell2 = cell.clone();
        let kk: K<'a> = Rc::new(move |fx: &mut Fcx<'a>, env: Env, _v: Val| {
            let mut env = env;
            let Some(i) = env.find(THREAD_BRK) else { return err(l.span(), fx.file(), "the run loop's value is lost") };
            let v = env.vars.remove(i);
            k(fx, env, Val { t: v.lean, ty: bt.clone() })
        });
        self.in_thread_loop = true;
        let p = self.loop_parts(
            &l.body,
            None,
            env,
            None,
            None,
            move |_fx, sty, rty, init, lam| {
                *cell2.borrow_mut() = Some((sty, rty, init, lam));
                Ok(String::new())
            },
            kk,
        );
        self.in_thread_loop = false;
        let p = p?;
        let Some((sty, rty, init, lam)) = cell.borrow_mut().take() else { return err(l.span(), f, "the run loop's body") };
        let Some((s, body)) = lam.strip_prefix("(fun ").and_then(|r| r.strip_suffix(')')).and_then(|r| r.split_once(" =>\n")) else {
            return err(l.span(), f, "the run loop's body");
        };
        let (used, used2) = (lean_names(body), lean_names(&p.after));
        if forbidden.iter().any(|n| used.contains(n) || used2.contains(n)) {
            return err(l.span(), f, "a thread's run loop (or what follows it) uses a local of what precedes it that the loop does not carry");
        }
        self.thread = Some(ThreadParts {
            sty,
            rty,
            init,
            s: s.to_string(),
            body: body.to_string(),
            s2: p.s2,
            after: p.after,
            n: p.n,
        });
        Ok(THREAD_MARK.to_string())
    }
}

impl<'s> Cx<'s> {
    /// The definitions of a function with a thread's run loop (`ThreadParts`):
    /// `f.pre` (its body up to the loop, returning the loop's initial
    /// state), `f.loop_1` (one iteration), `f.post` (what follows the loop,
    /// from the loop's final state), and `f` itself, their composition with
    /// at most `st.iters` iterations (`Rust.loopFuel`). `header` is `f`'s
    /// `def` line up to its result type.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn emit_thread(
        &self,
        lean: &str,
        header: &str,
        out_ty: &str,
        joins: &str,
        doc: &str,
        body: &str,
        t: &ThreadParts,
        span: Span,
    ) -> R<String> {
        let f = self.file();
        if body.matches(THREAD_MARK).count() != 1 || joins.contains(THREAD_MARK) {
            return err(span, f, "a thread's run loop after a branch (in a join point) or reached twice");
        }
        // The binders of `header` (` (n : t)`), by name.
        let rest = header.strip_prefix(&format!("def {lean}")).unwrap_or("");
        let mut binders: Vec<(String, String)> = Vec::new();
        let (mut depth, mut cur) = (0usize, String::new());
        for ch in rest.chars() {
            match ch {
                '(' => {
                    if depth > 0 {
                        cur.push(ch);
                    }
                    depth += 1;
                }
                ')' => {
                    depth -= 1;
                    if depth == 0 {
                        let (n, ty) = cur.split_once(" : ").map(|(a, b)| (a.to_string(), b.to_string())).unwrap_or_default();
                        binders.push((n, ty));
                        cur.clear();
                    } else {
                        cur.push(ch);
                    }
                }
                '{' if depth == 0 => return err(span, f, "a generic function with a thread's run loop"),
                _ if depth > 0 => cur.push(ch),
                _ => {}
            }
        }
        if binders.iter().any(|(n, _)| ["s0", "s1", "s2", "r0", "r"].contains(&n.as_str())) {
            return err(span, f, "a parameter named `s0`, `s1`, `s2`, `r0` or `r` (the composition's names)");
        }
        let all: String = binders.iter().map(|(n, ty)| format!(" ({n} : {ty})")).collect();
        let no_st: Vec<&(String, String)> = binders.iter().filter(|(n, _)| n != "st").collect();
        let bs: String = no_st.iter().map(|(n, ty)| format!(" ({n} : {ty})")).collect();
        let args: String = no_st.iter().map(|(n, _)| format!(" {n}")).collect();
        let all_args: String = binders.iter().map(|(n, _)| format!(" {n}")).collect();
        let (sty, rty) = (&t.sty, &t.rty);
        let mut out = String::from(joins);
        let pre = body.replace(THREAD_MARK, &format!(".ok {}", paren(&t.init)));
        let _ = write!(
            out,
            "/-- What `{lean}` does before its run loop: the loop's initial state. -/\ndef {lean}.pre{all} :\n    Rust.Out {sty} :=\n{pre}\n\n"
        );
        let _ = write!(
            out,
            "/-- One iteration of `{lean}`'s run loop, from the loop state `{}`. -/\ndef {lean}.loop_1{bs} ({} : {sty}) :\n    Rust.Out (Rust.Ctl {sty} {rty}) :=\n{}\n\n",
            t.s, t.s, t.body
        );
        let _ = write!(
            out,
            "/-- What `{lean}` does after its run loop, from the loop's final state `{}`. -/\ndef {lean}.post{bs} ({} : {sty}) :\n    Rust.Out {out_ty} :=\n{}\n\n",
            t.s2, t.s2, t.after
        );
        let stp = proj("s0", t.n - 1, t.n);
        let _ = write!(
            out,
            "{doc}{header} :\n    Rust.Out {out_ty} :=\nRust.bind ({lean}.pre{all_args}) (fun s0 =>\nRust.bind (@Rust.loopFuel {} {} {stp}.iters s0 (fun s1 => {lean}.loop_1{args} s1)) (fun r0 =>\nRust.loopThen r0 (fun s2 => {lean}.post{args} s2) (fun r => .ok r)))\n\n",
            paren(sty),
            paren(rty)
        );
        Ok(out)
    }
}

impl<'a> Fcx<'a> {
    /// `&x` of a local record `x` of a type that is also an object of the
    /// unit, where a reference to the object is expected (in the `os` crate:
    /// `dispatch(&p, &frame)` with `process_main`'s local `TrapFrame`): the
    /// record lives on the stack, at the run's next stack address
    /// (`Rust.stackObj`), whose modelled object fields are set to the
    /// record's (the borrow is shared: nothing writes them back).
    pub(super) fn record_as_object(&mut self, e: &'a Expr, env: &Env, exp: &Option<Ty>, k: K<'a>) -> Option<R<String>> {
        if !self.os() {
            return None;
        }
        let Expr::Reference(r) = e else { return None };
        let Some(Ty::Obj(o)) = exp else { return None };
        if r.mutability.is_some() || !self.cx.unit.records.iter().any(|x| x.name == o) {
            return None;
        }
        let name = path_string(&r.expr).filter(|p| !p.contains("::"))?;
        let i = env.find(&name)?;
        if env.vars[i].ty != Ty::Adt(o.clone()) {
            return None;
        }
        let f = self.file();
        Some((|| {
            let fields = self.cx.objects.get(o).cloned().unwrap_or_default();
            let rec = self.cx.structs.get(o).cloned().unwrap_or_default();
            let cur = self.var_term(env, i)?;
            let st = self.st(env)?;
            let a = self.fresh("o");
            let mut sets = Vec::new();
            for (n, t) in &fields {
                let Some((_, rt)) = rec.iter().find(|(m, _)| m == n) else {
                    return err(e.span(), f, format!("the record `{o}` has no field `{n}` of the object"));
                };
                if rt != t {
                    return err(e.span(), f, format!("the field `{n}` of the record `{o}` and of the object differ"));
                }
                sets.push(format!("{o}_{n} := Rust.Field.set {st}.{o}_{n} {a}.1 {}.{}", paren(&cur), lean_ident(n)));
            }
            let st2 = self.fresh("st");
            let mut env = env.clone();
            env.st = Some(st2.clone());
            let body = k(self, env, Val { t: format!("{a}.1"), ty: Ty::Obj(o.clone()) })?;
            Ok(format!(
                "Rust.bind (Rust.stackObj {st}.stack) (fun {a} =>\nlet {st2} := {{ {st} with stack := {a}.2{} }}\n{body})",
                sets.iter().map(|x| format!(", {x}")).collect::<String>()
            ))
        })())
    }
}
