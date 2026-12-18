//! `write!` and `writeln!` into a writer of `Unit::fmt_writers`
//! (`rust/README.md`, "Formatted output"): `core::fmt` is a parameter of the
//! translation, the formatter `core_fmt`, and so is the writer's `write_str`.

use super::*;

/// The placeholders of a format string (`format_args!`): each `{}` or
/// `{:spec}` with a spec of fill, alignment, sign, `#`, `0`, a width and a
/// precision given as literals and a type among `x`, `X`, `b`, `o`; `{{`
/// and `}}` are braces. `None` for any other placeholder (a position, a
/// name, a width or precision taken from an argument, `?`), which would
/// read something other than the next argument.
pub(super) fn placeholders(text: &str) -> Option<usize> {
    let mut n = 0;
    let mut cs = text.chars().peekable();
    while let Some(c) = cs.next() {
        match c {
            '{' if cs.peek() == Some(&'{') => {
                cs.next();
            }
            '}' if cs.peek() == Some(&'}') => {
                cs.next();
            }
            '}' => return None,
            '{' => {
                let mut inner = String::new();
                loop {
                    match cs.next() {
                        Some('}') => break,
                        Some('{') | None => return None,
                        Some(x) => inner.push(x),
                    }
                }
                if !inner.is_empty() && !spec_ok(inner.strip_prefix(':')?) {
                    return None;
                }
                n += 1;
            }
            _ => {}
        }
    }
    Some(n)
}

/// `[[fill]align][sign]['#']['0'][width]['.' precision][type]`, with a
/// literal width and precision.
fn spec_ok(spec: &str) -> bool {
    let cs: Vec<char> = spec.chars().collect();
    let mut i = 0;
    let align = |c: char| matches!(c, '<' | '^' | '>');
    if cs.len() >= 2 && align(cs[1]) {
        i = 2;
    } else if !cs.is_empty() && align(cs[0]) {
        i = 1;
    }
    if i < cs.len() && matches!(cs[i], '+' | '-') {
        i += 1;
    }
    if i < cs.len() && cs[i] == '#' {
        i += 1;
    }
    while i < cs.len() && cs[i].is_ascii_digit() {
        i += 1;
    }
    if i < cs.len() && cs[i] == '.' {
        i += 1;
        let s = i;
        while i < cs.len() && cs[i].is_ascii_digit() {
            i += 1;
        }
        if i == s {
            return false;
        }
    }
    if i < cs.len() && matches!(cs[i], 'x' | 'X' | 'b' | 'o') {
        i += 1;
    }
    i == cs.len()
}

impl<'a> Fcx<'a> {
    /// `write!(w, "..", args..)` and `writeln!(w, "..", args..)` for a local
    /// `w` of a writer of `Unit::fmt_writers`: the arguments, in order, then
    /// `Rust.writeFmt core_fmt W_write_str { template, args } st`, whose
    /// value is the `fmt::Result`.
    pub(super) fn write_macro(&mut self, m: &'a syn::Macro, nl: bool, args: &'a [Expr], env: Env, k: K<'a>) -> R<String> {
        let f = self.file();
        let bad = || err(m.span(), f, "`write!` into a local writer, with a format string literal");
        let [w, fmt, rest @ ..] = args else { return bad() };
        let Some(i) = path_string(w).and_then(|n| env.find(&n)) else { return bad() };
        let Ty::Writer(path) = env.vars[i].ty.clone() else { return bad() };
        let Expr::Lit(syn::ExprLit { lit: Lit::Str(ls), .. }) = fmt else { return bad() };
        let mut text = ls.value();
        if placeholders(&text) != Some(rest.len()) {
            return err(
                fmt.span(),
                f,
                "a format string whose placeholders are `{}` or `{:spec}` (literal width and precision; type `x`, `X`, `b`, `o` or none), one per argument",
            );
        }
        if let Some(a) = rest.iter().find(|a| matches!(a, Expr::Assign(_))) {
            return err(a.span(), f, "a named argument of `write!`");
        }
        if nl {
            text.push('\n');
        }
        let template = bytes_list(text.as_bytes());
        let wname = path.rsplit("::").next().unwrap_or(&path).to_string();
        let ws = format!("{wname}_write_str");
        self.use_opaque("core_fmt", "Rust.Fmt → List (List UInt8)".into());
        self.use_opaque(&ws, "List UInt8 → St → Rust.Out (Rust.Result Unit Unit × St)".into());
        let es: Vec<(&'a Expr, Option<Ty>)> = rest.iter().map(|a| (a, None)).collect();
        self.exprs(
            es,
            env,
            Rc::new(move |fx: &mut Fcx<'a>, env: Env, vs: Vec<Val>| {
                let mut items = Vec::new();
                for v in &vs {
                    match fx.deref(&v.ty) {
                        Ty::U64 | Ty::U32 | Ty::U16 | Ty::U8 => items.push(format!("Rust.FmtArg.int {}.toNat", v.p())),
                        Ty::Str => items.push(format!("Rust.FmtArg.str {}", v.p())),
                        _ => return err(m.span(), fx.file(), "`write!` of integers and strings only"),
                    }
                }
                let st = fx.st(&env)?;
                let op = format!(
                    "Rust.writeFmt core_fmt {ws} ({{ template := {template}, args := [{}] }} : Rust.Fmt) {st}",
                    items.join(", ")
                );
                fx.stateful_call(op, Ty::Result(Box::new(Ty::Unit), Box::new(Ty::Unit)), m.span(), env, k.clone())
            }),
        )
    }
}
