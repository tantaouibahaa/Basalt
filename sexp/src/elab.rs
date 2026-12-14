//! From s-expressions to kernel terms and commands.
//!
//! Name resolution is purely syntactic: a symbol bound by an enclosing
//! binder becomes a de Bruijn variable (innermost binder wins), any other
//! symbol becomes a constant with no universe arguments. All binders are
//! explicit (`BinderInfo::Default`).

use crate::parse::{Pos, ReaderError, Sexp, SexpKind};
use kernel::env::ReducibilityHint;
use kernel::{
    BinderInfo, Constructor, Declaration, Expr, InductiveDecl, InductiveType, Level, Name,
};

/// A top-level command.
#[derive(Clone, Debug)]
pub enum Command {
    Decl(Declaration),
    /// `(import "path")`, the path as written (relative to the importing file).
    Import(String),
    /// `(expect-error CODE command)`. The inner command is kept as the
    /// result of reading it, since a reader error may be what is expected.
    ExpectError {
        code: String,
        name: String,
        inner: Result<Declaration, ReaderError>,
    },
}

/// Words with a fixed meaning in expressions; they cannot be bound.
const RESERVED: &[&str] = &[
    "Prop", "Type", "Sort", "fun", "λ", "Pi", "Π", "∀", "forall", "->", "→", "let", "proj", "@",
    "_",
];

fn err<T>(pos: Pos, msg: impl Into<String>) -> Result<T, ReaderError> {
    Err(ReaderError::new(pos, msg))
}

fn describe(s: &Sexp) -> &'static str {
    match &s.kind {
        SexpKind::Sym(_, Some(_)) => "a symbol with universe arguments",
        SexpKind::Sym(_, None) => "a symbol",
        SexpKind::Num(_) => "a number",
        SexpKind::Str(_) => "a string",
        SexpKind::List(_) => "a list",
    }
}

fn expect_list<'a>(s: &'a Sexp, what: &str) -> Result<&'a [Sexp], ReaderError> {
    s.as_list().map_or_else(
        || err(s.pos, format!("expected {what}, found {}", describe(s))),
        Ok,
    )
}

/// A declaration / constant name: a plain symbol, not reserved.
fn decl_name(s: &Sexp) -> Result<Name, ReaderError> {
    match s.as_plain_sym() {
        Some(n) if !RESERVED.contains(&n) && !n.starts_with(':') => Ok(Name::from_dotted(n)),
        _ => err(s.pos, format!("expected a name, found {}", describe(s))),
    }
}

// ---------------------------------------------------------------------------
// Levels

/// `NUMBER | PARAM | (succ L) | (max L L) | (imax L L) | (+ L NUMBER)`.
pub fn level(s: &Sexp) -> Result<Level, ReaderError> {
    match &s.kind {
        SexpKind::Num(n) => match u32::try_from(n).ok() {
            Some(k) if k <= 1024 => Ok(Level::of_nat(k)),
            _ => err(s.pos, "universe level literal too large"),
        },
        SexpKind::Sym(p, None) => {
            if RESERVED.contains(&p.as_str()) || p.contains('.') {
                return err(s.pos, format!("`{p}` is not a universe parameter name"));
            }
            Ok(Level::param(Name::from_dotted(p)))
        }
        SexpKind::List(items) => {
            let head = items.first().and_then(|h| h.as_plain_sym());
            match (head, items.len()) {
                (Some("succ"), 2) => Ok(level(&items[1])?.succ()),
                (Some("max"), 3) => Ok(Level::max_core(&level(&items[1])?, &level(&items[2])?)),
                (Some("imax"), 3) => Ok(Level::imax_core(&level(&items[1])?, &level(&items[2])?)),
                (Some("+"), 3) => {
                    let mut l = level(&items[1])?;
                    let k = match &items[2].kind {
                        SexpKind::Num(n) => u32::try_from(n).ok().filter(|k| *k <= 1024),
                        _ => None,
                    };
                    let Some(k) = k else {
                        return err(items[2].pos, "expected a small number in `(+ L NUMBER)`");
                    };
                    for _ in 0..k {
                        l = l.succ();
                    }
                    Ok(l)
                }
                (Some("succ" | "max" | "imax" | "+"), _) => {
                    err(s.pos, "wrong number of arguments in universe level")
                }
                _ => err(
                    s.pos,
                    "expected a universe level: NUMBER, PARAM, (succ L), (max L L), (imax L L) or (+ L N)",
                ),
            }
        }
        _ => err(
            s.pos,
            format!("expected a universe level, found {}", describe(s)),
        ),
    }
}

fn level_params(s: &Sexp) -> Result<Vec<Name>, ReaderError> {
    let items = expect_list(s, "a list of universe parameters")?;
    items
        .iter()
        .map(|p| match p.as_plain_sym() {
            Some(n) if !RESERVED.contains(&n) && !n.contains('.') => Ok(Name::from_dotted(n)),
            _ => err(
                p.pos,
                format!("expected a universe parameter name, found {}", describe(p)),
            ),
        })
        .collect()
}

// ---------------------------------------------------------------------------
// Expressions

/// Local binder names, innermost last. `None` for `_`.
#[derive(Default)]
pub struct Ctx {
    locals: Vec<Option<String>>,
}

impl Ctx {
    fn lookup(&self, s: &str) -> Option<u32> {
        self.locals
            .iter()
            .rev()
            .position(|l| l.as_deref() == Some(s))
            .map(|i| i as u32)
    }
}

fn binder_name(s: &Sexp) -> Result<Option<String>, ReaderError> {
    match s.as_plain_sym() {
        Some("_") => Ok(None),
        Some(n) if !RESERVED.contains(&n) && !n.contains('.') && !n.starts_with(':') => {
            Ok(Some(n.to_string()))
        }
        _ => err(
            s.pos,
            format!("expected a binder name, found {}", describe(s)),
        ),
    }
}

fn kname(n: &Option<String>) -> Name {
    n.as_deref().map_or_else(Name::anon, Name::from_dotted)
}

/// Elaborate a closed expression.
pub fn expr(s: &Sexp) -> Result<Expr, ReaderError> {
    expr_in(&mut Ctx::default(), s)
}

/// Elaborate an expression in a local context.
pub fn expr_in(ctx: &mut Ctx, s: &Sexp) -> Result<Expr, ReaderError> {
    match &s.kind {
        SexpKind::Num(n) => Ok(Expr::nat_lit(n.clone())),
        SexpKind::Str(v) => Ok(Expr::str_lit(v)),
        SexpKind::Sym(name, univs) => {
            if let Some(us) = univs {
                if ctx.lookup(name).is_some() {
                    return err(
                        s.pos,
                        format!("`{name}` is a local variable and cannot take universe arguments"),
                    );
                }
                let ls = us.iter().map(level).collect::<Result<Vec<_>, _>>()?;
                return Ok(Expr::cnst(Name::from_dotted(name), ls));
            }
            match name.as_str() {
                "Prop" => return Ok(Expr::prop()),
                "Type" => return Ok(Expr::sort(Level::one())),
                "_" => return err(s.pos, "`_` cannot be referenced"),
                n if RESERVED.contains(&n) => {
                    return err(s.pos, format!("unexpected keyword `{n}`"));
                }
                _ => {}
            }
            if let Some(i) = ctx.lookup(name) {
                return Ok(Expr::bvar(i));
            }
            if name.starts_with(':') {
                return err(s.pos, format!("unexpected keyword `{name}`"));
            }
            Ok(Expr::cnst(Name::from_dotted(name), Vec::<Level>::new()))
        }
        SexpKind::List(items) => list_expr(ctx, s.pos, items),
    }
}

fn list_expr(ctx: &mut Ctx, pos: Pos, items: &[Sexp]) -> Result<Expr, ReaderError> {
    let Some(head) = items.first() else {
        return err(pos, "empty application `()`");
    };
    let args = &items[1..];
    match head.as_plain_sym() {
        Some("Type") => {
            if args.len() != 1 {
                return err(pos, "`(Type L)` takes exactly one level");
            }
            Ok(Expr::sort(level(&args[0])?.succ()))
        }
        Some("Sort") => {
            if args.len() != 1 {
                return err(pos, "`(Sort L)` takes exactly one level");
            }
            Ok(Expr::sort(level(&args[0])?))
        }
        Some("Prop") => err(head.pos, "`Prop` cannot be applied"),
        Some(kw @ ("fun" | "λ" | "Pi" | "Π" | "∀" | "forall")) => {
            let is_pi = !matches!(kw, "fun" | "λ");
            binders(ctx, pos, args, is_pi)
        }
        Some("->" | "→") => {
            if args.len() < 2 {
                return err(pos, "`(-> A B ...)` needs at least two types");
            }
            let tys = args
                .iter()
                .map(|a| expr_in(ctx, a))
                .collect::<Result<Vec<_>, _>>()?;
            let mut it = tys.into_iter().rev();
            let last = it.next().expect("at least two types");
            Ok(it.fold(last, |acc, a| Expr::arrow(a, acc)))
        }
        Some("let") => {
            if args.len() < 2 {
                return err(
                    pos,
                    "`(let (x T V) ... BODY)` needs at least one binding and a body",
                );
            }
            let (body, defs) = args.split_last().expect("nonempty");
            let mut bound = Vec::new();
            let n0 = ctx.locals.len();
            let r = (|| {
                for d in defs {
                    let parts = expect_list(d, "a let binding `(x T V)`")?;
                    if parts.len() != 3 {
                        return err(d.pos, "a let binding has the form `(x T V)`");
                    }
                    let x = binder_name(&parts[0])?;
                    let t = expr_in(ctx, &parts[1])?;
                    let v = expr_in(ctx, &parts[2])?;
                    bound.push((kname(&x), t, v));
                    ctx.locals.push(x);
                }
                expr_in(ctx, body)
            })();
            ctx.locals.truncate(n0);
            let mut e = r?;
            for (x, t, v) in bound.into_iter().rev() {
                e = Expr::let_(x, t, v, e);
            }
            Ok(e)
        }
        Some("proj") => {
            if args.len() != 3 {
                return err(pos, "`(proj STRUCT IDX E)` takes three arguments");
            }
            let s = decl_name(&args[0])?;
            let idx = match &args[1].kind {
                SexpKind::Num(n) => u32::try_from(n).ok(),
                _ => None,
            };
            let Some(idx) = idx else {
                return err(args[1].pos, "expected a field index");
            };
            Ok(Expr::proj(s, idx, expr_in(ctx, &args[2])?))
        }
        Some("@") => {
            let Some(c) = args.first() else {
                return err(pos, "`(@ NAME LEVEL*)` needs a name");
            };
            let n = decl_name(c)?;
            let ls = args[1..].iter().map(level).collect::<Result<Vec<_>, _>>()?;
            Ok(Expr::cnst(n, ls))
        }
        Some(kw) if RESERVED.contains(&kw) => err(head.pos, format!("misplaced `{kw}`")),
        _ => {
            if args.is_empty() {
                return err(pos, "application without arguments");
            }
            let f = expr_in(ctx, head)?;
            let args = args
                .iter()
                .map(|a| expr_in(ctx, a))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(Expr::apps(f, args))
        }
    }
}

/// `(fun (x T) (y U) ... BODY)` / `(Pi (x T) ... BODY)`.
fn binders(ctx: &mut Ctx, pos: Pos, args: &[Sexp], is_pi: bool) -> Result<Expr, ReaderError> {
    let Some((body, bs)) = args.split_last() else {
        return err(pos, "binder without body");
    };
    if bs.is_empty() {
        return err(pos, "binder needs at least one `(x T)`");
    }
    let n0 = ctx.locals.len();
    let mut bound = Vec::new();
    let r = (|| {
        for b in bs {
            let parts = expect_list(b, "a binder `(x T)`")?;
            if parts.len() != 2 {
                return err(b.pos, "a binder has the form `(x T)`");
            }
            let x = binder_name(&parts[0])?;
            let t = expr_in(ctx, &parts[1])?;
            bound.push((kname(&x), t));
            ctx.locals.push(x);
        }
        expr_in(ctx, body)
    })();
    ctx.locals.truncate(n0);
    let mut e = r?;
    for (x, t) in bound.into_iter().rev() {
        e = if is_pi {
            Expr::pi(x, BinderInfo::Default, t, e)
        } else {
            Expr::lam(x, BinderInfo::Default, t, e)
        };
    }
    Ok(e)
}

// ---------------------------------------------------------------------------
// Commands

/// Read one top-level command.
pub fn command(s: &Sexp) -> Result<Command, ReaderError> {
    let items = expect_list(s, "a command")?;
    match items.first().and_then(|h| h.as_plain_sym()) {
        Some("import") => {
            if items.len() != 2 {
                return err(s.pos, "`(import \"path\")` takes one string");
            }
            match &items[1].kind {
                SexpKind::Str(p) => Ok(Command::Import(p.clone())),
                _ => err(items[1].pos, "import path must be a string literal"),
            }
        }
        Some("expect-error") => {
            if items.len() != 3 {
                return err(
                    s.pos,
                    "`(expect-error CODE command)` takes a code and one command",
                );
            }
            let code = match items[1].as_plain_sym() {
                Some(c) => c.to_string(),
                None => return err(items[1].pos, "expected an error code"),
            };
            let name = guess_name(&items[2]);
            let inner = match items[2]
                .as_list()
                .and_then(|l| l.first())
                .and_then(|h| h.as_plain_sym())
            {
                Some("import" | "expect-error") => {
                    return err(items[2].pos, "`expect-error` must wrap a declaration");
                }
                _ => declaration(&items[2]),
            };
            Ok(Command::ExpectError { code, name, inner })
        }
        _ => Ok(Command::Decl(declaration(s)?)),
    }
}

/// Best-effort name of a (possibly malformed) declaration, for reports.
pub fn guess_name(s: &Sexp) -> String {
    let Some(items) = s.as_list() else {
        return "?".into();
    };
    let is_ind = items.first().and_then(|h| h.as_plain_sym()) == Some("inductive");
    let cand = if is_ind {
        items
            .get(3)
            .and_then(|g| g.as_list())
            .and_then(|g| g.first())
    } else {
        items.get(1)
    };
    cand.and_then(|c| c.as_plain_sym())
        .unwrap_or("?")
        .to_string()
}

/// Read a declaration command (`axiom`, `def`, `theorem`, `opaque`, `inductive`).
///
/// The universe parameter list of `axiom`/`def`/`theorem`/`opaque` may be
/// omitted when there are none: `(def T (Sort 1) (Sort 1))`. The arity
/// makes this unambiguous.
pub fn declaration(s: &Sexp) -> Result<Declaration, ReaderError> {
    let items = expect_list(s, "a declaration")?;
    let Some(head) = items.first() else {
        return err(s.pos, "empty command");
    };
    let kw = head.as_plain_sym().unwrap_or("");
    let (form, nexprs) = match kw {
        "axiom" => ("(axiom NAME (UPARAM*) TYPE)", 1),
        "def" => ("(def NAME (UPARAM*) TYPE VALUE [:abbrev | :opaque])", 2),
        "theorem" => ("(theorem NAME (UPARAM*) TYPE VALUE)", 2),
        "opaque" => ("(opaque NAME (UPARAM*) TYPE VALUE)", 2),
        "inductive" => return inductive(s.pos, items),
        _ => {
            return err(
                head.pos,
                "expected a command: axiom, def, theorem, opaque, inductive, import or expect-error",
            );
        }
    };
    let mut rest = &items[1..];
    let mut hint = None;
    if kw == "def"
        && let Some(last) = rest.last()
        && let Some(h) = last.as_plain_sym()
        && h.starts_with(':')
    {
        hint = Some(match h {
            ":abbrev" => ReducibilityHint::Abbrev,
            ":opaque" => ReducibilityHint::Opaque,
            _ => return err(last.pos, "expected `:abbrev` or `:opaque`"),
        });
        rest = &rest[..rest.len() - 1];
    }
    let (name, lparams, exprs) = match rest.len() {
        n if n == nexprs + 2 => (decl_name(&rest[0])?, level_params(&rest[1])?, &rest[2..]),
        // `()` here is an empty parameter list with a missing expression.
        n if n == nexprs + 1 && rest[1].as_list() != Some(&[]) => {
            (decl_name(&rest[0])?, Vec::new(), &rest[1..])
        }
        _ => return err(s.pos, format!("expected `{form}`")),
    };
    let ty = expr(&exprs[0])?;
    Ok(match kw {
        "axiom" => Declaration::Axiom { name, lparams, ty },
        "def" => Declaration::Definition {
            name,
            lparams,
            ty,
            value: expr(&exprs[1])?,
            hint,
        },
        "theorem" => Declaration::Theorem {
            name,
            lparams,
            ty,
            value: expr(&exprs[1])?,
        },
        _ => Declaration::Opaque {
            name,
            lparams,
            ty,
            value: expr(&exprs[1])?,
        },
    })
}

/// `(inductive (UPARAM*) NPARAMS (TYNAME TYPE (CTORNAME CTORTYPE)*)+)`.
fn inductive(pos: Pos, items: &[Sexp]) -> Result<Declaration, ReaderError> {
    if items.len() < 4 {
        return err(
            pos,
            "expected `(inductive (UPARAM*) NPARAMS (TYNAME TYPE (CTOR TYPE)*)+)`",
        );
    }
    let lparams = level_params(&items[1])?;
    let nparams = match &items[2].kind {
        SexpKind::Num(n) => u32::try_from(n).ok(),
        _ => None,
    };
    let Some(nparams) = nparams else {
        return err(items[2].pos, "expected the number of parameters");
    };
    let mut types = Vec::new();
    for g in &items[3..] {
        let parts = expect_list(g, "an inductive type `(NAME TYPE (CTOR TYPE)*)`")?;
        if parts.len() < 2 {
            return err(
                g.pos,
                "an inductive type has the form `(NAME TYPE (CTOR TYPE)*)`",
            );
        }
        let name = decl_name(&parts[0])?;
        let ty = expr(&parts[1])?;
        let mut ctors = Vec::new();
        for c in &parts[2..] {
            let cp = expect_list(c, "a constructor `(NAME TYPE)`")?;
            if cp.len() != 2 {
                return err(c.pos, "a constructor has the form `(NAME TYPE)`");
            }
            ctors.push(Constructor {
                name: decl_name(&cp[0])?,
                ty: expr(&cp[1])?,
            });
        }
        types.push(InductiveType { name, ty, ctors });
    }
    Ok(Declaration::Inductive(InductiveDecl {
        lparams,
        nparams,
        types,
    }))
}
