//! State that persists across commands of a file: scopes (namespaces,
//! sections, `open`, `universe`, `variable`), the notation table, classes
//! and instances, structure metadata and reducibility attributes.

use crate::meta::Reducibility;
use kernel::Name;
use rustc_hash::{FxHashMap, FxHashSet};
use syntax::{Binder, Span, Term, TermKind};

/// One level of `namespace` / `section` nesting.
#[derive(Clone, Debug)]
pub struct Scope {
    /// The name given to `namespace X` / `section X` (for `end X`).
    pub header: Option<String>,
    pub is_namespace: bool,
    /// The full current namespace.
    pub namespace: Name,
    pub opens: Vec<Name>,
    pub universes: Vec<Name>,
    pub variables: Vec<Binder>,
    /// Section variables named by `include`: parameters of every
    /// declaration, used or not.
    pub included: Vec<Name>,
    /// Instance-implicit section variables named by `omit`: not included
    /// just because the variables their types mention are.
    pub omitted: Vec<Name>,
    /// Names made visible by `open X (a)` / `open X renaming a → b`:
    /// short name ↦ full name.
    pub open_aliases: Vec<(Name, Name)>,
    /// Full names excluded by `open X hiding a`.
    pub hidden: Vec<Name>,
    /// Namespaces whose `scoped` instances are active through `open
    /// scoped X` (a plain `open X` also activates them).
    pub scoped_opens: Vec<Name>,
    /// `local instance`s and `attribute [local instance]`s of this scope
    /// (inherited by nested scopes, dropped at `end`).
    pub local_instances: Vec<InstanceInfo>,
}

impl Scope {
    fn root() -> Scope {
        Scope {
            header: None,
            is_namespace: false,
            namespace: Name::anon(),
            opens: Vec::new(),
            universes: Vec::new(),
            variables: Vec::new(),
            included: Vec::new(),
            omitted: Vec::new(),
            open_aliases: Vec::new(),
            hidden: Vec::new(),
            scoped_opens: Vec::new(),
            local_instances: Vec::new(),
        }
    }
}

/// Which syntactic shape a notation has.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum NotationKey {
    Binop(String),
    Prefix(String),
    Postfix(String),
    /// Any other notation, keyed by its atoms.
    Mixfix(Vec<String>),
}

/// What a notation expands to.
#[derive(Clone, Debug)]
pub enum Expansion {
    /// Apply the named constant to the operands, in order.
    Const(String),
    /// Apply the named constant to the operands in reverse order
    /// (`a > b` is `b < a`).
    ConstFlip(String),
    /// Lean's `binop%`: the operator trees of a binary operation are
    /// elaborated together, unifying the types of the leaves (see
    /// `term.rs`, "Operator trees").
    BinOp(String),
    /// Lean's `binrel%`: a relation whose two sides are elaborated as one
    /// operator tree (the result is not part of the tree).
    BinRel(String),
    /// `binrel%` with the operands swapped (`a > b` is `b < a`).
    BinRelFlip(String),
    /// Lean's `rightact%` (`x ^ n`): the left operand is part of the
    /// operator tree, the right one is elaborated on its own.
    RightAct(String),
    /// Apply a term to the operands, in order (`infixl:65 " +' " => f`).
    Fun(Term),
    /// Substitute the operands for the variables of `rhs` (`notation`).
    Macro { vars: Vec<String>, rhs: Term },
    /// `f $ x`, `f <| x`: application.
    ApplyLeft,
    /// `x |> f`: reversed application.
    ApplyRight,
}

/// The default operator table: Lean's notation mapped to the standard
/// library names. Arithmetic, bitwise and append operators go through the
/// heterogeneous classes (`HAdd.hAdd`, ...) as Lean's `binop%`, relations
/// as `binrel%`. `infixl` / `notation` commands extend or override it.
pub fn default_notations() -> FxHashMap<NotationKey, Expansion> {
    let mut m = FxHashMap::default();
    let bin = |m: &mut FxHashMap<NotationKey, Expansion>, op: &str, c: &str| {
        m.insert(NotationKey::Binop(op.into()), Expansion::Const(c.into()));
    };
    for (op, c) in [
        ("∧", "And"),
        ("∨", "Or"),
        ("↔", "Iff"),
        ("<->", "Iff"),
        ("×", "Prod"),
        ("⊕", "Sum"),
        ("⊕'", "PSum"),
        ("::", "List.cons"),
        ("∘", "Function.comp"),
        ("&&", "and"),
        ("||", "or"),
        ("∣", "Dvd.dvd"),
        ("∈", "Membership.mem"),
        (">>=", "Bind.bind"),
    ] {
        bin(&mut m, op, c);
    }
    for (op, c) in [
        ("+", "HAdd.hAdd"),
        ("-", "HSub.hSub"),
        ("*", "HMul.hMul"),
        ("/", "HDiv.hDiv"),
        ("%", "HMod.hMod"),
        ("++", "HAppend.hAppend"),
        ("&&&", "HAnd.hAnd"),
        ("|||", "HOr.hOr"),
        ("^^^", "HXor.hXor"),
        ("<<<", "HShiftLeft.hShiftLeft"),
        (">>>", "HShiftRight.hShiftRight"),
    ] {
        m.insert(NotationKey::Binop(op.into()), Expansion::BinOp(c.into()));
    }
    m.insert(NotationKey::Binop("^".into()), Expansion::RightAct("HPow.hPow".into()));
    for (op, c) in [
        ("=", "Eq"),
        ("≠", "Ne"),
        ("==", "BEq.beq"),
        ("!=", "bne"),
        ("<", "LT.lt"),
        ("≤", "LE.le"),
        ("<=", "LE.le"),
    ] {
        m.insert(NotationKey::Binop(op.into()), Expansion::BinRel(c.into()));
    }
    for (op, c) in [(">", "LT.lt"), ("≥", "LE.le"), (">=", "LE.le")] {
        m.insert(NotationKey::Binop(op.into()), Expansion::BinRelFlip(c.into()));
    }
    m.insert(NotationKey::Prefix("-".into()), Expansion::Const("Neg.neg".into()));
    m.insert(NotationKey::Prefix("~~~".into()), Expansion::Const("Complement.complement".into()));
    m.insert(NotationKey::Binop("$".into()), Expansion::ApplyLeft);
    m.insert(NotationKey::Binop("<|".into()), Expansion::ApplyLeft);
    m.insert(NotationKey::Binop("|>".into()), Expansion::ApplyRight);
    m.insert(NotationKey::Prefix("¬".into()), Expansion::Const("Not".into()));
    m.insert(NotationKey::Prefix("!".into()), Expansion::Const("not".into()));
    m
}

#[derive(Clone, Debug)]
pub struct InstanceInfo {
    pub name: Name,
    pub class: Name,
    pub priority: u32,
    /// A `scoped instance` declared in this namespace: active only inside
    /// it or where it is opened.
    pub scoped: Option<Name>,
}

/// Metadata of a structure (a one-constructor, index-free inductive
/// declared with `structure` / `class`).
#[derive(Clone, Debug)]
pub struct StructInfo {
    pub ctor: Name,
    pub nparams: usize,
    /// Field names, in constructor order.
    pub fields: Vec<Name>,
    /// `(field, parent structure)` for each `extends` parent; the field
    /// (`toB`) is one of `fields`.
    pub parents: Vec<(Name, Name)>,
    /// Default values of fields (`x : Nat := 0`), as syntax: they are
    /// elaborated in a structure instance with the other fields in scope.
    pub defaults: Vec<(Name, Term)>,
}

#[derive(Clone, Debug)]
pub struct State {
    pub scopes: Vec<Scope>,
    pub notations: FxHashMap<NotationKey, Expansion>,
    pub classes: FxHashSet<Name>,
    pub instances: Vec<InstanceInfo>,
    pub structures: FxHashMap<Name, StructInfo>,
    pub reducibility: Reducibility,
    pub protected: FxHashSet<Name>,
    /// Lemmas tagged `@[simp]` (or `attribute [simp]`), in order.
    pub simp_lemmas: Vec<Name>,
    /// Counter for generated names (`u_1`, instance names, ...).
    pub fresh: u64,
    /// Positions of the `outParam` arguments of each class.
    pub out_params: FxHashMap<Name, Vec<usize>>,
    /// Aliases from `export N (a)`: `a` (in the namespace of the `export`)
    /// ↦ `N.a`.
    pub aliases: FxHashMap<Name, Name>,
    /// `@[default_instance]` instances: (class, instance, priority).
    pub default_instances: Vec<(Name, Name, u32)>,
    /// Unfolding equations of definitions that do not unfold usefully by
    /// delta (well-founded recursion): `f` ↦ `f.eq_def`.
    pub eqn_lemmas: FxHashMap<Name, Name>,
    /// Auxiliary functions of mutual blocks: `g ↦ [f₁, …, fₖ]`, where
    /// `fᵢ x := (g x).i` (projections are folded back by `simp`).
    pub mutual_folds: FxHashMap<Name, Vec<Name>>,
    /// Declarations that failed to elaborate (and so are not in the
    /// environment): a use reports that, rather than an unknown name or a
    /// field-notation error.
    pub failed: FxHashSet<Name>,
}

impl Default for State {
    fn default() -> State {
        State::new()
    }
}

impl State {
    pub fn new() -> State {
        State {
            scopes: vec![Scope::root()],
            notations: default_notations(),
            classes: FxHashSet::default(),
            instances: Vec::new(),
            structures: FxHashMap::default(),
            reducibility: Reducibility::default(),
            protected: FxHashSet::default(),
            simp_lemmas: Vec::new(),
            fresh: 0,
            out_params: FxHashMap::default(),
            default_instances: Vec::new(),
            aliases: FxHashMap::default(),
            eqn_lemmas: FxHashMap::default(),
            mutual_folds: FxHashMap::default(),
            failed: FxHashSet::default(),
        }
    }

    pub fn scope(&self) -> &Scope {
        self.scopes.last().expect("root scope")
    }
    pub fn scope_mut(&mut self) -> &mut Scope {
        self.scopes.last_mut().expect("root scope")
    }
    pub fn namespace(&self) -> &Name {
        &self.scope().namespace
    }

    /// The enclosing namespaces, innermost first, ending with the root.
    pub fn namespaces(&self) -> Vec<Name> {
        let mut out = Vec::new();
        let mut n = self.namespace().clone();
        loop {
            out.push(n.clone());
            if n.is_anon() {
                break;
            }
            n = n.prefix();
        }
        out
    }

    /// A scoped instance is active inside its namespace and where that
    /// namespace is opened (`open X`, `open scoped X`).
    pub fn instance_active(&self, i: &InstanceInfo) -> bool {
        let Some(ns) = &i.scoped else { return true };
        let sc = self.scope();
        name_parts(&sc.namespace).starts_with(&name_parts(ns)) || sc.opens.contains(ns) || sc.scoped_opens.contains(ns)
    }

    pub fn is_class(&self, n: &Name) -> bool {
        self.classes.contains(n)
    }

    pub fn instances_of(&self, class: &Name) -> Vec<&InstanceInfo> {
        let mut v: Vec<&InstanceInfo> = self
            .instances
            .iter()
            .chain(self.scope().local_instances.iter())
            .filter(|i| &i.class == class && self.instance_active(i))
            .collect();
        // Later instances and higher priorities first.
        v.reverse();
        v.sort_by_key(|i| std::cmp::Reverse(i.priority));
        v
    }
}

/// Kernel name of a syntax name.
pub fn kname(n: &syntax::Name) -> Name {
    let mut r = Name::anon();
    for p in &n.parts {
        r = r.str(p);
    }
    r
}

/// Kernel name from string components.
pub fn kname_parts(parts: &[String]) -> Name {
    let mut r = Name::anon();
    for p in parts {
        r = r.str(p);
    }
    r
}

/// String components of a kernel name.
pub fn name_parts(n: &Name) -> Vec<String> {
    n.components()
        .into_iter()
        .map(|c| match c {
            kernel::name::NamePart::Str(s) => s.to_string(),
            kernel::name::NamePart::Num(k) => k.to_string(),
        })
        .collect()
}

/// The last component of a name, as a string.
pub fn last_part(n: &Name) -> String {
    name_parts(n).pop().unwrap_or_default()
}

/// An identifier term.
pub fn ident(s: &str, span: Span) -> Term {
    Term::new(TermKind::Ident { name: syntax::Name::new(s, span), univs: None }, span)
}

/// An identifier resolved from the root namespace (`_root_.n`).
pub fn root_ident(s: &str, span: Span) -> Term {
    let mut parts = vec!["_root_".to_string()];
    parts.extend(s.split('.').map(str::to_string));
    Term::new(TermKind::Ident { name: syntax::Name { parts, span }, univs: None }, span)
}
