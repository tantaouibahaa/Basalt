//! Unit tests per construct. Terms are rendered as compact s-expressions so
//! that precedence and associativity are visible.

use syntax::*;

fn binder(b: &Binder) -> String {
    let names: Vec<String> = b.names.iter().map(Name::dotted).collect();
    let open = match (b.kind, b.bracketed) {
        (_, false) => "",
        (BinderKind::Explicit, _) => "(",
        (BinderKind::Implicit, _) => "{",
        (BinderKind::StrictImplicit, _) => "⦃",
        (BinderKind::Inst, _) => "[",
    };
    let mut s = format!("{open}{}", names.join(" "));
    if let Some(t) = &b.ty {
        s.push_str(&format!(":{}", sx(t)));
    }
    if let Some(d) = &b.default {
        s.push_str(&format!(":={}", sx(d)));
    }
    s
}

fn alts(alts: &[MatchAlt]) -> String {
    alts.iter()
        .map(|a| {
            let pats: Vec<String> = a
                .pats
                .iter()
                .map(|g| g.iter().map(sx).collect::<Vec<_>>().join(","))
                .collect();
            format!("[{} => {}]", pats.join(" | "), sx(&a.rhs))
        })
        .collect::<Vec<_>>()
        .join(" ")
}

/// Renders a term as an s-expression.
fn sx(t: &Term) -> String {
    let j = |ts: &[Term]| ts.iter().map(sx).collect::<Vec<_>>().join(" ");
    match &t.kind {
        TermKind::Ident { name, univs: None } => name.dotted(),
        TermKind::Ident {
            name,
            univs: Some(u),
        } => format!("{}.{{{}}}", name.dotted(), u.len()),
        TermKind::DotIdent(n) => format!(".{}", n.dotted()),
        TermKind::Explicit(e) => format!("@{}", sx(e)),
        TermKind::Num(n) => n.clone(),
        TermKind::Str(s) => format!("{s:?}"),
        TermKind::Char(c) => format!("{c:?}"),
        TermKind::Hole => "_".into(),
        TermKind::SyntheticHole(Some(n)) => format!("?{}", n.dotted()),
        TermKind::SyntheticHole(None) => "?_".into(),
        TermKind::Sorry => "sorry".into(),
        TermKind::Cdot => "·".into(),
        TermKind::Sort { kind, level, star } => {
            let k = format!("{kind:?}");
            match (level, star) {
                (_, true) => format!("{k}*"),
                (Some(l), _) => format!("({k} {:?})", l.kind),
                _ => k,
            }
        }
        TermKind::App { func, args } => {
            let args: Vec<String> = args
                .iter()
                .map(|a| match a {
                    Arg::Pos(t) => sx(t),
                    Arg::Named { name, val, .. } => format!("({} := {})", name.dotted(), sx(val)),
                })
                .collect();
            format!("({} {})", sx(func), args.join(" "))
        }
        TermKind::Binop { op, lhs, rhs } => format!("({op} {} {})", sx(lhs), sx(rhs)),
        TermKind::Prefix { op, arg } => format!("({op} {})", sx(arg)),
        TermKind::Postfix { op, arg } => format!("(post{op} {})", sx(arg)),
        TermKind::Mixfix { parts } => {
            let ps: Vec<String> = parts
                .iter()
                .map(|p| match p {
                    MixPart::Atom(a) => a.clone(),
                    MixPart::Arg(t) => sx(t),
                })
                .collect();
            format!("(mix {})", ps.join(" "))
        }
        TermKind::Arrow { dom, cod } => format!("(→ {} {})", sx(dom), sx(cod)),
        TermKind::Pi {
            binders,
            body,
            style,
        } => {
            let bs: Vec<String> = binders.iter().map(binder).collect();
            format!("(Π{style:?} [{}] {})", bs.join(" "), sx(body))
        }
        TermKind::Exists { binders, body } => {
            let bs: Vec<String> = binders.iter().map(binder).collect();
            format!("(∃ [{}] {})", bs.join(" "), sx(body))
        }
        TermKind::Fun { binders, body } => {
            let bs: Vec<String> = binders
                .iter()
                .map(|b| match b {
                    FunBinder::Binder(b) => binder(b),
                    FunBinder::Pattern(p) => format!("pat{}", sx(p)),
                })
                .collect();
            format!("(fun [{}] {})", bs.join(" "), sx(body))
        }
        TermKind::FunMatch { alts: a } => format!("(fun-match {})", alts(a)),
        TermKind::Let { decl, body } | TermKind::Have { decl, body } => {
            let kw = if matches!(t.kind, TermKind::Let { .. }) {
                "let"
            } else {
                "have"
            };
            let lhs = match &decl.lhs {
                LetLhs::Name(n) => n.dotted(),
                LetLhs::Pattern(p) => sx(p),
                LetLhs::Anonymous => "this".into(),
            };
            let ty = decl
                .ty
                .as_ref()
                .map(|t| format!(" :{}", sx(t)))
                .unwrap_or_default();
            let val = decl.val.as_ref().map(|v| sx(v)).unwrap_or_default();
            format!("({kw} {lhs}{ty} {val} {})", sx(body))
        }
        TermKind::Show { ty, from } => match from {
            ShowFrom::None => format!("(show {})", sx(ty)),
            ShowFrom::From(e) => format!("(show {} from {})", sx(ty), sx(e)),
            ShowFrom::By(s) => format!("(show {} by {})", sx(ty), s.tactics.len()),
        },
        TermKind::If {
            hyp,
            cond,
            then_branch,
            else_branch,
        } => {
            let h = hyp
                .as_ref()
                .map(|h| format!("{}: ", h.dotted()))
                .unwrap_or_default();
            format!(
                "(if {h}{} {} {})",
                sx(cond),
                sx(then_branch),
                sx(else_branch)
            )
        }
        TermKind::Match {
            motive,
            discrs,
            alts: a,
        } => {
            let ds: Vec<String> = discrs.iter().map(|d| sx(&d.term)).collect();
            let m = motive
                .as_ref()
                .map(|m| format!("(motive {}) ", sx(m)))
                .unwrap_or_default();
            format!("(match {m}{} {})", ds.join(","), alts(a))
        }
        TermKind::IfLet {
            pat,
            val,
            then_branch,
            else_branch,
        } => format!(
            "(if-let {} {} {} {})",
            sx(pat),
            sx(val),
            sx(then_branch),
            sx(else_branch)
        ),
        TermKind::LetRec { decls, body } => {
            let ds: Vec<String> = decls.iter().map(let_decl).collect();
            format!("(let-rec [{}] {})", ds.join(", "), sx(body))
        }
        TermKind::Do(seq) => format!("(do {})", do_seq(seq)),
        TermKind::NestedAction(e) => format!("(← {})", sx(e)),
        TermKind::BoundedQuant {
            quant,
            names,
            pred,
            body,
        } => {
            let q = match quant {
                Quantifier::Forall => "∀",
                Quantifier::Exists => "∃",
            };
            let ns: Vec<String> = names.iter().map(Name::dotted).collect();
            format!(
                "({q} [{}] {} {} {})",
                ns.join(" "),
                pred.op,
                sx(&pred.bound),
                sx(body)
            )
        }
        TermKind::SetBuilder {
            var,
            ty,
            pred_bound,
            pred,
        } => {
            let ty = ty
                .as_ref()
                .map(|t| format!(":{}", sx(t)))
                .unwrap_or_default();
            let b = pred_bound
                .as_ref()
                .map(|b| format!(" {} {}", b.op, sx(&b.bound)))
                .unwrap_or_default();
            format!("(setOf {}{ty}{b} {})", var.dotted(), sx(pred))
        }
        TermKind::Sigma {
            binders,
            body,
            psigma,
            infix,
        } => {
            let bs: Vec<String> = binders.iter().map(binder).collect();
            let k = if *psigma { "Σ'" } else { "Σ" };
            let i = if *infix { "×" } else { "" };
            format!("({k}{i} [{}] {})", bs.join(" "), sx(body))
        }
        TermKind::AnonCtor(ts) => format!("⟨{}⟩", j(ts)),
        TermKind::Tuple(ts) => format!("(tuple {})", j(ts)),
        TermKind::Unit => "()".into(),
        TermKind::Paren(e) => format!("(paren {})", sx(e)),
        TermKind::Ascription { term, ty } => format!("(: {} {})", sx(term), sx(ty)),
        TermKind::PipeProj { term, field, args } => {
            let args: Vec<String> = args
                .iter()
                .map(|a| match a {
                    Arg::Pos(t) => sx(t),
                    Arg::Named { name, val, .. } => format!("({} := {})", name.dotted(), sx(val)),
                })
                .collect();
            format!("(|>. {} {} {})", sx(term), field.dotted(), args.join(" "))
        }
        TermKind::Proj { term, field } => match field {
            ProjField::Index(i) => format!("(proj {} {i})", sx(term)),
            ProjField::Name(n) => format!("(proj {} {})", sx(term), n.dotted()),
        },
        TermKind::StructInst { base, fields } => {
            let b = base
                .as_ref()
                .map(|b| format!("{} with ", sx(b)))
                .unwrap_or_default();
            let fs: Vec<String> = fields
                .iter()
                .map(|f| format!("{}:={}", f.name.dotted(), sx(&f.val)))
                .collect();
            format!("{{{b}{}}}", fs.join(" "))
        }
        TermKind::Subtype { var, ty, pred } => {
            let ty = ty
                .as_ref()
                .map(|t| format!(":{}", sx(t)))
                .unwrap_or_default();
            format!("(subtype {}{ty} {})", var.dotted(), sx(pred))
        }
        TermKind::ListLit(ts) => format!("[{}]", j(ts)),
        TermKind::Assumption(e) => format!("‹{}›", sx(e)),
        TermKind::NoImplicitLambda(e) => format!("(no_implicit_lambda {})", sx(e)),
        TermKind::By(seq) => {
            let names: Vec<String> = seq.tactics.iter().map(Tactic::name).collect();
            format!("(by {})", names.join(" "))
        }
        TermKind::Calc(c) => format!("(calc {})", c.steps.len()),
        TermKind::Error => "ERROR".into(),
        TermKind::Missing => "MISSING".into(),
    }
}

fn let_decl(d: &LetDecl) -> String {
    let lhs = match &d.lhs {
        LetLhs::Name(n) => n.dotted(),
        LetLhs::Pattern(p) => sx(p),
        LetLhs::Anonymous => "this".into(),
    };
    let bs: Vec<String> = d.binders.iter().map(binder).collect();
    let bs = if bs.is_empty() {
        String::new()
    } else {
        format!(" {}", bs.join(" "))
    };
    let ty =
        d.ty.as_ref()
            .map(|t| format!(" :{}", sx(t)))
            .unwrap_or_default();
    let val = d
        .val
        .as_ref()
        .map(|v| format!(" := {}", sx(v)))
        .unwrap_or_default();
    format!("{lhs}{bs}{ty}{val}")
}

/// Renders a `do` sequence as `[elem; elem; ...]`.
fn do_seq(s: &DoSeq) -> String {
    let es: Vec<String> = s.elems.iter().map(|e| do_elem(&e.kind)).collect();
    format!("[{}]", es.join("; "))
}

fn do_elem(k: &DoElemKind) -> String {
    match k {
        DoElemKind::Let { mutable, decl } => {
            format!(
                "let{} {}",
                if *mutable { " mut" } else { "" },
                let_decl(decl)
            )
        }
        DoElemKind::LetArrow {
            mutable,
            pat,
            ty,
            val,
        } => {
            let ty = ty
                .as_ref()
                .map(|t| format!(" :{}", sx(t)))
                .unwrap_or_default();
            format!(
                "let{} {}{ty} ← {}",
                if *mutable { " mut" } else { "" },
                sx(pat),
                sx(val)
            )
        }
        DoElemKind::LetRec(ds) => {
            let ds: Vec<String> = ds.iter().map(let_decl).collect();
            format!("let rec {}", ds.join(", "))
        }
        DoElemKind::Have(d) => format!("have {}", let_decl(d)),
        DoElemKind::Reassign { name, arrow, val } => format!(
            "{} {} {}",
            name.dotted(),
            if *arrow { "←" } else { ":=" },
            sx(val)
        ),
        DoElemKind::Expr(t) => sx(t),
        DoElemKind::Return(None) => "return".into(),
        DoElemKind::Return(Some(t)) => format!("return {}", sx(t)),
        DoElemKind::If {
            hyp,
            let_pat,
            cond,
            then_branch,
            else_branch,
        } => {
            let h = hyp
                .as_ref()
                .map(|h| format!("{}: ", h.dotted()))
                .unwrap_or_default();
            let l = let_pat
                .as_ref()
                .map(|p| format!("let {} := ", sx(p)))
                .unwrap_or_default();
            let e = else_branch
                .as_ref()
                .map(|e| format!(" else {}", do_seq(e)))
                .unwrap_or_default();
            format!("if {h}{l}{} then {}{e}", sx(cond), do_seq(then_branch))
        }
        DoElemKind::Unless { cond, body } => format!("unless {} {}", sx(cond), do_seq(body)),
        DoElemKind::For { pat, coll, body } => {
            format!("for {} in {} {}", sx(pat), sx(coll), do_seq(body))
        }
        DoElemKind::Match { discrs, alts } => {
            let ds: Vec<String> = discrs.iter().map(|d| sx(&d.term)).collect();
            let a: Vec<String> = alts
                .iter()
                .map(|a| {
                    let pats: Vec<String> = a
                        .pats
                        .iter()
                        .map(|g| g.iter().map(sx).collect::<Vec<_>>().join(","))
                        .collect();
                    format!("| {} => {}", pats.join(" | "), do_seq(&a.body))
                })
                .collect();
            format!("match {} {}", ds.join(","), a.join(" "))
        }
        DoElemKind::Break => "break".into(),
        DoElemKind::Continue => "continue".into(),
    }
}

/// Parses a term that must be error-free and renders it.
fn t(src: &str) -> String {
    let (term, diags) = parse_term(src);
    assert!(diags.is_empty(), "{src}: {diags:?}");
    sx(&term)
}

/// Parses a file that must be error-free.
fn file(src: &str) -> Module {
    let (m, diags) = parse_file(src);
    let idx = LineIndex::new(src);
    let rendered: Vec<String> = diags.iter().map(|d| d.render(&idx)).collect();
    assert!(diags.is_empty(), "{src}\n{}", rendered.join("\n"));
    m
}

fn decl(src: &str) -> Decl {
    let m = file(src);
    match m.commands.into_iter().next().map(|c| c.kind) {
        Some(CommandKind::Decl(d)) => *d,
        other => panic!("not a declaration: {other:?}"),
    }
}

fn body(src: &str) -> Term {
    match decl(src).value {
        DeclValue::Term(t) => t,
        v => panic!("no term body: {v:?}"),
    }
}

fn tactics(src: &str) -> Vec<Tactic> {
    match body(src).kind {
        TermKind::By(seq) => seq.tactics,
        k => panic!("not a tactic proof: {k:?}"),
    }
}

/// Diagnostics as `line:col` strings.
fn diag_positions(src: &str) -> Vec<String> {
    let (_, diags) = parse_file(src);
    let idx = LineIndex::new(src);
    diags
        .iter()
        .map(|d| idx.line_col(d.span.start).to_string())
        .collect()
}

// ------------------------------------------------------------------ lexer

#[test]
fn lexer_is_lossless_and_classifies() {
    let src = "def x.y «a b».c h₁' exact? := 0x1F \"s\\n\" 'c' -- hi\n/- a /- b -/ c -/ /-- doc -/ #check";
    let (toks, diags) = lex(src);
    assert!(diags.is_empty(), "{diags:?}");
    let joined: String = toks.iter().map(|t| t.span.text(src)).collect();
    assert_eq!(joined, src);
    let sig: Vec<(TokenKind, &str)> = toks
        .iter()
        .filter(|t| !t.kind.is_trivia())
        .map(|t| (t.kind, t.span.text(src)))
        .collect();
    use TokenKind::*;
    assert_eq!(
        sig,
        vec![
            (Keyword, "def"),
            (Ident, "x.y"),
            (Ident, "«a b».c"),
            (Ident, "h₁'"),
            (Ident, "exact?"),
            (Symbol, ":="),
            (Number, "0x1F"),
            (Str, "\"s\\n\""),
            (Char, "'c'"),
            (DocComment, "/-- doc -/"),
            (HashCommand, "#check"),
        ]
    );
}

#[test]
fn lexer_projections_and_symbols() {
    let src = "h.1.2 x.foo ⟨a,b⟩ a<|>b f<|x x|>f ←→ ¬p";
    let (toks, _) = lex(src);
    let texts: Vec<&str> = toks
        .iter()
        .filter(|t| !t.kind.is_trivia())
        .map(|t| t.span.text(src))
        .collect();
    assert_eq!(
        texts,
        vec![
            "h", ".", "1", ".", "2", "x.foo", "⟨", "a", ",", "b", "⟩", "a", "<|>", "b", "f", "<|",
            "x", "x", "|>", "f", "←", "→", "¬", "p"
        ]
    );
}

#[test]
fn lexer_errors() {
    let (_, d) = lex("a ¤ b");
    assert_eq!(d.len(), 1);
    assert_eq!(d[0].span, Span::new(2, 4));
    let (toks, d) = lex("\"abc\nx");
    assert_eq!(d[0].message, "unterminated string literal");
    assert_eq!(
        toks[0].span,
        Span::new(0, 4),
        "unterminated string stops at end of line"
    );
    let (_, d) = lex("/- never closed");
    assert_eq!(d[0].message, "unterminated comment");
    let (_, d) = lex("\"bad \\q escape\"");
    assert!(d[0].message.contains("invalid escape"));
    let (_, d) = lex("'ab'");
    assert!(!d.is_empty());
}

#[test]
fn string_and_char_values() {
    assert_eq!(t(r#""a\"b\\c\n\x41λ""#), format!("{:?}", "a\"b\\c\nAλ"));
    assert_eq!(t(r"'\n'"), "'\\n'");
    assert_eq!(t("'λ'"), "'λ'");
}

#[test]
fn line_index_counts_characters() {
    let src = "αβ\n  γ x";
    let idx = LineIndex::new(src);
    assert_eq!(idx.line_col(0), LineCol { line: 1, col: 1 });
    assert_eq!(idx.line_col("αβ".len() as u32), LineCol { line: 1, col: 3 });
    let x = src.find('x').unwrap() as u32;
    assert_eq!(idx.line_col(x), LineCol { line: 2, col: 5 });
}

// ------------------------------------------------------------------ precedence

#[test]
fn arithmetic_precedence() {
    assert_eq!(t("a + b * c"), "(+ a (* b c))");
    assert_eq!(t("a * b + c"), "(+ (* a b) c)");
    assert_eq!(t("a - b - c"), "(- (- a b) c)");
    assert_eq!(t("a ^ b ^ c"), "(^ a (^ b c))");
    assert_eq!(t("-x ^ 2"), "(- (^ x 2))");
    assert_eq!(t("a % b / c"), "(/ (% a b) c)");
    assert_eq!(t("xs ++ ys ++ zs"), "(++ (++ xs ys) zs)");
    assert_eq!(t("x :: y :: zs"), "(:: x (:: y zs))");
    assert_eq!(t("f x + g y z"), "(+ (f x) (g y z))");
}

#[test]
fn logic_precedence() {
    assert_eq!(t("a = b ∧ c = d ∨ e"), "(∨ (∧ (= a b) (= c d)) e)");
    assert_eq!(t("p ∧ q ∧ r"), "(∧ p (∧ q r))");
    assert_eq!(t("¬ a = b"), "(¬ (= a b))");
    assert_eq!(t("¬ p ∧ q"), "(∧ (¬ p) q)");
    assert_eq!(t("p ∧ q → r"), "(→ (∧ p q) r)");
    assert_eq!(t("A → B → C"), "(→ A (→ B C))");
    assert_eq!(t("A -> B"), "(→ A B)");
    assert_eq!(t("p ↔ q ∧ r"), "(↔ p (∧ q r))");
    assert_eq!(t("a ≤ b"), "(≤ a b)");
    assert_eq!(t("a ≠ b"), "(≠ a b)");
    assert_eq!(t("x ∈ s ∧ x ∉ t"), "(∧ (∈ x s) (∉ x t))");
    assert_eq!(t("h ▸ e"), "(▸ h e)");
    assert_eq!(t("f ∘ g ∘ h"), "(∘ f (∘ g h))");
    assert_eq!(t("A × B → C"), "(→ (× A B) C)");
}

#[test]
fn non_associative_operators_reject_chains() {
    let (_, d) = parse_term("a = b = c");
    assert_eq!(d.len(), 1);
    assert!(d[0].message.contains("unexpected token '='"));
}

#[test]
fn pipes_and_dollar() {
    assert_eq!(t("f $ g x"), "($ f (g x))");
    assert_eq!(t("f <| g <| x"), "(<| f (<| g x))");
    assert_eq!(t("x |> f |> g"), "(|> (|> x f) g)");
    assert_eq!(
        t("xs |>.map f |>.foldl g 0"),
        "(|>. (|>. xs map f) foldl g 0)"
    );
    assert_eq!(t("a + b |>.succ"), "(|>. (+ a b) succ )");
    assert_eq!(t("a >>= f >>= g"), "(>>= (>>= a f) g)");
    assert_eq!(t("f <$> x"), "(<$> f x)");
    assert_eq!(t("a <|> b"), "(<|> a b)");
    assert_eq!(t("a && b || c"), "(|| (&& a b) c)");
}

// ------------------------------------------------------------------ terms

#[test]
fn application_and_arguments() {
    assert_eq!(
        t("f x.1 (g y) ⟨a, b⟩"),
        "(f (proj x 1) (paren (g y)) ⟨a b⟩)"
    );
    assert_eq!(t("f (x := 1) y"), "(f (x := 1) y)");
    assert_eq!(t("@f α x"), "(@f α x)");
    assert_eq!(t("f fun x => x"), "(f (fun [x] x))");
    assert_eq!(t("f .succ n"), "(f .succ n)");
    assert_eq!(t("Nat.succ.inj h"), "(Nat.succ.inj h)");
    assert_eq!(t("List.nil.{u}"), "List.nil.{1}");
    assert_eq!(t("f ¬p"), "(f (¬ p))");
}

#[test]
fn projections() {
    assert_eq!(t("h.1.2"), "(proj (proj h 1) 2)");
    assert_eq!(t("(f x).foo.bar"), "(proj (paren (f x)) foo.bar)");
    assert_eq!(t("p.1.symm"), "(proj (proj p 1) symm)");
    assert_eq!(t("⟨a, b⟩.1"), "(proj ⟨a b⟩ 1)");
}

#[test]
fn literals_holes_and_sorts() {
    assert_eq!(t("42"), "42");
    assert_eq!(t("0xff"), "0xff");
    assert_eq!(t("_"), "_");
    assert_eq!(t("?m"), "?m");
    assert_eq!(t("?_"), "?_");
    assert_eq!(t("sorry"), "sorry");
    assert_eq!(t("Prop"), "Prop");
    assert_eq!(t("Type"), "Type");
    assert_eq!(t("Type*"), "Type*");
    assert_eq!(t("Type u"), "(Type Param(\"u\"))");
    assert_eq!(t("Sort 0"), "(Sort Num(0))");
    assert!(t("Sort (max u v)").contains("Max"));
    assert!(t("Type (u + 1)").contains("Add"));
    assert_eq!(t("‹p›"), "‹p›");
    assert_eq!(t("(· + 1)"), "(paren (+ · 1))");
    assert_eq!(t("«weird name»"), "weird name");
}

#[test]
fn brackets() {
    assert_eq!(t("()"), "()");
    assert_eq!(t("(a)"), "(paren a)");
    assert_eq!(t("(a, b, c)"), "(tuple a b c)");
    assert_eq!(t("(e : T)"), "(: e T)");
    assert_eq!(t("(f x y : T)"), "(: (f x y) T)");
    assert_eq!(t("⟨⟩"), "⟨⟩");
    assert_eq!(t("⟨_, _⟩"), "⟨_ _⟩");
    assert_eq!(t("[]"), "[]");
    assert_eq!(t("[1, 2, 3]"), "[1 2 3]");
    assert_eq!(t("{ x := 1, y := 2 }"), "{x:=1 y:=2}");
    assert_eq!(t("{ s with x := 1 }"), "{s with x:=1}");
    assert_eq!(t("{}"), "{}");
    assert_eq!(t("{ x // x > 0 }"), "(subtype x (> x 0))");
    assert_eq!(t("{ x : Nat // x > 0 }"), "(subtype x:Nat (> x 0))");
}

#[test]
fn binders_fun_forall_exists() {
    assert_eq!(t("fun x y => x"), "(fun [x y] x)");
    assert_eq!(t("fun x : Nat => x"), "(fun [x:Nat] x)");
    assert_eq!(
        t("fun (x : A) {y} [inst : C] => e"),
        "(fun [(x:A {y [inst:C] e)"
    );
    assert_eq!(t("λ x ↦ x"), "(fun [x] x)");
    assert_eq!(t("fun ⟨a, b⟩ => a"), "(fun [pat⟨a b⟩] a)");
    assert_eq!(t("fun (a, b) => a"), "(fun [pat(tuple a b)] a)");
    assert_eq!(t("fun _ => 0"), "(fun [_] 0)");
    assert_eq!(t("fun | 0 => 1 | _ => 2"), "(fun-match [0 => 1] [_ => 2])");
    assert_eq!(t("∀ x, p x"), "(ΠForall [x] (p x))");
    assert_eq!(t("∀ x y : Nat, x = y"), "(ΠForall [x y:Nat] (= x y))");
    assert_eq!(t("∀ (x : A) {y : B}, p"), "(ΠForall [(x:A {y:B] p)");
    assert_eq!(t("forall x, p"), "(ΠForall [x] p)");
    assert_eq!(t("Π x, p"), "(ΠPi [x] p)");
    assert_eq!(t("∃ x, p x ∧ q"), "(∃ [x] (∧ (p x) q))");
    assert_eq!(
        t("∃ (a : Nat) (b : Nat), a = b"),
        "(∃ [(a:Nat (b:Nat] (= a b))"
    );
}

#[test]
fn dependent_arrows() {
    assert_eq!(t("(x : A) → B x"), "(ΠArrow [(x:A] (B x))");
    assert_eq!(t("(x y : A) → B"), "(ΠArrow [(x y:A] B)");
    assert_eq!(t("{α : Type} → α → α"), "(ΠArrow [{α:Type] (→ α α))");
    assert_eq!(t("⦃x : A⦄ → B"), "(ΠArrow [⦃x:A] B)");
    assert_eq!(t("[inst : C α] → B"), "(ΠArrow [[inst:(C α)] B)");
    assert_eq!(t("[C α] → B"), "(ΠArrow [[:(C α)] B)");
    assert_eq!(t("(x : A) → B → C"), "(ΠArrow [(x:A] (→ B C))");
    // In argument position an ascription stays an ascription.
    assert_eq!(t("f (x : A)"), "(f (: x A))");
}

#[test]
fn let_have_show_if() {
    assert_eq!(t("let x := 1; x + 1"), "(let x 1 (+ x 1))");
    assert_eq!(t("let x : Nat := 1\nx"), "(let x :Nat 1 x)");
    assert_eq!(t("let (a, b) := p\na"), "(let (tuple a b) p a)");
    assert_eq!(t("have h : p := hp\nh"), "(have h :p hp h)");
    assert_eq!(t("have : p := hp; this"), "(have this :p hp this)");
    assert_eq!(t("show p from hp"), "(show p from hp)");
    assert_eq!(t("show p by simp"), "(show p by 1)");
    assert_eq!(t("if c then a else b"), "(if c a b)");
    assert_eq!(
        t("if h : c then a else if d then b else e"),
        "(if h: c a (if d b e))"
    );
}

#[test]
fn let_value_stops_at_its_column() {
    // `y` on the next line at the column of `let` is the body, not an argument.
    let src = "let x := f\n    a\ny";
    assert_eq!(t(src), "(let x (f a) y)");
}

#[test]
fn match_terms() {
    assert_eq!(
        t("match x with | 0 => a | n + 1 => b"),
        "(match x [0 => a] [(+ n 1) => b])"
    );
    assert_eq!(t("match x, y with\n| a, b => c"), "(match x,y [a,b => c])");
    assert_eq!(t("match h : x with | _ => 0"), "(match x [_ => 0])");
    assert_eq!(
        t("match x with | 1 | 2 => a | _ => b"),
        "(match x [1 | 2 => a] [_ => b])"
    );
}

#[test]
fn calc_terms() {
    let src = "calc a = b := h1\n  _ = c := h2\n  _ = d := by simp";
    assert_eq!(t(src), "(calc 3)");
    let src = "calc a = b := h1\n    _ = c := h2";
    assert_eq!(t(src), "(calc 2)");
}

#[test]
fn by_blocks() {
    assert_eq!(t("by simp"), "(by simp)");
    assert_eq!(t("by intro x; exact x"), "(by intro exact)");
    assert_eq!(t("by\n  intro x\n  exact x"), "(by intro exact)");
    assert_eq!(t("(by simp) + 1"), "(+ (paren (by simp)) 1)");
}

// ------------------------------------------------------------------ tactics

#[test]
fn core_tactics_are_structured() {
    let tacs = tactics(
        "theorem t : p := by\n  intro x ⟨a, b⟩\n  exact foo x\n  apply bar\n  refine ⟨?_, ?_⟩\n  exact?\n  omega\n  constructor\n  rfl\n  show p\n  have h : q := hq\n  have h2 : r\n  exact h2\n  obtain ⟨a, b⟩ := h",
    );
    let names: Vec<String> = tacs.iter().map(Tactic::name).collect();
    assert_eq!(
        names,
        vec![
            "intro",
            "exact",
            "apply",
            "refine",
            "exact?",
            "omega",
            "constructor",
            "rfl",
            "show",
            "have",
            "have",
            "exact",
            "obtain"
        ]
    );
    assert!(matches!(&tacs[0].kind, TacticKind::Intro(xs) if xs.len() == 2));
    assert!(matches!(&tacs[5].kind, TacticKind::Atomic(n) if n == "omega"));
    assert!(matches!(&tacs[10].kind, TacticKind::Have(d) if d.val.is_none()));
}

#[test]
fn rewrite_and_simp() {
    let tacs = tactics(
        "theorem t : p := by\n  rw [h₁, ← h₂] at h ⊢\n  simp only [foo, ← bar, -baz, *] at *\n  simp\n  simpa using h",
    );
    match &tacs[0].kind {
        TacticKind::Rewrite {
            variant,
            rules,
            loc,
        } => {
            assert_eq!(variant, "rw");
            assert_eq!(rules.len(), 2);
            assert!(!rules[0].rev && rules[1].rev);
            let loc = loc.as_ref().unwrap();
            assert_eq!(loc.hyps.len(), 1);
            assert!(loc.goal);
        }
        k => panic!("{k:?}"),
    }
    match &tacs[1].kind {
        TacticKind::Simp {
            only, args, loc, ..
        } => {
            assert!(*only);
            assert_eq!(args.len(), 4);
            assert!(matches!(&args[1], SimpArg::Lemma { rev: true, .. }));
            assert!(matches!(&args[2], SimpArg::Erase(n) if n.dotted() == "baz"));
            assert!(matches!(&args[3], SimpArg::Star(_)));
            assert!(loc.as_ref().unwrap().wildcard);
        }
        k => panic!("{k:?}"),
    }
    assert!(matches!(&tacs[2].kind, TacticKind::Simp { args, loc: None, .. } if args.is_empty()));
    assert!(matches!(
        &tacs[3].kind,
        TacticKind::Simp { using: Some(_), .. }
    ));
}

#[test]
fn induction_and_cases() {
    let tacs = tactics(
        "theorem t : p := by\n  induction n generalizing m with\n  | zero => simp\n  | succ n ih =>\n    rw [ih]\n    simp\n  cases h with\n  | inl a => exact a\n  | inr b => exact b",
    );
    assert_eq!(tacs.len(), 2);
    match &tacs[0].kind {
        TacticKind::Induction {
            kind: InductionKind::Induction,
            targets,
            generalizing,
            alts,
            ..
        } => {
            assert_eq!(targets.len(), 1);
            assert_eq!(generalizing.len(), 1);
            assert_eq!(alts.len(), 2);
            assert_eq!(alts[1].ctor.dotted(), "succ");
            assert_eq!(alts[1].args.len(), 2);
            assert_eq!(alts[1].body.tactics.len(), 2);
        }
        k => panic!("{k:?}"),
    }
    assert!(
        matches!(&tacs[1].kind, TacticKind::Induction { kind: InductionKind::Cases, alts, .. } if alts.len() == 2)
    );
}

#[test]
fn tactic_combinators() {
    let tacs = tactics(
        "theorem t : p := by\n  constructor <;> simp\n  · exact a\n    exact b\n  first | rfl | simp\n  repeat constructor\n  try simp\n  all_goals rfl\n  (simp; rfl)\n  case inl h => exact h\n  next => rfl",
    );
    let names: Vec<String> = tacs.iter().map(Tactic::name).collect();
    assert_eq!(
        names,
        vec![
            "<;>",
            "·",
            "first",
            "repeat",
            "try",
            "all_goals",
            "(",
            "case",
            "next"
        ]
    );
    assert!(matches!(&tacs[1].kind, TacticKind::Bullet(s) if s.tactics.len() == 2));
    assert!(matches!(&tacs[2].kind, TacticKind::First(alts) if alts.len() == 2));
    assert!(matches!(&tacs[6].kind, TacticKind::Paren(s) if s.tactics.len() == 2));
}

#[test]
fn unknown_tactics_are_raw_token_trees() {
    let tacs = tactics(
        "theorem t : p := by\n  rcases h with ⟨a, b⟩ | c\n  linarith [foo x, bar]\n  simp (config := {}) [h]",
    );
    match &tacs[0].kind {
        TacticKind::Raw { name, args } => {
            assert_eq!(name, "rcases");
            assert_eq!(args.len(), 5);
            assert!(
                matches!(&args[2], TokenTree::Group { delim: Delim::Angle, trees, .. } if trees.len() == 3)
            );
        }
        k => panic!("{k:?}"),
    }
    assert!(matches!(&tacs[1].kind, TacticKind::Raw { name, .. } if name == "linarith"));
    assert!(matches!(&tacs[2].kind, TacticKind::Raw { name, .. } if name == "simp"));
}

#[test]
fn tactic_block_layout() {
    // The nested block ends at the dedent; `exact h` belongs to the outer block.
    let tacs = tactics("theorem t : p := by\n  have h : p := by\n    simp\n    rfl\n  exact h");
    assert_eq!(tacs.len(), 2);
    match &tacs[0].kind {
        TacticKind::Have(d) => assert!(
            matches!(&d.val.as_ref().unwrap().kind, TermKind::By(s) if s.tactics.len() == 2)
        ),
        k => panic!("{k:?}"),
    }
    // A term argument continues on a deeper line but not at the block column.
    let tacs = tactics("theorem t : p := by\n  exact f\n    a\n  exact g");
    assert_eq!(tacs.len(), 2);
    assert!(matches!(&tacs[0].kind, TacticKind::Exact(e) if sx(e) == "(f a)"));
}

#[test]
fn tactic_calc() {
    let tacs =
        tactics("theorem t : a = c := by\n  calc a = b := by rw [h]\n    _ = c := h2\n  done");
    assert_eq!(tacs.len(), 2);
    assert!(matches!(&tacs[0].kind, TacticKind::Calc(c) if c.steps.len() == 2));
}

// ------------------------------------------------------------------ commands

#[test]
fn def_signatures() {
    let d = decl(
        "def f.{u, v} {α : Sort u} (x y : α) [inst : C α] [D α] ⦃z : α⦄ (w : α := x) : α := x",
    );
    assert_eq!(d.name.as_ref().unwrap().dotted(), "f");
    assert_eq!(d.univ_params.len(), 2);
    let kinds: Vec<BinderKind> = d.binders.iter().map(|b| b.kind).collect();
    use BinderKind::*;
    assert_eq!(
        kinds,
        vec![Implicit, Explicit, Inst, Inst, StrictImplicit, Explicit]
    );
    assert_eq!(d.binders[1].names.len(), 2);
    assert!(d.binders[3].names.is_empty());
    assert!(d.binders[5].default.is_some());
    assert!(d.ty.is_some());
}

#[test]
fn declaration_kinds() {
    let m = file(
        "def a := 1\ntheorem b : True := trivial\nlemma c : True := trivial\naxiom d : Nat\nabbrev e := Nat\nopaque f : Nat\nexample : True := trivial\ninstance : Inhabited Nat := ⟨0⟩\ninstance (priority := low) named : Inhabited Nat := ⟨0⟩",
    );
    let kws: Vec<&str> = m
        .commands
        .iter()
        .map(|c| match &c.kind {
            CommandKind::Decl(d) => d.kind.keyword(),
            _ => "?",
        })
        .collect();
    assert_eq!(
        kws,
        vec![
            "def", "theorem", "lemma", "axiom", "abbrev", "opaque", "example", "instance",
            "instance"
        ]
    );
    assert_eq!(m.decl_names(), vec!["a", "b", "c", "d", "e", "f", "named"]);
}

#[test]
fn equations_and_where() {
    let d = decl(
        "def f : Nat → Nat\n  | 0 => 1\n  | n + 1 => g n\nwhere\n  g (n : Nat) : Nat := n\n  h : Nat → Nat\n    | _ => 0",
    );
    assert!(matches!(&d.value, DeclValue::Equations(alts) if alts.len() == 2));
    assert_eq!(d.where_decls.len(), 2);
    assert!(matches!(&d.where_decls[1].value, DeclValue::Equations(a) if a.len() == 1));
    let d = decl("instance : Add Foo where\n  add a b := ⟨a.x + b.x⟩\n  zero := 0");
    assert!(matches!(&d.value, DeclValue::Where(fs) if fs.len() == 2 && fs[0].binders.len() == 2));
}

#[test]
fn termination_suffixes() {
    let d = decl(
        "def f (n : Nat) : Nat := f (n - 1)\ntermination_by n\ndecreasing_by\n  simp\n  omega",
    );
    assert!(d.termination_by.is_some());
    assert_eq!(d.decreasing_by.as_ref().unwrap().tactics.len(), 2);
    let d = decl("def f : Nat → Nat → Nat\n  | a, b => 0\ntermination_by a b => a");
    assert!(matches!(
        &d.termination_by.as_ref().unwrap().kind,
        TermKind::Fun { .. }
    ));
}

#[test]
fn inductive_types() {
    let d = decl(
        "inductive T (α : Type u) : Type u where\n  /-- leaf doc -/\n  | leaf : T α\n  | node (l : T α) (v : α) (r : T α) : T α\n  | other\n  deriving Repr, BEq",
    );
    match &d.kind {
        DeclKind::Inductive {
            ctors,
            is_class: false,
        } => {
            assert_eq!(ctors.len(), 3);
            assert_eq!(ctors[0].doc.as_deref(), Some("leaf doc"));
            assert_eq!(ctors[1].binders.len(), 3);
            assert!(ctors[2].ty.is_none());
        }
        k => panic!("{k:?}"),
    }
    assert_eq!(d.deriving.len(), 2);
    let d = decl("inductive C where | a | b | c");
    assert!(matches!(&d.kind, DeclKind::Inductive { ctors, .. } if ctors.len() == 3));
    let d = decl("class inductive D (p : Prop) where\n  | yes : D p");
    assert!(matches!(
        &d.kind,
        DeclKind::Inductive { is_class: true, .. }
    ));
}

#[test]
fn structures_and_classes() {
    let d = decl(
        "structure P (α : Type) extends Q α, R where\n  mk' ::\n  /-- x doc -/\n  x : α\n  y z : α := x\n  (w : Nat)\n  f (n : Nat) : α\n  deriving Repr",
    );
    match &d.kind {
        DeclKind::Structure {
            is_class: false,
            extends,
            ctor,
            fields,
        } => {
            assert_eq!(extends.len(), 2);
            assert_eq!(ctor.as_ref().unwrap().dotted(), "mk'");
            assert_eq!(fields.len(), 4);
            assert_eq!(fields[0].doc.as_deref(), Some("x doc"));
            assert_eq!(fields[1].names.len(), 2);
            assert!(fields[1].default.is_some());
            assert!(fields[2].bracketed);
            assert_eq!(fields[3].binders.len(), 1);
        }
        k => panic!("{k:?}"),
    }
    assert_eq!(d.deriving.len(), 1);
    let d = decl("class Foo (α : Type) where\n  foo : α");
    assert!(matches!(
        &d.kind,
        DeclKind::Structure { is_class: true, .. }
    ));
}

#[test]
fn modifiers_attributes_docs() {
    let d = decl("/-- Doc. -/\n@[simp, inline 2] private noncomputable def f := 1");
    assert_eq!(d.doc.as_deref(), Some("Doc."));
    assert_eq!(d.attrs.len(), 2);
    assert_eq!(d.attrs[1].args.len(), 1);
    assert!(d.mods.private && d.mods.noncomputable && !d.mods.protected);
    let d = decl("protected partial unsafe def g := 1");
    assert!(d.mods.protected && d.mods.partial && d.mods.unsafe_);
}

#[test]
fn simple_commands() {
    let m = file(
        "import Foo.Bar\nnamespace A.B\nsection S\nvariable {α : Type} [C α]\nuniverse u v\nopen Nat List\nset_option pp.all true\nset_option maxHeartbeats 100\n#check f x\n#eval 1 + 1\n#reduce id 1\n#print f\nattribute [simp] f g\nend S\nnoncomputable section\nend\nend A.B",
    );
    let kinds: Vec<String> = m
        .commands
        .iter()
        .map(|c| {
            format!("{:?}", c.kind)
                .split(['(', ' ', '{'])
                .next()
                .unwrap()
                .to_string()
        })
        .collect();
    assert_eq!(
        kinds,
        vec![
            "Import",
            "Namespace",
            "Section",
            "Variable",
            "Universe",
            "Open",
            "SetOption",
            "SetOption",
            "Check",
            "Eval",
            "Reduce",
            "Print",
            "Attribute",
            "End",
            "Section",
            "End",
            "End"
        ]
    );
    assert!(matches!(
        &m.commands[14].kind,
        CommandKind::Section {
            noncomputable: true,
            name: None
        }
    ));
}

#[test]
fn mutual_blocks() {
    let m = file("mutual\n  def a : Nat := b\n  def b : Nat := 0\nend\ndef c := 1");
    assert_eq!(m.commands.len(), 2);
    assert!(matches!(&m.commands[0].kind, CommandKind::Mutual(cs) if cs.len() == 2));
    assert_eq!(m.decl_names(), vec!["a", "b", "c"]);
}

#[test]
fn user_infix_operators_are_registered() {
    let m = file(
        "infixl:65 \" ⊕ \" => xor\ninfixr:90 \" ⊚ \" => comp\ninfix:50 \" ≈ \" => eqv\ndef a := x ⊕ y * z ⊕ w\ndef b := f ⊚ g ⊚ h\ndef c := x ⊕ y ≈ z",
    );
    let bodies: Vec<String> = m
        .commands
        .iter()
        .filter_map(|c| match &c.kind {
            CommandKind::Decl(d) => match &d.value {
                DeclValue::Term(t) => Some(sx(t)),
                _ => None,
            },
            _ => None,
        })
        .collect();
    assert_eq!(
        bodies,
        vec!["(⊕ (⊕ x (* y z)) w)", "(⊚ f (⊚ g h))", "(≈ (⊕ x y) z)"]
    );
}

#[test]
fn user_notations_and_prefix_postfix() {
    let m = file(
        "notation:50 a \" ≺ \" b => lt a b\nnotation \"‖\" x \"‖\" => norm x\nprefix:max \"√\" => sqrt\npostfix:max \"⁺\" => succ\nnotation \"ℕ\" => Nat\ndef a := ‖x + y‖ ≺ √z\ndef b : List ℕ := [n⁺]",
    );
    let bodies: Vec<String> = m
        .commands
        .iter()
        .filter_map(|c| match &c.kind {
            CommandKind::Decl(d) => match &d.value {
                DeclValue::Term(t) => Some(sx(t)),
                _ => None,
            },
            _ => None,
        })
        .collect();
    assert_eq!(
        bodies,
        vec![
            "(≺ (mix ‖ (+ x y) ‖) (√ sz))".replace("sz", "z"),
            "[(post⁺ n)]".into()
        ]
    );
    match &m.commands[0].kind {
        CommandKind::Notation(n) => {
            assert_eq!(n.kind, NotationKind::Notation);
            assert_eq!(n.prec, Some(Prec::Num(50)));
            assert_eq!(n.items.len(), 3);
        }
        k => panic!("{k:?}"),
    }
}

#[test]
fn notation_symbols_are_relexed() {
    // `+++` lexes as `++` `+` until the infix declaration adds it.
    let src = "infixl:65 \" +++ \" => app3\n#check a +++ b";
    let (m, toks, diags) = parse_file_with_tokens(src);
    assert!(diags.is_empty(), "{diags:?}");
    assert!(toks.iter().any(|t| t.span.text(src) == "+++"));
    match &m.commands[1].kind {
        CommandKind::Check(t) => assert_eq!(sx(t), "(+++ a b)"),
        k => panic!("{k:?}"),
    }
}

// ------------------------------------------------------------------ spans

#[test]
fn spans_are_precise() {
    let src = "def foo (x : Nat) : Nat := x + 1";
    let d = decl(src);
    assert_eq!(d.span, Span::new(0, src.len() as u32));
    assert_eq!(d.name.as_ref().unwrap().span.text(src), "foo");
    assert_eq!(d.binders[0].span.text(src), "(x : Nat)");
    match &d.value {
        DeclValue::Term(t) => {
            assert_eq!(t.span.text(src), "x + 1");
            match &t.kind {
                TermKind::Binop { lhs, rhs, .. } => {
                    assert_eq!(lhs.span.text(src), "x");
                    assert_eq!(rhs.span.text(src), "1");
                }
                k => panic!("{k:?}"),
            }
        }
        v => panic!("{v:?}"),
    }
    let (t, _) = parse_term("f (g x) ⟨a, b⟩.1");
    assert_eq!(t.span, Span::new(0, "f (g x) ⟨a, b⟩.1".len() as u32));
}

// ------------------------------------------------------------------ recovery

#[test]
fn missing_and_error_nodes() {
    let (t, d) = parse_term("1 +");
    assert_eq!(sx(&t), "(+ 1 MISSING)");
    assert_eq!(d.len(), 1);
    assert_eq!(d[0].expected, vec!["term"]);
    let (t, d) = parse_term("(1 + 2");
    assert_eq!(sx(&t), "(paren (+ 1 2))");
    assert!(d[0].message.contains("expected ')'"));
    let (t, d) = parse_term("f (1 2 3 : ) x");
    assert_eq!(d.len(), 1);
    assert!(sx(&t).contains("MISSING"));
}

#[test]
fn recovery_resynchronizes_at_commands() {
    let src = "def a := (1 +\ndef b := 2\ntheorem c : p := by\n  exact )\n  simp\ndef d := 3";
    let (m, diags) = parse_file(src);
    assert!(!diags.is_empty());
    assert_eq!(m.decl_names(), vec!["a", "b", "c", "d"]);
}

#[test]
fn recovery_inside_tactic_blocks() {
    let src = "theorem t : p := by\n  intro x\n  exact (f x\n  simp\ndef after := 1";
    let (m, _) = parse_file(src);
    assert_eq!(m.decl_names(), vec!["t", "after"]);
    // Junk at the end of a tactic line is skipped; the next tactic still parses.
    let src = "theorem t : p := by\n  simp at h ]] junk\n  rfl";
    let pos = diag_positions(src);
    assert_eq!(pos, vec!["2:13"]);
    let (m, _) = parse_file(src);
    match &m.commands[0].kind {
        CommandKind::Decl(d) => match &d.value {
            DeclValue::Term(Term {
                kind: TermKind::By(s),
                ..
            }) => assert_eq!(s.tactics.len(), 2),
            v => panic!("{v:?}"),
        },
        k => panic!("{k:?}"),
    }
}

#[test]
fn diagnostics_have_expected_lists() {
    let (_, d) = parse_file("def f : Nat\ndef g := 1");
    assert_eq!(d[0].expected, vec![":=", "where", "|"]);
    let (_, d) = parse_file("def f (x : Nat := 1");
    assert_eq!(d[0].expected, vec![")"]);
}

#[test]
fn printer_round_trips_terms() {
    for src in [
        "fun x => match x with | 0 => by simp | _ => 1",
        "let x := by\n  simp\n  rfl\nx",
        "{ a := by simp, b := 2 }",
        "⟨by simp, fun x => x, (y : Nat)⟩",
        "∀ {α : Type} [inst : C α] (x : α), ∃ y, x = y",
        "if h : a = b then h ▸ rfl else absurd rfl h",
        "calc a = b := h\n  _ = c := by rw [h]",
        "@f.{u} (x := 1) ‹p› ?m ?_ .succ «a b».c",
        "\"s\\n\" ++ toString 'c' ++ toString 0xff",
    ] {
        let (t1, d1) = parse_term(src);
        assert!(d1.is_empty(), "{src}: {d1:?}");
        let printed = printer::print_term(&t1);
        let (t2, d2) = parse_term(&printed);
        assert!(d2.is_empty(), "{printed}: {d2:?}");
        assert_eq!(sx(&t1), sx(&t2), "{src}\n=>\n{printed}");
    }
}

// ------------------------------------------------------------------ projections after closed terms

#[test]
fn projections_after_closed_terms() {
    assert_eq!(t("[1, 2].length"), "(proj [1 2] length)");
    assert_eq!(t("(f x).1"), "(proj (paren (f x)) 1)");
    assert_eq!(t("⟨a, b⟩.2"), "(proj ⟨a b⟩ 2)");
    assert_eq!(t("\"s\".length"), "(proj \"s\" length)");
    assert_eq!(t("'a'.toNat"), "(proj 'a' toNat)");
    assert_eq!(t("(a, b).fst.succ"), "(proj (tuple a b) fst.succ)");
    assert_eq!(t("{ x := 1 }.x"), "(proj {x:=1} x)");
    assert_eq!(t("(x : T).1"), "(proj (: x T) 1)");
    assert_eq!(t("@f.1"), "(proj @f 1)");
    assert_eq!(t("(·.1)"), "(paren (proj · 1))");
    assert_eq!(t("f [1].length x"), "(f (proj [1] length) x)");
    assert_eq!(t("[1].map f |>.length"), "(|>. ((proj [1] map) f) length )");
    // With whitespace before the dot it is a leading-dot argument.
    assert_eq!(t("f .succ"), "(f .succ)");
    // `↑` and `-` arguments take the projection.
    assert_eq!(t("↑x.1"), "(↑ (proj x 1))");
    assert_eq!(t("-x.1"), "(- (proj x 1))");
}

// ------------------------------------------------------------------ numerals

#[test]
fn numerals_with_separators_and_prefixes() {
    assert_eq!(t("1_000_000"), "1_000_000");
    assert_eq!(t("0xff_ff"), "0xff_ff");
    assert_eq!(t("0b1010_0101"), "0b1010_0101");
    assert_eq!(t("0o17_7"), "0o17_7");
    assert_eq!(t("0B11"), "0B11");
    // A trailing or doubled `_` is not part of the numeral.
    assert_eq!(t("f 1_"), "(f 1 _)");
    let (toks, _) = lex("1__0 0x_1");
    let sig: Vec<(TokenKind, &str)> = toks
        .iter()
        .filter(|t| !t.kind.is_trivia())
        .map(|t| (t.kind, t.span.text("1__0 0x_1")))
        .collect();
    assert_eq!(sig[0], (TokenKind::Number, "1"));
    assert_eq!(sig[2], (TokenKind::Error, "0x"));
    assert_eq!(syntax::lexer::numeral_value("1_000"), Some(1000));
    assert_eq!(syntax::lexer::numeral_value("0xff_ff"), Some(0xffff));
    assert_eq!(syntax::lexer::numeral_value("0b1_1"), Some(3));
    assert_eq!(syntax::lexer::numeral_value("0o1_7"), Some(15));
    assert!(t("Type 1_0").contains("Num(10)"));
    let m = file("infixl:6_5 \" ⊕ \" => f\ndef x := a ⊕ b * c");
    match &m.commands[0].kind {
        CommandKind::Notation(n) => assert_eq!(n.prec, Some(Prec::Num(65))),
        k => panic!("{k:?}"),
    }
}

// ------------------------------------------------------------------ prefix operators (Lean's table)

#[test]
fn prefix_operator_precedences_follow_lean() {
    // `notation:max "!" b:40 => not b`: the argument extends over `=` (50).
    assert_eq!(t("!(!b) = b"), "(! (= (paren (! b)) b))");
    assert_eq!(t("(!(!b)) = b"), "(= (paren (! (paren (! b)))) b)");
    assert_eq!(t("!b && c"), "(&& (! b) c)");
    assert_eq!(t("!a || b"), "(|| (! a) b)");
    assert_eq!(t("f !b"), "(f (! b))");
    // `notation:max "¬" p:40`.
    assert_eq!(t("¬a = b"), "(¬ (= a b))");
    assert_eq!(t("¬ ¬ p"), "(¬ (¬ p))");
    assert_eq!(t("¬p ∧ q"), "(∧ (¬ p) q)");
    // `prefix:75 "-"`: node and argument at 75, so `f -x` is subtraction.
    assert_eq!(t("f -x"), "(- f x)");
    assert_eq!(t("n -1"), "(- n 1)");
    assert_eq!(t("f (-x)"), "(f (paren (- x)))");
    assert_eq!(t("-x ^ 2"), "(- (^ x 2))");
    assert_eq!(t("-x * y"), "(* (- x) y)");
    assert_eq!(t("a * -b"), "(* a (- b))");
    assert_eq!(t("-f x"), "(- (f x))");
    assert_eq!(t("- -x"), "(- (- x))");
    assert_eq!(t("-x⁻¹"), "(- (post⁻¹ x))");
    // `↑` at max with a max argument.
    assert_eq!(t("↑f x"), "((↑ f) x)");
    assert_eq!(t("↑x + 1"), "(+ (↑ x) 1)");
    // `prefix:100 "~~~"`.
    assert_eq!(t("~~~a &&& b"), "(&&& (~~~ a) b)");
}

#[test]
fn infix_operator_precedences_follow_lean() {
    // `infixr:80 " ^ "` binds tighter than `▸`/`<<<` (75).
    assert_eq!(t("a ^ b * c"), "(* (^ a b) c)");
    assert_eq!(t("a <<< b ^ c"), "(<<< a (^ b c))");
    // `syntax:20 term:21 " <|> " term:20` is right-associative.
    assert_eq!(t("a <|> b <|> c"), "(<|> a (<|> b c))");
    // `notation:50 a:50 " ∈ " b:50`.
    assert_eq!(t("a ∈ s ∪ t"), "(∈ a (∪ s t))");
    assert_eq!(t("a • b + c"), "(+ (• a b) c)");
    assert_eq!(t("A ×' B"), "(×' A B)");
    assert_eq!(t("a ||| b &&& c"), "(||| a (&&& b c))");
    assert_eq!(t("p /\\ q \\/ r"), "(\\/ (/\\ p q) r)");
    assert_eq!(t("s ⊂ t"), "(⊂ s t)");
    assert_eq!(t("a *> b <* c"), "(<* (*> a b) c)");
}

// ------------------------------------------------------------------ open / export / in / opaque commands

fn names(ns: &[Name]) -> Vec<String> {
    ns.iter().map(Name::dotted).collect()
}

#[test]
fn open_forms_and_export() {
    let m = file(
        "open A.B C\nopen X (a b)\nopen X hiding a b\nopen X renaming a → b, c -> d\nopen scoped X Y\nexport Nat (succ zero)",
    );
    let ks: Vec<&CommandKind> = m.commands.iter().map(|c| &c.kind).collect();
    assert!(matches!(ks[0], CommandKind::Open(ns) if names(ns) == ["A.B", "C"]));
    assert!(
        matches!(ks[1], CommandKind::OpenDecl(OpenDecl::Only { ns, names: xs }) if ns.dotted() == "X" && names(xs) == ["a", "b"])
    );
    assert!(
        matches!(ks[2], CommandKind::OpenDecl(OpenDecl::Hiding { ns, names: xs }) if ns.dotted() == "X" && names(xs) == ["a", "b"])
    );
    match ks[3] {
        CommandKind::OpenDecl(OpenDecl::Renaming { ns, renames }) => {
            assert_eq!(ns.dotted(), "X");
            let rs: Vec<(String, String)> = renames
                .iter()
                .map(|(a, b)| (a.dotted(), b.dotted()))
                .collect();
            assert_eq!(rs, vec![("a".into(), "b".into()), ("c".into(), "d".into())]);
        }
        k => panic!("{k:?}"),
    }
    assert!(
        matches!(ks[4], CommandKind::OpenDecl(OpenDecl::Scoped(ns)) if names(ns) == ["X", "Y"])
    );
    assert!(
        matches!(ks[5], CommandKind::Export { ns, names: xs } if ns.dotted() == "Nat" && names(xs) == ["succ", "zero"])
    );
    // Errors.
    assert_eq!(diag_positions("open X (\ndef y := 1"), vec!["2:1"]);
    assert_eq!(diag_positions("export X\ndef y := 1"), vec!["2:1"]);
    assert_eq!(
        diag_positions("open X renaming a b\ndef y := 1"),
        vec!["1:19"]
    );
}

#[test]
fn command_in() {
    let m = file(
        "open Foo.Bar in\ndef x := 1\nset_option pp.all true in\nopen A in\ntheorem t : p := by\n  simp\ndef y := 2",
    );
    assert_eq!(m.commands.len(), 3);
    match &m.commands[0].kind {
        CommandKind::In { cmd, body } => {
            assert!(matches!(&cmd.kind, CommandKind::Open(ns) if names(ns) == ["Foo.Bar"]));
            assert!(matches!(&body.kind, CommandKind::Decl(_)));
        }
        k => panic!("{k:?}"),
    }
    match &m.commands[1].kind {
        CommandKind::In { cmd, body } => {
            assert!(matches!(&cmd.kind, CommandKind::SetOption { .. }));
            assert!(matches!(&body.kind, CommandKind::In { .. }));
        }
        k => panic!("{k:?}"),
    }
    assert_eq!(m.decl_names(), vec!["x", "t", "y"]);
    // `in` without a command after it.
    assert_eq!(diag_positions("open X in\n"), vec!["2:1"]);
    assert_eq!(diag_positions("open X in 3\ndef y := 1"), vec!["1:11"]);
    // Deep chains do not overflow.
    let deep = "open X in ".repeat(5000) + "def z := 1";
    let (_, d) = parse_file(&deep);
    assert!(!d.is_empty());
}

#[test]
fn macro_and_syntax_commands_are_opaque() {
    let src = "syntax \"⊞\" term : term\nmacro_rules\n  | `(⊞ $x) => `($x + $x)\n\n@[simp] local macro \"twice \" t:tactic : tactic => `(tactic| ($t; $t))\ndeclare_syntax_cat foo\nsyntax:65 term \" +++ \" term:66 : term\nelab \"bar\" : term => return default\nelab_rules : tactic\n  | `(tactic| bar) => pure ()\ndef after := 1";
    let m = file(src);
    let kws: Vec<String> = m
        .commands
        .iter()
        .map(|c| match &c.kind {
            CommandKind::Opaque(o) => o.keyword.clone(),
            CommandKind::Decl(_) => "decl".into(),
            k => format!("{k:?}"),
        })
        .collect();
    assert_eq!(
        kws,
        vec![
            "syntax",
            "macro_rules",
            "macro",
            "declare_syntax_cat",
            "syntax",
            "elab",
            "elab_rules",
            "decl"
        ]
    );
    match &m.commands[2].kind {
        CommandKind::Opaque(o) => {
            assert!(o.mods.local);
            assert_eq!(o.attrs.len(), 1);
        }
        k => panic!("{k:?}"),
    }
    // Atoms of `syntax` are lexed as symbols afterwards (no lexer errors at uses).
    let (_, d) = parse_file("syntax \"⊞\" term : term\nmacro_rules | `(⊞ $x) => `($x)");
    assert!(d.is_empty(), "{d:?}");
    // An unbalanced bracket inside is reported, and the next command recovers.
    let (m, d) = parse_file("macro_rules | `(foo => bar\ndef ok := 1");
    assert_eq!(d.len(), 1);
    assert_eq!(m.decl_names(), vec!["ok"]);
}

// ------------------------------------------------------------------ if / if let / let rec / match motive

#[test]
fn if_forms() {
    assert_eq!(t("if c then a else b"), "(if c a b)");
    assert_eq!(t("if h : c then a else b"), "(if h: c a b)");
    assert_eq!(
        t("if let some x := o then x else 0"),
        "(if-let (some x) o x 0)"
    );
    assert_eq!(
        t("if let ⟨a, b⟩ := p then a + b else 0"),
        "(if-let ⟨a b⟩ p (+ a b) 0)"
    );
    let (_, d) = parse_term("if let x then a else b");
    assert_eq!(d[0].expected, vec![":="]);
}

#[test]
fn let_rec_and_let_equations() {
    assert_eq!(
        t("let rec f := 1, g x := f; g 0"),
        "(let-rec [f := 1, g x := f] (g 0))"
    );
    assert_eq!(
        t("let rec go : Nat → Nat\n  | 0 => 0\n  | n + 1 => go n\ngo 3"),
        "(let-rec [go :(→ Nat Nat) := (fun-match [0 => 0] [(+ n 1) => (go n)])] (go 3))"
    );
    // `let f : T | p => e` is `let f : T := fun | p => e`.
    assert_eq!(
        t("let f : Nat → Nat\n  | _ => 1\nf"),
        "(let f :(→ Nat Nat) (fun-match [_ => 1]) f)"
    );
    // A local named `rec` is still allowed.
    assert_eq!(t("let rec := 1; rec"), "(let rec 1 rec)");
}

#[test]
fn match_motive() {
    assert_eq!(
        t("match (motive := Nat → Prop) n with | 0 => a | _ => b"),
        "(match (motive (→ Nat Prop)) n [0 => a] [_ => b])"
    );
    let tacs =
        tactics("theorem t : p := by\n  match (motive := Nat → Prop) n with\n  | _ => trivial");
    assert!(matches!(
        &tacs[0].kind,
        TacticKind::Match {
            motive: Some(_),
            ..
        }
    ));
}

// ------------------------------------------------------------------ binder predicates, set-builder, Σ

#[test]
fn binder_predicates() {
    assert_eq!(t("∀ x ∈ s, p x"), "(∀ [x] ∈ s (p x))");
    assert_eq!(t("∃ x < n, p x"), "(∃ [x] < n (p x))");
    assert_eq!(t("∀ x y ≥ 1, x * y ≥ 1"), "(∀ [x y] ≥ 1 (≥ (* x y) 1))");
    assert_eq!(
        t("∀ x > 0, ∃ y ∣ x, y ≠ x"),
        "(∀ [x] > 0 (∃ [y] ∣ x (≠ y x)))"
    );
    assert_eq!(t("∀ s ⊆ t, s = s"), "(∀ [s] ⊆ t (= s s))");
    assert_eq!(t("∀ x ∉ s ∪ t, q"), "(∀ [x] ∉ (∪ s t) q)");
    // Ordinary binders are unchanged.
    assert_eq!(t("∀ x : Nat, x = x"), "(ΠForall [x:Nat] (= x x))");
    assert_eq!(t("∃ x, x ∈ s"), "(∃ [x] (∈ x s))");
}

#[test]
fn set_builder() {
    assert_eq!(t("{x | p x}"), "(setOf x (p x))");
    assert_eq!(t("{ x : Nat | x > 0 }"), "(setOf x:Nat (> x 0))");
    assert_eq!(t("{x ∈ s | p x}"), "(setOf x ∈ s (p x))");
    assert_eq!(
        t("{x | p x ∨ q x}.Nonempty"),
        "(proj (setOf x (∨ (p x) (q x))) Nonempty)"
    );
    // Subtypes and structure instances still parse as before.
    assert_eq!(t("{ x // x > 0 }"), "(subtype x (> x 0))");
    assert_eq!(t("{ x : Nat // x > 0 }"), "(subtype x:Nat (> x 0))");
    assert_eq!(t("{ s with x := 1 }"), "{s with x:=1}");
    assert_eq!(t("{x : A} → B"), "(ΠArrow [{x:A] B)");
}

#[test]
fn sigma_types() {
    assert_eq!(t("Σ x, B x"), "(Σ [x] (B x))");
    assert_eq!(t("Σ' (x : A) (y : B), C"), "(Σ' [(x:A (y:B] C)");
    assert_eq!(t("Σ x : A, B x"), "(Σ [x:A] (B x))");
    assert_eq!(t("(x : A) × B x"), "(Σ× [(x:A] (B x))");
    assert_eq!(t("(x : A) ×' B x"), "(Σ'× [(x:A] (B x))");
    assert_eq!(t("(x : A) × (y : B) × C"), "(Σ× [(x:A] (Σ× [(y:B] C))");
    // A plain product of an ascription in argument position is unchanged.
    assert_eq!(t("A × B"), "(× A B)");
    assert_eq!(t("f (x : A) × B"), "(× (f (: x A)) B)");
}

// ------------------------------------------------------------------ do notation

fn do_body(src: &str) -> String {
    sx(&body(src))
}

#[test]
fn do_blocks() {
    assert_eq!(
        do_body(
            "def f : IO Unit := do\n  let x ← getLine\n  let y := x.length\n  IO.println y\n  return ()"
        ),
        "(do [let x ← getLine; let y := x.length; (IO.println y); return ()])"
    );
    assert_eq!(
        t("do let a ← f; let b ← g a; return a + b"),
        "(do [let a ← f; let b ← (g a); return (+ a b)])"
    );
    assert_eq!(
        t("do\n  let mut acc := 0\n  acc := acc + 1\n  acc ← f acc\n  pure acc"),
        "(do [let mut acc := 0; acc := (+ acc 1); acc ← (f acc); (pure acc)])"
    );
    assert_eq!(
        t("do\n  let (a, b) ← p\n  let c : Nat ← q\n  return"),
        "(do [let (tuple a b) ← p; let c :Nat ← q; return])"
    );
    // Nested `(← e)`.
    assert_eq!(t("do f (← g x)"), "(do [(f (← (g x)))])");
}

#[test]
fn do_control_flow() {
    let src = "do\n  if c then\n    return 1\n  else if d then\n    pure 2\n  else\n    pure 3\n  if h : x > 0 then return x\n  for i in xs do\n    if i > 2 then break\n    continue\n  unless b do\n    pure ()\n  match x with\n  | 0 => return 0\n  | _ => pure 1";
    assert_eq!(
        t(src),
        "(do [if c then [return 1] else [if d then [(pure 2)] else [(pure 3)]]; if h: (> x 0) then [return x]; for i in xs [if (> i 2) then [break]; continue]; unless b [(pure ())]; match x | 0 => [return 0] | _ => [(pure 1)]])"
    );
    // `if let` and `let rec` inside `do`.
    assert_eq!(
        t("do\n  if let some x := o then\n    return x\n  let rec go := 1\n  pure go"),
        "(do [if let (some x) := o then [return x]; let rec go := 1; (pure go)])"
    );
    // A nested `if` without `else` does not steal the outer `else`.
    assert_eq!(
        t("do\n  if a then\n    if b then\n      x\n  else\n    y"),
        "(do [if a then [if b then [x]] else [y]])"
    );
}

#[test]
fn do_block_layout_and_errors() {
    // The block ends at a line left of its column.
    let m = file("def f := do\n  a\n  b\ndef g := 1");
    assert_eq!(m.decl_names(), vec!["f", "g"]);
    // A deeper line continues the previous element (as an argument).
    assert_eq!(t("do\n  f\n    x\n  g"), "(do [(f x); g])");
    // Errors: missing value, empty block.
    assert_eq!(
        diag_positions("def f := do\n  let x\n  pure x"),
        vec!["3:3"]
    );
    assert_eq!(diag_positions("def f := do\ndef g := 1"), vec!["2:1"]);
    // Recovery inside a block.
    let (m, d) = parse_file("def f := do\n  let x ← )\n  pure x\ndef g := 1");
    assert!(!d.is_empty());
    assert_eq!(m.decl_names(), vec!["f", "g"]);
}

#[test]
fn printer_round_trips_new_terms() {
    for src in [
        "do\n  let x ← f\n  if x then\n    return 1\n  else if y then\n    pure 2\n  else\n    pure 3",
        "do\n  for i in xs do\n    acc := acc + i\n  match x with\n  | 0 => return 0\n  | _ => pure (← g)",
        "if let some x := o then x else 0",
        "let rec f := 1, g := by simp\nf",
        "∀ x ∈ s, ∃ y < x, {z | z = y} = {z : Nat | z ∈ s}",
        "Σ' x, (y : A) × B y",
        "match (motive := Nat → Prop) n with | 0 => a | _ => b",
        "fun x => do let y ← x; return y",
        "f (do pure 1) (← g)",
    ] {
        let (t1, d1) = parse_term(src);
        assert!(d1.is_empty(), "{src}: {d1:?}");
        let printed = printer::print_term(&t1);
        let (t2, d2) = parse_term(&printed);
        assert!(d2.is_empty(), "{printed}: {d2:?}");
        assert_eq!(sx(&t1), sx(&t2), "{src}\n=>\n{printed}");
    }
}

#[test]
fn do_nested_blocks_on_the_next_line() {
    // A block introduced at the end of a line may sit left of the `do`/`then`
    // that introduced it, as long as it is right of that line's indentation.
    assert_eq!(
        t("do\n  match x with\n  | _ => do\n    let y ← f\n    pure y\n  pure 3"),
        "(do [match x | _ => [(do [let y ← f; (pure y)])]; (pure 3)])"
    );
    assert_eq!(
        t("do\n  for x in xs do for y in ys do\n    f x y\n  g"),
        "(do [for x in xs [for y in ys [(f x y)]]; g])"
    );
    assert_eq!(
        t("do\n  if c then do\n    f\n  g"),
        "(do [if c then [(do [f])]; g])"
    );
    // Not at or left of the introducing line's indentation.
    assert_eq!(
        diag_positions("def f := do\n  if c then do\n  g"),
        vec!["3:3"]
    );
    assert_eq!(t("∅"), "(mix ∅)");
    assert_eq!(t("s = ∅"), "(= s (mix ∅))");
}

#[test]
fn do_as_an_argument() {
    assert_eq!(
        t("Id.run do\n  let x ← f\n  pure x"),
        "(Id.run (do [let x ← f; (pure x)]))"
    );
    assert_eq!(t("f a do g"), "(f a (do [g]))");
    // ... but not in `for … in coll do` / `unless c do` (Lean's `withForbidden "do"`).
    assert_eq!(
        t("do\n  for x in f xs do\n    g x\n  unless p x do\n    h"),
        "(do [for x in (f xs) [(g x)]; unless (p x) [h]])"
    );
    // Brackets lift the restriction.
    assert_eq!(
        t("do\n  for x in (Id.run do pure xs) do\n    g x"),
        "(do [for x in (paren (Id.run (do [(pure xs)]))) [(g x)]])"
    );
    let (t1, d) = parse_term("Id.run do\n  let x ← f\n  pure x");
    assert!(d.is_empty());
    let printed = printer::print_term(&t1);
    let (t2, d2) = parse_term(&printed);
    assert!(d2.is_empty(), "{printed}");
    assert_eq!(sx(&t1), sx(&t2));
}

#[test]
fn pipe_projection_with_index() {
    assert_eq!(t("f x |>.1"), "(|>. (f x) 1 )");
    // As in Lean, what follows the field is an argument (here `.succ`).
    assert_eq!(t("p |>.2.succ"), "(|>. p 2 .succ)");
    let (t1, d) = parse_term("(f x |>.1) + y |>.2 z");
    assert!(d.is_empty(), "{d:?}");
    let printed = printer::print_term(&t1);
    assert_eq!(printed, "(f x |>.1) + y |>.2 z");
}

#[test]
fn fun_match_alternatives_left_of_the_layout_column_are_reported() {
    // Found by the fuzzer: the calc step sets the column to that of `Nat`, so
    // the `|` lines cannot belong to `fun`; this used to be silently empty.
    let src = "def f : A → calc Nat := fun\n  | some n => n\n  | none => 0\ndef g := 1";
    assert_eq!(diag_positions(src), vec!["2:3"]);
}
