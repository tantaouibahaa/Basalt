; String literals are not supported (yet).

(axiom String () Type)
(expect-error InvalidLiteral (def s () String "hello"))
