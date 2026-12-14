; A name can be declared only once; the failed attempt leaves the
; environment unchanged, so `a` keeps its first type.

(axiom A () Type)
(axiom B () Type)
(axiom a () A)
(expect-error AlreadyDeclared (axiom a () B))
(expect-error AlreadyDeclared (def a () A a))
(def b () A a)
