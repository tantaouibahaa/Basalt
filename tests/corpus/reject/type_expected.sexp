; The type of a declaration must be a type.

(axiom A () Type)
(axiom a () A)
(expect-error TypeExpected (axiom b () a))
(expect-error TypeExpected (def c () (Pi (x a) A) (fun (x a) x)))
