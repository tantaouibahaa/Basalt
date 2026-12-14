; A theorem's type must be a proposition.

(axiom A () Type)
(axiom a () A)
(expect-error TheoremNotProp (theorem t () A a))
(expect-error TheoremNotProp (theorem t2 () Type A))
