; Type : Type is rejected: Sort 1 has type Sort 2, not Sort 1.

(expect-error DeclTypeMismatch (def T (Sort 1) (Sort 1)))
(expect-error DeclTypeMismatch (def T' () Type Type))
(expect-error DeclTypeMismatch (def P (u) (Sort u) (Sort u)))
