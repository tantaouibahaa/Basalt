; Universe parameters of an inductive must be declared.
(import "../../../stdlib/prelude.sexp")

(expect-error UndeclaredLevelParam
  (inductive () 0
    (Box (Type u)
      (Box.mk Box))))
