; A universe-polymorphic inductive in Type u cannot store a Type u (which
; lives in Type (u+1)).
(import "../../../stdlib/prelude.sexp")

(expect-error UniverseTooBig
  (inductive (u) 0
    (Box (Type u)
      (Box.mk (-> (Type u) Box.{u})))))
