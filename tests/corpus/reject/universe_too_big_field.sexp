; An inductive in Type cannot have a field of type Type (that lives in Type 1).
(import "../../../stdlib/prelude.sexp")

(expect-error UniverseTooBig
  (inductive () 0
    (Big Type
      (Big.mk (-> Type Big)))))
