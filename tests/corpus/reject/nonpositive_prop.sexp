; Negative occurrences are rejected for Props too: Bad : Prop with (Bad → False) → Bad.
(import "../../../stdlib/prelude.sexp")

(expect-error NonPositive
  (inductive () 0
    (Bad Prop
      (Bad.mk (-> (-> Bad False) Bad)))))
