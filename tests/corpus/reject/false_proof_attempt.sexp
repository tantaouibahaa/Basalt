; Not every term proves False: True.intro is not a proof of False, and the
; recursor of True cannot produce one without a proof of False.
(import "../../../stdlib/prelude.sexp")

(expect-error DeclTypeMismatch (theorem bad () False True.intro))
(expect-error AppTypeMismatch
  (theorem bad2 () False (True.rec.{0} (fun (_ True) False) True.intro True.intro)))
