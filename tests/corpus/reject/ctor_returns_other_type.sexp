; A constructor must return the inductive type being defined.
(import "../../../stdlib/prelude.sexp")

(expect-error BadConstructor
  (inductive () 0
    (Foo Type
      (Foo.mk Nat))))
