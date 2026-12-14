; A constructor whose name is already declared.
(import "../../../stdlib/prelude.sexp")

(expect-error AlreadyDeclared
  (inductive () 0
    (Foo Type
      (Nat.zero Foo))))
