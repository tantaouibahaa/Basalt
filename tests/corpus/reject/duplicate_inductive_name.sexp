; Redeclaring Nat.
(import "../../../stdlib/prelude.sexp")

(expect-error AlreadyDeclared
  (inductive () 0
    (Nat Type
      (Nat.zero' Nat))))
