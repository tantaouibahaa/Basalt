; An inductive named Nat with a non-standard shape (constructors swapped)
; does not enable Nat literals.

(inductive () 0
  (Nat Type
    (Nat.succ (-> Nat Nat))
    (Nat.zero Nat)))
(expect-error InvalidLiteral (def three () Nat 3))
