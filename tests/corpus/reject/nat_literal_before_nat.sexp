; A Nat literal cannot be typed before Nat is declared.

(axiom T () Type)
(expect-error InvalidLiteral (def three () T 3))
