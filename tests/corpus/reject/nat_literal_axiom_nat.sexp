; An axiomatized Nat is not the real Nat: literals stay untypeable.

(axiom Nat () Type)
(axiom Nat.zero () Nat)
(axiom Nat.succ () (-> Nat Nat))
(expect-error InvalidLiteral (def three () Nat 3))
