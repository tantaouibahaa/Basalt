; Mutual block where A occurs negatively through B: A.mk : (B → Nat) → A.
(import "../../../stdlib/prelude.sexp")

(expect-error NonPositive
  (inductive () 0
    (A Type
      (A.mk (-> (-> B Nat) A)))
    (B Type
      (B.mk (-> A B)))))
