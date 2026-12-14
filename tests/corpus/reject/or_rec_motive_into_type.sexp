; Or.rec's motive must land in Prop; a motive into Type is ill-typed.
(import "../../../stdlib/prelude.sexp")

(expect-error AppTypeMismatch
  (def or_to_nat () (Pi (a Prop) (b Prop) (-> (Or a b) Nat))
    (fun (a Prop) (b Prop) (h (Or a b))
      (Or.rec a b (fun (_ (Or a b)) Nat) (fun (_ a) 0) (fun (_ b) 1) h))))
