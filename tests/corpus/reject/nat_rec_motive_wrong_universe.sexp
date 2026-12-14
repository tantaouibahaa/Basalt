; Nat.rec.{0} has a motive into Prop; a motive into Type needs Nat.rec.{1}.
(import "../../../stdlib/prelude.sexp")

(expect-error AppTypeMismatch
  (def f () (-> Nat Nat)
    (fun (m Nat)
      (Nat.rec.{0} (fun (_ Nat) Nat) Nat.zero (fun (_ Nat) (ih Nat) ih) m))))
