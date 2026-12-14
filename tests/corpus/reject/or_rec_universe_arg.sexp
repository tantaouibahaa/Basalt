; Or eliminates only into Prop: its recursor has no universe parameter, so
; trying to eliminate into Type by passing a universe is rejected.
(import "../../../stdlib/prelude.sexp")

(expect-error WrongNumLevels
  (def or_to_nat () (Pi (a Prop) (b Prop) (-> (Or a b) Nat))
    (fun (a Prop) (b Prop) (h (Or a b))
      (Or.rec.{1} a b (fun (_ (Or a b)) Nat) (fun (_ a) 0) (fun (_ b) 1) h))))
