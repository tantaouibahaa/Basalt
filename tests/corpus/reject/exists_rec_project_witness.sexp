; The witness of an Exists cannot be extracted: Exists.rec's motive must be
; a Prop, so the motive fun _ => α is ill-typed.
(import "../../../stdlib/prelude.sexp")

(expect-error AppTypeMismatch
  (def witness (u) (Pi (α (Sort u)) (p (-> α Prop)) (-> (Exists.{u} α p) α))
    (fun (α (Sort u)) (p (-> α Prop)) (h (Exists.{u} α p))
      (Exists.rec.{u} α p (fun (_ (Exists.{u} α p)) α) (fun (w α) (_ (p w)) w) h))))
