; Large elimination: eliminating Eq, And, Iff, True and False (all Props
; that are allowed to) into Type, including cast and K-like reduction.

(import "../../../stdlib/prelude.sexp")

; cast along Eq.refl computes.
(def cast_nat () Nat (cast.{1} Nat Nat (Eq.refl.{2} Type Nat) 3))
(theorem cast_nat_eq () (Eq.{1} Nat cast_nat 3) (Eq.refl.{1} Nat 3))

; K-like reduction: Eq.rec reduces even when the proof is a variable, since
; its type Eq Nat Nat is that of Eq.refl.
(theorem cast_any_proof () (Pi (h (Eq.{2} Type Nat Nat)) (Eq.{1} Nat (cast.{1} Nat Nat h 3) 3))
  (fun (h (Eq.{2} Type Nat Nat)) (Eq.refl.{1} Nat 3)))
(theorem rec_any_proof () (Pi (h (Eq.{1} Nat 2 (Nat.add 1 1))) (Eq.{1} Nat (Eq.transport.{1, 1} Nat (fun (_ Nat) Nat) 2 (Nat.add 1 1) h 7) 7))
  (fun (h (Eq.{1} Nat 2 (Nat.add 1 1))) (Eq.refl.{1} Nat 7)))

; Transport along an equation (here into Prop, v = 0).
(def transport_prop () (Pi (n Nat) (-> (Eq.{1} Nat n 0) (Eq.{1} Nat (Nat.add n 0) 0)))
  (fun (n Nat) (h (Eq.{1} Nat n 0))
    (Eq.transport.{1, 0} Nat (fun (k Nat) (Eq.{1} Nat (Nat.add k 0) 0)) 0 n
      (Eq.symm.{1} Nat n 0 h)
      (Eq.refl.{1} Nat 0))))

; Eq into Type: a type-valued function of a proof.
(def eq_type () (Pi (a Nat) (b Nat) (-> (Eq.{1} Nat a b) Type))
  (fun (a Nat) (b Nat) (h (Eq.{1} Nat a b))
    (Eq.rec.{2, 1} Nat a (fun (x Nat) (_ (Eq.{1} Nat a x)) Type) Bool b h)))
(theorem eq_type_refl () (Eq.{2} Type (eq_type 1 1 (Eq.refl.{1} Nat 1)) Bool)
  (Eq.refl.{2} Type Bool))

; And into Type.
(def and_to_nat () (Pi (a Prop) (b Prop) (-> (And a b) Nat))
  (fun (a Prop) (b Prop) (h (And a b))
    (And.rec.{1} a b (fun (_ (And a b)) Nat) (fun (_ a) (_ b) 42) h)))
(theorem and_to_nat_eq () (Pi (a Prop) (b Prop) (ha a) (hb b) (Eq.{1} Nat (and_to_nat a b (And.intro a b ha hb)) 42))
  (fun (a Prop) (b Prop) (ha a) (hb b) (Eq.refl.{1} Nat 42)))

; Iff into Type.
(def iff_to_type () (Pi (a Prop) (b Prop) (-> (Iff a b) Type))
  (fun (a Prop) (b Prop) (h (Iff a b))
    (Iff.rec.{2} a b (fun (_ (Iff a b)) Type) (fun (_ (-> a b)) (_ (-> b a)) Nat) h)))

; True into Type: computes on True.intro.
(def true_nat () Nat (True.rec.{1} (fun (_ True) Nat) 7 True.intro))
(theorem true_nat_eq () (Eq.{1} Nat true_nat 7) (Eq.refl.{1} Nat 7))
; ... and on any proof of True (K-like: True has one constructor without fields).
(theorem true_nat_any () (Pi (t True) (Eq.{1} Nat (True.rec.{1} (fun (_ True) Nat) 7 t) 7))
  (fun (t True) (Eq.refl.{1} Nat 7)))

; False into Type and into Type 1.
(def false_nat () (-> False Nat) (fun (h False) (False.rec.{1} (fun (_ False) Nat) h)))
(def false_type () (-> False Type) (fun (h False) (False.rec.{2} (fun (_ False) Type) h)))
(def false_elim_type () (-> False (Type 1)) (False.elim.{3} (Type 1)))
