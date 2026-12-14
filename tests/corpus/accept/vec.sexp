; An indexed family: length-indexed vectors, with functions and proofs by
; its recursor.

(import "../../../stdlib/prelude.sexp")

(inductive (u) 1
  (Vec (Pi (α (Type u)) (-> Nat (Type u)))
    (Vec.nil (Pi (α (Type u)) (Vec.{u} α Nat.zero)))
    (Vec.cons (Pi (α (Type u)) (n Nat) (a α) (v (Vec.{u} α n)) (Vec.{u} α (Nat.succ n))))))

; Vec.rec.{v, u} : (α : Type u) → (motive : (n : Nat) → Vec α n → Sort v)
;   → (nil : motive Nat.zero (Vec.nil α))
;   → (cons : (n : Nat) → (a : α) → (v : Vec α n) → motive n v → motive (Nat.succ n) (Vec.cons α n a v))
;   → (n : Nat) → (t : Vec α n) → motive n t

(def Vec.length (u) (Pi (α (Type u)) (n Nat) (-> (Vec.{u} α n) Nat))
  (fun (α (Type u)) (n Nat) (v (Vec.{u} α n))
    (Vec.rec.{1, u} α
      (fun (k Nat) (_ (Vec.{u} α k)) Nat)
      Nat.zero
      (fun (k Nat) (_ α) (_ (Vec.{u} α k)) (ih Nat) (Nat.succ ih))
      n v)))

(def Vec.map (u) (Pi (α (Type u)) (β (Type u)) (f (-> α β)) (n Nat) (-> (Vec.{u} α n) (Vec.{u} β n)))
  (fun (α (Type u)) (β (Type u)) (f (-> α β)) (n Nat) (v (Vec.{u} α n))
    (Vec.rec.{(succ u), u} α
      (fun (k Nat) (_ (Vec.{u} α k)) (Vec.{u} β k))
      (Vec.nil.{u} β)
      (fun (k Nat) (a α) (_ (Vec.{u} α k)) (ih (Vec.{u} β k)) (Vec.cons.{u} β k (f a) ih))
      n v)))

(def Vec.replicate (u) (Pi (α (Type u)) (n Nat) (a α) (Vec.{u} α n))
  (fun (α (Type u)) (n Nat) (a α)
    (Nat.rec.{(succ u)} (fun (k Nat) (Vec.{u} α k))
      (Vec.nil.{u} α)
      (fun (k Nat) (ih (Vec.{u} α k)) (Vec.cons.{u} α k a ih))
      n)))

(def v2 () (Vec.{0} Nat 2)
  (Vec.cons.{0} Nat 1 7 (Vec.cons.{0} Nat 0 8 (Vec.nil.{0} Nat))))

(theorem length_v2 () (Eq.{1} Nat (Vec.length.{0} Nat 2 v2) 2)
  (Eq.refl.{1} Nat 2))

(theorem map_v2 ()
  (Eq.{1} (Vec.{0} Nat 2) (Vec.map.{0} Nat Nat Nat.succ 2 v2)
    (Vec.cons.{0} Nat 1 8 (Vec.cons.{0} Nat 0 9 (Vec.nil.{0} Nat))))
  (Eq.refl.{1} (Vec.{0} Nat 2) (Vec.cons.{0} Nat 1 8 (Vec.cons.{0} Nat 0 9 (Vec.nil.{0} Nat)))))

(theorem replicate_3 ()
  (Eq.{1} (Vec.{0} Nat 3) (Vec.replicate.{0} Nat 3 5)
    (Vec.cons.{0} Nat 2 5 (Vec.cons.{0} Nat 1 5 (Vec.cons.{0} Nat 0 5 (Vec.nil.{0} Nat)))))
  (Eq.refl.{1} (Vec.{0} Nat 3) (Vec.replicate.{0} Nat 3 5)))

; The length function agrees with the index, by induction on the vector.
(theorem Vec.length_eq (u) (Pi (α (Type u)) (n Nat) (v (Vec.{u} α n)) (Eq.{1} Nat (Vec.length.{u} α n v) n))
  (fun (α (Type u)) (n Nat) (v (Vec.{u} α n))
    (Vec.rec.{0, u} α
      (fun (k Nat) (w (Vec.{u} α k)) (Eq.{1} Nat (Vec.length.{u} α k w) k))
      (Eq.refl.{1} Nat Nat.zero)
      (fun (k Nat) (a α) (w (Vec.{u} α k)) (ih (Eq.{1} Nat (Vec.length.{u} α k w) k))
        (congrArg.{1, 1} Nat Nat Nat.succ (Vec.length.{u} α k w) k ih))
      n v)))

; Vectors of types: the family at a higher universe.
(def tys () (Vec.{1} Type 1) (Vec.cons.{1} Type 0 Nat (Vec.nil.{1} Type)))
