; Universe levels: succ, max, imax, (+ l n), the (@ NAME LEVEL*) syntax,
; and impredicativity of Prop. No inductive types.

(def Sort_succ (u) (Type u) (Sort u))
(def Type_plus (u) (Type (+ u 2)) (Type (+ u 1)))
(def max_sort (u v) (Type (max u v)) (Sort (max u v)))
; max is commutative up to level equivalence.
(def max_comm (u v) (Type (max v u)) (Sort (max u v)))
(def max_self (u) (Type u) (Sort (max u u)))
(def max_zero (u) (Type u) (Sort (max u 0)))

(def at_levels () (Type 3) (@ Type_plus 1))
(def at_levels' () (Type 3) Type_plus.{1})
(def at_max () (Type 2) (@ max_sort 1 (succ 1)))

; Pi (α : Sort u), α → α lives in Sort (imax (u+1) u).
(def IdType (u) (Sort (imax (succ u) u)) (Pi (α (Sort u)) (-> α α)))
; At u = 0 that is Prop (impredicativity) ...
(def IdProp () Prop IdType.{0})
(theorem idProp () IdProp (fun (p Prop) (h p) h))
; ... and at u = 1 it is Type 1.
(def IdType1 () (Type 1) (@ IdType 1))
(def idType1 () IdType1 (fun (α Type) (a α) a))

; Arrows between sorts: (α → β) : Sort (imax u v).
(def Arrow (u v) (Pi (α (Sort u)) (β (Sort v)) (Sort (imax u v)))
  (fun (α (Sort u)) (β (Sort v)) (-> α β)))
(def PropArrow () (-> Prop Prop Prop) Arrow.{0, 0})
(def TypeToProp () (-> Type Prop Prop) Arrow.{1, 0})

; A universe-polymorphic definition used at several levels.
(def pid (u) (Pi (α (Sort u)) (-> α α)) (fun (α (Sort u)) (a α) a))
(def pid_prop () (Pi (p Prop) (-> p p)) pid.{0})
(def pid_type () (Pi (α Type) (-> α α)) pid.{1})
(def pid_poly (u v) (Pi (α (Sort (max u v))) (-> α α)) pid.{(max u v)})
