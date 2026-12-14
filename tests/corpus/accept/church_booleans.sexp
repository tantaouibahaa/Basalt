; Church booleans, checked by conversion. No inductive types.

(def CBool () (Type 1) (Pi (α Type) (-> α α α)))
(def ctrue () CBool (fun (α Type) (t α) (f α) t))
(def cfalse () CBool (fun (α Type) (t α) (f α) f))
(def cif () (Pi (α Type) (-> CBool α α α))
  (fun (α Type) (b CBool) (t α) (e α) (b α t e)))
(def cnot () (-> CBool CBool)
  (fun (b CBool) (α Type) (t α) (f α) (b α f t)))
(def cand () (-> CBool CBool CBool)
  (fun (a CBool) (b CBool) (α Type) (t α) (f α) (a α (b α t f) f)))
(def cor () (-> CBool CBool CBool)
  (fun (a CBool) (b CBool) (α Type) (t α) (f α) (a α t (b α t f))))

(def LEq (u) (Pi (α (Sort u)) (-> α α Prop))
  (fun (α (Sort u)) (x α) (y α) (Pi (P (-> α Prop)) (-> (P x) (P y)))))
(theorem LEq.refl (u) (Pi (α (Sort u)) (x α) (LEq.{u} α x x))
  (fun (α (Sort u)) (x α) (P (-> α Prop)) (h (P x)) h))

(theorem not_true () (LEq.{2} CBool (cnot ctrue) cfalse) (LEq.refl.{2} CBool cfalse))
(theorem not_false () (LEq.{2} CBool (cnot cfalse) ctrue) (LEq.refl.{2} CBool ctrue))
(theorem and_tf () (LEq.{2} CBool (cand ctrue cfalse) cfalse) (LEq.refl.{2} CBool cfalse))
(theorem and_tt () (LEq.{2} CBool (cand ctrue ctrue) ctrue) (LEq.refl.{2} CBool ctrue))
(theorem or_ft () (LEq.{2} CBool (cor cfalse ctrue) ctrue) (LEq.refl.{2} CBool ctrue))
(theorem or_ff () (LEq.{2} CBool (cor cfalse cfalse) cfalse) (LEq.refl.{2} CBool cfalse))
; Double negation of a variable needs eta.
(theorem not_not () (Pi (b CBool) (LEq.{2} CBool (cnot (cnot b)) b))
  (fun (b CBool) (LEq.refl.{2} CBool b)))
; De Morgan, pointwise on closed values.
(theorem de_morgan_tf () (LEq.{2} CBool (cnot (cand ctrue cfalse)) (cor (cnot ctrue) (cnot cfalse)))
  (LEq.refl.{2} CBool ctrue))

(axiom A () Type)
(axiom x () A)
(axiom y () A)
(theorem if_true () (LEq.{1} A (cif A ctrue x y) x) (LEq.refl.{1} A x))
(theorem if_false () (LEq.{1} A (cif A cfalse x y) y) (LEq.refl.{1} A y))

; Church numerals: isZero.
(def CNat () (Type 1) (Pi (α Type) (-> (-> α α) α α)))
(def czero () CNat (fun (α Type) (f (-> α α)) (x α) x))
(def ctwo () CNat (fun (α Type) (f (-> α α)) (x α) (f (f x))))
(def cisZero () (-> CNat CBool)
  (fun (n CNat) (α Type) (t α) (f α) (n α (fun (_ α) f) t)))
(theorem isZero_zero () (LEq.{2} CBool (cisZero czero) ctrue) (LEq.refl.{2} CBool ctrue))
(theorem isZero_two () (LEq.{2} CBool (cisZero ctwo) cfalse) (LEq.refl.{2} CBool cfalse))
