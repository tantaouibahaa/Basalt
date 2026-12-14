; Church numerals in Type 1, with equalities checked by conversion.
; No inductive types: equality is Leibniz equality (Prop) or its
; Prop-free variant in Type.

(def CNat () (Type 1) (Pi (α Type) (-> (-> α α) α α)))

(def czero () CNat (fun (α Type) (f (-> α α)) (x α) x))
(def csucc () (-> CNat CNat)
  (fun (n CNat) (α Type) (f (-> α α)) (x α) (f (n α f x))))
(def cadd () (-> CNat CNat CNat)
  (fun (m CNat) (n CNat) (α Type) (f (-> α α)) (x α) (m α f (n α f x))))
(def cmul () (-> CNat CNat CNat)
  (fun (m CNat) (n CNat) (α Type) (f (-> α α)) (m α (n α f))))

(def one () CNat (csucc czero))
(def two () CNat (csucc one))
(def three () CNat (csucc two))
(def four () CNat (fun (α Type) (f (-> α α)) (x α) (f (f (f (f x))))))
(def six () CNat (csucc (csucc four)))

; Leibniz equality.
(def LEq (u) (Pi (α (Sort u)) (-> α α Prop))
  (fun (α (Sort u)) (x α) (y α) (Pi (P (-> α Prop)) (-> (P x) (P y)))))
(theorem LEq.refl (u) (Pi (α (Sort u)) (x α) (LEq.{u} α x x))
  (fun (α (Sort u)) (x α) (P (-> α Prop)) (h (P x)) h))

(theorem two_add_two () (LEq.{2} CNat (cadd two two) four)
  (LEq.refl.{2} CNat four))
(theorem two_mul_three () (LEq.{2} CNat (cmul two three) six)
  (LEq.refl.{2} CNat six))
(theorem two_mul_two () (LEq.{2} CNat (cmul two two) (cadd two two))
  (LEq.refl.{2} CNat four))

; For a variable n, cadd czero n ≡ n needs eta.
(theorem zero_add () (Pi (n CNat) (LEq.{2} CNat (cadd czero n) n))
  (fun (n CNat) (LEq.refl.{2} CNat n)))
; (cadd m (csucc n) ≡ csucc (cadd m n) is NOT definitional for a variable m.)
(theorem succ_add () (Pi (m CNat) (n CNat) (LEq.{2} CNat (cadd (csucc m) n) (csucc (cadd m n))))
  (fun (m CNat) (n CNat) (LEq.refl.{2} CNat (csucc (cadd m n)))))

; The same statement without Prop: a transport function in Type that
; exists only because both sides are convertible.
(def TEq () (-> CNat CNat (Type 1))
  (fun (x CNat) (y CNat) (Pi (P (-> CNat Type)) (-> (P x) (P y)))))
(def two_add_two_t () (TEq (cadd two two) four)
  (fun (P (-> CNat Type)) (h (P four)) h))
(def two_add_two_t' () (Pi (P (-> CNat Type)) (-> (P (cadd two two)) (P four)))
  (fun (P (-> CNat Type)) (h (P (cadd two two))) h))

; Evaluating a numeral at a concrete type.
(axiom A () Type)
(axiom s () (-> A A))
(axiom z () A)
(theorem eval_four () (LEq.{1} A (cadd two two A s z) (s (s (s (s z)))))
  (LEq.refl.{1} A (s (s (s (s z))))))
