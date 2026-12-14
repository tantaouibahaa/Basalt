; Self-contained: Nat, its recursor, addition, and the two halves of the
; identity law: zero_add by computation, add_zero by induction.

(inductive () 0
  (Nat Type
    (Nat.zero Nat)
    (Nat.succ (-> Nat Nat))))

(inductive (u) 2
  (Eq (Pi (α (Sort u)) (a α) (-> α Prop))
    (Eq.refl (Pi (α (Sort u)) (a α) (Eq.{u} α a a)))))

; The recursor's type, restated: Nat.rec.{u} : (motive : Nat → Sort u)
;   → motive zero → ((n : Nat) → motive n → motive (succ n)) → (t : Nat) → motive t
(def Nat.rec' (u)
  (Pi (motive (-> Nat (Sort u)))
      (zero (motive Nat.zero))
      (succ (Pi (n Nat) (-> (motive n) (motive (Nat.succ n)))))
      (t Nat)
      (motive t))
  Nat.rec.{u})

(def add () (-> Nat Nat Nat)
  (fun (m Nat) (n Nat)
    (Nat.rec.{1} (fun (_ Nat) Nat) n (fun (_ Nat) (ih Nat) (Nat.succ ih)) m)))

(def double () (-> Nat Nat)
  (fun (n Nat) (Nat.rec.{1} (fun (_ Nat) Nat) Nat.zero (fun (_ Nat) (ih Nat) (Nat.succ (Nat.succ ih))) n)))

(theorem congrArg (u v)
  (Pi (α (Sort u)) (β (Sort v)) (f (-> α β)) (a α) (b α) (h (Eq.{u} α a b))
    (Eq.{v} β (f a) (f b)))
  (fun (α (Sort u)) (β (Sort v)) (f (-> α β)) (a α) (b α) (h (Eq.{u} α a b))
    (Eq.rec.{0, u} α a
      (fun (x α) (_ (Eq.{u} α a x)) (Eq.{v} β (f a) (f x)))
      (Eq.refl.{v} β (f a))
      b h)))

; Iota reduction on closed terms.
(theorem one_add_one () (Eq.{1} Nat (add (Nat.succ Nat.zero) (Nat.succ Nat.zero)) (Nat.succ (Nat.succ Nat.zero)))
  (Eq.refl.{1} Nat (Nat.succ (Nat.succ Nat.zero))))
(theorem double_two () (Eq.{1} Nat (double (Nat.succ (Nat.succ Nat.zero))) (add (Nat.succ (Nat.succ Nat.zero)) (Nat.succ (Nat.succ Nat.zero))))
  (Eq.refl.{1} Nat (Nat.succ (Nat.succ (Nat.succ (Nat.succ Nat.zero))))))

; add recurses on its first argument, so this is by computation.
(theorem zero_add () (Pi (n Nat) (Eq.{1} Nat (add Nat.zero n) n))
  (fun (n Nat) (Eq.refl.{1} Nat n)))

; ... and this needs induction.
(theorem add_zero () (Pi (n Nat) (Eq.{1} Nat (add n Nat.zero) n))
  (fun (n Nat)
    (Nat.rec.{0}
      (fun (k Nat) (Eq.{1} Nat (add k Nat.zero) k))
      (Eq.refl.{1} Nat Nat.zero)
      (fun (k Nat) (ih (Eq.{1} Nat (add k Nat.zero) k))
        (congrArg.{1, 1} Nat Nat Nat.succ (add k Nat.zero) k ih))
      n)))

; double n = add n n, by induction, using add_succ.
(theorem add_succ () (Pi (n Nat) (m Nat) (Eq.{1} Nat (add n (Nat.succ m)) (Nat.succ (add n m))))
  (fun (n Nat) (m Nat)
    (Nat.rec.{0}
      (fun (k Nat) (Eq.{1} Nat (add k (Nat.succ m)) (Nat.succ (add k m))))
      (Eq.refl.{1} Nat (Nat.succ m))
      (fun (k Nat) (ih (Eq.{1} Nat (add k (Nat.succ m)) (Nat.succ (add k m))))
        (congrArg.{1, 1} Nat Nat Nat.succ (add k (Nat.succ m)) (Nat.succ (add k m)) ih))
      n)))

(theorem Eq.trans (u)
  (Pi (α (Sort u)) (a α) (b α) (c α) (h1 (Eq.{u} α a b)) (h2 (Eq.{u} α b c)) (Eq.{u} α a c))
  (fun (α (Sort u)) (a α) (b α) (c α) (h1 (Eq.{u} α a b)) (h2 (Eq.{u} α b c))
    (Eq.rec.{0, u} α b (fun (x α) (_ (Eq.{u} α b x)) (Eq.{u} α a x)) h1 c h2)))

(theorem Eq.symm (u)
  (Pi (α (Sort u)) (a α) (b α) (h (Eq.{u} α a b)) (Eq.{u} α b a))
  (fun (α (Sort u)) (a α) (b α) (h (Eq.{u} α a b))
    (Eq.rec.{0, u} α a (fun (x α) (_ (Eq.{u} α a x)) (Eq.{u} α x a)) (Eq.refl.{u} α a) b h)))

(theorem double_eq_add () (Pi (n Nat) (Eq.{1} Nat (double n) (add n n)))
  (fun (n Nat)
    (Nat.rec.{0}
      (fun (k Nat) (Eq.{1} Nat (double k) (add k k)))
      (Eq.refl.{1} Nat Nat.zero)
      ; double (succ k) ≡ succ (succ (double k)) = succ (succ (add k k)) = succ (add k (succ k)) ≡ add (succ k) (succ k)
      (fun (k Nat) (ih (Eq.{1} Nat (double k) (add k k)))
        (Eq.trans.{1} Nat
          (Nat.succ (Nat.succ (double k)))
          (Nat.succ (Nat.succ (add k k)))
          (Nat.succ (add k (Nat.succ k)))
          (congrArg.{1, 1} Nat Nat (fun (x Nat) (Nat.succ (Nat.succ x))) (double k) (add k k) ih)
          (congrArg.{1, 1} Nat Nat Nat.succ (Nat.succ (add k k)) (add k (Nat.succ k))
            (Eq.symm.{1} Nat (add k (Nat.succ k)) (Nat.succ (add k k)) (add_succ k k)))))
      n)))
