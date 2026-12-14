; Malformed commands are reader errors.

(axiom A () Type)
(expect-error ReaderError (def f () (-> A A) (fun x x)))
(expect-error ReaderError (def g () A (Type 1 2)))
(expect-error ReaderError (def h () (-> A A) (fun (x A) x.{u})))
(expect-error ReaderError (axiom k (Prop) A))
(def ok () (-> A A) (fun (x A) x))
