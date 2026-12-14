; Free symbols are constants; an undeclared one is rejected.

(axiom A () Type)
(expect-error UnknownConstant (def f () (-> A A) (fun (x A) y)))
