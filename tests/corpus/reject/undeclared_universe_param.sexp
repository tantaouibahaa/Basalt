; Universe parameters must be declared in the command's parameter list.

(expect-error UndeclaredLevelParam (axiom A () (Sort u)))
(expect-error UndeclaredLevelParam (def id (u) (Pi (α (Sort u)) (-> α α)) (fun (α (Sort v)) (a α) a)))
