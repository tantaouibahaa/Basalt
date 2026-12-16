-- expect-error: structural recursion over `A` cannot be used
-- expect-error: which is not a strict subterm of the matched argument
-- Mutual recursion over a mutual block that is not structural.
mutual
inductive A where
  | a0 : A
  | a1 : B → A
inductive B where
  | b1 : A → B
end

mutual
def A.bad : A → Nat
  | .a0 => 0
  | .a1 b => B.bad (.b1 (.a1 b))
def B.bad : B → Nat
  | .b1 a => a.bad
end
