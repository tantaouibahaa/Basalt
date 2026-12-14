-- expect-error: UniverseTooBig
inductive Big : Type where
  | mk : Type → Big
