-- Updated fields are not unchanged: the shapes of
-- `tests/lean/stdlib/structure_update.lean`, but false.
import UInt
-- expect-error: type mismatch
-- expect-error: The rfl tactic failed
example (p : UInt64 × UInt64) : ({ p with snd := p.snd + 4096 }).snd = p.snd := rfl
example (p : UInt64 × UInt64) : ({ p with fst := p.fst + 4096 }).fst = p.fst := by rfl
example (p : UInt64 × UInt64) : (p.1 + 4096, p.2).1 = p.1 := rfl
example (p : UInt64 × UInt64) : ({ p with fst := p.fst + 4096 }).snd = ({ p with snd := p.fst }).snd := rfl
