-- `Classical.propDecidable` is a scoped instance: without `open Classical`,
-- an arbitrary proposition is not decidable.
-- expect-error: failed to synthesize instance
import Classical

noncomputable def indicator (p : Prop) : Nat := if p then 1 else 0
