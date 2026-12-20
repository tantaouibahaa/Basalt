# basalt-export

Writes kernel environments in Basalt's textual export format, reads them
back, and replays them through the kernel (`basalt-replay FILE`, with
`--strict` to reject non-standard axioms).

The format is specified in [`../EXPORT.md`](../EXPORT.md), which is
normative. In short: it is line-based; names, levels and expressions go in
hash-consed tables; inductive blocks are exported as declared, and the
checker re-derives their recursors; the optional `EXPECTED` section holds
derived constants for differential testing and is not trusted.

Any change to what this crate emits or accepts, including the version and
feature rules of §9, is made in `EXPORT.md` first. `checker2/` implements
the same document independently.
