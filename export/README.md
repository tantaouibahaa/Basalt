# basalt-export

This crate writes kernel environments in the stable textual export format and
reads them back.

The format is specified in [`../EXPORT.md`](../EXPORT.md), which is
normative. In short:

* The format is line-based.
* Names, levels and expressions go in hash-consed tables.
* Inductive blocks are exported as the user declared them. The checker
  re-derives recursors itself.
* The `EXPECTED` section is optional and untrusted. It holds derived constants
  for differential testing.

Any change to what this crate emits or accepts must be made in `EXPORT.md`
first. That includes changes to the version and feature rules in §9.
`checker2/` implements the same document independently.
