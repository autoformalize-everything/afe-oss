/-!
# PNG: the specification

The PNG standard in Lean: what a PNG datastream is and what image it decodes to, stated
declaratively from the W3C PNG Specification, Third Edition (`standard/png-3.md`, cited by
section: `png-3.md §11.2.1`). Where libpng (`projects/libpng/upstream`, v1.6.59) departs from
the standard, the departure is a field of `Png.Spec.Quirks`: the spec is stated for every
`Quirks`, `Quirks.strict` is the standard, `Quirks.libpng` is what libpng does, and each field
has its entry in `docs/DEVIATIONS.md` with a witness.

Each part is its own module under `Png.Spec`; Lake builds them all (see `lakefile.toml`), and a
module imports the parts it needs directly. This file lists none of them and is not edited by
tasks (`tools/check-sources.sh` rejects it). Definitions here favour clarity over speed; they
need not be executable. They import Mathlib and other `Png.Spec` modules only, never
`Png.Decoder` or `Png.Oracle`.
-/
