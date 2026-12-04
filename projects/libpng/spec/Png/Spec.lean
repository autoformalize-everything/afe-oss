/-!
# libpng: the specification

What libpng's inputs and outputs are, stated declaratively, as the vendored libpng behaves:
`projects/libpng/upstream`, commit cd952f4, v1.6.59. Its C sources are the reference, and
`docs/surface-area.md` documents them. The oracle must agree with this specification, and
`Png.Proofs` shows that it does.

Each part is its own module under `Png.Spec`; Lake builds them all (see `lakefile.toml`), and a
module imports the parts it needs directly. This file lists none of them and is not edited by
tasks (`tools/check-sources.sh` rejects it). Definitions here favour clarity over speed; they
need not be executable. They import Mathlib and other `Png.Spec` modules only, never
`Png.Oracle`.
-/
