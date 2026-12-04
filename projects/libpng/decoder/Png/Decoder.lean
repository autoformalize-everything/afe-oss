/-!
# PNG: a decoder written from the standard

An executable PNG decoder written from the standard (`standard/png-3.md`), not from libpng: for
every `Quirks` it decodes what `Png.Spec` says a datastream decodes to under those quirks, and
`Png.Proofs` proves it does. With `Quirks.strict` it is a standard-conforming decoder; with
`Quirks.libpng` it must agree with `Png.Oracle`, libpng's mirror, and where the two disagree on
an input, either a quirk is missing or one of them is wrong.

The decoder imports Lean core, `Std` and one spec module, `Png.Spec.Quirks` (which imports
nothing), for the `Quirks` it decodes under: no Mathlib, no other `Png.Spec` module, no
`Png.Oracle` (`tools/check-sources.sh`). Each part is its own module under `Png.Decoder`; Lake
builds them all. This file lists none of them and is not edited by tasks.
-/
