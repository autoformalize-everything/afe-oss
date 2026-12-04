/-!
# libpng: the oracle

The executable Lean implementation of libpng, accepting and rejecting exactly what the vendored
libpng (`projects/libpng/upstream`) does. The diff fuzzer compares it with the C library, and
`Png.Proofs` proves it meets `Png.Spec`.

The oracle imports Lean core and `Std` only: no Mathlib, no `Png.Spec`. Each part is its own
module under `Png.Oracle`; Lake builds them all. This file is not edited by tasks
(`tools/check-sources.sh` rejects it); the task that defines the oracle's public API says where
it lives.
-/
