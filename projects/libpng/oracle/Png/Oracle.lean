/-!
# PNG: the oracle, libpng mirrored in Lean

libpng's decoding (`projects/libpng/upstream`, v1.6.59) mirrored in Lean: the same structure,
state (`png_struct`, `png_info`), order of checks and errors as the C code, function by function
where that is practical, so that it accepts, rejects and outputs exactly what libpng does. The
diff fuzzer compares it with the C library; a second comparison holds it to
`Png.Decoder` under `Quirks.libpng`, and `Png.Proofs` relates it to `Png.Spec` where it can.

The oracle imports Lean core and `Std` only: no Mathlib, no `Png.Spec`, no `Png.Decoder`
(`tools/check-sources.sh`). Each part is its own module under `Png.Oracle`; Lake builds them
all. This file is not edited by tasks; the task that defines the oracle's public API says
where it lives.
-/
