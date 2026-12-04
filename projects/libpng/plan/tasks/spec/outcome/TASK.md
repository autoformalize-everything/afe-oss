# Spec: the decoded image and its canonical encoding

Define, in `projects/libpng/spec/Png/Spec/Outcome.lean` (module `Png.Spec.Outcome`), what a decode
produces and how it is written down, so that the spec, the decoder, the oracle and the C library can be
compared by `==` on bytes (`docs/PLAN.md`, "How the decoder and the oracle meet"):

- `structure Image` with `width height bitDepth colorType : Nat`, `interlaced : Bool`,
  `palette : List (UInt8 × UInt8 × UInt8)` (the PLTE entries kept: for an indexed image at most
  2^bitDepth of them, empty when there is none or it was dropped), `trns : Option (List UInt8)` (the tRNS
  data kept, as the chunk's bytes: one alpha byte per palette entry for colour type 3, two bytes for
  grey, six for truecolour) and `samples : List Nat`: `width * height * channels` samples, row by row,
  pixel by pixel, de-interlaced, each below `2 ^ bitDepth` (no padding bits; sixteen-bit samples are
  numbers, not byte pairs); `deriving DecidableEq, Repr`;
- `encode : Option Image → List UInt8`, the canonical encoding (`none` is an error; the cause of an error
  is never compared): `[0]` for an error, else `[1]`, `width` and `height` as four bytes big-endian,
  `bitDepth`, `colorType`, `interlaced` as one byte each (0 or 1), the palette length as four bytes and the
  entries as red, green, blue, `0` if `trns` is `none` else `1` followed by its length as four bytes and its
  bytes, then every sample as two bytes big-endian. libpng's C side prints the same bytes
  (`fuzz/ffi/libpng_app.c`, task `libpng/fuzz/ffi`).

`Png.Decoder.Outcome` and `Png.Oracle.Outcome` are the decoder's and the oracle's own copies, with the same
fields and the same encoding (`libpng/decoder/decode`, `libpng/oracle/outcome`: they import no spec module), and
`libpng/proofs/decode` proves the decoder's equal to the spec's after `encode`.

## Done when

- `Png.Spec.Outcome.Image` and `Png.Spec.Outcome.encode` exist as in `checks/spec/outcome.lean`.
- `#guard`s show the encoding of an error, of a 2x2 grey image with and without a tRNS chunk, and of a palette image with and without one, byte for byte.
- `projects/libpng/tools/check-task.sh spec/outcome` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/spec/Png/Spec/Outcome.lean`
- `projects/libpng/spec/Png/Spec/Outcome/*`
- `projects/libpng/tests/Png/Test/SpecOutcome*.lean`

## Ground rules

Read "The Lean formalization" in `projects/libpng/README.md` and all of
`projects/libpng/STYLE.md` first; reviewers hold the change to exactly those rules and this
task. What a PNG is and means is the standard's: `projects/libpng/standard/png-3.md` (W3C Third Edition, `projects/libpng/standard/README.md`); cite it as `png-3.md §<number>` after reading the section. Where libpng departs from it, that is a quirk (`Png.Spec.Quirks`), never a change to the spec for `Quirks.strict`. What libpng does is the vendored source's: the C sources in `projects/libpng/upstream` (libpng 1.6.59), documented in `projects/libpng/docs/surface-area/*.md`; cite them as `file.c:LINE` or `file.c:FROM-TO`, and read the lines before you cite them. This module imports Mathlib and other `Png.Spec` modules only (`Spec/Quirks.lean` imports nothing).

Change only the files listed under "Files" above: add your own modules, import what you need
directly, and leave everything else alone, in particular `projects/libpng/upstream`,
`projects/libpng/standard`, `projects/libpng/tools/`, `projects/libpng/checks/` and the root
modules. Unit tests are `#guard`s in the test module named there.

`projects/libpng/tools/verify.sh` must pass; it runs named stages (`packages sources build style axioms lint test`),
and after a failure you can rerun one: `projects/libpng/tools/verify.sh style`. Quote its `verify: ...` lines in your
result's summary.

`projects/libpng/tools/check-task.sh spec/outcome` must pass too: `checks/spec/outcome.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
