# Decoder: the whole decode

Write, in `projects/libpng/decoder/Png/Decoder/Outcome.lean` (module `Png.Decoder.Outcome`) the decoder's `Image`
and `encode` (the fields and the canonical encoding of `Png.Spec.Outcome`, `libpng/spec/outcome`; a copy,
because the decoder imports no spec module but `Png.Spec.Quirks`), and in
`projects/libpng/decoder/Png/Decoder/Decode.lean` (module `Png.Decoder.Decode`):

- `decode (inflate : Inflate) (q : Quirks) (input : List UInt8) : Option Image`, the pipeline of
  `Png.Spec.Decode.decode` (`libpng/spec/decode`) over the decoder's parts. The IHDR chunk is found in
  `Png.Decoder.Sequence.effective`'s list by its type, not as its head: with `allowUnknownBeforeIhdr` the
  list keeps an unknown ancillary chunk in front of it (`wAllowUnknownBeforeIhdr`). The IDAT payloads go to
  `Png.Decoder.Zlib.decompress` one by one, with the row sizes of `Png.Spec.Scanline.rowSizes` and room
  `1 + rowBytes width` after the last row, as in the spec;
- `structure Limits` (`maxWidth maxHeight : Nat`) and `Limits.libpng` (1,000,000 each: libpng's default user
  limits, set at `png.c:276-277` and tested by `png_check_IHDR` at `png.c:2010-2040`), and
  `decodeWith (limits : Limits) ...`: the same decode, rejecting an
  IHDR that exceeds the limits; `decode` is `decodeWith Limits.libpng` (the comparison with the oracle
  runs libpng in its default configuration); the spec has no such limit, which is why
  `libpng/proofs/decode` states the agreement with the limits at `maxWidth = maxHeight = 2^31 - 1`;
- `Decodes (inflate : Inflate) (q : Quirks) (input : List UInt8) (img : Image) : Prop := decode inflate q input =
  some img`, as the spec has it (`checks/decoder/decode.lean` shows the two are the same by `Iff.rfl`).

Memory: nothing proportional to the image's size (width times height) is allocated before the IDAT
data that fills it has been decompressed. The list of row sizes (one number per row) is allowed. A
10-byte input with a 1000000 x 1000000 header must fail on the data, quickly.
`checks/decoder/decode.lean` repeats the 21 quirk witnesses of `checks/spec/decode.lean` with the
decoder's own types.

## Done when

- `Png.Decoder.Decode` and `Png.Decoder.Outcome` have the definitions of `checks/decoder/decode.lean`.
- Every `#guard` of it holds: the encodings of `checks/spec/outcome.lean`, the minimal datastream and the 21 quirk witnesses, each with `Quirks.libpng` and with only its own field off.
- `projects/libpng/tools/check-task.sh decoder/decode` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/decoder/Png/Decoder/Outcome.lean`
- `projects/libpng/decoder/Png/Decoder/Outcome/*`
- `projects/libpng/decoder/Png/Decoder/Decode.lean`
- `projects/libpng/decoder/Png/Decoder/Decode/*`
- `projects/libpng/tests/Png/Test/DecoderOutcome*.lean`
- `projects/libpng/tests/Png/Test/DecoderDecode*.lean`

## Ground rules

Read "The Lean formalization" in `projects/libpng/README.md` and all of
`projects/libpng/STYLE.md` first; reviewers hold the change to exactly those rules and this
task. The decoder is written from the standard, not from libpng: what it does is justified by `projects/libpng/standard/png-3.md` (cite `png-3.md §<number>` after reading the section), and its `Quirks` argument says where libpng's behaviour differs (`docs/DEVIATIONS.md`). It imports Lean core, `Std`, `Png.Spec.Quirks` and other `Png.Decoder` modules only: never another `Png.Spec` module, `Png.Oracle` or `Png.Proofs`. Public functions use the same names and types as the spec module of the same name (`checks/` fixes them), so that `Png.Proofs` states `decoder = spec` plainly; inside, write for speed (tail recursion, `Array`, tables), and prove nothing here. Cite C code (`file.c:LINE`, read first) only for what the `Quirks` argument changes.

Change only the files listed under "Files" above: add your own modules, import what you need
directly, and leave everything else alone, in particular `projects/libpng/upstream`,
`projects/libpng/standard`, `projects/libpng/tools/`, `projects/libpng/checks/` and the root
modules. Unit tests are `#guard`s in the test module named there.

`projects/libpng/tools/verify.sh` must pass; it runs named stages (`packages sources build style axioms lint test`),
and after a failure you can rerun one: `projects/libpng/tools/verify.sh style`. Quote its `verify: ...` lines in your
result's summary.

`projects/libpng/tools/check-task.sh decoder/decode` must pass too: `checks/decoder/decode.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
