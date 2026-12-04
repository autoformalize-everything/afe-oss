# Spec: the zlib stream, abstractly

The standard fixes the compression of the image data (`png-3.md §10.1`; `png-3.md §10.2`: the IDAT
contents, concatenated, are one zlib datastream, and the chunk boundaries are arbitrary; `png-3.md §11.2.3`:
a decoder should ignore the unused trailing bytes at the end of the final IDAT chunk), but DEFLATE
itself is outside this formalization (`docs/PLAN.md`, "zlib"). The spec is parameterised by an abstract
inflate, and executables reach zlib through the FFI. libpng's departures here depend on how it calls
zlib, so the abstract inflate is fed call by call, as zlib is. Define, in
`projects/libpng/spec/Png/Spec/Zlib.lean` (module `Png.Spec.Zlib`):

- `inductive Status | streamEnd | needMore | dataError` (deriving `DecidableEq`, `Repr`): how one call
  ended. The stream ended, or the call stopped with the stream unfinished (out of input, or out of room
  for output), or the data is corrupt (a wrong Adler-32 included).
- `structure Inflated` (deriving `DecidableEq`, `Repr`): one call's result. It has `out : List UInt8`
  (the bytes this call wrote), `used : Nat` (the input bytes this call consumed) and `status : Status`.
- `structure Inflate` with `State : Type`, `init : State` and
  `step : State → List UInt8 → Nat → Inflated × State`. This is one call of zlib's
  `inflate(strm, Z_SYNC_FLUSH)` with this input and room for this many bytes of output, from a state.
- `Inflate.run i input room` (one call on a new stream) and
  `Inflate.feed i (calls : List (List UInt8 × Nat)) : List Inflated` (the calls in turn from `init`).
- `adler32 : List UInt8 → UInt32`: RFC 1950's check value, as a bitwise definition.
- `stored : Inflate`: a computable reference for zlib streams made only of stored blocks. It makes the
  header checks of `png-3.md §10.1` (compression method 8, window at most 32 KiB, no preset dictionary,
  header check bits), then reads the block header, `LEN`/`NLEN` and the Adler-32 trailer. Its call
  stops when the input runs out or when the next byte to copy has no room. Headers and the trailer are
  read without room, byte by byte as they arrive, as zlib reads them. After the end of the stream a call
  consumes nothing and is `streamEnd` again, and after an error it is `dataError` again (zlib's `DONE` and
  `BAD` modes). Anything with a compressed block is `dataError`, and the module doc says so in so many
  words.
- `inductive After | streamEnd | unused | trailing | extra | error | needMore`: what libpng's reading met after
  the last row.
- `readImage (i : Inflate) (rows : List Nat) (full : Nat) (idat : List (List UInt8)) :
  Option (List UInt8 × After)`: libpng's progressive reading of the IDAT payloads `idat`
  (`png_process_IDAT_data`, `pngpread.c:496-606`) with the whole datastream given in one call
  (`docs/PLAN.md`, section 3). `rows` is each row's size in bytes, filter byte included, in order.
  - Each non-empty payload is fed in calls. A call's room is what is left of the current row; a row's
    room is renewed only once the row is full (`pngpread.c:525-532`).
  - Before the last row is written, a call that fails or makes no progress is `none`, and so is the
    stream ending. The error test comes before the row is processed (`pngpread.c:544-567`), so the call
    that would fill the last row and also meets an error loses that row.
  - Once the last row is written, the reading goes on with room `full` per call (unless the call that
    wrote it already ended the stream), until one of these:
    - an error is `.error` ("Truncated compressed data in IDAT", `pngpread.c:553-555`);
    - output is `.extra` ("Extra compressed data in IDAT", `pngpread.c:576-588`);
    - the end of the stream. Let `end` be where it ended, counted in the bytes of all the payloads taken
      together, `total` their number and `lastStart` the number in all the payloads but the last. It is
      `.streamEnd` when `end = total`; `.unused` when `lastStart ≤ end < total`, every byte left lying in
      the last payload (the unused trailing bytes of `png-3.md §11.2.3`); and `.trailing` when
      `end < lastStart`, bytes being left in a payload that another follows. In the last two libpng warns
      "Extra compression data in IDAT" (`pngpread.c:600-605`) and keeps the image. The last payload is the
      last IDAT chunk, empty or not;
    - running out of IDAT data is `.needMore` ("Not enough compressed data", `pngpread.c:420-425`).
  - The value is the rows' bytes with what came after them.
- `decompress (q : Quirks) (i : Inflate) (rows : List Nat) (full : Nat) (idat : List (List UInt8)) :
  Option (List UInt8)`: the filtered image data the IDAT payloads stand for.
  - The standard: one call on the concatenated payloads, with room for one byte more than the image's
    `rows.sum`, must end the stream and write exactly `rows.sum` bytes (`png-3.md §10.1`,
    `png-3.md §10.2`, `png-3.md §15.3.3`: the image data is one compressed datastream stored in the IDAT
    chunks). It need not use every byte: `png-3.md §11.2.3` says "Some images have unused trailing bytes at
    the end of the final IDAT chunk. ... A decoder should ignore these trailing bytes", and `Quirks.strict`
    does, as a validating decoder that follows the standard's advice. So the bytes the call leaves must all
    lie in the last payload: `lastStart ≤ used`. That includes a stream that ends where the last payload
    begins, which then holds nothing but unused bytes: the chunk boundaries are arbitrary (`png-3.md §10.2`),
    and the reason §11.2.3 gives, a whole buffer stored in place of its used part, holds for a buffer with
    no used part. Then the value is the `rows.sum` bytes.
  - Otherwise, the value comes from `readImage`: `.trailing` under `q.allowTrailingIdatData` (the bytes
    after the stream's end that `png-3.md §11.2.3` does not cover: some lie in an IDAT chunk that another
    follows), `.extra` under `q.allowExtraImageData`, and `.error` under `q.ignoreZlibErrorAfterImage`.
  - Everything else is `none`: `.needMore` under every `Quirks`, and `.streamEnd` and `.unused`, which the
    standard's call has already accepted whenever the inflate gives the same results however its calls
    are split, as zlib does (the module doc says what real zlib guarantees).

`spec/decode` passes `full = 1 + h.rowBytes h.width`. After the last row, libpng's `iwidth` is the image
width (`pngpread.c:865-868` computes pass 6's), and its room is `PNG_ROWBYTES(pixel_depth, iwidth) + 1`
(`pngpread.c:528-529`).

These are the corners:

- A wrong Adler-32, or any other error, met by the call that fills the last row loses that row, so every
  `Quirks` rejects it. Met by a later call, it is `ignoreZlibErrorAfterImage`.
- When the IDAT data ends before the stream does, libpng says "Not enough compressed data", and every
  `Quirks` rejects it. That is a stream without its trailer, and also a stream with more data than the
  image when the last row's call used up the input. zlib holds a decoded literal or back-reference it has
  no room for, so that call consumes the extra data without writing it.
- The same stream with one more IDAT byte after it is `.extra`.
- Bytes left after the stream's end, all in the last IDAT chunk: they are `png-3.md §11.2.3`'s and every
  `Quirks` ignores them (`.unused`; libpng warns "Extra compression data in IDAT" and keeps the image).
  If some lie in an IDAT chunk that another follows, they are not, and only `allowTrailingIdatData`
  accepts them (`.trailing`; libpng warns and keeps the image here too).

So the outcome depends on where the IDAT boundaries fall, and `readImage` takes the payloads, not their
concatenation.

The module doc says what real zlib guarantees that `Inflate` does not state: the output does not depend
on how the input and the room are split into calls, and a call with input and room makes progress. The
proofs assume nothing of the inflate: `libpng/proofs/decode` is stated for every `Inflate`.

## Done when

- `Png.Spec.Zlib` has the definitions of `checks/spec/zlib.lean`, and `stored` and `readImage` run on
  the examples there.
- The examples cover these cases:
  - a stored stream fed in one call and in two;
  - a wrong Adler-32 (`dataError`) and a truncated stream (`needMore`);
  - each `After`, with `decompress` accepting each corner only under its own quirk, except `.unused`,
    which every `Quirks` accepts (`png-3.md §11.2.3`), also with the stream ending where the last IDAT
    begins, and `.trailing` with the stream ending before it, an empty last IDAT included;
  - the wrong Adler-32 that loses the last row;
  - a toy inflate that holds a byte when it has no room.
- `projects/libpng/tools/check-task.sh spec/zlib` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/spec/Png/Spec/Zlib.lean`
- `projects/libpng/spec/Png/Spec/Zlib/*`
- `projects/libpng/tests/Png/Test/SpecZlib*.lean`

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

`projects/libpng/tools/check-task.sh spec/zlib` must pass too: `checks/spec/zlib.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
