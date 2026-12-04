# Spec: signature, chunk layout and chunk names

Define, in `projects/libpng/spec/Png/Spec/Chunk.lean` (module `Png.Spec.Chunk`):

- `signature : List UInt8` (the eight bytes of `png-3.md §5.2`);
- `structure Chunk` with `type : List UInt8` (four bytes), `data : List UInt8` and `crcOk : Bool` (whether
  the CRC stored after the data equals `Png.Spec.Crc.chunkCrc type data`); `deriving DecidableEq, Repr`;
- `parse (q : Quirks) (bytes : List UInt8) : Option (List Chunk)`: the chunks of a datastream up to and
  including the first `IEND`, `none` when the datastream cannot be framed: the signature is wrong; a length,
  type, data or CRC field runs past the end of the input; a length above 2^31 - 1 (`png-3.md §5.3`); a
  type with a byte that is not an ASCII letter (`png-3.md §5.4`), or (when `q.rejectReservedBit`) a third
  letter in lower case; the input ends before an `IEND` chunk; or bytes follow the `IEND` chunk and
  `q.ignoreTrailingData` is `false`. The CRC is *not* judged here: `crcOk` records it, and
  `libpng/spec/sequence` decides what a wrong one means.

Quirks this module takes (their ledger entries: `docs/DEVIATIONS.md`): `rejectReservedBit` (libpng
rejects a chunk type with the reserved bit set, where the standard says to treat the chunk as unknown,
`png-3.md §13.5`: with it off, a lower-case third letter is accepted), `skipTypeCheckAfterIdat` (libpng's
progressive reader does not check the type of the chunk right after the last IDAT chunk, `pngpread.c:412-418`,
against the check every other header gets, `pngrutil.c:214-215`: with it on, the first chunk after a run
of IDAT chunks needs no valid type, and is never rejected for its type) and `ignoreTrailingData`
(`pngpread.c:133-137`).

The chunk *name* checks are the only validation of a type here: which names are known, and where they may
stand, is `libpng/spec/sequence`.

## Done when

- `Png.Spec.Chunk` has the definitions of `checks/spec/chunk.lean`.
- `#guard`s parse the 74-byte datastream of the check, and show each of the three quirks (and a bad signature, a truncated chunk and a missing IEND) in both directions.
- `projects/libpng/tools/check-task.sh spec/chunk` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/spec/Png/Spec/Chunk.lean`
- `projects/libpng/spec/Png/Spec/Chunk/*`
- `projects/libpng/tests/Png/Test/SpecChunk*.lean`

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

`projects/libpng/tools/check-task.sh spec/chunk` must pass too: `checks/spec/chunk.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
