# Decoder: CRC-32, table-driven

Write, in `projects/libpng/decoder/Png/Decoder/Crc.lean` (module `Png.Decoder.Crc`), the CRC-32 of
`png-3.md §5.5` as a decoder runs it: a 256-entry table computed once (`Array UInt32` or a
`ByteArray`-backed constant), one table lookup per byte, a tail-recursive or `foldl` loop; and
`chunkCrc (type data : List UInt8) : UInt32` (`png-3.md §5.3`: over the type and the data).
Same names and types as `Png.Spec.Crc` (`checks/decoder/crc.lean`); `libpng/proofs/crc` proves
`crc32 = Png.Spec.Crc.crc32`, so write the loop so that the proof is an induction over the list
(state the table's entries as the bitwise recurrence, and say how in the module doc).

## Done when

- `Png.Decoder.Crc` has the definitions of `checks/decoder/crc.lean`.
- The `#guard`s hold: the CRC of `"123456789"`, of `IEND`, of an IHDR chunk, and of the empty list.
- `projects/libpng/tools/check-task.sh decoder/crc` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/decoder/Png/Decoder/Crc.lean`
- `projects/libpng/decoder/Png/Decoder/Crc/*`
- `projects/libpng/tests/Png/Test/DecoderCrc*.lean`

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

`projects/libpng/tools/check-task.sh decoder/crc` must pass too: `checks/decoder/crc.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
