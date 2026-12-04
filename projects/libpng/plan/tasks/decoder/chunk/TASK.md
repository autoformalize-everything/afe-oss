# Decoder: signature, chunk layout and chunk names

Write, in `projects/libpng/decoder/Png/Decoder/Chunk.lean` (module `Png.Decoder.Chunk`), the framing of a
datastream (`png-3.md §5.2`-`§5.5`) as a decoder does it: read the signature, then chunks (four-byte length,
type, data, CRC) until the first `IEND`, with `Png.Decoder.Crc.chunkCrc` giving `crcOk`. `Chunk`, `signature`
and `parse (q : Quirks) (bytes : List UInt8) : Option (List Chunk)` as in `Png.Spec.Chunk` (the rejections are
listed in `libpng/spec/chunk`: signature, truncation, a length above 2^31 - 1, a type with a non-letter, the
reserved bit under `q.rejectReservedBit`, no IEND, trailing bytes unless `q.ignoreTrailingData`, and
`q.skipTypeCheckAfterIdat` exempting the first chunk after a run of IDAT chunks from the type check).
Do not allocate in proportion to a length field before the bytes are there: a chunk that claims 2^31 - 1
bytes in a 20-byte input is a truncation, found without building anything. Tail recursion; no
`List.append` in the loop.

## Done when

- `Png.Decoder.Chunk` has the definitions of `checks/decoder/chunk.lean`; the `#guard`s hold.
- `projects/libpng/tools/check-task.sh decoder/chunk` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/decoder/Png/Decoder/Chunk.lean`
- `projects/libpng/decoder/Png/Decoder/Chunk/*`
- `projects/libpng/tests/Png/Test/DecoderChunk*.lean`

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

`projects/libpng/tools/check-task.sh decoder/chunk` must pass too: `checks/decoder/chunk.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
