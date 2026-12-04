# Decoder: the zlib stream, abstractly

Write, in `projects/libpng/decoder/Png/Decoder/Zlib.lean` (module `Png.Decoder.Zlib`), the decoder's
side of `Png.Spec.Zlib` (`libpng/spec/zlib` says what the types mean and why): `Status`, `Inflated`,
`Inflate`, `adler32` (table-free, one pass), `stored` (zlib streams of stored blocks, `png-3.md §10.1`: the
header checks, `LEN`/`NLEN`, the Adler-32 trailer; any compressed block is `dataError`) and
`decompress (q : Quirks) (inflate : Inflate) (expected : Nat) (z : List UInt8) : Option (List UInt8)` with the
quirks `allowTrailingIdatData` and `allowExtraImageData`. The Lean executables reach real zlib through
`fuzz/ffi`, which supplies an `Inflate` built on the C library: do not write DEFLATE.

## Done when

- `Png.Decoder.Zlib` has the definitions of `checks/decoder/zlib.lean`; the `#guard`s hold.
- `projects/libpng/tools/check-task.sh decoder/zlib` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/decoder/Png/Decoder/Zlib.lean`
- `projects/libpng/decoder/Png/Decoder/Zlib/*`
- `projects/libpng/tests/Png/Test/DecoderZlib*.lean`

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

`projects/libpng/tools/check-task.sh decoder/zlib` must pass too: `checks/decoder/zlib.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
