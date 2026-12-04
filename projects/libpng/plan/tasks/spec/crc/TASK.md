# Spec: CRC-32 as the standard defines it

Define, in `projects/libpng/spec/Png/Spec/Crc.lean` (module `Png.Spec.Crc`):

- `crc32 : List UInt8 → UInt32`: the CRC-32 of `png-3.md §5.5` (polynomial 0xEDB88320, reflected, initial
  value 0xFFFFFFFF, final complement), as a bitwise definition over a list of bytes, not a table, so
  that the decoder's table-driven version (`libpng/decoder/crc`) has something to be proved against;
- `chunkCrc (type data : List UInt8) : UInt32`: the CRC a chunk carries (`png-3.md §5.3`: over the type
  field and the data field, not the length).

State in the module doc how the bit loop is written and why (the proofs of `libpng/proofs/crc` unroll it).
libpng computes the same function with zlib's `crc32` (`png_calculate_crc`, `png.c:151-200`); that is
the oracle's concern (`libpng/oracle/chunk`), not this module's.

## Done when

- The definitions exist in `Png.Spec.Crc`.
- `example`s show the CRC of the empty list is 0, of `"123456789"` is 0xCBF43926, and of the type `IEND` with no data is 0xAE426082 (the CRC at the end of every PNG file).
- `projects/libpng/tools/check-task.sh spec/crc` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/spec/Png/Spec/Crc.lean`
- `projects/libpng/spec/Png/Spec/Crc/*`
- `projects/libpng/tests/Png/Test/SpecCrc*.lean`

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

`projects/libpng/tools/check-task.sh spec/crc` must pass too: `checks/spec/crc.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
