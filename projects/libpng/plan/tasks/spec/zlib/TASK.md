# Spec: the zlib stream, abstractly

The standard fixes the compression of the image data (`png-3.md §10.1`, `png-3.md §10.2`: zlib, deflate, the
concatenated IDAT data is one stream) but DEFLATE itself is outside this formalization
(`docs/PLAN.md`, "zlib"): the spec is parameterised by an abstract inflate, and executables reach zlib
through the FFI. Define, in `projects/libpng/spec/Png/Spec/Zlib.lean` (module `Png.Spec.Zlib`):

- `inductive Status | streamEnd | needMore | dataError`: how inflating a whole input ended (the stream
  ended, the input ended inside it, or the data is corrupt, including a wrong Adler-32);
- `structure Inflated` with `out : List UInt8` (the bytes produced), `used : Nat` (how many input bytes
  were consumed: all of them unless the stream ended or failed before the end of the input) and
  `status : Status`; `abbrev Inflate := List UInt8 → Inflated`;
- `adler32 : List UInt8 → UInt32` (RFC 1950's check value, as a bitwise definition);
- `stored : Inflate`, a computable reference for zlib streams made only of stored blocks (the header
  checks of `png-3.md §10.1`: compression method 8, window at most 32 KiB, no preset dictionary, header
  check bits; block header, `LEN`/`NLEN`; the Adler-32 trailer): anything with a compressed block is
  `dataError` there, which the module doc says in so many words; `needMore` returns what was produced so
  far;
- `decompress (q : Quirks) (inflate : Inflate) (expected : Nat) (z : List UInt8) : Option (List UInt8)`:
  the filtered image data a datastream's concatenated IDAT bytes `z` stand for when the image needs
  `expected` bytes: `inflate z` must end with `streamEnd`, the stream must use every byte of `z`
  (unless `q.allowTrailingIdatData`) and produce exactly `expected` bytes (unless `q.allowExtraImageData`,
  when longer output is cut to `expected`); too short, `needMore` and `dataError` are always `none`.

What the quirks mean: libpng's progressive reader drops IDAT bytes after the end of the stream with the
warning "Extra compression data in IDAT" and decompressed bytes after the last row with "Extra compressed
data in IDAT" (`png_process_IDAT_data`, `pngpread.c:496-606`: `pngpread.c:576-582` and
`pngpread.c:600-605`) and then finishes normally. A wrong Adler-32 or a missing trailer is *not* a quirk:
the outcome compared is "all rows delivered, `end` called", and libpng loses a row or stops (see
`docs/PLAN.md`), so every `Quirks` rejects them.

Say in the module doc what real zlib guarantees that `Inflate` does not state (the proofs assume only
`libpng/proofs/decode`'s hypotheses; see there).

## Done when

- `Png.Spec.Zlib` has the definitions of `checks/spec/zlib.lean`; `stored` runs on the examples there.
- The examples show a stored stream, a wrong Adler-32 (`dataError`), a truncated stream (`needMore`), and `decompress` accepting trailing bytes and extra output only under the quirks that say so.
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
