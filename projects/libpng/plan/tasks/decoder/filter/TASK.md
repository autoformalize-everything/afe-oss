# Decoder: the five filters, fast

Write, in `projects/libpng/decoder/Png/Decoder/Filter.lean` (module `Png.Decoder.Filter`), the five filters of
`png-3.md §9` as a decoder runs them: `bytesPerPixel`, `paeth`, `unfilterRow`, `unfilter` with the types and
results of `Png.Spec.Filter` (`libpng/spec/filter`), computed by tail recursion over the row with the left
neighbours carried (no `List.get` by index in the inner loop). `libpng/proofs/filter` proves it equal to the
spec; keep the loop's invariants simple enough for that.

## Done when

- `Png.Decoder.Filter` has the definitions of `checks/decoder/filter.lean`; the `#guard`s hold.
- `projects/libpng/tools/check-task.sh decoder/filter` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/decoder/Png/Decoder/Filter.lean`
- `projects/libpng/decoder/Png/Decoder/Filter/*`
- `projects/libpng/tests/Png/Test/DecoderFilter*.lean`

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

`projects/libpng/tools/check-task.sh decoder/filter` must pass too: `checks/decoder/filter.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
