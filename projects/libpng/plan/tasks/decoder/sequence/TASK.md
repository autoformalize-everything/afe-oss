# Decoder: chunk ordering, multiplicity and the CRC policy

Write, in `projects/libpng/decoder/Png/Decoder/Sequence.lean` (module `Png.Decoder.Sequence`), the chunk
ordering rules of `png-3.md §5.6` (Table 7), `§11.2` and `§13.1` as a decoder applies them: one pass over the
chunk list with a small state (seen IHDR / PLTE / IDAT run / after IDAT, and the set of chunk types seen),
`effective (q : Quirks) (cs : List Chunk) : Option (List Chunk)` with the result and the quirks of
`Png.Spec.Sequence.effective` (`libpng/spec/sequence`: `ignoreAncillaryCrc`, `ignoreIendCrc`,
`useBadCrcPlteInRgb`, `allowUnknownBeforeIhdr`, `allowMisplacedAncillary`, `allowDuplicateAncillary`,
`ignoreLateIdat`, `ignoreIendData`). This includes the PLTE after a tRNS or bKGD of a truecolour image: it is
dropped only after one that libpng accepted, judged with `Png.Decoder.Palette.trns` and
`Png.Decoder.Palette.bkgd` (`ignoreUnmaskedBkgd`), and a bKGD that `bkgd` does not keep is dropped. The placement table is data here too (a `match` on the type bytes or an
`Array`), written from the standard's Table 7 (`standard/png-3.html`, `id="table53"`: the markdown shows `[TABLE]`), *not* copied from the spec
task's module.

## Done when

- `Png.Decoder.Sequence` has the definitions of `checks/decoder/sequence.lean`; the `#guard`s hold.
- `projects/libpng/tools/check-task.sh decoder/sequence` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/decoder/Png/Decoder/Sequence.lean`
- `projects/libpng/decoder/Png/Decoder/Sequence/*`
- `projects/libpng/tests/Png/Test/DecoderSequence*.lean`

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

`projects/libpng/tools/check-task.sh decoder/sequence` must pass too: `checks/decoder/sequence.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.

## Note

This task was held from 2026-12-04 to 2026-12-17: `tools/verify.sh` failed on master, in no file of
this task, because `tests/Png/Test/DecoderZlib.lean` and `SpecZlib.lean` declared the same names at the
root (`lean_audit.py` imports every module together). Each is now in its own namespace (afe-oss#191). Run the
task as written; an earlier attempt's PR may hold work to reuse.
