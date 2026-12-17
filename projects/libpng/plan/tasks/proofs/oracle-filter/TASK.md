# Proofs: libpng's read filters are the spec's

Prove, in `projects/libpng/proofs/Png/Proofs/OracleFilter.lean` (module `Png.Proofs.OracleFilter`), that the
oracle's mirror of libpng's filter routines (`pngrutil.c:3962-4177`) computes `png-3.md §9`'s reconstruction:
`read_filter_row_eq_spec`: for a row and its previous row of the same size, a filter type from 0 to 4 and
`bpp = (pixel_depth + 7) / 8` from 1 to the row size, `Png.Spec.Filter.unfilterRow bpp ft prior row = some
(Png.Oracle.Filter.readFilterRow ri row prev ft).toList`. The two Paeth routines of libpng (one-byte pixels and
the rest) are separate code: the theorem covers both, through the common predicate (`paeth`). The hypothesis
`bpp <= rowbytes` is there because the Avg routine computes `rowbytes - bpp` unsigned (`pngrutil.c:3996-4021`): a
row shorter than a pixel would wrap; no valid image has one, and the statement says so rather than hiding it.
The hypothesis `0 < pixel_depth` is there because at `bpp = 0` libpng's `*(rp - bpp)` reads the byte being
rewritten (`pngrutil.c:3973-3977`), where the spec's left neighbour is 0; no valid image has one either, since
`pixel_depth = bit_depth * channels >= 1` (`pngrutil.c:966`, `png.c:2044-2049`).
`libpng/fuzz/unit-filter` tests the same equality against the C routines.

State each theorem as in `checks/proofs/oracle-filter.lean`, under the names there. Where the two sides have their own
copies of a type (the decoder's `Header`, `Chunk`, `Zlib.Inflate`... are not the spec's: the decoder imports no
spec module but `Png.Spec.Quirks`), the module defines the structure-preserving map (`toSpec`) and states the
equality through it. The proofs are by induction on the decoder's loops against the spec's definitions;
if the decoder's definition is awkward to reason about, say so in `debug` and ask for the decoder task to be
reopened rather than weakening the statement.

## Done when

- `Png.Proofs.OracleFilter` has the theorem of `checks/proofs/oracle-filter.lean`, with exactly that statement.
- No `sorry`, no `native_decide`.
- `projects/libpng/tools/check-task.sh proofs/oracle-filter` passes; `verify.sh axioms` shows no `sorry`, no `native_decide`, no new axiom.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/proofs/Png/Proofs/OracleFilter.lean`
- `projects/libpng/proofs/Png/Proofs/OracleFilter/*`

## Ground rules

Read "The Lean formalization" in `projects/libpng/README.md` and all of
`projects/libpng/STYLE.md` first; reviewers hold the change to exactly those rules and this
task. Proofs import all three layers (`Png.Spec`, `Png.Decoder`, `Png.Oracle`), and Mathlib where useful. The statements are fixed by `checks/` and `docs/PLAN.md`; prove them as stated, for every `Quirks` where they say so. No `sorry`, no `native_decide`, no new axiom (verify.sh's `axioms` stage). A statement that turns out to be false is a finding: say so in your result's `debug` with the counterexample, and do not weaken the statement without the reviewer. Cite the standard as `png-3.md §<number>` and C code as `file.c:LINE`, after reading them.

Change only the files listed under "Files" above: add your own modules, import what you need
directly, and leave everything else alone, in particular `projects/libpng/upstream`,
`projects/libpng/standard`, `projects/libpng/tools/`, `projects/libpng/checks/` and the root
modules. Unit tests are `#guard`s in the test module named there.

`projects/libpng/tools/verify.sh` must pass; it runs named stages (`packages sources build style axioms lint test`),
and after a failure you can rerun one: `projects/libpng/tools/verify.sh style`. Quote its `verify: ...` lines in your
result's summary.

`projects/libpng/tools/check-task.sh proofs/oracle-filter` must pass too: `checks/proofs/oracle-filter.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
