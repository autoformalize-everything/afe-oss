# Proofs: the decoder's Adam7 and scanline layout are the spec's

Prove, in `projects/libpng/proofs/Png/Proofs/Adam7.lean` (module `Png.Proofs.Adam7`), that the decoder's pass
geometry, de-interlacing and sample unpacking are the spec's (`png-3.md §8.1`, `§7.2`): `decoder_pass_params_eq_spec`,
`decoder_pass_width_eq_spec`, `decoder_pass_height_eq_spec`, `decoder_position_eq_spec`,
`decoder_deinterlace_eq_spec` (the linear-time array version against the spec's), and, through
`Png.Proofs.Header.toSpec`, `decoder_pass_sizes_eq_spec`, `decoder_data_size_eq_spec` and
`decoder_unpack_row_eq_spec`. The spec has a lemma that the seven passes partition the image
(`checks/spec/adam7.lean`); the decoder's `deinterlace` must put each pixel at that pixel's position.

State each theorem as in `checks/proofs/adam7.lean`, under the names there. Where the two sides have their own
copies of a type (the decoder's `Header`, `Chunk`, `Zlib.Inflate`... are not the spec's: the decoder imports no
spec module but `Png.Spec.Quirks`), the module defines the structure-preserving map (`toSpec`) and states the
equality through it. The proofs are by induction on the decoder's loops against the spec's definitions;
if the decoder's definition is awkward to reason about, say so in `debug` and ask for the decoder task to be
reopened rather than weakening the statement.

## Done when

- `Png.Proofs.Adam7` has the theorems of `checks/proofs/adam7.lean`, with exactly those statements.
- No `sorry`, no `native_decide`.
- `projects/libpng/tools/check-task.sh proofs/adam7` passes; `verify.sh axioms` shows no `sorry`, no `native_decide`, no new axiom.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/proofs/Png/Proofs/Adam7.lean`
- `projects/libpng/proofs/Png/Proofs/Adam7/*`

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

`projects/libpng/tools/check-task.sh proofs/adam7` must pass too: `checks/proofs/adam7.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.

Note (2026-12-18): the first attempt found three statements false on headers and depths `parse`
never gives: the decoder treated every interlace method but 0 as Adam7 and gave no samples at a
bit depth other than 1, 2, 4, 8 and 16. The decoder now agrees with the spec there (one pass for a
method other than 1; the spec's samples at every depth), so the statements hold as written, with
no hypothesis on the header.
