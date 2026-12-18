# Proofs: the decoder's header, PLTE, tRNS and bKGD are the spec's

Prove, in `projects/libpng/proofs/Png/Proofs/Header.lean` (module `Png.Proofs.Header`), that the decoder's image
header and palette handling are the spec's (`png-3.md §11.2.1`, `§11.2.2`, `§11.3.1.1`, `§11.3.4.1`): define
`toSpec : Png.Decoder.Header.Header -> Png.Spec.Header` (field by field) and `dispositionToSpec` (the same
for `Disposition`; `Rgb` is the same type on both sides) and prove `decoder_parse_eq_spec` (`parse`),
`decoder_channels_eq_spec`, `decoder_bits_per_pixel_eq_spec`, `decoder_row_bytes_eq_spec`, and, for every
`Quirks`, `decoder_plte_eq_spec`, `decoder_trns_eq_spec` (the dispositions and the palette and transparency
data they keep or drop) and `decoder_bkgd_eq_spec`.
Every later proof about a header goes through `toSpec`, so keep it a plain structure map.

State each theorem as in `checks/proofs/header.lean`, under the names there. Where the two sides have their own
copies of a type (the decoder's `Header`, `Chunk`, `Zlib.Inflate`... are not the spec's: the decoder imports no
spec module but `Png.Spec.Quirks`), the module defines the structure-preserving map (`toSpec`) and states the
equality through it. The proofs are by induction on the decoder's loops against the spec's definitions;
if the decoder's definition is awkward to reason about, say so in `debug` and ask for the decoder task to be
reopened rather than weakening the statement.

## Done when

- `Png.Proofs.Header` has the definitions and theorems of `checks/proofs/header.lean`, with exactly those statements.
- No `sorry`, no `native_decide`.
- `projects/libpng/tools/check-task.sh proofs/header` passes; `verify.sh axioms` shows no `sorry`, no `native_decide`, no new axiom.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/proofs/Png/Proofs/Header.lean`
- `projects/libpng/proofs/Png/Proofs/Header/*`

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

`projects/libpng/tools/check-task.sh proofs/header` must pass too: `checks/proofs/header.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.

Note (2026-12-18): the decoder now agrees with the spec on headers whose colour type is not 0, 2,
3, 4 or 6 (`parse` never gives one): `Header.channels` is 4, `plte` rejects and `bkgd` is false
there, as in `Png.Spec`. So the statements of `checks/proofs/header.lean` hold for every header,
with no hypothesis on the colour type.
