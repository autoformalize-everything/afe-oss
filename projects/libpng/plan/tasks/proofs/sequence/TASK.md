# Proofs: the decoder's chunk ordering rules are the spec's

Prove, in `projects/libpng/proofs/Png/Proofs/Sequence.lean` (module `Png.Proofs.Sequence`), that the decoder's
one-pass ordering and multiplicity checks equal the spec's (`png-3.md §5.6` Table 7, `§11.2`, `§13.1`) for every
`Quirks`: `decoder_effective_eq_spec`: `(Png.Decoder.Sequence.effective q cs).map (List.map
Png.Proofs.Chunk.toSpec) = Png.Spec.Sequence.effective .libpng q (cs.map Png.Proofs.Chunk.toSpec)` for every chunk
list. Where the standard leaves the order of two checks of one chunk open, the spec takes it as a
`Png.Spec.Sequence.CheckOrder`, and the decoder follows libpng's, `CheckOrder.libpng`
(`docs/DEVIATIONS.md`, "libpng's order of checks").
The decoder's table of chunk placements was written from the standard independently of the spec's, so the
proof is also the check that the two tables agree; if they do not, the disagreement is a finding for `debug`.

State each theorem as in `checks/proofs/sequence.lean`, under the names there. Where the two sides have their own
copies of a type (the decoder's `Header`, `Chunk`, `Zlib.Inflate`... are not the spec's: the decoder imports no
spec module but `Png.Spec.Quirks`), the module defines the structure-preserving map (`toSpec`) and states the
equality through it. The proofs are by induction on the decoder's loops against the spec's definitions;
if the decoder's definition is awkward to reason about, say so in `debug` and ask for the decoder task to be
reopened rather than weakening the statement.

## Done when

- `Png.Proofs.Sequence` has the theorem of `checks/proofs/sequence.lean`, with exactly that statement.
- No `sorry`, no `native_decide`.
- `projects/libpng/tools/check-task.sh proofs/sequence` passes; `verify.sh axioms` shows no `sorry`, no `native_decide`, no new axiom.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/proofs/Png/Proofs/Sequence.lean`
- `projects/libpng/proofs/Png/Proofs/Sequence/*`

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

`projects/libpng/tools/check-task.sh proofs/sequence` must pass too: `checks/proofs/sequence.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.

Note (2026-12-18): the first attempt found the statement false: the spec checked the CRC of a
chunk before its place, repeat and content, and libpng and the decoder after, and the decoder
dropped an empty PLTE of a greyscale image after a bKGD that libpng rejects. The spec now leaves the
order open (`CheckOrder`), the statement compares with `CheckOrder.libpng`, and the decoder's PLTE
case is fixed. A random comparison of the two sides on 200,000 chunk lists found no difference.
