# Proofs: the decoder meets the spec, for every Quirks

Prove, in `projects/libpng/proofs/Png/Proofs/Decode.lean` (module `Png.Proofs.Decode`), the theorem the three
layers exist for: the executable decoder decodes exactly what the specification says, for every `Quirks`, every
inflate and every input.

- `decoder_encode_decode_with_eq_spec`: with the decoder's limits at the largest an IHDR can hold,
  `Png.Decoder.Outcome.encode (Png.Decoder.Decode.decodeWith ⟨2147483647, 2147483647⟩ i q x) =
  Png.Spec.Outcome.encode (Png.Spec.Decode.decode .libpng (Png.Proofs.Zlib.toSpec i) q x)`, the spec with
  libpng's order of the checks of one chunk (`Png.Spec.Sequence.CheckOrder.libpng`): the images are compared
  through the canonical encoding, which is how the harnesses compare them (`docs/PLAN.md`, "How the decoder and
  the oracle meet");
- `decode_eq_decode_with_of_small`: `Png.Decoder.Decode.decode` (libpng's limits, 1,000,000 columns and rows) is the
  same function as the unlimited one on every input whose unlimited decode has width and height within them, so
  the theorem above gives the decoder the harness runs, on every input a libpng with default limits accepts.

The proof composes `Png.Proofs.Chunk`, `Sequence`, `Header`, `Zlib`, `Filter` and `Adam7`: one lemma per stage of
the pipeline, each of the shape "stage output = spec stage output", then a congruence through the `Option`
binds. Resource limits are not part of the statement: both functions are mathematical, and the decoder's
resource behaviour (a header that claims 10^6 x 10^6 pixels) is tested, not proved (`libpng/decoder/decode`).

State each theorem as in `checks/proofs/decode.lean`, under the names there. Where the two sides have their own
copies of a type (the decoder's `Header`, `Chunk`, `Zlib.Inflate`... are not the spec's: the decoder imports no
spec module but `Png.Spec.Quirks`), the module defines the structure-preserving map (`toSpec`) and states the
equality through it. The proofs are by induction on the decoder's loops against the spec's definitions;
if the decoder's definition is awkward to reason about, say so in `debug` and ask for the decoder task to be
reopened rather than weakening the statement.

## Done when

- `Png.Proofs.Decode` has the theorems of `checks/proofs/decode.lean`, with exactly those statements.
- No `sorry`, no `native_decide`.
- `projects/libpng/tools/check-task.sh proofs/decode` passes; `verify.sh axioms` shows no `sorry`, no `native_decide`, no new axiom.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/proofs/Png/Proofs/Decode.lean`
- `projects/libpng/proofs/Png/Proofs/Decode/*`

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

`projects/libpng/tools/check-task.sh proofs/decode` must pass too: `checks/proofs/decode.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
