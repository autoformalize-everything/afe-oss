# Proofs: the CRC-32 functions agree

Prove, in `projects/libpng/proofs/Png/Proofs/Crc.lean` (module `Png.Proofs.Crc`), that the three CRC-32
implementations compute `png-3.md §5.5`'s function:

- `decoder_crc32_eq_spec`: `Png.Decoder.Crc.crc32 l = Png.Spec.Crc.crc32 l` for every list, and
  `decoder_chunk_crc_eq_spec` for `chunkCrc` (`png-3.md §5.3`);
- `oracle_crc32_eq_spec`: `Png.Oracle.Chunk.crc32 0 b = Png.Spec.Crc.crc32 b.toList` for every `ByteArray`, and
  `oracle_crc32_append`: `Png.Oracle.Chunk.crc32 (Png.Oracle.Chunk.crc32 0 a) b = Png.Oracle.Chunk.crc32 0 (a ++ b)`
  (libpng computes a chunk's CRC piece by piece, `png.c:151-200`).

The table-driven loops are proved against the bitwise spec by showing that each table entry is the bitwise
recurrence run eight times and that one table step equals eight bit steps (the standard argument: the update is
linear over GF(2)). Both the decoder's and the oracle's tables are decided to be the same table by `decide` or by
the same lemma, whichever the modules allow.

State each theorem as in `checks/proofs/crc.lean`, under the names there. Where the two sides have their own
copies of a type (the decoder's `Header`, `Chunk`, `Zlib.Inflate`... are not the spec's: the decoder imports no
spec module but `Png.Spec.Quirks`), the module defines the structure-preserving map (`toSpec`) and states the
equality through it. The proofs are by induction on the decoder's loops against the spec's definitions;
if the decoder's definition is awkward to reason about, say so in `debug` and ask for the decoder task to be
reopened rather than weakening the statement.

## Done when

- `Png.Proofs.Crc` has the theorems of `checks/proofs/crc.lean`, with exactly those statements.
- No `sorry`, no `native_decide`.
- `projects/libpng/tools/check-task.sh proofs/crc` passes; `verify.sh axioms` shows no `sorry`, no `native_decide`, no new axiom.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/proofs/Png/Proofs/Crc.lean`
- `projects/libpng/proofs/Png/Proofs/Crc/*`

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

`projects/libpng/tools/check-task.sh proofs/crc` must pass too: `checks/proofs/crc.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
