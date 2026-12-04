# Proofs: libpng's IHDR check accepts what the standard allows

Prove, in `projects/libpng/proofs/Png/Proofs/OracleIhdr.lean` (module `Png.Proofs.OracleIhdr`), that libpng's
IHDR validation as mirrored (`png_check_IHDR`, `png.c:1960-2122`, the default configuration with the MNG filter
branch, the progressive reader) accepts exactly the headers of `png-3.md §11.2.1` within the user limits:
`check_ihdr_ok_iff_spec`: for every `w h : UInt32` and `bd ct il cm fm : UInt8`, running `checkIHDR w h bd ct il
cm fm` from a fresh read struct returns without an error iff `Png.Spec.Header.parse (ihdrBytes w h bd ct cm fm
il)` is `some` and `w ≤ 1000000` and `h ≤ 1000000`. `ihdrBytes` writes the 13 data bytes of the chunk (the
module defines it); note that `checkIHDR`'s arguments are in libpng's order (interlace, compression, filter)
and `ihdrBytes`'s in the datastream's (compression, filter, interlace).

State each theorem as in `checks/proofs/oracle-ihdr.lean`, under the names there. Where the two sides have their own
copies of a type (the decoder's `Header`, `Chunk`, `Zlib.Inflate`... are not the spec's: the decoder imports no
spec module but `Png.Spec.Quirks`), the module defines the structure-preserving map (`toSpec`) and states the
equality through it. The proofs are by induction on the decoder's loops against the spec's definitions;
if the decoder's definition is awkward to reason about, say so in `debug` and ask for the decoder task to be
reopened rather than weakening the statement.

## Done when

- `Png.Proofs.OracleIhdr` has the definition and theorem of `checks/proofs/oracle-ihdr.lean`, with exactly those statements.
- No `sorry`, no `native_decide`.
- `projects/libpng/tools/check-task.sh proofs/oracle-ihdr` passes; `verify.sh axioms` shows no `sorry`, no `native_decide`, no new axiom.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/proofs/Png/Proofs/OracleIhdr.lean`
- `projects/libpng/proofs/Png/Proofs/OracleIhdr/*`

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

`projects/libpng/tools/check-task.sh proofs/oracle-ihdr` must pass too: `checks/proofs/oracle-ihdr.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
