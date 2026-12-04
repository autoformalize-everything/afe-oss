# Proofs: libpng's pass stepping is the spec's Adam7

Prove, in `projects/libpng/proofs/Png/Proofs/OracleAdam7.lean` (module `Png.Proofs.OracleAdam7`), that the
progressive reader's stepping through an interlaced image (`png_read_start_row` for pass 0, then
`png_read_push_finish_row` after every row, `pngpread.c:838-881` and `pngrutil.c:4423-4441`, without interlace
handling) visits exactly the rows of the non-empty Adam7 passes of `png-3.md §8.1`, in order, and then reaches
pass 7:

- `headerState (w h : Nat)`: a new read struct with the header fields `png_handle_IHDR` sets for a `w` x `h`
  eight-bit grey interlaced image; `stepsFrom (fuel : Nat) (st : PngStruct stored)`: the `(pass, row_number)`
  pairs before each `readPushFinishRow` from `st` until `pass` is 7; and `visited (w h : Nat) : List (Nat × Nat)`,
  `stepsFrom` with `2 * h + 7` calls after the oracle's `readStartRow` on `headerState w h`. The theorems
  `headerState_def`, `stepsFrom_zero`, `stepsFrom_succ` and `visited_def` of `checks/proofs/oracle-adam7.lean`
  pin the three to the oracle, so that `visited_eq_spec` is about the oracle's code;
- `visited_eq_spec`: for `0 < w < 2^31` and `0 < h < 2^31`, `visited w h` is the list over the passes `p` of
  `Png.Spec.Adam7.passHeight h p` rows numbered from 0, for the passes with `passWidth w p ≠ 0` and
  `passHeight h p ≠ 0` (libpng's skip conditions `pass == 1 && width < 5` and the others,
  `pngpread.c:854-857`, and its loop `while (iwidth == 0 || num_rows == 0)`, `pngpread.c:878`, are the
  statement that empty passes are skipped).

State each theorem as in `checks/proofs/oracle-adam7.lean`, under the names there. Where the two sides have their own
copies of a type (the decoder's `Header`, `Chunk`, `Zlib.Inflate`... are not the spec's: the decoder imports no
spec module but `Png.Spec.Quirks`), the module defines the structure-preserving map (`toSpec`) and states the
equality through it. The proofs are by induction on the decoder's loops against the spec's definitions;
if the decoder's definition is awkward to reason about, say so in `debug` and ask for the decoder task to be
reopened rather than weakening the statement.

## Done when

- `Png.Proofs.OracleAdam7` has the definitions and theorem of `checks/proofs/oracle-adam7.lean`, with exactly those statements.
- No `sorry`, no `native_decide`.
- `projects/libpng/tools/check-task.sh proofs/oracle-adam7` passes; `verify.sh axioms` shows no `sorry`, no `native_decide`, no new axiom.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/proofs/Png/Proofs/OracleAdam7.lean`
- `projects/libpng/proofs/Png/Proofs/OracleAdam7/*`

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

`projects/libpng/tools/check-task.sh proofs/oracle-adam7` must pass too: `checks/proofs/oracle-adam7.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
