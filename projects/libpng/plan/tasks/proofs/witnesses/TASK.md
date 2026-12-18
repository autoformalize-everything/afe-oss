# Proofs: every quirk has a witness that tells it from the standard

Prove, in `projects/libpng/proofs/Png/Proofs/Witnesses.lean` (module `Png.Proofs.Witnesses`), the facts that
`docs/DEVIATIONS.md` claims for each `Png.Spec.Quirks` field, about the spec and about the decoder, as theorems
rather than `#guard`s:

- `structure Witness` (`field : String`, `bytes : List UInt8`, `on off : Quirks`, `onEnc offEnc : List UInt8`) and
  `all : List Witness`: the 21 witnesses of `checks/spec/quirks.lean` (the byte strings copied, since a module
  cannot import a check), `on = Quirks.libpng`, `off = { Quirks.libpng with <field> := false }`, and the encoded
  outcomes of `checks/spec/decode.lean` (the libpng column and the standard column);
- `all_length : all.length = 21` and `fields_nodup`. `checks/proofs/witnesses.lean` pins `all` with `#guard`s:
  the fields in the order of `Png.Spec.Quirks`, each witness's length and CRC-32, its `on` and `off`, and the
  two encoded outcomes;
- `spec_outcomes`: for every witness, `Png.Spec.Outcome.encode (Png.Spec.Decode.decode .libpng Png.Spec.Zlib.stored w.on w.bytes) =
  w.onEnc` and the same with `w.off` and `w.offEnc`;
- `decoder_outcomes`: the same for `Png.Decoder.Decode.decode Png.Decoder.Zlib.stored` (no dependence on
  `libpng/proofs/decode`: this is what the decoder does on the witnesses, directly);
- `on_ne_off`: `w.onEnc ≠ w.offEnc`, which is what makes each quirk necessary: without its field the decoder
  gives another outcome on its own witness.

These are closed computations: use `decide` (or `decide +kernel`) on the witnesses one at a time, keeping every
call inside the default limits (no `maxRecDepth` or heartbeat options: if a computation is too big, rewrite the
spec or decoder function that makes it so, or split the check by witness, and say which in `debug`).

## Done when

- `Png.Proofs.Witnesses` has the definitions and theorems of `checks/proofs/witnesses.lean`, with exactly those statements, and its `#guard`s hold.
- No `sorry`, no `native_decide`, no option overrides.
- `projects/libpng/tools/check-task.sh proofs/witnesses` passes; `verify.sh axioms` shows no `sorry`, no `native_decide`, no new axiom.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/proofs/Png/Proofs/Witnesses.lean`
- `projects/libpng/proofs/Png/Proofs/Witnesses/*`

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

`projects/libpng/tools/check-task.sh proofs/witnesses` must pass too: `checks/proofs/witnesses.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
