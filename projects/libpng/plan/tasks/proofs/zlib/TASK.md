# Proofs: the decoder's zlib module is the spec's

Prove, in `projects/libpng/proofs/Png/Proofs/Zlib.lean` (module `Png.Proofs.Zlib`), that the decoder's
zlib module is the spec's (`png-3.md §10.1`, `png-3.md §10.2`). `toSpec` maps the decoder's `Inflate` (and
its `Status` and `Inflated`) to the spec's. The theorems are:

- `decoder_adler32_eq_spec`: the one-pass Adler-32 against the spec's definition.
- `decoder_stored_eq_spec`: the two stored-blocks references give the same results on every sequence of
  calls on a new stream (`Inflate.feed`). Their states are their own types, so the statement is about
  results, not the structures.
- `decoder_decompress_eq_spec`: for every `Quirks`, every `Inflate`, every list of row sizes, every room
  after the image and every list of IDAT payloads. This covers the three quirks of `decompress`,
  including libpng's reading (`readImage`) call by call.

Nothing is proved about real zlib: it is outside the formalization (`docs/PLAN.md`, "zlib").

State each theorem as in `checks/proofs/zlib.lean`, under the names there. Where the two sides have their
own copies of a type, the module defines the structure-preserving map (`toSpec`) and states the equality
through it. (The decoder's `Header`, `Chunk`, `Zlib.Inflate`... are not the spec's: the decoder imports no
spec module but `Png.Spec.Quirks`.)

The proofs are by induction on the decoder's loops against the spec's definitions. If the spec's
`readImage` runs on fuel, a proof needs a lemma that the fuel never runs out, or one that relates both
sides at every fuel large enough. If the decoder's definition is awkward to reason about, say so in
`debug` and ask for the decoder task to be reopened rather than weakening the statement.

## Done when

- `Png.Proofs.Zlib` has the definitions and theorems of `checks/proofs/zlib.lean`, with exactly those statements.
- No `sorry`, no `native_decide`.
- `projects/libpng/tools/check-task.sh proofs/zlib` passes; `verify.sh axioms` shows no `sorry`, no `native_decide`, no new axiom.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/proofs/Png/Proofs/Zlib.lean`
- `projects/libpng/proofs/Png/Proofs/Zlib/*`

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

`projects/libpng/tools/check-task.sh proofs/zlib` must pass too: `checks/proofs/zlib.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.

## Note

This task was held from 2026-12-04 to 2026-12-17: `tools/verify.sh` failed on master, in no file of
this task, because `tests/Png/Test/DecoderZlib.lean` and `SpecZlib.lean` declared the same names at the
root (`lean_audit.py` imports every module together). Each is now in its own namespace (afe-oss#191). Run the
task as written; an earlier attempt's PR may hold work to reuse.
