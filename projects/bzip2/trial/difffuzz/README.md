# The Rocq–Lean differential fuzzer

The Rocq tracks (`vst`, `refinedc`) prove each C function against a Rocq copy of its Lean Oracle
function (`rocqspec/theories/`). The copy is written by hand, so nothing but testing says it is
the Oracle. Each harness here checks one copy: libFuzzer decodes its input into the function's
arguments, within the preconditions the proofs assume, and runs

- the Lean Oracle function, compiled by Lean, through an `@[export]` function of the Lean module
  `Bzip2.DiffFuzz.<function>` (`ffi/Bzip2/DiffFuzz/<function>.lean`, Lake library
  `Bzip2DiffFuzz`);
- the Rocq copy, extracted to OCaml (`rocqspec/ocaml/`, `rocqspec/README.md`), compiled by
  `ocamlopt` and linked in natively: the harness starts the OCaml runtime once (`caml_startup`)
  and calls the closures that its glue `<function>.ml` registers (`caml_callbackN`);

and aborts, after one `AFE-FUZZ: <function>: ...` line, when the two differ. A function's L2
counts only after its harness has run its quota without a finding (`trial/README.md`).

| File | What it is |
|---|---|
| `<function>.c` | the harness: input layout, preconditions, checks (header comment) |
| `<function>.ml` | its OCaml glue: OCaml ints to the extracted types and back, the closures |
| `ffi/Bzip2/DiffFuzz/<function>.lean` | its Oracle calls, as `@[export]` functions over `ByteArray`s |
| `difffuzz.h` | the input reader; starting OCaml, calling a closure on ints and int arrays; with `fuzz/unit/unit.h` for the Lean side |
| `build.sh` | checks the extraction, then builds every harness into `build/<function>` |
| `template/` | the four files of a new harness, with `TODO`s |

`BZ2_hbAssignCodes.c` is the first harness and the worked example. It compares
`Bzip2Spec.AssignCodes.assign_codes` with `Bzip2.Oracle.Compress.Huffman.assignCodes` on every
entry, and also the form the VST and RefinedC theorems give the C function,
`(ac_before L a mn (mx + 1) (c, 0)).1`, from any initial array `c` and with `alphaSize` below the
arrays' length, on every coded symbol.

## Building and running

In the `afe-bzip2-difffuzz:dev` image (`images/bzip2-difffuzz/Dockerfile`: Lean, clang with
libFuzzer, OCaml and Rocq), from the repository root:

    sh projects/bzip2/trial/difffuzz/build.sh                    # every harness
    sh projects/bzip2/trial/difffuzz/build.sh BZ2_hbAssignCodes  # one
    projects/bzip2/trial/difffuzz/build/BZ2_hbAssignCodes -max_len=1400 \
        projects/bzip2/trial/difffuzz/corpus/BZ2_hbAssignCodes

`build.sh` fails first if `rocqspec/ocaml/` is not what `rocqspec/extract.sh` generates today.
`corpus/` and `build/` are not committed. A crash leaves `crash-<sha1>` in the current directory
(or under `-artifact_prefix`); rerun the program on that file to see both values.

## The quota

A function's harness must run **10 million inputs, or 24 hours of fuzzing for the slow ones,
whichever comes first**, without a finding, before the function's L2 counts
(`trial/README.md`). The count is the fuzz campaign's (`afe-fleet fuzz stats`), summed over its
rounds. A finding is a disagreement: it goes into `trial/bugs.toml` as a bug in the Rocq copy, or
in the Oracle when the C sides with the copy, and the count starts again once it is fixed.

## Adding a harness for the next Oracle function

For a function `F` (named as in `trial/targets.tsv`) whose Oracle function is `O` and whose Rocq
copy is module `M`:

1. **The Rocq copy.** `rocqspec/theories/M.v`: the Oracle function's loops, as the tracks need
   them, with the definition that is the Oracle function itself (from its initial state, as
   `assign_codes` is) named in its header. It must build on both tracks' Rocq versions
   (`rocqspec/README.md`, "Rocq versions").
2. **Its extraction.** Copy `template/Extract.v` to `rocqspec/extraction/M.v`, list the functions
   the harness calls, run `sh rocqspec/extract.sh` and commit `rocqspec/ocaml/M.ml` and `.mli`.
   Do not map `nat` or `Z` to OCaml integers (`rocqspec/README.md`, "Integers").
3. **The Lean side.** Copy `template/FUNCTION.lean` to `ffi/Bzip2/DiffFuzz/F.lean`: module
   `Bzip2.DiffFuzz.F`, one `@[export bzip2_difffuzz_lean_<name>]` function per Oracle call, over
   `ByteArray`s and `UInt32`s in the format of `Bzip2.Ffi.Unit.Bytes` (numbers as 32-bit
   little-endian words). No list to edit: Lake builds it by glob.
4. **The OCaml glue.** Copy `template/FUNCTION.ml` to `F.ml`: `open M`, the conversions (as
   they are), and one wrapper per Rocq function, ints and int arrays in, an int array out,
   registered as `"F.<name>"`. `build.sh` compiles the `rocqspec/ocaml/` modules it names.
5. **The harness.** Copy `template/FUNCTION.c` to `F.c` and fill in the header comment first:
   - the preconditions, from the Rocq tracks' theorems about `F` (their results records'
     `preconditions`, or the proofs' READMEs), each with how the decoding keeps it;
   - the input layout;
   - the checks, and on which entries (where the C leaves an entry unset, the proofs say
     nothing about it: compare only what both sides define).

   Then decode, call both sides, and compare. The initializer is
   `initialize_bzip2_Bzip2_DiffFuzz_<F with every _ doubled>`.
   Only this file is instrumented for coverage, so libFuzzer cannot steer into the Lean or
   OCaml code, and its corpus stays a few short inputs. So: read the input with
   `difffuzz_u8`/`u16`/`u32`, which go on past its end with bytes seeded by the input (a short
   input still gives full-size, varied arguments); decode every input into range (`%`, never
   `return 0` on a bad one); and make the cases that matter common (`BZ2_hbAssignCodes.c`
   draws its lengths in three ways from a mode byte). Print both values before `unit_fail`,
   whose text has no numbers.
6. **Prove it can fail.** Change the Rocq copy so that it is wrong on some inputs (an
   off-by-one, a swapped branch), run `extract.sh` and the harness, and see it abort within
   seconds; then undo the change. Record how long it took in the PR.
7. **Its campaign.** Add a `[[campaign]]` to the fleet's `fuzz.toml` (below), and run the quota.

## The fuzz campaign

A harness runs as an afe-fleet fuzz campaign, so its inputs and seconds are counted like the
other campaigns', and a crash becomes a fuzz-findings task. The campaign for
`BZ2_hbAssignCodes`:

    [[campaign]]
    name = "difffuzz-BZ2_hbAssignCodes"
    build = ["sh", "projects/bzip2/trial/difffuzz/build.sh", "BZ2_hbAssignCodes"]
    target = "projects/bzip2/trial/difffuzz/build/BZ2_hbAssignCodes"
    flags = ["-timeout=60", "-max_len=1400"]
    every = "1h"
    minutes = 15
    jobs = 4
    max_open = 1
    priority = 65
    paths = ["projects/bzip2/rocqspec/theories/AssignCodes.v",
             "projects/bzip2/rocqspec/ocaml/AssignCodes.ml",
             "projects/bzip2/rocqspec/ocaml/AssignCodes.mli"]
    fix = """
The differential fuzzer projects/bzip2/trial/difffuzz/BZ2_hbAssignCodes.c (its header gives the
input layout and the checks) found arguments on which the Rocq copy of assignCodes
(projects/bzip2/rocqspec/theories/AssignCodes.v, extracted to rocqspec/ocaml/) and the Lean Oracle
(Bzip2.Oracle.Compress.Huffman.assignCodes) differ. Rerun input.bin to see both values. libbz2
(projects/bzip2/upstream/huffman.c:152-166) decides which is right: read those lines and cite them.
If the copy is wrong, fix it so it agrees with the Oracle, keep it building on both Rocq versions
(rocqspec/README.md), and regenerate rocqspec/ocaml/ with rocqspec/extract.sh. If the Oracle is
wrong, report the task broken: the Oracle and its proofs are outside this task's paths."""

afe-fleet runs every campaign of a project in the project's image (`project.toml`'s `image`);
a campaign has no image of its own. These campaigns need `afe-bzip2-difffuzz:dev`, so they go
in a fleet project whose image that is, or the `bzip2` project's image becomes it (it contains
all of `afe-bzip2-lean:dev`).
