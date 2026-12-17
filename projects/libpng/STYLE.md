# libpng formalization: style

Hard rules. `tools/verify.sh` checks what a machine can check (the stage is named in brackets);
reviewers check the rest and should not ask for anything beyond these rules and the task.

## Files and names

- One module per part. A module's declarations live in the namespace named after it:
  `spec/Png/Spec/Filter.lean` declares in `Png.Spec.Filter`. The exceptions are
  `Spec/Quirks.lean`, which declares `Png.Spec.Quirks`, and `Spec/Header.lean`, which declares
  the structure `Png.Spec.Header` (in `namespace Png.Spec`) and its functions in
  `Png.Spec.Header` (`Png.Spec.Header.Header` would trip Mathlib's `linter.dupNamespace`). [style]
- Add your own files; do not edit a file another task owns, and never the root modules
  `Png/Spec.lean`, `Png/Oracle.lean`, `Png/Proofs.lean`. [sources] Import the modules you
  need directly.
- Names follow Mathlib: `lowerCamelCase` for definitions and functions, `UpperCamelCase` for
  types, structures and `Prop`-valued definitions, `snake_case` for theorems, with the
  conclusion first (`unfilter_filter`, `crc32_eq_spec`). Name things after the C code where one
  exists (`rowbytes`, `bit_depth`), so the two can be read side by side.
- Every module starts with a module doc (`/-! ... -/`): what it defines, which part of the C
  source it follows, and the edge cases it settles. [style]
- Every definition, structure and inductive has a doc string saying what it is, not how it is
  computed. [lint]

## Claims about the C code

- The PNG standard (`standard/png-3.md`, the W3C Third Edition: `standard/README.md`) says what
  a PNG datastream is and means; the vendored source (`upstream/`) says what libpng does with
  it. The normative spec follows the standard, and where libpng departs from it, that is a
  quirk (`Png.Spec.Quirks`, with its entry in `docs/DEVIATIONS.md`). Cite the standard by
  section, as its headings number them: `` `png-3.md §11.2.1` ``, `` `png-3.md §D` ``.
  [sources: the section exists] Cite no other copy or edition of it.
- Cite the C source as `` `pngrutil.c:908` `` or `` `pngread.c:288-310` ``: exactly that form,
  so the citation can be checked. [sources: the file exists and has those lines; a C function,
  macro or global named in backticks right before its citations, as in
  `` `png_read_filter_row_paeth_1byte_pixel` (`pngrutil.c:4023-4072`) ``, is within 5 lines of
  them, or they lie inside its definition] Only the top-level `.c` and `.h` files can be cited
  (`tools/check_citations.py` reads no subdirectory): not the SIMD filters under `arm/`,
  `intel/` and the like.
- Before you write a citation, read those lines. A citation says "this is where the code does
  it", not "somewhere around here". Cite the place a value is computed or a check is made, not
  where it is merely read or stored.
- Say which reader's behaviour it is: the progressive reader's (`png_process_data`), the
  sequential reader's (`png_read_info`, `png_read_row`) or the simplified API's
  (`png_image_finish_read`), and under which build configuration (`pnglibconf.h`). They differ,
  for instance on input that ends early.
- Where the task leaves a choice (a type, a representation), make it, and say in the module doc
  what you chose and why.

## Lean

- No `sorry`, `admit` or `axiom`. [sources, build] Proofs rest on `propext`,
  `Classical.choice` and `Quot.sound` only: no `native_decide`. [axioms, style]
- No `set_option maxHeartbeats`, and no linter switched off: make the proof cheaper, or fix
  what the linter reports. [style] The build must be free of warnings in our sources. [style]
- Lines of at most 100 characters, no tabs, no trailing whitespace. [style]
- `spec/` imports Mathlib and other `Png.Spec` modules only, and `Spec/Quirks.lean` imports
  nothing. `decoder/` imports Lean core, `Std`, `Png.Spec.Quirks` and other `Png.Decoder`
  modules only. `oracle/` imports Lean core, `Std` and other `Png.Oracle` modules only: the
  decoder and the oracle never import each other. `proofs/` imports all three. [sources]
- The decoder is written from the standard: cite `png-3.md` sections, not libpng, for what it
  does. The oracle is written from libpng: cite the C lines it mirrors, and keep its
  structure close enough to the C code that the two can be read side by side.
- Spec definitions are written to be reasoned about: structural recursion on lists, `Option`
  or an error type for failure, no arrays or machine words unless the C arithmetic is the
  point. Oracle definitions are written to run: `ByteArray`, `Array`, `UInt32`, tail
  recursion, no `List` on hot paths.
- Examples in the spec are `example ... := by decide` (or `decide +kernel`), small enough to
  check in seconds. Unit tests of the oracle are `#guard`s in
  `tests/Png/Test/<Part>.lean`. [build]
- A comment on a `#guard` (or another `#` command) is `/- ... -/` or `--`: a doc comment
  there does not parse. [style]

## Running Lean code

How to check things while you work; reviewers do not hold changes to this section.

- `lean --run`, `#eval` and `#guard` run the interpreter, which is around 50 to 100 times
  slower than compiled code. Keep what you run that way small: inputs of a few kilobytes, a
  few hundred cases, seconds in all. A `#guard` also runs in every build.
- For large images or timing, run compiled code: the golden vectors with `lake test`, and
  the oracle's executable once a task adds one. Do not time anything under the interpreter.
- A scratch check (outside the repository, e.g. `/tmp/scratch/`) should finish in about a
  minute. If it does not, shrink it; do not rerun it with a longer timeout.
- Randomized cross-checks against a naive reference: a few hundred small cases, and keep the
  naive side naive but small (`n` up to a hundred or so).

## Changes

- A change does one task. Everything it touches is in the task's `paths`; nothing else is
  created, not even temporarily committed (result files, logs, build output). [the fleet's
  scope check]
- `checks/<task>.lean` states what the task must provide: the declarations other tasks will
  import, under these names, and the examples that must hold. `tools/check-task.sh <task>`
  runs it. Do not edit it; if it is wrong, say so in your result's `debug`.
- When your branch is behind `origin/master`, merge it; resolve conflicts minimally and take
  `origin/master`'s version of any file you do not own.
- Commit messages: `<task id>: <what changed>`, one line, then why if it is not obvious.
