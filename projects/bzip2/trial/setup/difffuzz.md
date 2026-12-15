# Setup: the Rocq–Lean differential fuzzer

Phase-1 setup for the Rocq tracks (`trial/README.md`, "The Rocq–Lean differential fuzzer"):
the shared home of the Rocq copies, their extraction to OCaml, the harness template and the
first harness, and an image for the fuzz runner. Done by one agent (Claude Opus 5.5), in the
worktree `afe-oss-t-difffuzz`, branch `trial-setup-difffuzz`.

| | |
|---|---|
| Start | 2026-12-14T23:37:02Z |
| End | 2026-12-15T00:10:00Z (about 33 minutes) |
| Image | `afe-bzip2-difffuzz:dev`, 13.12 GB (`afe-bzip2-lean:dev` is 11.89 GB: +1.23 GB), built in 451 s |
| Smoke run | 1,000,000 inputs in 321 s, one process: 3,115 exec/s; with `-fork=4`, 1.6 M inputs in 129 s, about 12,400 exec/s. No finding |
| Mutation test | five mutated copies, all caught: four in 0.1 to 0.2 s, one in 0.9 to 6.9 s |
| Bugs found | none in the Rocq copy or the Lean Oracle |

## What was built

| Component | Files | Lines |
|---|---|---|
| Rocq copy of `assignCodes` | `rocqspec/theories/AssignCodes.v` | 134 |
| Its extraction | `rocqspec/extraction/AssignCodes.v` | 12 |
| Extraction script (build, extract, `--check`) | `rocqspec/extract.sh`, `_CoqProject`, `.gitignore` | 41 + 1 + 12 |
| Extracted OCaml (generated, committed) | `rocqspec/ocaml/AssignCodes.ml`, `.mli` | 416 + 139 |
| Harness `BZ2_hbAssignCodes` | `trial/difffuzz/BZ2_hbAssignCodes.c` | 113 |
| Its OCaml glue | `trial/difffuzz/BZ2_hbAssignCodes.ml` | 43 |
| Its Lean `@[export]` module | `trial/difffuzz/ffi/Bzip2/DiffFuzz/BZ2_hbAssignCodes.lean` (+ 6-line library root) | 22 |
| Shared C helpers (input reader, OCaml start and calls) | `trial/difffuzz/difffuzz.h` | 137 |
| Build script | `trial/difffuzz/build.sh` | 76 |
| Template for the next harness | `trial/difffuzz/template/` (`.c`, `.ml`, `.lean`, `Extract.v`) | 72 + 35 + 20 + 10 |
| Lake library `Bzip2DiffFuzz` | `lakefile.toml` | +10 |
| Image | `images/bzip2-difffuzz/Dockerfile` | 48 |
| Docs | `rocqspec/README.md`, `trial/difffuzz/README.md` | 85 + 127 |

Of these, the per-function cost of the next harness is the Rocq copy, its 12-line extraction
file, and about 100 lines of C, 40 of OCaml glue (20 of them the same conversions in every
harness) and 20 of Lean.

## Decisions

- **One `.v`, both Rocq versions.** `rocqspec/theories/AssignCodes.v` builds on Rocq 9.1.1 with
  std++ 1.12.0 (`afe-vst:2.17`) and on Rocq 9.3.0 with std++ dev.2026-11-27 (`afe-refinedc:e52b77f`),
  without warnings, checked in both images. The definitions are round 0's text exactly; the
  lemma statements are round 0's, plus one helper lemma. Three things were needed
  (`rocqspec/README.md`, "Rocq versions"): proofs in plain Ltac (9.3 deprecates ssreflect's
  `rewrite` for `rw`, which 9.1 lacks), no std++ lemma whose statement changed between the two
  std++ versions (`list_lookup_total_insert`), and the coercion `Z.of_nat` declared locally.
  The tracks are not yet switched to import it: their own copies are in `vst/` and `refinedc/`,
  which this setup did not touch.
- **Extraction under Rocq 9.1.1 + std++ 1.12.0** (the VST image's versions, in the difffuzz
  image). Rocq 9.3 + std++ dev extracts the same code with std++'s list functions inside a
  module `Coq_list`; the text differs, so `rocqspec/ocaml/` is pinned to the image.
- **No integer mapping in extraction.** `nat`, `positive`, `Z`, lists and booleans are extracted
  from their Rocq definitions. Trusted: Rocq's extraction, the OCaml compiler, and 20 lines of
  hand-written conversions per harness. `ExtrOcamlNatInt` + `ExtrOcamlZInt` would add every
  realised operation to the trusted base and wrap on overflow, and measured slower: 2.6 ms per
  258-symbol `assign_codes` call against 1.3 ms unmapped.
- **What the harness compares.** (1) the copy `assign_codes` against the Oracle `assignCodes`,
  every entry; (2) the form the VST and RefinedC theorems give the C function,
  `(ac_before L a mn (mx + 1) (c, 0)).1`, from an arbitrary initial `code` array and with
  `alphaSize` below the arrays' length, against the Oracle on every coded symbol. (2) tests the
  lemma round 0's RefinedC README lists as not done (the analogue of PR #62's
  `outerFold_eq_assignCodes`). Preconditions kept: `0 ≤ minLen ≤ maxLen ≤ 20`,
  `alphaSize ≤ 258`, `alphaSize` at most each array's length, lengths are bytes; initial codes
  are any `int32`.
- **The Lean side is a new Lake library**, `Bzip2DiffFuzz` (`trial/difffuzz/ffi`, by glob, not a
  default target, so `tools/verify.sh` does not build it), not the existing
  `bzip2_unit_lean_assign_codes` of `fuzz/`: each future harness gets its own module without
  touching `fuzz/`.
- **Sanitizers.** The harness C is built with ASan, UBSan and libFuzzer, like `fuzz/`. The Lean
  archives and the OCaml object are not instrumented.

## The mutation test

Each mutation was made in `rocqspec/theories/AssignCodes.v`, lemmas whose proofs it broke were
admitted for the test only, then `extract.sh` and `build.sh`, then one fuzzing process from an
empty corpus until the first abort; the copy was restored afterwards and `extract.sh --check`
confirms `rocqspec/ocaml/` is back to the committed text.

| Mutation | Caught by | Time to abort (3 runs) |
|---|---|---|
| `assign_codes` stops one length early (`mx` for `mx + 1`) | check 1 | first input (one run) |
| `vec` not incremented for symbols at index 250 and above | check 1 | 0.12 s (one run) |
| symbols of length 200 also coded in pass 19 | check 1 | 0.13 s, 0.12 s, 0.23 s |
| `vec << 1` gives 2001 when `vec` is exactly 1000 | check 1 | 6.9 s, 1.6 s, 0.9 s |
| inner loop runs over `alphaSize + 1` symbols (only visible when the arrays are longer than `alphaSize`) | check 2 | 0.10 s, 0.10 s, 0.09 s |

The third mutation first took 36 to 60 s (one process). The cause: libFuzzer sees coverage of the
C harness only, which saturates at 137 counters within a second, so its corpus stays a few
inputs under 200 bytes, and the arguments past an input's end were zeros. The input reader now
continues past the end with bytes from a generator seeded by a hash of the input
(`difffuzz_u8`, `difffuzz.h`), so a short input gives full-size, varied arguments; that took the
same mutation to 0.1 to 0.2 s. This is the main lesson for the next harnesses, and the template
and README say so.

## Smoke run

In `afe-bzip2-difffuzz:dev`, one CPU, empty corpus, `-max_len=1400`:
- 1,000,000 inputs, 321 s, 3,115 exec/s, no finding. Peak RSS 611 MB, growing over the run.
  The same 600,000 inputs with `ASAN_OPTIONS=quarantine_size_mb=0` stay at 48 MB, flat: the
  growth is ASan's quarantine (256 MB by default), not a leak in the Lean or OCaml calls.
- As the fuzz runner runs it (`-fork=4 -ignore_crashes=1 ...`, 4 CPUs, 120 s): 1,601,207
  inputs in 129 s, about 12,400 exec/s; the status lines match the runner's `fuzz_stats`
  pattern. The 10 M-input quota takes about 14 minutes at 4 jobs.

## Toolchain maturity notes

- **Rocq extraction** worked first time on std++ code (type classes, `bool_decide`, list
  lookup and insert) and produced self-contained, readable OCaml (416 lines). Its output depends
  on the std++ version's module layout. It warns unless an output directory is set
  (`-w -extraction-default-directory`, since it writes into the current directory).
- **`rocq makefile -o`** accepts only a file in the current directory (`Error: Output file must
  be in the current directory.`), so the generated makefile lives beside `_CoqProject` (ignored
  by git).
- **Rocq 9.1 to 9.3:** ssreflect's `rewrite` is deprecated in 9.3 (`rw`), and std++ dev
  restated `list_lookup_insert` and `list_lookup_total_insert`. Round 0's two copies had
  already diverged on both; one source for both needed plain Ltac and a local lemma.
- **OCaml in a libFuzzer program:** `ocamlopt -output-complete-obj` gives one object with the
  OCaml runtime, which links with clang, ASan, UBSan, libFuzzer and the Lean runtime under
  `-no-pie` without symbol clashes, first time. Two adjustments: `-std=gnu11` for `sigaction`,
  and saving and restoring the SIGSEGV and SIGBUS handlers around `caml_startup`, which installs
  its own (stack-overflow detection) over libFuzzer's and ASan's. OCaml 4.14 (the version both
  Rocq images use); OCaml 5's runtime was not tried.
- **Lean:** the `@[export]` route of `fuzz/` carried over unchanged. A module name with `_`
  gets every `_` doubled in its initializer (`initialize_bzip2_Bzip2_DiffFuzz_BZ2__hbAssignCodes`).
- **Image:** opam 2.1.3 from Debian bookworm, a source-built OCaml 4.14.2 switch, Rocq 9.1.1,
  rocq-stdlib 9.0.0, std++ 1.12.0, from opam's default repository and `coq-released`; 451 s on
  the shared host (8 opam jobs), no failure.

## Not done

- The campaign is not declared: afe-tasks' `tasks/bzip2/fuzz.toml` is outside this setup. The
  proposed entry is in `trial/difffuzz/README.md`, "The fuzz campaign". afe-fleet takes a
  campaign's image from its project (`project.toml`'s `image`), so the campaign needs the
  `bzip2` project's image to become `afe-bzip2-difffuzz:dev` (a superset of
  `afe-bzip2-lean:dev`), or a fleet project of its own.
- The quota (10 M inputs) has not been run for `BZ2_hbAssignCodes`: 3.2 M inputs in all
  during setup (1 M + 1.6 M + 0.6 M), no finding.
- `vst/` and `refinedc/` still carry their own copies of `assign_codes.v`; switching them to
  `Bzip2Spec.AssignCodes` is for their setup.
