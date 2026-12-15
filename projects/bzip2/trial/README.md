# The bzip2 verification trial

Five ways of proving things about C code are run over the whole of libbz2, by fleet agents
under the same rules. The output is a comparison for choosing how to verify the next project:

- what each approach costs;
- what it proves, and what it rests on;
- which bugs it finds;
- how mature its toolchain is;
- what it needs to run.

Each track already proves `BZ2_hbAssignCodes` (round 0, done by hand with agents). This trial
scales that to every function.

## The five tracks

| Track | Approach | What the proof is about | Prover | Baseline |
|---|---|---|---|---|
| `bridge` | Our LLVM-IR lifter: clang `-O0` + `mem2reg` IR, one Lean function per block | LLVM IR, before optimization | Lean 4.36 | PR #62, `bridge/` |
| `leanmlir` | Lean-MLIR, SLLVM dialect, with our patches | an `scf`/SLLVM program (hand-written in round 0) | Lean (Lean-MLIR's toolchain) | PR #105, `leanmlir/` |
| `prooflib` | DeepMind's ProofLib: decompiled AArch64 machine code, Sail-derived ISA semantics | the `-O2` object code, for any link placement | Lean 4.35 | PR #104, `prooflib/` |
| `vst` | VST (Floyd) on CompCert's Clight | the C source, through `clightgen` | Rocq 9.1 | PR #103, `vst/` |
| `refinedc` | RefinedC: annotated C, Caesium semantics, Lithium automation | the C source, through Cerberus | Rocq 9.3 | PR #83, `refinedc/` |

Specs:
- **The Lean tracks** prove refinement of the Lean Oracle (`oracle/`) and, where an
  `Oracle ⊑ Spec` theorem exists, chain the two.
- **The Rocq tracks** prove against a Rocq copy of the Oracle function. Each copy is checked
  against the Lean Oracle by a differential fuzzer (below). Writing the copy and its fuzz harness
  counts as effort, because a second spec language is part of these approaches' cost.

### The Rocq–Lean differential fuzzer

For each function the Rocq tracks prove, one libFuzzer harness `trial/difffuzz/<function>.c`:
- decodes the input into the function's arguments, within the preconditions the proofs assume;
- calls the Lean Oracle function, compiled by Lean and called through an `@[export]` symbol, as
  the existing harnesses in `fuzz/` do;
- calls the Rocq copy, extracted to OCaml and linked in natively through OCaml's C interface;
- aborts when the two results differ.

One copy serves both Rocq tracks: VST and RefinedC prove against the same `.v` file, so the
fuzzer checks it once. Each harness:
- runs as an afe-fleet fuzz campaign (`fuzz.toml`), so its inputs per second and total inputs
  are counted like the other campaigns';
- turns a crash into a fuzz-findings task.

A disagreement goes into `bugs.toml` as a bug in the copy, or in the Oracle when the C sides with
the copy. A function's L2 counts only once its harness has run its quota without a finding:
10 million inputs, or 24 hours of fuzzing for the slow ones, whichever comes first.

## Targets

`targets.tsv` lists the library's 64 functions (the seven objects of `libbz2.a`, 3,430 lines of
function bodies), each with its source lines and the library functions it calls. They are
grouped into milestones, done bottom-up:

| Milestone | Functions | Lines | Notes |
|---|---|---|---|
| M1 Huffman | 3 | 132 | `BZ2_hbAssignCodes` is round 0 |
| M2 Small helpers | 15 | 145 | bit writer, maps, RLE helpers: the first struct (`EState`) work |
| M3 Fallback sort | 3 | 238 | |
| M4 Main sort | 6 | 628 | `mainSort` is 262 lines |
| M5 Compress block | 3 | 540 | `sendMTFValues` is 361 lines, 276 field accesses |
| M6 Decompress block | 3 | 790 | `BZ2_decompress`: 542 lines, 85 `goto`s, a resumable state machine |
| M7 Stream API | 14 | 509 | `bzalloc`/`bzfree` through function pointers |
| M8 stdio layer | 17 | 448 | `FILE*`, no Oracle: memory safety only, a probe of each track's environment model |

### What "done" means

For each function, a track records the highest level it reached:

| Level | Meaning |
|---|---|
| L0 ingested | The function is in the track's formal form (lifted, parsed, decompiled or annotated), pinned to the source's hash |
| L1 safe | It has no undefined behaviour (no fault, for `prooflib`) and terminates, under stated preconditions |
| L2 functional | It refines the Oracle function (for the Rocq tracks, the Rocq copy, once the differential fuzzer has run its quota) |
| L3 modular | The proof uses its callees' proved specs, not their code, and meets their preconditions |
| L4 end to end | Chained to `Spec` through an existing `Oracle ⊑ Spec` theorem |

L3 is what keeps preconditions honest: a caller's proof has to establish what its callees
assumed, so a precondition chosen to make one proof easy fails one level up.

## How it runs

Phase 0 is the baselines; phases 1 to 3 are each followed by a review with you:

0. **Baselines.** Merge the five round-0 PRs (#62, #83, #103, #104, #105) so fleet tasks start
   from them.
1. **Track setup, done directly.** Per track:
   - a fleet image;
   - `verify.sh` and `check-task.sh` for the whole-library layout;
   - an `AGENTS`/recipes file written from the round-0 notes;
   - a fleet project in afe-tasks.

   The gaps known from round 0 are:
   - `leanmlir` has no C importer: round 0's program was transcribed by hand.
   - `bridge`'s lifter covers a subset of the IR.
   - The Rocq tracks need the differential fuzzer's base: OCaml extraction of the Rocq copies,
     and a harness template that links the Lean Oracle and the extracted OCaml together.

   Building these counts as the track's setup effort.
2. **Pilot: M1 on every track.** Calibrate the caps, prompts and checks. Stop and review the
   numbers before scaling.
3. **Campaign: M2 to M7**, all tracks in parallel. The fleet's capacity is shared, and effort is
   counted in agent time and tokens, not elapsed days.
4. **M8 probe**, then the report: a published comparison page with a recommendation.

### Fleet tasks

There is one task per track and function, `bzip2/verify/<track>/<function>`, 320 in all:
- **Dependencies:** each task depends on its track's tasks for its callees, and on the track's
  setup.
- **Agent settings:** every task gets the same model and effort.
- **Each track's check** (`check-task.sh <track> <function>`) fails on any of:
  - a `sorry`, `Admitted` or `admit`, or an axiom outside the track's allow-list;
  - a changed C source (for `refinedc`, a change other than annotations);
  - a theorem that is not about the named function, or that does not state its level and
    preconditions in the agreed form.

**Caps.**
- A task gets 7 work attempts. After that it is marked blocked, with the reason, and the
  blocker is a result.
- If more than half of a milestone is blocked on a track, that track pauses until we review it.

## What is measured

`tools/collect.py` builds `metrics.csv`, one row per track and function, from three sources:
- the fleet's records;
- a measured re-check of the proof;
- the ledgers in this directory.

**Effort**
- Fleet events for the task: work and review attempts, agent wall time, tokens (input, output,
  cache read and write), and cost where the agent reports it.
- Review rounds and the changes they asked for.
- Time from first claim to a passing proof.
- Effort outside the fleet (images, importers, toolchain patches, fixes made by hand) in
  `interventions.toml`, with hours and what was done.

**Result**
- Level reached, and the preconditions assumed.
- The statement, the axioms it rests on, and the trusted base: translator, semantics and
  checker, with line counts.

**Size**
- Lines of spec, proof, glue and annotations, separately, and each as a ratio to the C lines.

**Resources to verify**
- A cold check of the function's proof: wall time, CPU time and peak RSS, measured by
  `collect.py` under `/usr/bin/time` with a memory cap.
- The same for an incremental re-check, and for the track's whole library.
- Toolchain image size, disk used by build artefacts, and how long the toolchain takes to build.

**Bugs** (`bugs.toml`)
- One entry per bug, wherever it is:
  - in bzip2;
  - in our Oracle or Spec;
  - in a track's toolchain (for example, SLLVM's `store`, below);
  - in our lifters and checks;
  - in the fleet.
- Each entry records the track that found it, how (proof failure, review, differential fuzzing,
  fuzzing), its severity, and a link.

**Toolchain maturity** (`toolchains.md`), one scorecard per track:
- the pinned versions, upstream activity and releases, and the license;
- how far its Lean or Rocq version lags the current one;
- the patches we carry, and whether they went upstream;
- tool crashes and hangs;
- documentation;
- how readable its errors are to an agent;
- a C-feature matrix, filled in as functions reach each feature: structs, arrays in structs,
  function pointers, `goto`, `switch` fall-through, varargs (`fprintf` in the assert path),
  `malloc`/`free`, `FILE*`, 64-bit and signed-overflow arithmetic, casts.

**Robustness**, measured at the end:
- Does each proof survive a toolchain bump?
- For `prooflib`, does it survive another compiler, `-O3`, or the flags a distro uses? Round 0
  found that `-O3` already changes `BZ2_hbAssignCodes`.

**Agent behaviour**
- Failure modes, classified from a sample of transcripts: stuck on an invariant, tool error,
  timeout, an attempt to weaken the statement.
- How often a check or a review caught a weakened statement.

### Agent logs

The fleet keeps every attempt:
- under `~/.local/share/afe-fleet/fleets/<fleet>/logs/<task>/<time>-e<epoch>-<kind>-<worker>/`:
  the transcript (gzipped JSONL), the TASK.md and task.json it was given, and what it wrote to
  `out/`;
- the event log, with per-turn tokens, under `.../events/`.

Nothing prunes either. For the trial:
- after each milestone, `tools/archive-logs.sh` copies the trial's logs to a dated archive outside
  the fleet's home (`/var/data/autoformalize-everything/trial-logs/<date>/`, with checksums);
- `metrics.csv` names each row's log directories;
- transcripts are around a megabyte each, so 320 tasks with retries fit easily in the free disk.

## Files

| File | What it is |
|---|---|
| `CONTRACT.md` | what each track provides the fleet: image, AGENTS.md, layout, results records, `check-task.sh` |
| `targets.tsv` | the 64 functions: milestone, source lines, size, library callees (including functions whose address is taken, `bzlib.c:165-166`, `505-506`) |
| `oracle-map.tsv` | the Oracle function each C function is proved against at L2; empty means L1 is its highest level. One row per function, in `targets.tsv` order: `oracle` (the Lean name, the same for every track), `fit` (`exact`: same computation and granularity; `part`: the proof must bridge a different interface or scope, said in `notes`; `none`) and `notes` |
| `bugs.toml` | the bug ledger |
| `interventions.toml` | effort spent outside the fleet |
| `toolchains.md` | the maturity scorecards |
| `tracks.toml` | per track: directory, fleet image, prepare command, where a function's files live |
| `tools/collect.py` | builds `metrics.csv` and `summary.md`; `--measure` adds cold-check measurements to `measurements.jsonl` |
| `tools/gen-tasks.py` | writes the fleet tasks for chosen milestones into an afe-tasks checkout: one per track and function, one per Rocq copy of an Oracle function |
| `tools/archive-logs.sh` | copies the trial's agent logs and events to a dated archive |
| `metrics.csv`, `summary.md`, `measurements.jsonl` | generated, committed as snapshots at each milestone |
