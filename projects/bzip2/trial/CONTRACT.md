# What each track provides

Every track (`bridge`, `leanmlir`, `prooflib`, `vst`, `refinedc`) offers the fleet the same
interface, so that tasks, checks and measurements are alike across tracks. `<t>` is the track's
directory under `projects/bzip2/`, and `<f>` a function name exactly as in `targets.tsv`.

## 1. An image

`images/bzip2-<t>/Dockerfile` builds `afe-bzip2-<t>:dev`, for afe-fleet's container runtime:
- **How it runs.** The agent CLI runs on the host. Its commands run in a container made from the
  image, as the worker's uid, with the worktree mounted at the same path.
- **What it contains:**
  - `bash`, `git` (with `safe.directory '*'`), `python3`, coreutils and GNU `time`;
  - the track's whole toolchain, with its commands on the `PATH` of login shells (link them
    into `/usr/local/bin`).
- **No network during a task.** Prebuilt dependencies (Mathlib, opam switches, Rust tools) live
  read-only in the image. If the checkout needs them, a `prepare` script links them in, as
  `tools/use-image-packages.sh` does for the Lean formalization.
- **The header comment** gives the build command, what the image contains, and when to rebuild.
- **Sharing:** `bridge` may use `afe-bzip2-lean:dev` if that image already has what it needs.

## 2. Instructions for agents

`<t>/AGENTS.md` tells an agent that has never seen the track how to take a function from
nothing to its highest level:
- the layout;
- the commands;
- the statement for each level;
- the recipes and pitfalls from round 0 (from the track's README);
- what to do when the toolchain cannot express something.

The last of these is: stop, record a blocker, and do not work around the toolchain. Changing the
toolchain is setup work, not a function task.

## 3. One directory per function

A function's task writes only:
- under `<t>/fn/<f>/` (or the track's equivalent, named in `AGENTS.md`);
- `<t>/results/<f>.toml`.

Two consequences:
- Tasks for different functions never touch the same file.
- A task may import its callees' directories, but may not edit them.

The track's shared library (semantics, tactics, lemmas used everywhere) is setup work. A lemma
that a function task needs and that belongs in the shared library is written in the function's
own directory and reported as a follow-up.

## 4. A results record

`<t>/results/<f>.toml`, written by the task that proves `<f>`:

```toml
function = "BZ2_hbAssignCodes"
level = "L2"                      # L0 .. L4, as in README.md
theorems = ["Bzip2ProofLib.HbAssignCodes.hbAssignCodes_refines"]   # fully qualified names
oracle = "Bzip2.Oracle.Compress.Huffman.assignCodes"   # Lean Oracle function, or Rocq copy
preconditions = [                 # every assumption of the top theorem, in words
  "alphaSize <= 258",
  "code and length are disjoint arrays",
]
uses = []                         # callees whose proved specs the proof uses (L3)
blocked = ""                      # why the function stops below the next level, if it does
notes = ""
```

## 5. `check-task.sh`

`<t>/check-task.sh <f>` exits 0 only if all of the following hold, starting from a clean state
for `<f>` (it deletes `<f>`'s build outputs first):
- `results/<f>.toml` parses and has every field above.
- The C sources are upstream's (`refinedc`: upstream's plus annotations only).
- The track's formal form of `<f>` regenerates and matches what is committed, where the track
  generates one: lifted Lean, Clight, decompiled blocks.
- Everything under `<t>/fn/<f>/` builds.
- Each theorem in `theorems` exists and rests only on the track's allowed axioms. For the Lean
  tracks these are `propext`, `Classical.choice` and `Quot.sound`. For the Rocq tracks, the list
  is in `AGENTS.md`, and printing the theorem's assumptions catches an `Admitted`.
- There is no `sorry`, `admit` or `Admitted` under `<t>/fn/<f>/`.
- From L2 up, the statement involves the `oracle` named. From L3 up, each entry of `uses` has
  its own results record at L2 or above.

It prints each failure on a line starting with `check-task: FAIL`. `trial/tools/collect.py`
times it under `/usr/bin/time` to measure the cost of a cold check.

`<t>/verify.sh` runs `check-task.sh` for every function that has a results record.

## 6. Round 0 in this layout

`BZ2_hbAssignCodes` from round 0 moves into the layout, with its results record, and passes
`check-task.sh`.

## 7. The setup target: L0 for all 64 functions

A track's setup is done when every function in `targets.tsv` reaches L0:
- `results/<f>.toml` says `level = "L0"`;
- `check-task.sh <f>` passes.

A function the toolchain cannot ingest gets `blocked` set to the reason, and an entry in
`trial/toolchains.md`'s C-feature matrix.

## 8. Decisions made during setup

These settle questions the track setups raised (`trial/setup/<t>.md`). They bind every task.

- **L2 means the Oracle function itself.** The top theorem's statement applies the function
  named in `oracle`: the Lean Oracle's, or for the Rocq tracks its Rocq copy in `rocqspec/`
  (`Bzip2Spec`), once that copy's differential fuzzer has run its quota. A transcription, a
  restatement or a relation written for the proof does not count; a function proved against one
  of those stays at L1.
- **Callees without an Oracle function.** A function that `oracle-map.tsv` gives no Oracle
  function (its record has `oracle = ""`) can only reach L1. For L3, an entry of `uses` must be at
  L2, or at L1 when `oracle-map.tsv` gives it no Oracle function. The checks read the map, not
  the callee's record, whose `oracle` is also empty while it is below L2.
- **Termination is recorded separately.** A results record may carry `terminates = true` when the
  proof also shows that the function returns. Without the field, termination is not shown. VST
  and RefinedC prove partial correctness ("if it returns, ..."); the bridge and ProofLib prove
  termination as part of their statements. Every L1+ record says which, and the comparison
  reports L1 with and without termination.
- **The build.** libbz2 as upstream's Makefile builds it: the default configuration, with stdio
  (no `BZ_NO_STDIO`). ProofLib's object code: clang 22.1.8, `-O2 -fno-inline`.
- **Preconditions on `verbosity`** (for example `verbosity < 2`, which skips the `fprintf`
  progress output) are allowed, and listed in `preconditions` like any other.
- **Generated forms are committed:** lifted Lean, Clight, imported Lean-MLIR programs,
  decompiled blocks. `check-task.sh` regenerates and compares them.
- **Toolchains: patch everything we can.** When a toolchain cannot express something, the
  function task stops and records a blocker. Patching the toolchain is setup work, done outside
  function tasks and counted in `interventions.toml`. The C is never changed (`refinedc`:
  annotations only).
- **Rocq axioms.** The Rocq tracks may rest on `eq_rect_eq`, `functional_extensionality_dep`,
  `propositional_extensionality`, `proof_irrelevance` and `classic`, and nothing else.
- **Not ingested:** `level = "none"`, with `blocked` set to the reason.
- **L4 for the Rocq tracks** is not defined (there is no Rocq `Spec`): their highest level is L3.
- **`check-task.sh`** is executable and runs from any directory.
