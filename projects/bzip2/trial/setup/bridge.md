# Setup of the `bridge` track (phase 1)

Done directly by one agent (Claude Opus 5.5), in the worktree `afe-oss-t-bridge`, on branch
`trial-setup-bridge`.
- Start: 2026-12-14T23:35:34Z
- End: 2026-12-15T00:22:13Z, about 47 minutes of wall time.
- Iterations, roughly:
  - 8 lifter runs over the whole library;
  - 14 Lean builds: 3 to get all 64 lifted files to build, 4 for `Ops.lean`, 3 for the round-0
    proof, the rest for the library and the tests;
  - 4 runs of the differential test;
  - 4 `check-task.sh` sessions, including the negative tests;
  - 1 full `verify.sh`.

## Result

| Level | Functions |
|---|---|
| L2 | 1: `BZ2_hbAssignCodes` (round 0, re-proved on the new semantics) |
| L0 | 63: every other function of `targets.tsv` |
| blocked | none |

Every function lifts and builds, and `check-task.sh` passes for all 64. `verify.sh` passes.
All seven objects lift:
- `crctable` and `randtable` have no functions; their tables are in
  `bridge/Bzip2/Bridge/Lifted/Globals.lean`, with every other global of the library.

The lifted library also runs. `BZ2_bzBuffToBuffCompress` and `BZ2_bzBuffToBuffDecompress`,
lifted, linked through `Library.link` and run by `#eval`, compress five inputs to the same
bytes as the C library and decompress them back:
- the inputs are a sentence, the empty input, 2,000 equal bytes, 3,000 random bytes, and 20,000
  random bytes over four letters;
- the last goes through `mainSort`, the others through `fallbackSort`;
- the test is `bridge/tests/run-library.sh`, about a minute.

This is evidence for the lifter and the semantics on the paths those inputs take, beyond
"it builds".

## What was built, and why

| Component | Lines before → after | What changed |
|---|---|---|
| `bridge/tools/lift_llvm.py` | 471 → 1,486 | see "The lifter" below |
| `Bzip2/Bridge/Semantics.lean` | 122 → 385 | see "The semantics" below |
| `Bzip2/Bridge/Link.lean` | 0 → 93 | globals' initial memory; `Libc.malloc`/`free`/`exit` |
| `Bzip2/Bridge/Proofs/Ops.lean` | 64 → 229 | see "Shared lemmas" below |
| `fn/BZ2_hbAssignCodes/Proof.lean` | 477 → 507 | round 0 moved in; memory section rewritten (126 lines added, 96 removed), Oracle half unchanged |
| `tools/check_task.py` + `check-task.sh` | 0 → 207 | the checks of CONTRACT §5 |
| `verify.sh` | 40 → 45 | rewritten for the layout |
| `tests/` (Lean, C, sh) | 0 → 175 | the differential test |
| `AGENTS.md`, `README.md`, `RECIPES.md` | 124 → 421 | |
| `images/bzip2-bridge/Dockerfile` | 0 → 20 | |
| `upstream.sha256` | 0 → 9 | the pinned C sources and headers |
| generated: `fn/*/Lifted.lean` | 153 → 58,149 | 64 files, 3.2 MB; `BZ2_decompress` 21,280 lines, `sendMTFValues` 8,178 |
| generated: `Lifted/Globals.lean`, `Library.lean` | 0 → 807 | |

**The lifter** (`lift_llvm.py`):
- A tokenizer and recursive-descent parser for LLVM 14's typed-pointer IR: struct, array and
  function types; constant `getelementptr` and `bitcast` expressions; multi-line `switch`; call
  argument attributes.
- x86-64 struct layout, so that GEPs become byte offsets.
- Liveness for block parameters.
- One file per function, `fn/<f>/Lifted.lean`, so that a task checks and rebuilds only its own
  function.
- `--all` for the globals and the linked library.
- `--check` kept: it regenerates in memory and compares. The header now pins the SHA-256 of the
  C file and of `bzlib.h`/`bzlib_private.h`, and the compiler.

**The semantics** (`Semantics.lean`):
- **Memory.** It replaced round 0's typed regions (one element width per region) with
  byte-addressed objects after CompCert, because libbz2 needs it:
  - `arr1` is both `UInt32*` and `UInt16*`, and `arr2` is the `UChar*` block;
  - the structs hold pointers;
  - `memset` writes bytes.
- **Accesses.** Pointer fragments in memory; alignment checks; `getelementptr inbounds`
  partial-sum checks; `alloca`/`frame`.
- **Calls through an `Env`**, so that an L3 proof sees only its callees' specs, not their code:
  - library and external functions are called by name;
  - function pointers are `Ptr.fn`, called through `callInd`;
  - the `Env` also gives `ptrtoint` its addresses, `undef` operands their values, and new
    objects their initial bytes.
- **Integer operations.** `udiv`/`urem`/`sdiv`/`srem` with their UB.
- **Floats** (only in verbose printing) as `Float32`/`Float`.
- **Blocks.** A `Label`/`Step` encoding replaced round 0's `mutual` block of definitions: one
  non-recursive definition per block, and `Step.run` with fuel. The `mutual` block does not
  scale to `BZ2_decompress`'s 471 blocks.

**Shared lemmas** (`Ops.lean`):
- `run_step_succ`, for stepping through blocks;
- `run_` lemmas for `gep`, `access`, `load`, `store` and `storeBytes` on the new memory;
- the byte views `enc8`/`enc32`, with load and store lemmas (`decode32_enc32`,
  `store32_enc32`).

### Layout

- `bridge/fn/<f>/`: `Lifted.lean`, generated, module `fn.<f>.Lifted`, namespace
  `Bzip2.Bridge.Fn.<f>`. A task adds its proof modules here (`fn.<f>.Proof`, `fn.<f>.Spec`).
  The `Bzip2Bridge` library builds them by the glob `fn.*` in `lakefile.toml`.
- `bridge/results/<f>.toml`: the 64 records.
- `bridge/check-task.sh <f>`:
  - parses the record and checks its fields and level;
  - checks the sources against `upstream.sha256`;
  - runs `lift_llvm.py <f> --check`;
  - looks for holes with `tools/lean_holes.py`;
  - deletes `.lake/build/{lib/lean,ir}/fn/<f>` and builds every module under `fn/<f>/`;
  - for each theorem, through `collectAxioms` and the constants of its type: that it is a
    theorem, its axioms, and that its statement mentions `Fn.<f>.lifted` or `.entry`;
  - L2+: some theorem mentions the `oracle`. L4: some theorem mentions a `Bzip2.Spec`
    constant. L3+: every `uses` entry has a record at L2 or above.
- Negative tests run by hand all failed as they should: a wrong `oracle`, an edited
  `Lifted.lean`, and a `sorry` theorem (flagged three ways: the hole, `sorryAx`, and "not
  about the lifted function").

## Image

`afe-bzip2-lean:dev` has the whole toolchain:
- clang and `opt` 14 (`/usr/lib/llvm-14/bin/opt`);
- Lean 4.36 with the prebuilt Mathlib;
- python3.11, which has `tomllib`;
- git with `safe.directory '*'`.

It lacks GNU `time`, which CONTRACT §1 requires. `images/bzip2-bridge/Dockerfile` builds
`afe-bzip2-bridge:dev`:
- it is `FROM afe-bzip2-lean:dev` plus `apt-get install time`;
- the layer is 1.32 MB, and the image 11.89 GB in all, as the base;
- it built in 4.8 s wall, 46 MB peak RSS on the docker client;
- it needs network at build time only.

If `time` is added to `images/bzip2-lean` instead, this image can go.

## Check times

In `afe-bzip2-bridge:dev`, under `docker --memory=12g --cpus=8`, measured with
`/usr/bin/time -v`. Mathlib, the Oracle and the shared bridge modules were already built. Each
`check-task.sh` is cold for its own function, because it deletes the function's outputs.

| Check | Wall | User + sys CPU | Peak RSS |
|---|---|---|---|
| `check-task.sh BZ2_hbAssignCodes` (L2, round 0) | 10.1 s | 16.2 s | 3.72 GB, from loading Mathlib to check the theorems |
| `check-task.sh bsW` (typical small L0, 4 blocks) | 1.6 s | 1.8 s | 0.83 GB |
| `check-task.sh mainSort` (L0, 80 blocks) | 4.9 s | 6.7 s | 0.84 GB |
| `check-task.sh BZ2_decompress` (L0, 471 blocks) | 1:29 | 110 s | 1.87 GB |
| `check-task.sh sendMTFValues` (L0, 1,000-instruction blocks) | 1:44 | 113 s | 1.52 GB |
| `verify.sh`: everything, 64 check-tasks, the differential test | 6:39 | 457 s | 3.72 GB |
| `tests/run-library.sh` alone | 0:59 | 59 s | not measured |
| first build of all 64 `Lifted.lean` from clean, before the compiler-limit fixes | 1:49 | 265 s | not measured |

Disk: `.lake/build` of the worktree is 208 MB; 145 MB of it is the `fn/` oleans and 40 MB their
IR. `bridge/build` is 3.4 MB and gitignored. The 33 dangling docker images on the host are not
from this setup, which created none.

## Bugs and findings

**bzip2: none.** One read of uninitialized memory was found. It is not UB, and harmless:
- **Where.** `fallbackSort`'s sentinel loop (`blocksort.c:248-251`) sets and clears bits up to
  `nblock + 63` in `bhtab`, that is, words up to `(nblock + 63) >> 5`.
- **The gap.** Only the words below `nBhtab = 2 + nblock/32` were zeroed
  (`blocksort.c:241-242`). When `nblock % 32 ≠ 0`, the word `nblock/32 + 2` is read and written
  uninitialized: it is `s->ftab`, from `malloc`.
- **Why it is not UB.** In C it is an indeterminate `unsigned int` in heap memory: not UB.
- **Why it is harmless.** The bits read uninitialized lie above `nblock + 63`. The scans stop
  at the sentinels below them, so those bits never decide anything; a bit-precise checker such
  as Memcheck or MSan should not report it either.
- **Evidence.** The first differential run stopped with
  `UB: load of bytes that are not an integer's (uninitialized, or a pointer's) <- fallbackSort <- BZ2_blockSort <- BZ2_compressBlock <- handle_compress <- BZ2_bzCompress <- BZ2_bzBuffToBuffCompress`
  on a 40-byte input.
- **For `bugs.toml`.** Worth an entry with severity "none / not a bug": it shows that an
  "uninitialized read is UB" model rejects real, correct C code.

**Our semantics: one design bug, fixed.** The first version made any load of an uninitialized
byte UB. That is stricter than C and than LLVM (which gives `undef`), and it would have blocked
L1 of `fallbackSort` and of every caller up to `BZ2_bzCompress`. New objects (`alloca`,
`Libc.malloc`) now start with values from `Env.junk`, so a theorem must hold for every initial
content. `Byte.undef` loads remain UB, but nothing produces such bytes any more.

> **Superseded (2026-12-18).** Task `bzip2/toolchain/bridge-strict-memory` (afe-oss#209) replaced
> `Env.junk` with per-bit tracking of undefined bits (MemorySanitizer's propagation): a new
> object's bytes have no defined bit, copying them is not UB, and UB comes only when an undefined
> bit decides something. `fallbackSort`'s sentinel loop passes under it. That task also added C's
> pointer rules (provenance, lifetime, pointers changed in place). See `bridge/README.md`, "The
> semantics", and the bridge row of `trial/toolchains.md`.

**Lifter bugs met while building it** (setup iterations, not in any committed version):
- calls whose result was unused were emitted as a bare `M Val` statement (type error);
- `Library.link`'s structure-instance syntax was wrong.

**Oracle/Spec:** nothing; no proof beyond round 0 was attempted.

## Toolchain maturity facts (for `toolchains.md`)

- **Lean 4.36 limits met by generated code. All were worked around in the lifter; none needs a
  patch to Lean.**
  - An inductive cannot be compiled past about 240 constructors ("tag for constructor ... is
    too big, this is a limitation of the current runtime"). `BZ2_decompress`'s 471-block
    `Label` is split into groups of 200.
  - A `do` block of about 1,000 binds overflows the default `maxRecDepth`, and the code
    generator's `LCNF simp` needs more than 200,000 heartbeats: `sendMTFValues`'s unrolled
    `BZ_ITER` block has about 1,000 instructions. Files with a block of more than 150
    instructions set `maxRecDepth 100000` and `maxHeartbeats 4000000`.
  - A `mutual` block of 471 structurally recursive definitions was not tried; the `Step`
    encoding avoids it.
- `if_neg` is deprecated in this Lean/Mathlib, so `Ops.lean` has its own `ite_neg`/`ite_pos`.
- clang 14's IR after `mem2reg,instnamer,simplifycfg` uses everything in the matrix below. It
  had no instruction outside what the lifter now covers: no `exact`, no non-inbounds GEPs, no
  `inttoptr`, no `freeze`, and one `undef` operand.
- **Patches carried:** none. Upstream: our own tool.
- **Errors:** a lift failure names the IR line. The Lean errors in generated code were readable
  (type mismatch, unknown identifier, the runtime limit).
- **Build cost:** the two biggest lifted functions take 1.5 minutes of Lean each to elaborate
  and compile, before any proof.

## C-feature matrix, `bridge` row (at L0; proofs not yet attempted except round 0)

| structs | arrays in structs | function pointers | `goto` | `switch` fall-through | varargs | `malloc`/`free` | `FILE*` | 64-bit, signed overflow | casts |
|---|---|---|---|---|---|---|---|---|---|
| yes: byte offsets from the layout | yes | yes: `Ptr.fn`, `callInd` through `Env` | yes: the CFG, 471 blocks in `BZ2_decompress` | yes: clang lowers it to CFG edges | yes: an opaque external call with every argument (`fprintf`) | yes: external through `Env`; `Libc` gives a meaning | yes, opaque: pointers to unknown objects, external functions | yes: `i64`; `nsw`/`nuw` overflow is UB | yes: `sext`/`zext`/`trunc`/`bitcast`/`ptrtoint`, `sitofp`/`fpext` |

## For the orchestrator to decide

1. **Image.** Use `afe-bzip2-bridge:dev` (one extra layer with GNU `time`), or add `time` to
   `images/bzip2-lean` and use `afe-bzip2-lean:dev`.
2. **L3 and fuel.** L3 theorems are stated for any `Env` meeting the callees' `Spec`s
   (`AGENTS.md`). There is no lemma yet that `Library.link base n` meets them for `n` large
   enough. That needs fuel monotonicity of the linked library: setup work, wanted before L4
   claims about the whole library.
3. **Shared lemmas for M2.** `Ops.lean` has byte views of whole `i8`/`i32` arrays only. Struct
   field lemmas (a load or store at a constant offset; distinct fields are disjoint) would save
   every M2 task from writing its own. That is a setup follow-up, or the first M2 task's
   reported follow-up.
4. **Module names.** Per-function modules are `fn.<f>.*`, from `srcDir = "bridge"` and the glob
   `fn.*` in `lakefile.toml`, so the path is `bridge/fn/<f>/` literally, as the contract says.
5. **Not done here:** the fleet project in afe-tasks (not in this task's list), and the entries
   in `bugs.toml`, `interventions.toml` and `toolchains.md` (to be folded in from this file).
6. **Warnings.** `check-task.sh` does not fail on lint warnings, because the contract does not
   ask it to. `verify.sh` fails on warnings in the shared library only.
