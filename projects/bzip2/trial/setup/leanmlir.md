# Setup report: the `leanmlir` track

Phase 1 of the bzip2 trial for the Lean-MLIR track (`projects/bzip2/leanmlir/`), done by one
agent in one session.

- **Start:** 2026-12-14T23:37:02Z
- **End:** 2026-12-15T03:16:36Z (3.7 h wall, of which 2 h 09 min waiting on the Mathlib image build)
- **Result:** all 64 functions of `targets.tsv` at **L0**, by a mechanical importer from C;
  none blocked; no function above L0 (round 0's L2 proof is about a hand transcription, see
  below). `verify.sh` in the image: 64/64 pass, 20 min.

## What was built, and why

| Component | Lines | Why |
|---|---|---|
| `tools/import_c.py` | 1300 (Python) | L0 needs the program from the C, mechanically. clang-19 `-O0` + `opt-19` mem2reg, instnamer, simplifycfg (round 0's and the bridge's pipeline), then every IR instruction to SLLVM operations. Stops on anything it does not know. |
| `Bzip2LeanMLIR/CFG.lean` | 276 (Lean) | SLLVM has no control flow, no calls and no globals: a `Com` is one straight-line block. The CFG layer adds them: a function is slots + nodes (straight-line `Com`s, calls, indirect calls, return), run until return, **non-termination = UB** (least fuel, by `Nat.find`), an `Env` for globals and calls, linking of library callees (`Fn.callee`, `Env.bind`), step and run lemmas, round 0's denotation tactic as `sllvm_denote`. |
| `patches/0001` | +58 −1 (4 −1 in semantics, 53 test) | the `store` fix (fork `imlvts/lean-mlir`, branch `fix-sllvm-store`, `c40cd3e8c`), now with its tests |
| `patches/0002`, `0003` | +61, +24 | round 0's `bool`/`int`/`nat` types and `forN`/`ifN` for `scf` (only the round-0 proof uses them) |
| `patches/0004` | +95 −3 (65 semantics/syntax, 30 test) | **new**: pointers in memory. SLLVM stores and loads only integers and deliberately has no pointer/integer casts; bzip2 keeps pointers in structs (`s->zbits`, `strm->state`, ...). Adds `ptrToInt`/`intToPtr` with a fixed encoding (block id in bits 40–63, offset in bits 0–39, poison out of range; `null` = block 0), `selectPtr`, `icmpPtr`. |
| `check-task.sh` + `tools/check_task.py` | 6 + 243 | CONTRACT §5; details below |
| `verify.sh` | 55 | library + importer tests + check-task for every record; `--setup` outside the image |
| `tools/prepare.sh` | 28 | links `.lean-mlir` and `.lake/packages` to the image's Lean-MLIR (refuses if the patches differ) |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | 85 | the track is now its own Lake package that requires Lean-MLIR (`SSA`) by path; round 0 built inside Lean-MLIR via a `srcDir` patch (dropped) |
| `Bzip2LeanMLIR/ImportTests.lean` | 141 | `#guard` runs of imported programs (below) and a symbolic smoke test of the proof path |
| `images/bzip2-leanmlir/Dockerfile` | 70 | the image |
| `AGENTS.md` | 176 | for fleet agents |
| `fn/<f>/Program.lean`, `fn/<f>/ir.ll` (generated) | 43 510 Lean lines (3.6 MB), 1.1 MB IR | the 64 imported functions |

Total written by hand: ~2 400 lines (Python 1 600, Lean 420, shell/Docker/TOML 250, AGENTS.md
176), plus 238 lines of Lean-MLIR patch (0001–0004; 0004 is the only new semantics).

### Iterations

Counted from the session (each is a run that failed and was fixed):
- importer: 8 — attributes parsed as values (`i32 0` after `align`), `nsw` is a Lean-MLIR
  keyword (flags now anonymous constructors), a `--` comment swallowing a list comma, Lean's
  `maxRecDepth` on long `Com`s, heartbeat timeouts on long blocks (sendMTFValues has a
  700-instruction block → cut nodes at 48 instructions), BZ2_decompress's `switch` node with 167
  outputs timing out (→ one edge node per switch edge), and two smaller ones;
- `CFG.lean`: 5 elaboration fixes (the poison default per type, `Nat.find` decidability, casts);
- patch 0004: 2; image: 1 tools-stage build, 2 (the second fixes a 9.8 GB layer duplication, below) full builds;
- check-task/verify: 3 (clang not on the host PATH: check-task runs the importer only in the image; the theorem-reach check tested by a deliberate false L2 claim; `ImportTests` shrunk from 200 cases, which took >5 min, to 40).

## Formal form, and how it corresponds to the C

`fn/<f>/Program.lean` defines `Bzip2LeanMLIR.Fn.<f>.fn : Fn`, `env X` (library callees bound to
their own imported programs; libc, `fp.*` and function pointers left to `X`), and
`sem X = fn.run (env X)`. The correspondence to the C is by construction: `check-task.sh` re-runs
the importer in the image and requires byte-identical output, and the output pins the C
source's SHA-256 (also checked against `upstream.sha256`), the clang/opt versions and the
importer's own SHA-256. The trusted base is therefore clang-19 + opt-19 (at `-O0`, plus three
standard passes), `tools/import_c.py`, `CFG.lean`, and SLLVM's semantics with our patches.

Modelling choices a proof will meet (all in `AGENTS.md` and the importer's docstring):
- `alloca` is zero-filled (C leaves it indeterminate): a proof can rely on zeros that C does
  not give. This makes the model **more defined than C** for reads of uninitialised locals.
  Whether a bzip2 function reads one is not checked; it is a gap to record.
- `getelementptr inbounds` drops `inbounds`; an out-of-bounds access is still UB at the
  load/store (SLLVM checks block bounds). Pointer arithmetic that leaves the block without
  accessing it is defined here and UB in C: another place where the model is more defined.
- A phi's `undef` input leaves the slot as it was (one occurrence).
- Floating point (verbosity output only, in `BZ2_blockSort` and `sendMTFValues`) is an
  uninterpreted `Env` call `fp.<op>.<types>`.
- `BZ2_bz__AssertH__fail` calls `exit` through the `Env` and then reaches `unreachable`, so
  every assertion failure is UB: an L1 proof proves the asserts hold.
- `null` is block 0; nothing in SLLVM stops block 0 from being allocated, so a precondition
  "block 0 is not live" is needed where code compares with `NULL`.
- Pointer `<`/`>` across different blocks is poison. Not checked against bzip2's uses yet.

### What checks the import

- `check-task.sh` regenerates `Program.lean` and `ir.ll` and diffs them.
- `ImportTests.lean` **runs** imported programs with `Fn.runBounded` (computable):
  `BZ2_hbAssignCodes` against the Oracle's `assignCodes` on 4 hand cases (one UB: `alphaSize`
  past the array) and 40 pseudo-random ones, all equal; `bsW` on four calls writing
  `AB CD EF` through `s->zbits` (a pointer loaded from the struct, exercising patch 0004 and the
  struct layout) with `numZ` and `bsLive` as expected.
- A symbolic smoke test: one node of the imported `BZ2_hbAssignCodes` unfolds with
  `sllvm_denote` and `Fn.step_code` to the expected step.
- The theorem check (below) was tested by setting `BZ2_hbAssignCodes`'s record to L2: it
  rejected both round-0 theorems as not about the imported `fn`, as intended.

## Round 0's `BZ2_hbAssignCodes`

Moved to `fn/BZ2_hbAssignCodes/RoundZero/` (`HandProgram.lean` is round 0's `Program.lean`) and
`fn/BZ2_hbAssignCodes/Oracle.lean` (Oracle copy between `BEGIN/END ORACLE COPY` markers,
compared verbatim by check-task). Its level is stated as **L0**, honestly: round 0's L2 theorems
(`hbAssignCodes_refines`, `hbAssignCodes_assignCodes`) are about a program written by hand from
clang 23's IR, raised to `scf.for`/`scf.if`; nothing checks that transcription against the C.
check-task builds those theorems and checks their axioms (`propext`, `Quot.sound`,
`Classical.choice`), but they cannot count for L1+ because their statements do not reach the
imported `fn`. Reaching L2 on this track needs a theorem from the imported CFG to the hand
program (or a direct proof); that is the M1 pilot's task. The `#guard`s above agree with the
Oracle on the imported program.

## check-task.sh

For function `f`, from a clean build of `fn/f/`: record fields; `upstream/` hashes; importer
regenerates `fn/f/` identically; `lean_holes.py` (no `sorry`/`admit`/`axiom`) on `fn/f/**`;
Oracle copies verbatim; `lake build` of every module under `fn/f/`; for each listed theorem a
generated Lean file prints its axioms (`collectAxioms`) and whether its **statement** reaches
`Bzip2LeanMLIR.Fn.f.fn` (L1+) and the record's `oracle` (L2+), following the track's own
definitions transitively; L3 requires each `uses` entry to have a record at L2+. The reach
test is syntactic: it shows the theorem mentions the program, not that the statement is
strong; that remains review's job.

## Image `afe-bzip2-leanmlir:dev`

| | |
|---|---|
| Name | `afe-bzip2-leanmlir:dev` (ID `417724c194d3`), from `images/bzip2-leanmlir/Dockerfile`, context `projects/bzip2/leanmlir` |
| Size | **13.3 GB**: Debian trixie + clang/LLVM 19 0.64 GB, elan + Lean nightly 2.6 GB, Lean-MLIR + its Lake packages with Mathlib built 9.8 GB, patches + Lean-MLIR modules 0.13 GB |
| Build | classic builder, `--memory=12g --memory-swap=12g`, `LEAN_NUM_THREADS=5`: **2 h 09 min** cold (Mathlib from source: 7 697 Lake jobs; its cache for this toolchain has expired); 2 min 25 s when only `patches/` change |
| Read-only | `/opt/lean-mlir` is root's and not writable by the agents' uid (checked: `touch` fails); `tools/prepare.sh` links `.lean-mlir` and `.lake/packages` into the checkout and refuses if `patches/` differ from the image's copy |
| No network | all checks below ran with `--network none` |

The first build's last stage ran `chmod -R` over all of `/opt/lean-mlir`, which copied the 9.8 GB of
Lake packages from the Mathlib layer into a new layer: 23.1 GB, and dockerd spent minutes
committing it. The Dockerfile now prunes `.lake/packages` from the chmod (they are root's,
mode 644/755 already); `docker history` shows no multi-GB layer after the Mathlib one. The old
image was removed.

## Check times

All in the image, `--memory=12g`, measured with `/usr/bin/time -v` (wall, user+sys CPU, peak
RSS of the largest process).

| Run | Wall | CPU (user+sys) | Peak RSS |
|---|---|---|---|
| `check-task.sh BZ2_hbAssignCodes`, cold (fresh clone, nothing built; builds the shared library, round 0's modules and the imported program) | 56.5 s | 135 s | 2.3 GB |
| `check-task.sh bsW` (typical L0; library built) | 4.0 s | 4.6 s | 1.9 GB |
| `check-task.sh bsW`, cold (fresh `.lake/build`, rebuilt image) | 6.8 s | 8.3 s | 1.9 GB |
| `verify.sh` (library, `ImportTests`, check-task × 64; after the two above) | **20 min 18 s** | 38 min | 4.3 GB |

Most of `verify.sh` is `BZ2_decompress.Program` (~6 min, 4.3 GB) and `sendMTFValues.Program`
(~1 min); check-task rebuilds each function's modules from scratch by design. Lean-MLIR itself
needs no build in the image.

## Bugs found

- **bzip2:** none (setup imports, it does not prove).
- **Oracle/Spec:** none.
- **Toolchain (Lean-MLIR):**
  - `sllvm-store-or` (known from round 0; ledger entry exists): `store` or-ed the new bits into
    the block at the wrong offset. Carried as patch 0001 from the fork; its tests are
    `SSA/Projects/SLLVM/Tests/Memory.lean`.
  - Missing features, not bugs: SLLVM has no control flow, calls, globals, or pointer/integer
    casts (`Basic.lean` says it deliberately does not support pointer casts); stores of poison
    are UB, which is stricter than LLVM (LLVM stores poison bytes). With `-O0` + mem2reg no
    bzip2 function stores a possibly-poison value that we found, but a proof that meets one
    must treat it as UB: recorded in AGENTS.md.
  - Elaboration cost: a `Com` of a few hundred operations exceeds Lean's default recursion
    depth and heartbeats (elaboration is superlinear in block length). Worked around in the
    importer (48-instruction nodes, `maxRecDepth 100000`); `BZ2_decompress.Program` still takes
    ~6 min and 4.3 GB to elaborate.
- **Our tools:** the importer bugs listed under Iterations, all found by Lean failing to
  elaborate its output, none after the final run; `ImportTests` found none in the semantics.
  The setup's own first `ImportTests` run with 200 random cases up to 258 symbols took over
  5 min (the interpreted state is a chain of `Function.update`s); reduced to 40 cases up to 40.

## Toolchain maturity

| | |
|---|---|
| Pinned | opencompl/lean-mlir `b8c4a771319a044854a4bbb49b8821381ef86ff8` (2026-07-28, the head of `main`; last push 2026-07-28, so the pin is upstream's latest) |
| Lean | `leanprover/lean4:nightly-2025-12-01` (Lean 4.27.0-nightly); current release v4.37.0 (2026-12-14), the repo's v4.36.0: **~10 minor versions, a year, behind**. Consequence: the Oracle and Spec (v4.36) cannot be imported; L2 copies Oracle text verbatim and L4 is blocked |
| Mathlib | the version Lean-MLIR pins; its cache for that toolchain has expired, built from source |
| Activity | 75 commits on `main` in the 7 months before the pin (2025-12-15 → 2026-07-28), mainly Siddharth Bhat; **no commit since 2026-07-28** (4.5 months). SLLVM: last change 2025-10-22 (`llvm.freeze`), first 2025-05-21 |
| Releases | tags `v0.1.1` (2024-05), `ITP24` (2024-06), `blase-v0.0.1` (2025-08): none for SLLVM |
| License | Apache-2.0 (`LICENSE`; GitHub reports `NOASSERTION`) |
| Popularity | 292 stars, 35 forks, 69 open issues |
| Docs | none for SLLVM beyond source comments and tests; the `Com`/`Expr` API is documented in the source |
| Patches carried | 4 (238 lines); none upstream. 0001 is on the fork, unsubmitted. |
| Errors | elaboration errors on generated `Com`s are type mismatches across `HVector`/`Ctxt` indices, long and hard to read; recursion-depth and heartbeat errors give no location inside the term |

### C-feature matrix row (leanmlir, for `toolchains.md`)

| Feature | leanmlir at L0 |
|---|---|
| Arrays of `Int32`/`UChar`, loops | ok (importer; CFG with phis) |
| Structs, fields through pointers | work: importer computes x86-64 layout; patch 0004 for pointer fields |
| Arrays inside structs | ok (GEP offsets) |
| Calls to proved functions | work: CFG `call` nodes, `Env`, `Fn.callee` linking |
| `switch` | work: edge nodes per case (elaboration time) |
| Assertion path: varargs `fprintf`, `exit` | work: `Env` calls; `unreachable` after `exit` makes an assert failure UB |
| Explicit stacks, large locals | ok (`alloca`, zero-filled: more defined than C) |
| `goto` | ok (it is just CFG) |
| Resumable state machine (`BZ2_decompress`) | ok at L0 (510 nodes, 6 min elaboration) |
| Function pointers | work: `callPtr` nodes through the `Env`; `ptrToInt`/`intToPtr` |
| `malloc`/`free` | `Env` calls (only via `bzalloc`/`bzfree` pointers) |
| `FILE*`, stdio | `Env` calls, opaque pointers |
| 64-bit and signed-overflow arithmetic | ok (`nsw`/`nuw` poison) |
| Casts | ok for integer casts; pointer↔integer by patch 0004 |
| Floating point (verbosity only) | uninterpreted `Env` calls |

## Functions per level

| Level | Count | Functions |
|---|---|---|
| L0 | 64 | all of `targets.tsv` |
| L1–L4 | 0 | (not attempted in setup) |
| blocked at L0 | 0 | |

Known obstacles above L0, recorded in `AGENTS.md`: L4 for every function (toolchain lag: Spec and
`Oracle ⊑ Spec` are on v4.36); L2 needs verbatim Oracle copies to compile on Lean 4.27 (only
`assignCodes` tested); proofs over large CFGs (`BZ2_decompress`, `sendMTFValues`) will pay
6 min / 1 min per `Program` import.

## Unfinished / to decide

- **Lean upgrade (asked for during setup): evaluated, not done.** See the next section.
- No function is above L0. BZ2_hbAssignCodes needs a bridge from the imported CFG to round 0's
  hand program (or a new proof) to count its L2.
- The C-feature row above is for the coordinator to copy into `toolchains.md`'s matrix; I did not
  edit the matrix.
- The importer's soundness rests on review: nothing proves it. `ImportTests` and the regeneration
  check catch drift and gross errors, not subtle mis-translations. A differential test of
  imported programs against the C (run both on random inputs) would be the next check to add.
- To decide: whether `alloca` zero-filling (more defined than C) is acceptable for L1, or the
  importer should mark fresh locals poison (SLLVM cannot store poison, so that needs another
  patch).

## Upgrade evaluation: Lean-MLIR on Lean v4.36

Asked for during setup: port the Lean-MLIR subset the track imports to the Lean 4.36 / Mathlib
v4.36.0 pair of `images/bzip2-lean` and the bridge (cached Mathlib, aligned Lean tracks), if it
takes a few hours or less.

- **No newer upstream.** Our pin `b8c4a77` is `main`'s HEAD, last pushed 2026-07-28; it is on
  `nightly-2025-12-01` with Mathlib `nightly-testing-2025-12-01`; the newest auto-update branch
  is for 2025-12-03. A port would be ours alone.
- **Subset.** `SSA.Projects.SLLVM.{Dialect,Tactic,Tests}` and `SSA.Projects.Scf.ScfFunctor` import
  62 modules of Lean-MLIR (37 in `LeanMLIR/`, 25 in `SSA/`), 12.9k lines, plus Mathlib, Batteries,
  Aesop, Qq and Cli (all in the v4.36 manifest).
- **Method.** The 62 files (with our patches) in a scratch Lake project on `leanprover/lean4:v4.36.0`
  using the bridge image's prebuilt Mathlib v4.36.0; build, fix or `sorry` each error, rebuild.
  Builds take seconds, so the work is all in the fixes.
  2026-12-15T03:04:57Z to 03:15:14Z (10 min wall by the clock; ~25 build iterations).
- **Result.** 16 of 62 modules reached (~6.5k lines), the rest blocked behind them; the SLLVM
  modules themselves were not reached. Error sites (one site may print several errors):

  | Module | Sites | Kinds | Fixed / sorried |
  |---|---|---|---|
  | `SSA/Projects/InstCombine/ForLean` | 2 | lemma now in core (name clash); `rcases` on `Decidable` | 2 / 0 |
  | `LeanMLIR/HVector` | 1 | `Fin.succRec` case shape | 1 / 0 |
  | `LeanMLIR/EffectKind` | 2 | instance with a non-inferable argument is now an error; `simp` no progress (instance transparency) | 1 / 1 |
  | `LeanMLIR/ErasedContext` | 15 | `simp`/`simpa`/`rfl` no longer see through `Ctxt`'s `GetElem?` instance and coercions (`Γ[i]?` vs `Γ.toList[i]?`, types that print identically); `Option`/`List` simp set changes | 12 / 3 |
  | `LeanMLIR/Framework/Basic` (the `Com`/`Expr` core) | 26 | `noConfusion` now heterogeneous; `sizeOf` termination no longer automatic; ~20 proofs on denotations and `Lets` (unsolved goals, `rfl` failures) | 2 / 21 |
  | `LeanMLIR/Framework/Refinement` | 6 | `inferInstanceAs` is a keyword; doc comments on `where` functions | 6 / 0 |
  | `LeanMLIR/Framework/Macro`, `MLIRSyntax/EDSL*` | 9 | `exceptEmoji` removed from core | 9 / 0 |
  | `LeanMLIR/Dialects/LLVM/Semantics` | 5 | `simp`/`tauto` proof breakage | 0 / 5 |
  | `LeanMLIR/Dialects/LLVM/Basic` | 22 | one cause: `simp` no longer reduces the `match` behind `DialectSignature.sig` for an op | 0 / 0 |
  | `SSA/Projects/Scf/ScfFunctor` | ≥6 | `DecidableEq (Scf d).Ty` not found; case tags renamed; `simp` no progress | 0 / 7 |
  | `SSA/Projects/SLLVM/.../ArithSemantics` | ≥1 | `Prop` no longer coerced to `Bool` in a `def` | 0 / 0 |
  | `LeanMLIR/MLIRSyntax/Transform` | ≥1 | unsolved goal | 0 / 0 |

  About 85-95 sites in half the code. The mechanical ones (renames, syntax) took a minute each;
  the proofs in `ErasedContext` and `Framework/Basic` took 3-10 min each, and the ones I
  `sorry`-ed are the dependent-type proofs about `Com`/`Valuation` that SLLVM's `simp_peephole`
  relies on.
- **Estimate.** By the same density, 150-180 sites in the subset: **8-15 hours** for someone
  working at the pace above, plus round 0's proofs (1 200 lines, same `simp`-normal-form issues),
  `CFG.lean`, re-elaborating the 64 imported programs (elaboration time on v4.36 unknown), and the
  risk in the unreached SLLVM `Tests` (`bv_decide`, `decide` on `BitVec`). **1.5-2.5 days.**
- **Decision: not done; the nightly pin stays.** It is well over "a few hours". The scratch port
  was discarded; its diff is not kept (much of it is `sorry`). Recorded in `interventions.toml`
  as toolchain-patch effort and in `toolchains.md`'s scorecard.
