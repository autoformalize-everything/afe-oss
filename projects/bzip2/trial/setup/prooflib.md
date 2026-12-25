# Setup of the `prooflib` track (phase 1)

The phase 1 account below uses the original engine. See the final section for the
current pin and L0 coverage.

Start 2026-12-14T23:37:02Z, end 2026-12-15T00:41:31Z (1 h 5 min wall; image builds and
decompilation ran alongside the writing). One agent (Claude Opus 5.5), working directly, about 30
iterations (tool runs that changed the plan: build, decompile, check, fix).

## What was built, and why

| Component | What | Lines |
|---|---|---|
| `images/bzip2-prooflib/Dockerfile` | `afe-bzip2-prooflib:dev`: code-verification v0.4.0 (`72cffaef`) with Arm64, ProofLib and VDec built, read-only in `/opt/code-verification`; rust-obj2lean, arm64-decompile, bv-smt (rustc 1.98.1, the repo's pin); Lean 4.35; clang 22.1.8 (official release, SHA-256 checked) and Debian's AArch64 glibc headers | 105 |
| `prooflib/objects/build.sh`, `SHA256SUMS`, `SOURCES.sha256` | compiles the seven objects of libbz2.a with pinned flags and checks their hashes; pins the C sources | 43 + 16 |
| `prooflib/objects/<obj>.toml` (7) | rust-obj2lean configurations: every defined symbol exported | 112 |
| `prooflib/scripts/prooflib.py` | atoms and decompile generators, regeneration check, record check, `init` (decompile.toml from `--inspect`, with C-prototype signatures for external callees), `facts` | 416 |
| `prooflib/check-task.sh`, `verify.sh` | CONTRACT.md §5, including a Lean meta-check of each theorem (axioms, module, atom, level form, oracle) | 134 + 28 |
| `prooflib/scripts/use-image-packages.sh`, `scripts/rebuild.sh` | prepare (links the image's engine), rebuild from scratch outside the image | 19 + 54 |
| `prooflib/AGENTS.md` | levels in ProofLib terms, layout, commands, recipes, pitfalls, the blocker rule | 170 |
| `prooflib/lakefile.lean` | libraries `Bzip2ProofLib` (atoms), `Fn` (`fn/**`), `Bzip2Oracle` (`../oracle` built with Lean 4.35) | 37 |
| generated: `Bzip2ProofLib/Atoms/*.lean` (+ 2 `.bin`) | code and data atoms of the seven objects | 3,391 |
| generated: `fn/<f>/Decomp.lean` (61) | LowIR blocks + kernel-checked byte and lifting certificates | 78,853 (`BZ2_decompress`: 32,676) |
| generated: `fn/<f>/decompile.toml` (61), `results/<f>.toml` (64) | per-function configuration; records | 1,142; 520 |

Hand-written: about 1,100 lines. Generated: about 82,000 lines, 6.1 MB.

Choices, in the order they were forced:

1. **`-fno-inline`.** At `-O2` with the engine's flags clang inlines 22 of the 64 functions (all
   `static` helpers: `bsW`, `makeMaps_e`, `mainSort`, `sendMTFValues`, ...): they have no code of
   their own to verify. `-O2 -fno-inline` gives 63 of 64 their own section and leaves
   `BZ2_hbAssignCodes` byte for byte as in round 0 (`huffman.o` has the same SHA-256). The cost:
   the objects are not what a distribution ships (which inlines), and clang may still change a
   static function's ABI (it drops unused arguments: `mainQSort3` takes 7 registers for 8 C
   parameters). `bz_config_ok` still has no code: clang folds it to the constant 1.
2. **clang 22.1.8, not 23.1.7.** The latest release, 23.1.7, compiles `BZ2_hbAssignCodes`
   differently (it hoists the `alphaSize < 1` test out of the outer loop, as `-O3` did in round
   0), so round 0's proof would not apply. Round 0 used a host snapshot (apt.llvm.org
   `23~++20260403`), which cannot be downloaded any more. 22.1.8 (June 2026, the last 22.x, and
   the LLVM of the engine's pinned rustc 1.98.1) reproduces round 0's `huffman.o` exactly. The
   objects are the same with Debian bookworm's glibc 2.36 headers and Ubuntu 26.04's 2.43.
3. **Explicit headers** (`-nostdlibinc -isystem /usr/aarch64-linux-gnu/include`): without a GCC
   cross toolchain, clang silently took the host's x86-64 `/usr/include` for the AArch64 build
   (and failed on `bits/libc-header-start.h`).
4. **One atoms module per object, one directory per function.** Atoms are shared setup output;
   a function's check builds only its object's atoms and its own blocks.
5. **External callees get their C prototypes' signatures.** The decompiler guesses an external
   callee's arity from the caller's live registers: `fwrite` with 7 arguments, `fgetc` with none,
   `BZ2_bz__AssertH__fail` with a result. Global functions (whose ABI clang cannot change) and
   the C library get the prototype; `fprintf` gets all eight argument registers and no result
   (the decompiler requires a tail call's callee to return what the caller returns, and
   `mainSort` tail-calls `fprintf`). Static callees keep the inferred signature.
6. **The Oracle builds under Lean 4.35** unchanged (32 modules, 10 s): `lean_lib Bzip2Oracle`
   with `srcDir = "../oracle"`. L2 statements can name `Bzip2.Oracle.*` functions directly,
   instead of round 0's copied folds.

## Image

`afe-bzip2-prooflib:dev` (image id `c7e2928499cd`): 7.49 GB, built from scratch in 20 min 19 s
wall (legacy builder, `--memory=12g --memory-swap=12g`; only the base image was cached). Layers:
Debian bookworm-slim 75 MB, apt 407 MB, Rust 626 MB, elan + Lean 4.35 3.15 GB, the
code-verification sources 474 MB, the three Rust tools 204 MB, ProofLib + VDec built 2.14 GB,
clang 22.1.8 (only clang and the llvm-obj* tools) 414 MB. ProofLib's 857 jobs and VDec's 246 ran
under the 12 GB cap with no out-of-memory restart. Three full builds in all (the first with
clang 23.1.7 and a separate chmod layer, 9.13 GB, 20 min 23 s). Problems met while building
it, all fixed in the Dockerfile:
- LLVM 23's `.tar.zst` needs `zstd --long=31` (1 GB window); 22.1.8 ships only `.tar.xz`;
- `lake build` in ProofLib does not build the facets a downstream package needs (`VDec:shared`
  and the roots' `c.o`): with the engine read-only, the first downstream build failed with
  `Permission denied`; a throwaway package that imports them builds them;
- a `chmod -R` in its own layer copied the 2 GB engine (9.13 GB image instead of 7.49 GB);
- the build context: `.dockerignore` keeps the 240 MB `.lake/` out (only `lean-toolchain` is
  needed).

## Levels

| Level | Functions |
|---|---|
| L1 | 1: `BZ2_hbAssignCodes` (round 0; its result is stated as PR #62's folds, not the Oracle function, so L1 until `outerFold` is related to `Bzip2.Oracle.Compress.Huffman.assignCodes`) |
| L0 | 60 |
| none (blocked at L0) | 3: `sendMTFValues`, `generateMTFValues`, `bz_config_ok` |

L0 means: `fn/<f>/Decomp.lean` regenerates from the pinned object and its `<fn>_decompiled`
theorem (`checkFnDecompiled atom MachCFG Hints IR = true`, `decide +kernel` per block, no axioms)
checks: each block's instructions decode from the bytes, and each block's LowIR is its lifting.

Blockers:
- `sendMTFValues` (at `72cffaef`; at `d0650dd` see "Move to code-verification `d0650dd`"
  below): no scalar floating point in the decompiler. `fmov d8, x10` (the constant
  100.0 of a verbosity >= 3 report, hoisted by clang onto the main path) and
  `scvtf/fcvt/fmul/fdiv` are `unsupported leaf instruction`. The ISA model has them; the
  decompiler and VDec's certificate do not. Toolchain work (Rust and Lean, in ProofLib).
- `generateMTFValues`: `cannot materialize32 EntrySp(-320)`: `sub w15, w15, w12` takes the low
  32 bits of a stack address (`j = ryy_j - &(yy[0])`, a pointer difference into a local array).
- `bz_config_ok`: no code (folded by clang).
- `BZ2_blockSort` is at L0 with one block (the `verbosity >= 3` report with a float ratio) lifted
  as unreachable, so its proofs need `s->verbosity < 3`. Same floating-point gap. (This said
  `>= 2` and `< 2` until the move to `d0650dd`: see the corrections below.)
- Downstream: `BZ2_compressBlock` calls `sendMTFValues` and `generateMTFValues`, so its L3 needs
  their specs, which cannot be proved; it can reach L1/L2 with them as hypotheses.

Per function (instructions, LowIR blocks, relocations, calls, data, indirect calls): in each
`results/<f>.toml` `notes`, and `python3 scripts/prooflib.py facts`. No function has GOT
relocations (`-fno-pic`) or veneers (the object has none; a link may add them, which
`AtomVeneersLoaded` covers). Indirect calls (`blr`, through `strm->bzalloc`/`bzfree`): 20 sites
in 5 functions (`BZ2_bzCompressInit` 8, `BZ2_bzCompressEnd` 4, `BZ2_bzDecompressEnd` 4,
`BZ2_decompress` 3, `BZ2_bzDecompressInit` 1), each lifted with a signature the decompiler
infers (no `indirect_sigs` given).

## Check times

Measured in the image (`/usr/bin/time -v`, container capped at 12 GB, engine prebuilt, 32-core
host shared with the running fleet). "Cold": `.lake/` and `objects/build/` deleted first, so the
time includes compiling the object and building its atoms module. Peak RSS is the largest single
process (Lean), not the sum over parallel processes. `verify.sh` result: 64 records, 0 failing
(60 L0, 1 L1, 3 none).

| Check | Wall | CPU (user + sys) | Peak RSS |
|---|---|---|---|
| `check-task.sh BZ2_hbAssignCodes` (cold; L1, round 0's proof) | 11.1 s | 22.5 s | 2.11 GB |
| `check-task.sh mainGtU` (cold; L0, 171 instructions; includes blocksort's atoms) | 15.3 s | 19.1 s | 1.98 GB |
| `check-task.sh mainSort` (L0, 469 instructions, 74 blocks) | 25.1 s | 32.6 s | 1.98 GB |
| `check-task.sh BZ2_decompress` (L0, 4,414 instructions, 8 shards) | 1 min 30 s | 536 s | 2.01 GB |
| the same, one module (before sharding) | 7 min 15 s | 628 s | 6.85 GB |
| `verify.sh -j 4` (all 64 records, cold: no `.lake`, no objects) | 2 min 40 s | 1,143 s | 2.12 GB |

## Bugs found

No bug in bzip2 was found at L0 (L0 says nothing about behaviour). Toolchain bugs and defects,
none of them a soundness problem (each one makes a check fail or a statement unprovable, never
a false theorem):

1. **arm64-decompile: wrong callee signatures from `--inspect`.** It infers an external callee's
   arity from the registers live at the call: `fwrite` with 7 arguments (`size_t fwrite(const
   void*, size_t, size_t, FILE*)` has 4), `fgetc` with 0 (has 1), and `BZ2_bz__AssertH__fail`
   (`void`) with a result. Evidence: `arm64-decompile --inspect` (what `prooflib.py init` reads)
   on the callers (`fwrite` in `BZ2_bzWrite`/`BZ2_bzWriteClose64`, `fgetc` in `myfeof`) and on
   `BZ2_bz__AssertH__fail` itself. A proof against such a signature
   would need a callee spec that no real `fwrite` meets. Workaround: `EXTERN_SIGS` in
   `scripts/prooflib.py`.
2. **arm64-decompile: cold-block heuristic.** `--inspect` suggests `unreachable_blocks` for
   `BZ2_bz__AssertH__fail`'s `fwrite` and `exit` blocks, which run on every call. Taking the
   suggestion would make the function's spec unprovable (the obligation that the block is not
   reached is false). Workaround: `init` drops every suggestion; the one `unreachable_blocks` in
   the tree (`BZ2_blockSort` block 11) was chosen by hand.
3. **arm64-decompile: tail calls need the callee to return what the caller returns.** `mainSort`
   (`void`) ends in a tail call of `fprintf` (`int`): with `fprintf`'s true signature the
   decompiler rejects it (`jump26 ... sym_sigs mismatches (fprintf, 8, 1 ...)`). Workaround:
   `fprintf` = 8 arguments, no result, everywhere; the result is never used in bzip2.
4. **arm64-decompile: sharded output names modules from the repository root.** With `shards`,
   `Decomp.lean` imports `projects.bzip2.prooflib.fn.BZ2_decompress.Decomp.Meta` (the path from
   the nearest ancestor with a lakefile and `.git`, `infer.rs: find_repo_root`), which does not
   exist in a package that is not at the repository root (`unknown module prefix 'projects'`).
   Without `shards` the names come from the configuration. Workaround: `prooflib.py` renames the
   imports after generation.
5. **ProofLib packaging: the prebuilt engine is not enough for a downstream package.** `lake
   build` and `lake build VDec` in ProofLib leave out facets that a package importing them needs
   (`VDec:shared`, the roots' `c.o`); with the engine read-only the first downstream build failed
   with `Permission denied` on `ProofLib/VDec.c.o.export`. Workaround: the image builds a
   throwaway package that imports them.
6. **rust-obj2lean needs `rustc` and `cargo` on the PATH** even for a C-only configuration
   (`untrusted_driver/mod.rs`, `Toolchain::new` bails out without them); the image puts them
   there.
7. **Documentation**: the tools README points to `tools/dev` (`lean-ide`, `arm64-dev`,
   `spec-coverage`), and the top README to zlib and jemalloc case studies, none of which is in
   the public repository.
8. **Our own, fixed before use**: the round-0 `build.sh` took the host's x86-64 `/usr/include`
   for the AArch64 build when no cross GCC is installed (any header-dependent code would differ
   or fail); the first Dockerfile could not unpack LLVM 23's `.tar.zst` (window too large) and
   duplicated 2 GB in a chmod layer.

Not bugs, but they cost time: `BZ2_decompress` in one module checks in 7 min 15 s with a 6.9 GB
peak (`shards = 8`: 1 min 30 s, 2.0 GB); a minor clang release changes round 0's bytes.

## Toolchain maturity (for toolchains.md)

- **Pinned**: google-deepmind/code-verification `72cffaefbd014bdc9dea1765251eb851cf02914a` = tag
  v0.4.0, the latest (2026-12-09); Lean 4.35.0 (current: 4.37.0, released 2026-12-14: two
  minor versions behind; the bzip2 project is on 4.36); rustc 1.98.1; clang 22.1.8 (current
  23.1.7).
- **Upstream activity**: the repository was created 2026-10-26; it has 5 commits, each an
  "Export from internal repository" code drop (the last three on 2026-11-19, 12-04, 12-09),
  4 tags (v0.1.0 to v0.4.0, 2026-12-07..09), 2 contributors, 9 issues/PRs (2 open; the issues
  are rust-obj2lean ELF-handling bugs and questions). Development happens internally; the
  public repository is a mirror.
- **License**: Apache-2.0 for the engine (per-file headers), with MIT and AGPL-3.0 third-party
  parts (libsignal case study); GitHub reports `NOASSERTION` because LICENSE lists several.
- **Size**: ProofLib about 396,000 lines with Iris vendored; trusted Arm64 semantics about
  14,000 lines; the decompiler 105,000 lines of Rust.
- **Documentation**: good engine-level guides written for agents (`AGENT_MEMORY.md`,
  `COOKBOOK.md`, per-tool READMEs), but they describe the internal repository: the tools
  README's developer tools (`tools/dev`: `lean-ide`, `arm64-dev` disassembler, `spec-coverage`)
  are not in the public tree, and the README's zlib/jemalloc case studies are absent. No C
  library walkthrough except `VerifiedLibraries/Musl`.
- **Patches we carry**: none. Workarounds in our scripts: signatures for external callees,
  dropping the inspector's cold-block suggestion, the warm-up package in the image.
- **Tool crashes and hangs**: none. Decompiler errors are precise (instruction word and
  offset, or the value it cannot materialize) but say nothing about the C.
- **Decompiler limits met**: no scalar floating point (`fmov` GPR to FP, `scvtf`, `ucvtf`,
  `fcvt`, `fmul`, `fdiv`); no 32-bit view of a stack address; its `--inspect` cold-block
  heuristic marks blocks unreachable that always run (`BZ2_bz__AssertH__fail`'s `fwrite` and
  `exit`); external callee arities guessed from liveness are wrong (above).
- **Errors readable to an agent**: Lake's errors when the read-only engine lacks a facet
  (`Permission denied` on a `.c.o.export`) do not say what is missing.
- **Robustness**: a compiler minor-version bump (22.1.8 to 23.1.7) already changes round 0's
  function; `-O3` does too (round 0). Every proof is tied to the pinned bytes.

## C-feature matrix row (`prooflib`, at L0)

| structs | arrays in structs | function pointers | goto | switch fall-through | varargs | malloc/free | FILE* | 64-bit / signed overflow | casts | floating point |
|---|---|---|---|---|---|---|---|---|---|---|
| ingested (byte offsets) | ingested | ingested: `blr`, signature inferred | ingested (machine CFG) | ingested (no jump tables: `-fno-jump-tables`) | calls ingested (fprintf: 8 registers, no result) | external calls | external calls, opaque pointers | machine arithmetic, no UB to model | free | **not supported** (sendMTFValues blocked, blockSort block dead) |

At L0 the machine code has no C features left: the matrix only says what the decompiler accepts.
What each costs in a proof is for the fleet to measure.

## Unfinished / to decide

Unfinished:
- Nothing above L0 beyond round 0 (as asked). `BZ2_hbAssignCodes` stays L1: round 0 states its
  result as PR #62's folds; L2 needs a lemma that they equal
  `Bzip2.Oracle.Compress.Huffman.assignCodes` (the Oracle now builds in this package, so the
  lemma is a function task).
- The three blocked functions need toolchain work (floating point in the decompiler and VDec;
  a 32-bit view of a stack address). Under the stop rule no function task may do it.

To decide (the user):
1. **clang 22.1.8 instead of the latest 23.1.7**, to keep round 0's proof. With 23.1.7 round 0's
   `BZ2_hbAssignCodes` must be re-proved (its bytes change).
2. **`-fno-inline`**: the verified objects are not what a distribution's `-O2` build ships, but
   without it 22 functions have no code. Other tracks compiling C should know the choice.
3. **`level = "none"` with `blocked`** for a function that does not reach L0: the contract's
   level set has no name for it; align it across tracks.
4. **`BZ2_blockSort`'s dead block**: its L0 is for the code with block 11 (verbosity >= 3
   report; corrected from `>= 2`, below) pruned; every proof about it carries `verbosity < 3`.
   Accept as L0, or count it as
   blocked until the decompiler lifts floating point.
5. **L4** cannot be one kernel check here: the `Oracle ⊑ Spec` theorems live in `../proofs/`
   (Lean 4.36 + Mathlib), which a Lean 4.35 package cannot import. As AGENTS.md says, the chain
   is by name (the record's `notes` names the `Oracle ⊑ Spec` theorem). Accept, or ask for a
   ProofLib port to 4.36 (toolchain work). (Upstream moved to 4.36 in `d0650dd`, and the track
   with it, below; Mathlib, which this package does not require, still keeps `../proofs` out.)
6. **Image size**: 7.49 GB, mostly the Lean toolchain (3.15 GB) and the built engine (2.14 GB).

## Move to code-verification `d0650dd` (Lean 4.36)

Task `bzip2/toolchain/prooflib-upgrade`, epoch 3 (the attempt before it did not start: the
fleet's prepare still ran the old `use-image-packages.sh`, which checks the pin). Start
2026-12-18T14:31:03Z, end 2026-12-18T15:11:41Z (41 min wall, the last check included), one
agent (Claude Opus 5.5), in the image `afe-bzip2-prooflib:cv-d0650dd`
(`images/bzip2-prooflib/Dockerfile` on master, built by hand beforehand).

**The pin.** code-verification `d0650dd3a2ec5f02e3fb75f21ecaca0e26ebc979` (upstream,
2026-12-17), taken from our fork autoformalize-everything/code-verification, branch `afe`
(upstream's commit, nothing of ours yet); Lean 4.36.0, the version of the Oracle, Spec and proofs
and of the trial's other Lean tracks. clang 22.1.8 and the seven objects are unchanged
(`objects/build.sh`: all seven match `objects/SHA256SUMS`).

**What changed upstream, as it reached this track.**
- Lean 4.35 to 4.36, and the engine split into layered Lake packages: `asm-core`, `arm64`,
  `prooflib-core` and `prooflib-arm64` (with the opt-in `VDec` library). Module names stayed
  (`ProofLib.VDec.V2.Sound`, ...), but `prooflib-core` and `prooflib-arm64` both build modules
  under `ProofLib/`, so `lake env lean <file>` (one `LEAN_PATH`) looks for `ProofLib.olean` in the
  wrong package and fails; `lake lean <file>` works.
- `rust-obj2lean` became `elf2lean`, with the same options. The atoms it writes have the same
  bodies (bytes, relocations, names). Its trusted part hashes differently (`trusted_common`,
  `trusted_extractor`: sha256 `9c1a9d25...` at `72cffaef`, `900107d5...` now), and its module doc
  gives the configuration's path relative to the engine's checkout (absolute in the image).
- The statements' vocabulary kept its names and definitions (`AbiCallOk`, `FnSpecAt`, `CallSpec`,
  `CodeAtomLoaded`, `checkFnDecompiled`, the `liftFn_abiCallOk_decompiled*` bridges). Under it,
  `ExecAt` now joins the old strict anchor with two that tolerate out-of-memory, and `Reaches`,
  `ptsTo`, ... are AArch64 instances of new generic definitions. The bridges' side conditions
  default to `decide +kernel` and `v2_chk_spec`, and there are new `_mod16` bridges. Details:
  `prooflib/AGENTS.md`, "Moving to `d0650dd`".
- The `i*` proof-mode tactics are deprecated (since 2026-12-10) for the `ipm <verb>` language;
  they still elaborate, with a warning each.
- Files moved and grew (the WP lemmas to `VDec/V2/WPGeneric.lean`, `ExecAt`'s body to
  `Core/ModelCore.lean`, ...), so every engine `file:line` a record cited had moved.
  `VDec/V2/AGENT_MEMORY.md` is gone, though other guides still cite it (`VDec/V2/README.md` is the
  one-page entry now). Most Musl proofs are now ProofLib V4, `Memset.lean` (round 0's model)
  among them, so they show contracts rather than tactics for this V2 track. Not all moved:
  `Exit.lean` still uses `sym_stack_alloc`, `sym_steps` and `sym_call` on `Reaches`, like several
  other start-up and exit proofs, and remains the current example of the symbolic-execution route
  that `BZ2_bz__AssertH__fail`'s proof follows.
- The decompiler lifts some scalar floating point (`fmov d8, x10`; `scvtf` and `ucvtf` from a `w`
  register), not yet `scvtf s1, s1` or `fdiv`, and spreads `BZ2_decompress`'s blocks differently
  over its 8 shards.

**What had to change here.**
- `lean-toolchain` (the engine's), `lakefile.lean` (requires `«prooflib-arm64»` from
  `vendor/code-verification/arm64-semantics/ProofLib/Arm64`; the Oracle now builds with its own
  Lean), `lake-manifest.json` (four path packages); `scripts/use-image-packages.sh` and
  `scripts/rebuild.sh` (the pin, the fork, the packages, `elf2lean`).
- `scripts/prooflib.py`: `elf2lean` for the atoms, and the configuration's path in their module
  doc written from the repository root (provenance only: regen-check compares the files without
  the module doc, as before).
- `check-task.sh`: the theorem meta-check elaborates with `lake lean` instead of `lake env lean`.
  It checks the same things with the same axiom allow-list: the engine's axioms did not change
  (every theorem still rests on `propext`, `Classical.choice` and `Quot.sound` only). It still
  fails a wrong atom, a missing oracle, an unknown theorem and a conclusion that is not
  `AbiCallOk`/`FnSpecAt` (each tried, then restored).
- Regenerated: the seven atoms modules (only their provenance lines changed) and all 61
  `Decomp.lean`: the same except `BZ2_decompress`'s `Decomp/` (the same blocks, other shard
  boundaries). regen-check still fails on a changed byte in a `Decomp.lean` or an atoms module
  and on a missing shard (tried, then restored).
- The original proof bodies built against the new API. Review identified a semantic change in
  the contracts for external calls and indirect callbacks. The strict compatibility proofs
  described below preserve the original callee hypotheses and caller guarantees.
- Records: engine citations moved to their new files and lines; `sendMTFValues`' and
  `generateMTFValues`' `blocked` describe the new decompiler; `BZ2_blockSort`'s note corrected
  (below); "this Lean 4.35 package" now says what still keeps `../proofs` out: Mathlib.
- Docs: `AGENTS.md` (pin, fork, Lean, guides, `lake lean`, the recipes in `ipm` syntax, `elf2lean
  layout`, "Moving to `d0650dd`"), `README.md` (a note on the move), comments.

**The blocked records with the new decompiler** (each rerun with `arm64-decompile`; none is
unblocked):
- `sendMTFValues`: gets past the hoisted `fmov d8, x10` (+0x164) and the report's first
  conversion, `scvtf s0, w26` (+0x268), and stops at `scvtf s1, s1` (+0x280, `unsupported leaf
  instruction at +0x280: 0x5e21d821`) in the verbosity >= 3 report. Pruning that block
  (`--unreachable-block 28`) gets past it and then fails with `32-bit load from private slot 2
  expected i32, got Some(SavedD(0))`. For bzip2/toolchain/prooflib-decompiler.
- `generateMTFValues`: still `cannot materialize32 EntrySp(-320)`, with or without
  `--allocas 0:256`.
- `BZ2_blockSort` (L0 with block 11 pruned): unpruned, it lifts `ucvtf s1, w21` and
  `scvtf s0, w2` and stops at `fdiv s0, s0, s1` (+0x148).
- `bz_config_ok`: no code, as before.

**Corrections to the phase-1 text above.** Block 11 of `BZ2_blockSort` is the `verbosity >= 3`
report (blocksort.c:1069-1074, entered from `cmp w23, #0x3; b.ge` at +0x9c..+0xa0), not the
`>= 2` one (the block at +0x15c, without floating point): its proofs need `s->verbosity < 3`.
`sendMTFValues`' `fmov d8, x10` is at +0x164, not +0x168, and `generateMTFValues`' pointer
difference is compress.c:205, not 162.

**Times** (in the image, container quota 8 CPUs, on a 64-core host shared with the fleet; engine
prebuilt):

| Check | Wall | CPU (user + sys) | Peak RSS |
|---|---|---|---|
| `verify.sh -j 4` (cold: no `.lake`, no objects) | 3 min 35 s | 1,322 s | 2.70 GB |
| `lake build Fn` (every module under `fn/`) | 2 min 57 s | 1,110 s (user) | 2.70 GB |
| `check-task.sh BZ2_hbAssignCodes` (L4) | 8.5 s | | 2.27 GB |
| regen-check of the 61 functions with a `Decomp.lean` | 6.4 s | | |

`verify.sh`: 64 records, 0 failing, each at the level it had (6 L4, 1 L3, 4 L1, 50 L0, 3 none).
`lake build Fn` prints 1,439 warnings, nearly all the deprecated `i*` syntax of the committed
proofs; porting them to `ipm` is left to whoever next edits each proof. The built engine takes
2.4 GB (`/opt/code-verification`).

**Review rounds.** Two review rounds followed. Both were answered with documentation and comment
changes only: no proof, statement, check or generated file changed. The first round's changes
corrected the proof instructions: the `ipm` recipes in `AGENTS.md`, `BZ2_blockSort`'s
`decompile.toml` comment, and the wording on what carried over. The second corrected the Musl
examples: not all of them moved to V4, and `Exit.lean` still shows the `sym_*` route. It also
corrected one engine path in `BZ2_bz__AssertH__fail`'s record (`infer.rs` is in `src/`, not
`fn_lift/`). That round started at 2026-12-18T15:37Z and took about 15 minutes, including a full
rerun of the task's check (`verify.sh -j 4`, then regen-check of the 61 functions). The rerun
took 3 min 39 s wall and 1,312 s CPU, with a 2.70 GB peak; all 64 records passed at their levels.

The next review round checked `FnSpecAt` at the level of its execution anchors. At `72cffaef`,
the continuation and result of `WpAt` both used strict execution. At `d0650dd`, both use the
conjunction of strict, OOM-tolerant total and OOM-tolerant partial execution. Projecting the
strict result alone still requires a continuation for all three anchors.

The compatibility proofs in `prooflib/Bzip2ProofLib/StrictExec.lean` mint the engine's persistent
strict-mode token from the strict machine interpretation. The token rules out the machine
premises of the two OOM-tolerant anchors. `StrictABI.lean` uses these facts to supply the callee
and return continuations in the current proof and recover the original strict contract. Both
Huffman-length theorems, `myfeof_safe` and `bz__AssertH__fail_safe` take the original strict callee
contracts. The four `bzfree` contracts in `bzCompressEnd_refines` use the same conversion inside
`closePre`. The acceptance check recognizes `StrictAbiCallOk` at the head of a theorem conclusion
and applies the existing atom, Oracle, level and axiom checks.

The strict-contract follow-up took about 14 minutes, including verification in the prebuilt
image. The reviewer command printed `verify: 64 records, 0 failing`. Standalone regeneration
passed for all 61 functions with generated blocks. The two MTF failures and the unpruned
`BZ2_blockSort` failure reproduced at the documented instructions.

The L3 recipe follow-up took about four minutes. The example in `prooflib/AGENTS.md` uses the
recorded `myfeof_safe` theorem to derive `StrictFnSpecAt`, then supplies the V2 call contract
in `strictMode ∗ ctx`. The example extracted from the guide passed `lake lean` in the image.
The reviewer command passed all 64 record checks and all 61 standalone regeneration checks.

## Move to code-verification `48b00ab3`

Task `bzip2/toolchain/prooflib-decompiler` added the V2 support in the fork's `afe` branch
in [code-verification#2](https://github.com/autoformalize-everything/code-verification/pull/2).
It certifies scalar single- and double-precision conversions and arithmetic through Arm64's
ISA semantics. It models low-word reads of stack addresses and private spills, including
saved D-register slots. Variadic calls and tail calls can carry prepared FP arguments across
sites and control-flow edges, with undefined values in slots that a site does not prepare.

Task `bzip2/toolchain/prooflib-engine-fp` moved the track to
`48b00ab3053da848c7e93f90d643757b3cb93936` using the prebuilt
`afe-bzip2-prooflib:cv-48b00ab` image. Lean is still 4.36 and all seven objects match
`objects/SHA256SUMS`. The Lake manifest uses local path dependencies. Regenerating the seven
atoms and all 61 existing decompilations produced byte-for-byte identical files. The other 62
records kept their levels, and all L1+ theorem statements carry over.

- `sendMTFValues` reaches L0 with 184 blocks. Its report (`compress.c:302-306`) passes the
  computed double to `fprintf` in V0. `prooflib.py init` keeps the inferred FP count when
  writing `fprintf = [8, 0, 1, 0]`. The only extra setting is `shards = 8` for parallel
  certificate checking.
- `generateMTFValues` reaches L0 with 31 blocks from the configuration `init` writes. A
  low-word read of the stack address supports the pointer difference into `yy`
  (`compress.c:122`, `compress.c:205`).
- A scratch `BZ2_blockSort` configuration with block 11 restored and `fprintf = [8, 0, 1, 0]`
  generated a kernel-checked certificate, including the ratio report (`blocksort.c:1069-1074`).
  The committed certificate still prunes block 11. Removing the pruning is a function follow-up.
- `BZ2_bz__AssertH__fail` still uses symbolic execution for its L1 proof. The front end
  continues to prune its `fwrite` and `exit` blocks. `bz_config_ok` is the sole target below
  L0 because clang emits no code atom for it.

`verify.sh -j 4` reported `verify: 64 records, 0 failing`. The standalone `regen-check` loop
then passed for all 63 functions with generated decompilations.
