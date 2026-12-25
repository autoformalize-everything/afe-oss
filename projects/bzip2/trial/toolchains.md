# Toolchain maturity scorecards

One section per track, updated as the trial goes. "?" is not yet known. Round 0 facts come from
each experiment's README.

## C-feature matrix

How each track handled a C feature when a function first needed it:
- **ok:** handled with no extra work;
- **work:** handled after extra work: setup work (logged in `interventions.toml`), or an agent's
  own lemma or rule (said in the cell);
- **assumed:** the track cannot prove it, so the proof takes it as a precondition;
- **no:** not handled, with a bug or blocker id;
- **–:** not reached yet.

| Feature | First needed in | bridge | leanmlir | prooflib | vst | refinedc |
|---|---|---|---|---|---|---|
| Arrays of `Int32`/`UChar`, loops | M1 | ok | work (hand transcription) | ok | ok | ok |
| Structs, fields through pointers (`EState`, `DState`) | M2 | ok | ok | ok | ok | ok |
| Arrays inside structs | M2 (`inUse[256]`) | ok | ok | ok | ok | ok |
| Calls to proved functions | M2 (`bsPutUInt32` → `bsW`) | – | – | – | – | – |
| `switch` | M2 (`add_pair_to_block`) | ok | ok | ok | ok | ok |
| Initialised global tables (`BZ2_crc32Table`) | M2 (`add_pair_to_block`) | ok (contents proved by `decide`) | assumed (no initializers in the semantics) | ok (the object's data bytes proved by `decide +kernel`) | ok (`clightgen`'s initializer proved by `vm_compute`) | assumed (owned as a precondition) |
| Unsigned wrap-around (`blockCRC << 8`) | M2 (`add_pair_to_block`) | ok | ok | ok | ok | work (RefinedC's `<<` rule forbids wrap; the agent proved a wrapping rule from Caesium, `apb_shl.v`) |
| String literals, pointers to read-only data | M1 (`BZ2_bzlibVersion`) | ok | ok (the address only: no initializers, so not the string's bytes) | ok | ok | no (not translated; Caesium has no read-only memory) |
| Assertion failure path: varargs `fprintf`, `exit` | M1 (`BZ2_bz__AssertH__fail`) | ok (`exit` ends the run, `Stop.exit 3`; `fprintf` a hypothesis) | no (every call returns: nothing models `noreturn`) | ok (`exit`'s contract has postcondition `False`; `fprintf`, `fwrite` hypotheses) | no (Clight has no step for a variadic call, so no VST rule can cover it) | no (string literals; behind them the variadic call crashes the frontend) |
| Same-named locals in nested blocks (`UPHEAP`/`DOWNHEAP` expanded 4 times) | M1 (`BZ2_hbMakeCodeLengths`) | ok | ok | ok | ok | no (the frontend hoists locals by printed name: "Variable name collision") |
| Assignment inside an expression (`a = b = c`) | M1 (`BZ2_hbMakeCodeLengths`) | ok | ok | ok | ok | no ("Forbidden: nested assignment") |
| Out-of-range conversion to an unsigned type | M1 (`len[i-1] = j`) | ok | ok | ok | – | no (Caesium's cast is stuck there: a proof must show the value fits) |
| Recursion-free explicit stacks, large locals | M3/M4 | – | – | – | – | – |
| `goto` | M4 (`mainSort`), M6 | – | – | – | no (Floyd's only `goto` rule, `semax_goto`, has precondition `FF`, so a reachable `goto` has no proof; 6 functions stay at L0. Setup task `bzip2/toolchain/vst-goto` found that no rule can help: VST's `semax_body` is false for such a function, `vst/goto/README.md`) | – |
| Resumable state machine (`switch` into loops, 85 `goto`s) | M6 (`BZ2_decompress`) | – | – | – | no (as `goto`: its 39 `RETURN(…)`s are `goto save_state_and_return`) | – |
| Function pointers (`bzalloc`, `bzfree`) | M7 | – | – | – | – | – |
| `malloc`/`free` | M7 | – | – | – | – | – |
| `FILE*`, stdio | M8 | – | – | – | – | – |

## bridge: LLVM-IR lifter to Lean

| | |
|---|---|
| Pinned versions | Lean 4.36; clang and `opt` versions recorded by `lift_llvm.py --check` |
| Upstream | ours: no upstream, no outside users |
| License | ours |
| Translator in the trusted base | `tools/lift_llvm.py` and `Bzip2/Bridge/Semantics.lean`, written for #62 |
| Patches carried | – |
| Known gaps | Bounds are per allocation (`alloca`, `malloc`, global). A pointer can cross the end of an array member inside a struct while staying in the allocation. C11 6.5.6p8 is stricter. The bridge permits `null + 0`. The 64 lifted functions use neither `inttoptr` nor relational pointer comparisons nor `llvm.memcpy`. The rule tests exercise these separately. |
| Memory model (M1) | Stack and heap allocations start with no defined bits. Integer and floating representations carry bit masks through loads, stores and copies. Bitwise operations, casts of the representation and shifts propagate individual bits. A known zero in `and` or one in `or` defines that bit. A phi or `select` preserves the chosen mask. Arithmetic and comparisons lose the entire mask on a partial input. Defined bits that force overflow still cause UB. **Quirks:** named, opt-in definitions of specific UB (`Bzip2/Bridge/Quirks.lean`): one `Bool` field of `Quirks` each, all off in `Quirks.strict`, the default of `Env.quirks`. The one quirk is `cmpDeadPtr`: `==` and `!=` on a pointer into a dead object compare addresses (C11 6.2.4p2; the owner check of `bzlib.c:414`, `474`, `815`, `868`), and other uses apart from copying stay UB. A theorem without a quirk in its statement is about strict C and holds for every `E.quirks`; one under a quirk has `E.quirks.<name> = true` as its hypothesis, and its record lists it (`quirks`), which `check_task.py` enforces in both directions. A heap block carries its allocator-chosen address. `Libc.mallocAt` checks the placement guarantees against live objects before allocating, so a new block can take a dead one's address. **Stack bounds.** `Env.stack` budgets the model's live stack objects (default 8 MiB). An over-budget `alloca` stops with `Stop.stack`. With room in the address space (`Placement.Room`), the default `Placement.reuse` places a new stack object above the live objects and can reuse a returned frame's address. Each L1+ theorem takes `StackRoom E m X`. The `_stack` theorem excludes `Stop.stack` on all inputs and restores live stack objects on return. A caller assumes `Env.CallsFit` with each callee's bound and needs its own frame plus the maximum. External calls and user callbacks are assumed to need zero bytes. Of eleven proved bounds, ten are zero and `BZ2_hbMakeCodeLengths` needs 5216 bytes. The bridge README lists all 64 functions. |
| Where defined bits are required | Conditions, addresses, divisors, shift amounts, called pointers, external arguments (including callbacks) and public results. The differential test checks both status values, lengths and returned buffer prefixes. Ignored results of `ungetc` and `fprintf` may remain undefined. |
| Pointers (M1) | Arithmetic stays within the live allocation through one past. Ordering and subtraction require one object (C11 6.5.6, 6.5.8). `ptrtoint` remembers the object even across an intact store and load. Equality can compare any usable pointers. Heap and stack objects record their addresses. For an object without a recorded address, `E.addr` chooses a base above all preceding objects. The bump layout reserves `16 * (size / 16 + 1)` bytes per object with integer division. Placements keep a gap between live objects to exclude C11 6.5.9p6 adjacency. `Libc.malloc` uses the bump layout, and `Libc.mallocAt` permits reuse. After free or stack return, pointers to the object can only be copied (C11 6.2.4p2). Enabling `cmpDeadPtr` also permits `==` and `!=`. |
| Stricter than C or LLVM (M1) | The bridge stops immediately on poison from flagged overflow and oversized shifts. It checks `getelementptr` even without `inbounds` and requires a defined `select` condition. `inttoptr` never recovers provenance from an exposed address. A stored pointer needs all eight matching fragments in order. Even one fragment can only be copied. A changed pointer can be copied but any other use is UB. |
| What it found in bzip2 (M1) | One UB, and C11 has it too (`bugs.toml`, `bzip2-owner-check-dangling-pointer`). The check `s->strm != strm` (`bzlib.c:414`, `474`, `815`, `868`) compares a pointer to a dead object when a copied stream outlives the original (C11 6.2.4p2, J.2). The `BZ2_bzCompressEnd` record now requires a usable owner, with the stopping run in `fn/BZ2_bzCompressEnd/Example.lean:73`. The quirk `cmpDeadPtr` defines that comparison, and the record's theorems under it say what `BZ2_bzCompressEnd` does for a dead owner at another address (`BZ_PARAM_ERROR`) and at the stream's (the check passes and it frees the state). No new stop comes from a rule that is stricter than C, and the five differential inputs run with no UB. The sentinel loop in `blocksort.c:254-257` needs no special case. It can reach a word beyond the prefix cleared at lines 243–244, each set or clear defines one bit, and the scans stop before an undefined bit determines a branch. The compressed streams match C and all five round trips return fully defined bytes. |
| Proof and test changes (M1) | All 11 proofs retain their levels (3 L1, 2 L3, 6 L4). The records for `BZ2_bzCompressEnd`, `BZ2_bz__AssertH__fail` and `myfeof` cite checked runs that meet the previous hypotheses and now stop on unusable pointers. The three local arrays in `BZ2_hbMakeCodeLengths` use `Option Nat` to distinguish unwritten words. The lifter regenerates the functions, globals and linked library. `verify.sh` checks them and runs `tests/Rules.lean`, `tests/DeadOwner.lean` (the owner check of `bugs.toml`, on four functions) and the differential test. |
| Resources (round 0) | ? |

## leanmlir: Lean-MLIR (SLLVM)

| | |
|---|---|
| Pinned versions | lean-mlir `b8c4a7713` (= upstream `main` HEAD) with our port to Lean v4.36.0 and Mathlib v4.36.0 (the project's; prebuilt Mathlib from `afe-bzip2-lean:dev`), replacing upstream's `nightly-2025-12-01`; clang/opt 19.1.7 recorded by `import_c.py --check` |
| Upstream | **inactive since 2026-07-28** (last push; 75 commits in the 7 months before, mostly one author); SLLVM unchanged since 2025-10-22; no newer toolchain branch than 2025-12-03; no CONTRIBUTING file or AI policy; CODEOWNERS for `LeanMLIR/`: alexkeizer |
| License | Apache-2.0 (`LICENSE`; GitHub API says NOASSERTION) |
| Global initializers (probe) | **None in the semantics**: `ir.ll` declares a table such as `BZ2_crc32Table` as an external global, so its contents are a hypothesis of every proof that reads it (`add_pair_to_block`'s `hTab`). The track cannot discharge it; at L3 it moves up to the callers and ends up as an assumption about the whole compressor, sound only by the bridge's proof of the table. Every global table (`BZ2_rNums`, the CRC table in decompression) will do the same |
| Simplifier gaps (probe) | `CFG.lean`'s `sllvm_denote` does not unfold `select` or `xor`; `add_pair_to_block` does it locally, and memory lemmas are repeated per function (follow-ups of #143) |
| Calls that do not return (M1) | **No `noreturn`**: an Env call returns a value or is UB, so `BZ2_bz__AssertH__fail`, whose last act is `exit(3)`, runs on past it into `unreachable`, which is UB. It stays at L0; callers can still assume its spec |
| Lag | **None against the project, but ours to carry**: upstream is on `nightly-2025-12-01` (~10 Lean minor versions behind) and inactive, so every future Lean/Mathlib bump of the repo needs our patches 0005-0006 redone or extended. The port (setup/leanmlir.md, "Lean 4.36 port") took ~1 h; most of the breakage was one Lean 4.36 default (`backward.isDefEq.respectTransparency`), turned back off in the lakefiles. The Oracle, Spec and Proofs are imported (L2 without copies; L4 unblocked) |
| Translator in the trusted base | `leanmlir/tools/import_c.py` (clang-19 IR to SLLVM CFG) and `Bzip2LeanMLIR/CFG.lean`, written in setup |
| Patches carried | 6 (1 773 patch lines, `leanmlir/patches/`): 0001-0004 (515 lines; the `store` fix, round 0's scf types, pointers in memory), 0005 build files for v4.36 and the subset only (488 lines, mostly the two Lake manifests), 0006 the port (770 lines: 42+/36- lines of fixes in 13 files, the rest 190 lines of `ScfFunctor` examples moved, unported, to a module the track does not build); none upstream |
| Bugs found | `sllvm-store-or` |
| Known gaps | SLLVM has no CFG, calls, globals or pointer casts (added by our layer and patch 0004); `alloca` zero-fills; storing poison is UB |
| Resources | image 11.4 GB (incl. 10.5 GB copied from `afe-bzip2-lean:dev`), 3 min 11 s build (prebuilt Mathlib; was 13.3 GB, 2 h 09 min on the nightly); full `verify.sh` 15 min 23 s, 4.1 GB peak (was 20 min 18 s); `BZ2_decompress.Program` 6 min, 4.3 GB (nightly) |

## prooflib: DeepMind code-verification (AArch64)

| | |
|---|---|
| Pinned versions | code-verification `48b00ab3053da848c7e93f90d643757b3cb93936` from our fork autoformalize-everything/code-verification (branch `afe`), Lean 4.36, the project's version |
| Cost of the lag (probe) | No Lean lag since `d0650dd`: the Oracle builds here with its own Lean, 4.36. Mathlib remains: the package does not require it (the image holds none), so `../proofs` still cannot be imported, L4 is linked to the Spec by name, never checked in one environment, and a function whose proof needs an Oracle lemma ports it: `bsW` ported `Writer.writeBits_spec` (then to 4.35, without Mathlib) and reached a private Oracle function through an elaborator. The cost grows with how much Oracle theory a function needs. The move to 4.36 added compatibility proofs for the existing strict-only callee contracts (setup/prooflib.md) |
| Upstream | ? |
| License | Apache-2.0 |
| Translator in the trusted base | Sail-derived ISA semantics, `elf2lean` exporter (`rust-obj2lean` until `d0650dd`); the decompiler is untrusted (its output is checked) |
| Patches carried | One engine change on the fork, [code-verification#2](https://github.com/autoformalize-everything/code-verification/pull/2), adds V2 scalar FP, stack-address word reads and FP argument handling for variadic calls |
| Floating point and varargs (M5) | `sendMTFValues` reaches L0 with its scalar single- and double-precision verbosity report. The `fprintf` signature `[8, 0, 1, 0]` carries the computed double in V0. `BZ2_blockSort` can lift its ratio report with the same signature. The committed certificate still prunes that block. |
| Stack addresses (M5) | `generateMTFValues` reaches L0. V2 supplies the low 32 bits of a stack address for the local-array pointer difference. |
| Known gaps | AArch64 only. V2 rejects scalar FP16. A symbolic stack address outside the allocas can still fail as the count of a 64-bit variable shift or rotate. The front end still prunes the `fwrite` and `exit` blocks of `BZ2_bz__AssertH__fail`. Proofs depend on the exact object bytes. |
| Resources (round 0) | project rebuild 7.7 s; Rust tools build 28.6 s, peak 1.9 GB |

## vst: VST on Clight

| | |
|---|---|
| Pinned versions | VST 2.17, CompCert 3.18, Rocq 9.1.1 |
| Upstream | ? |
| License | ? (VST and CompCert to check: CompCert is not all under an open-source license) |
| Translator in the trusted base | `clightgen` (CompCert's front end, unverified up to Clight) |
| Patches carried | 0 |
| Variadic calls (M1) | **Not verifiable**: Clight's `step_call` evaluates arguments against the declared parameters only, so a call with extra arguments (`fprintf(stderr, fmt, errcode, ...)`) has no step, and Floyd's call rule fails its typecheck (`wrong_signature`). `BZ2_bz__AssertH__fail` stays at L0. A fix needs a Clight semantics for variadic arguments and a new soundness proof, not a rule. M8's stdio layer will meet it again |
| `goto` | **Not verifiable**: Floyd's rule is `semax_goto: semax Delta FF (Sgoto l) P` (`VST/floyd/SeparationLogicAsLogic.v:264`), and `semax_Sgoto_inv` (`:851`) shows every proof of a `goto` needs a precondition that entails `FF`: the logic has no assertions for labels. Six functions reach a `goto` and stay at L0: `BZ2_decompress` (39 `RETURN`s), `unRLE_obuf_to_output_FAST` (5; a 1-byte decompression reaches two of them, #178), `BZ2_bzCompress`, `BZ2_bzBuffToBuffCompress`, `BZ2_bzBuffToBuffDecompress` (2 each) and `mainSort` (1, `blocksort.c:854`). Their callees are unaffected. No rule for labels can fix this. VST's triple must hold inside any running function (`VST/veric/semax.v:523`), and in one without the label a `goto` is stuck (`VST/veric/Clight_core.v:273`). So `semax_body` itself is false for a function and spec under which a `goto` is reached: setup task `bzip2/toolchain/vst-goto` proved it in Rocq for a function with one `goto` (`vst/goto/README.md`) |
| Known gaps | spec is a Rocq copy of the Oracle |
| Resources (round 0) | image 3.0 GB, ~20 min to build; check ~10 s of `coqc`, ~19 s wall |

## refinedc: RefinedC

| | |
|---|---|
| Pinned versions | RefinedC `e52b77f` (a commit from the day of round 0), Rocq 9.3, dune 3.23.1 |
| Upstream | moves fast; needed a dune pin to build its pinned Cerberus |
| License | ? |
| Translator in the trusted base | Cerberus front end + `ail_to_coq.ml` (~1,600 lines OCaml); Caesium semantics (~6,600 lines Rocq) |
| Typing-rule gaps (probe) | `<<` on unsigned ints requires the result to fit, so wrap-around (defined C) fails; `add_pair_to_block` proved a wrapping rule from Caesium (`apb_shl.v`), not trusted. String literals are not translated at all ("Not implemented: expr str"), which stops `BZ2_bzlibVersion` and the assertion path |
| Patches carried | 0 |
| Known gaps | spec is a Rocq copy of the Oracle; the C carries annotations (`check_source.py` allows nothing else) |
| Resources (round 0) | image 4.6 GB; check ~14 s |
| Silent non-termination (M1) | The automation's `simpl` can unfold spec functions over fixed index ranges without bound: `refinedc check` ran 3.5 h on `BZ2_hbCreateDecodeTables` with no error, until killed. The agent found the cause only by stepping Lithium by hand. Workaround: `Global Opaque` and sealed definitions (AGENTS.md, "Recipes from M1"). Cost: 3 attempts and about 6 h of agent time, against 0.5–1.1 h on the Lean tracks. |
| Frontend gaps (M1) | `ail_to_coq.ml` rejects valid C that M1 already uses, and an annotation cannot get past it: string literals ("expr str"); same-named locals in nested blocks, which it hoists to one scope by printed name; assignments inside expressions; variadic calls, which crash it (`Failure("nth")`, no location). So `BZ2_hbMakeCodeLengths` and the assertion path are not ingested, and the same limits stop `fallbackQSort3`, `mainQSort3`, `copy_input_until_stop`, `sendMTFValues` and `BZ2_decompress`. Caesium's integer cast is stuck on an out-of-range conversion to an unsigned type, which C defines as wrapping |
| Setup gap (M1) | Could not load the shared Rocq copies (`Bzip2Spec`) until afe-oss #126 |
