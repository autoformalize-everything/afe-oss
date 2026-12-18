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
| Known gaps | every function of the library is lifted (64, `lift_llvm.py --all`); none of them uses `inttoptr`, a relational pointer comparison or `llvm.memcpy`, which have rules that only `tests/Rules.lean` runs; floats are Lean's `Float32`/`Float`, with no mask |
| Memory model (M1) | CompCert-style objects of bytes. A byte is defined, undefined, partly defined, or one of the 8 fragments of a stored pointer, and an integer carries a mask of its defined bits. **Bits:** a new object (`alloca`, `malloc`) starts with no defined bit; `and`/`or` use a defined 0/1, `xor`, `not`, `trunc`, `zext`, `sext`, `bitcast` and a shift by a defined amount carry the mask bit by bit, and anything else is undefined if any input bit is; a load and a store keep the mask, so copying undefined bits is not UB. UB when an undefined bit reaches a branch, `switch` or `select` condition, an address, a divisor, a shift amount, a called pointer, an argument of an external function, or the bytes handed back to the caller. **Pointers** (C11 6.5.6, 6.5.8, 6.5.9, 6.2.4; each rule's doc string cites its clause): null, a function, or object + offset; arithmetic stays within `[0, size]` with or without `inbounds` (on null only `+ 0`); a relational comparison needs one object, equality any two; `ptrtoint` remembers the object, so a difference needs one; `inttoptr` gives a pointer usable only for copying; after `free` or return every pointer to the object is indeterminate (copying it is not UB); a pointer changed in place is invalid. `tests/Rules.lean` has 243 `#guard` cases, a firing case and the nearest non-firing one for each rule; `verify.sh` runs them. The three records whose statement got narrower (`BZ2_bzCompressEnd`, `BZ2_bz__AssertH__fail`, `myfeof`) each cite a run of the lifted function that is UB, next to the nearest one that is not (`fn/<f>/Example.lean`) |
| Stricter than C or LLVM (M1) | Poison is UB where it arises (`nsw`/`nuw` overflow, an out-of-range shift), where LLVM carries it; an undefined `select` condition is UB (LLVM picks an arm); `getelementptr` without `inbounds` must stay in the object (LLVM wraps); `inttoptr` makes a pointer without provenance (ISO/IEC TS 6010 gives an exposed object's); a pointer changed in place is invalid (TS 6010 lets copies of its other bytes keep the provenance); a byte of a stored pointer may only be copied. Where a rule is read narrowly (the inputs of a `select` or a phi are the value it takes, `null + 0`, what the pure operations do with a pointer's byte) `bridge/README.md` says so |
| What it found in bzip2 (M1) | **No C undefined behaviour**, so no `bugs.toml` entry. The differential test (five inputs, the C library's bytes) runs with no UB and fully defined output (`run-library: ok`). `fallbackSort`'s sentinel loop (`blocksort.c:254-257`) reads words of `bhtab` that were not cleared (`blocksort.c:243-244`) and passes, as the rule says it should: `\|=` with a defined 1 and `&=` with a defined 0 define their bit, and no undefined bit reaches a branch |
| Cost of the strict rules (M1) | Semantics, link and lifter +684/-189 lines, the shared `Proofs/Ops.lean` and `Attr.lean` +438/-8, and the tests +623/-14; all 64 `Lifted.lean` files and the library regenerated (63 differ). The 11 proofs were repaired at their old levels (L1 x3, L3 x2, L4 x6; +937/-746 lines in 37 files, and +296/-15 in the 5 `Example.lean` files), no record lost its level: numerals in statements typed as `BitVec`, stores of `Bits.ofBitVec`, a `bits_simp` simp set for the new operations. Four statements changed. Three are narrower, because a pointer an external call is given must now be one that may be used: `myfeof` (`Callees` and `Post` say `callExt`), `BZ2_bz__AssertH__fail` (`Callees` says `callExt`, so an `Io` that a model of `fprintf` can use says the stream may be used) and `BZ2_bzCompressEnd` (`BadParameter` has a `Usable` owner, `FreeSpec` says `callExt`); each record gives the reason and cites a run of the lifted function that is UB without it. One is restated: `BZ2_hbMakeCodeLengths`'s three local arrays became `Nat → Option Nat` (`none`: four undefined bytes; a word is read only after it is stored), and so did the dead arrays its theorems leave existential |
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
| Pinned versions | code-verification `72cffaef`, Lean 4.35 (one minor version behind the project's 4.36) |
| Cost of the lag (probe) | The track cannot import the Oracle or its proofs (Lean 4.36). L4 is linked to the Spec by name, never checked in one environment, and a function whose proof needs an Oracle lemma ports it: `bsW` ported `Writer.writeBits_spec` to 4.35 and reached a private Oracle function through an elaborator. The cost grows with how much Oracle theory a function needs; a port of the track to 4.36 would remove it |
| Upstream | ? |
| License | Apache-2.0 |
| Translator in the trusted base | Sail-derived ISA semantics, `rust-obj2lean` exporter; the decompiler is untrusted (its output is checked) |
| Patches carried | 0 |
| Known gaps | AArch64 only; proofs are tied to the exact object bytes, so a recompile redoes them |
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
