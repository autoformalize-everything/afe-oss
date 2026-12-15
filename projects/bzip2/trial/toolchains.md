# Toolchain maturity scorecards

One section per track, updated as the trial goes. "?" is not yet known. Round 0 facts come from
each experiment's README.

## C-feature matrix

How each track handled a C feature when a function first needed it:
- **ok:** handled with no extra work;
- **work:** handled after setup work, logged in `interventions.toml`;
- **no:** not handled, with a bug or blocker id;
- **–:** not reached yet.

| Feature | First needed in | bridge | leanmlir | prooflib | vst | refinedc |
|---|---|---|---|---|---|---|
| Arrays of `Int32`/`UChar`, loops | M1 | ok | work (hand transcription) | ok | ok | ok |
| Structs, fields through pointers (`EState`, `DState`) | M2 | – | – | – | – | – |
| Arrays inside structs | M2 | – | – | – | – | – |
| Calls to proved functions | M2 (`bsPutUInt32` → `bsW`) | – | – | – | – | – |
| `switch` | M2 (`add_pair_to_block`) | – | – | – | – | – |
| Assertion failure path: varargs `fprintf`, `exit` | M1 (`BZ2_hbMakeCodeLengths`) | – | – | – | – | – |
| Recursion-free explicit stacks, large locals | M3/M4 | – | – | – | – | – |
| `goto` | M4 (`mainSort`), M6 | – | – | – | – | – |
| Resumable state machine (`switch` into loops, 85 `goto`s) | M6 (`BZ2_decompress`) | – | – | – | – | – |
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
| Known gaps | the lifter covers the IR subset that `BZ2_hbAssignCodes` needs |
| Resources (round 0) | ? |

## leanmlir: Lean-MLIR (SLLVM)

| | |
|---|---|
| Pinned versions | lean-mlir `b8c4a7713` (= upstream `main` HEAD), Lean `nightly-2025-12-01` (4.27.0-nightly), Mathlib `nightly-testing-2025-12-01` built from source (no cache); clang/opt 19.1.7 recorded by `import_c.py --check` |
| Upstream | **inactive since 2026-07-28** (last push; 75 commits in the 7 months before, mostly one author); SLLVM unchanged since 2025-10-22; no newer toolchain branch than 2025-12-03; no CONTRIBUTING file or AI policy; CODEOWNERS for `LeanMLIR/`: alexkeizer |
| License | Apache-2.0 (`LICENSE`; GitHub API says NOASSERTION) |
| Lag | ~10 Lean minor versions (a year) behind v4.37.0; Spec and Oracle (v4.36) cannot be imported, so L2 copies Oracle text verbatim and L4 is blocked. A port of the imported subset to v4.36 was evaluated (setup/leanmlir.md): ~85 error sites in the first 16 of 62 modules, estimated 1.5-2.5 days; not done |
| Translator in the trusted base | `leanmlir/tools/import_c.py` (clang-19 IR to SLLVM CFG) and `Bzip2LeanMLIR/CFG.lean`, written in setup |
| Patches carried | 4 (238 lines, `leanmlir/patches/`): the `store` fix, round 0's scf types, and pointers in memory (`ptrToInt`/`intToPtr`, new in setup); none upstream |
| Bugs found | `sllvm-store-or` |
| Known gaps | SLLVM has no CFG, calls, globals or pointer casts (added by our layer and patch 0004); `alloca` zero-fills; storing poison is UB |
| Resources | image 13.3 GB, ~2 h 10 min cold build (Mathlib from source); full `verify.sh` 20 min, 4.3 GB peak; `BZ2_decompress.Program` 6 min, 4.3 GB |

## prooflib: DeepMind code-verification (AArch64)

| | |
|---|---|
| Pinned versions | code-verification `72cffaef`, Lean 4.35 (one minor version behind the project's 4.36) |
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
| Known gaps | spec is a Rocq copy of the Oracle |
| Resources (round 0) | image 3.0 GB, ~20 min to build; check ~10 s of `coqc`, ~19 s wall |

## refinedc: RefinedC

| | |
|---|---|
| Pinned versions | RefinedC `e52b77f` (a commit from the day of round 0), Rocq 9.3, dune 3.23.1 |
| Upstream | moves fast; needed a dune pin to build its pinned Cerberus |
| License | ? |
| Translator in the trusted base | Cerberus front end + `ail_to_coq.ml` (~1,600 lines OCaml); Caesium semantics (~6,600 lines Rocq) |
| Patches carried | 0 |
| Known gaps | spec is a Rocq copy of the Oracle; the C carries annotations (`check_source.py` allows nothing else) |
| Resources (round 0) | image 4.6 GB; check ~14 s |
