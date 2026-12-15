# The C ↔ Lean bridge (WS6; the trial's `bridge` track)

Proofs that bzip2's C code, as Clang compiles it, computes what the Lean oracle computes. With
`Bzip2.Proofs` (the oracle meets the spec) this gives C → oracle → spec, and freedom from
undefined behaviour on the inputs the theorems cover.

```
upstream/*.c ──clang -O0, opt mem2reg──▶ LLVM IR ──tools/lift_llvm.py──▶ fn/<f>/Lifted.lean
                                                                         │ fn/<f>/Proof.lean
                                     Oracle function ◀────────────────────┘
                                     │ Bzip2.Proofs.*
                                     ▼
                                     Spec
```

Agents working on a function: read `AGENTS.md`. `sh bridge/verify.sh` (from `projects/bzip2`,
in the image `afe-bzip2-bridge:dev`) checks the whole track; `bridge/check-task.sh <f>` checks
one function (`trial/CONTRACT.md` §5).

## Layout

- `tools/lift_llvm.py`: the lifter.
  - It compiles `upstream/FILE.c` with `clang -O0 -Xclang -disable-O0-optnone -emit-llvm`, then
    `opt -passes=mem2reg,instnamer,simplifycfg`, parses the IR (types, struct layouts, constant
    expressions), and writes one Lean file per function.
  - Each file records the SHA-256 of the C file and of the headers, and the compiler; `--check`
    regenerates and compares.
  - `--all` also writes `Lifted/Globals.lean` and `Lifted/Library.lean`.
- `fn/<f>/Lifted.lean`: function `<f>`, lifted; generated, do not edit. `fn/<f>/*.lean`: its
  proofs.
- `results/<f>.toml`: the level each function reached (`trial/CONTRACT.md` §4).
- `Bzip2/Bridge/Semantics.lean`: what the lifted code means (below).
- `Bzip2/Bridge/Link.lean`: globals' initial memory, `Libc` (`malloc`, `free`, `exit`).
- `Bzip2/Bridge/Lifted/`: generated. `Globals.lean` holds every global of the seven objects;
  `Library.lean` links the 64 functions through an `Env`.
- `Bzip2/Bridge/Proofs/Ops.lean`: the shared lemmas (one `run_` lemma per operation, block
  stepping, byte views of arrays).
- `check-task.sh` (with `tools/check_task.py`), `verify.sh`, `upstream.sha256`: the checks.
- `tests/`: the differential test. The lifted `BZ2_bzBuffToBuffCompress` and
  `BZ2_bzBuffToBuffDecompress`, run by `#eval` in Lean through `Library.link`, are compared with
  the C library on five inputs (`run-library.sh`).
- `RECIPES.md`: how the proofs are written.

## The semantics (`Semantics.lean`)

**Blocks.** Each function is an inductive `Label` of its blocks (each constructor carries the
block's phis and live-in values) and one non-recursive definition per block that returns the
next `Step`. `Step.run` runs them with fuel.
- Round 0 used one `mutual` block of definitions instead. That does not scale:
  `BZ2_decompress` has 471 blocks, and the Lean runtime caps an inductive at about 240
  constructors, so `Label` is split into groups of 200.

**Memory.** Byte-addressed objects, after CompCert.
- Pointers are an object and a byte offset; pointers stored in memory are kept as their eight
  fragments.
- Accesses check liveness, bounds and alignment. `getelementptr inbounds` checks every partial
  sum.
- A new object's bytes are indeterminate values taken from `Env.junk`.
- Round 0 had typed regions of one element width; libbz2 needs bytes:
  - `EState.arr1` is used both as `UInt32*` and `UInt16*`, and `arr2` as the `UChar*` block;
  - the structs hold pointers;
  - `memset` writes bytes.

**Calls.** Every call goes through `Env.call`, by name, so a caller's proof assumes what it needs
of its callees (L3: their proved specs).
- Function pointers (`bzalloc`, `bzfree`) are `Ptr.fn name`.
- External functions (`fprintf`, `fwrite`, `fopen`, ...) are opaque: whatever the `Env` does.
- `Library.link base n` is the library with each call running the callee's lifted code.

**UB** is a stop with a message. It covers out-of-bounds, misaligned or dead accesses,
`nsw`/`nuw` overflow, oversized shifts, division by zero and `INT_MIN / -1`, loads of
uninitialized or pointer bytes as integers, `unreachable`, and bad calls. Poison is treated as
UB where it arises, which is stricter than LLVM.

**Floats** (`sitofp`, `fdiv`, `fmul`, `fpext`, only in verbose-printing paths) are Lean's
`Float32`/`Float`.

### The IR the library uses, and what the lifter does with it

| IR feature | Where | Lifted as |
|---|---|---|
| struct GEPs, arrays in structs | `EState`, `DState`, `bz_stream`, `bzFile` | constant byte offsets from the x86-64 layout |
| `i8`/`i16`/`i32`/`i64`, `i1` | everywhere | `BitVec N`, `Bool` |
| `switch` (16) | `BZ2_decompress`'s state machine, `BZ2_bzCompress` | a chain of `if`s; duplicate edges share phi values |
| calls between library functions (276 calls) | everywhere | `E.call "g" [Val...]` |
| function pointers through struct fields | `bzalloc`/`bzfree` | `Ptr.fn`, `callInd E p args` |
| varargs (`fprintf` in the assert and verbose paths) | `BZ2_bz__AssertH__fail`, `VPrintf` | an ordinary external call with all arguments |
| `malloc`/`free`, `FILE*` functions | `bzlib.c` | external calls through `Env`; `Libc` gives `malloc`/`free`/`exit` |
| `llvm.memset` | `bzopen_or_bzdopen` | `memset` |
| `alloca` (32, address-taken locals, local arrays) | sorts, `sendMTFValues`, stdio layer | fresh stack objects, killed on return (`frame`) |
| `ptrtoint` (a pointer difference; null tests that `simplifycfg` made integer compares) | `generateMTFValues`; `BZ2_bzWrite`, `BZ2_bzRead`, `BZ2_bzReadClose` | `E.addr` of the object plus the offset |
| globals (CRC table, `BZ2_rNums`, `incs`, strings, `bzerrorstrings`) | all objects | `E.glob`, `Lifted/Globals.lean` |
| `undef` operand (1) | `sendMTFValues`'s `nSelectors` phi | `E.arb` |
| `unreachable` (1) | after `exit` | `ub "unreachable"` |
| floating point | verbose statistics in `BZ2_blockSort`, `sendMTFValues` | `Float32`/`Float` |

Nothing in the 64 functions was left unlifted.

### Checked against the C library

`tests/run-library.sh` runs the lifted compressor and decompressor in Lean (`#eval`, about a
minute) on five inputs: a sentence, the empty input, 2,000 equal bytes, 3,000 random bytes, and
20,000 random bytes over four letters (the last goes through `mainSort`; the others through
`fallbackSort`). The compressed streams are byte-for-byte those of the C library compiled from
`upstream/`, and the lifted decompressor gives the inputs back.

The first version of the semantics made any load of an uninitialized byte UB, and the test
stopped in `fallbackSort`. The cause is its sentinel loop (`blocksort.c:248-251`):
`SET_BH(nblock + 2*i)` for `i < 32` reads and writes `bhtab` words up to
`(nblock + 63) >> 5`, but only words below `2 + nblock/32` were cleared (`blocksort.c:241-242`).
When `nblock % 32 ≠ 0`, the word `nblock/32 + 2` is read uninitialized.
- This is not UB in C: the word is heap memory read as an `unsigned int`.
- It is harmless: the bits read uninitialized are never tested, because the scans stop at the
  sentinels.

New objects now start with indeterminate values (`Env.junk`), as C says.

## Stage 0: which lifter (decided 2026-12-04)

**Option A, upstream lean-mlir: rejected.**
- Its toolchain is `nightly-2025-12-01`, about ten releases behind our Lean 4.36.
- Its LLVM dialect is integer operations on bitvectors, with no memory, pointers, branches or
  loops.

**Option B, a focused lifter: chosen.** It is shallow (each block a Lean definition, so `simp`
steps through the code and proofs read like the IR) and strict (anything outside the subset
stops the lift with the offending line).

## Round 0: `BZ2_hbAssignCodes` (L2)

`fn/BZ2_hbAssignCodes/Proof.lean`:
- `hbAssignCodes_refines`: no UB, termination, only the code object written, the oracle loops'
  codes.
- `hbAssignCodes_correct`: with every length in `[minLen, maxLen]`, the codes of
  `Oracle.Compress.Huffman.assignCodes`.

Moving it to the whole-library semantics changed only its memory section:
- the objects are byte arrays viewed through `enc32`/`enc8`;
- blocks are stepped with `run_step_succ`.

The Oracle-side half (folds, simulation, congruence) is unchanged.

## Not yet

- **Fuel and linking.** There is no lemma that `Library.link base n` meets the callees' specs
  for large `n` (fuel monotonicity). L3 theorems are therefore about any `Env` meeting the
  specs; see `AGENTS.md`.
- **Arrays at an offset.** The round-0 theorem takes whole objects. `sendMTFValues` passes
  `&(s->code[t][0])`, inside `EState`.
- **Lemmas for structs.** `Ops.lean` has byte views of whole `i8`/`i32` arrays only. Field
  access lemmas (`load`/`store` at a constant offset, disjointness of distinct fields) will be
  wanted from M2 on.
- **Tactics.** `mvcgen`, `sym =>` and `grind` were not tried.
