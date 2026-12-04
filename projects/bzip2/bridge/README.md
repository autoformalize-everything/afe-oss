# The C ↔ Lean bridge (WS6)

Proofs that bzip2's C code, as Clang compiles it, computes what the Lean oracle computes. With
`Bzip2.Proofs` (the oracle meets the spec) this gives C → oracle → spec, and freedom from
undefined behaviour on the inputs the theorems cover.

```
upstream/huffman.c ──clang -O0, opt mem2reg──▶ LLVM IR ──tools/lift_llvm.py──▶ Lifted/Huffman.lean
                                                                                 │ Proofs/HbAssignCodes.lean
                                     Oracle.Compress.Huffman.assignCodes ◀───────┘
                                     │ Proofs.Huffman.Codes.assignCodes_eq_spec
                                     ▼
                                     Spec.Huffman.code
```

`sh bridge/verify.sh` (from `projects/bzip2`, in the image) checks everything: the lifted modules
regenerate identically from the source with this compiler, the `Bzip2Bridge` library builds
without warnings, and `bridge/axioms.lean`'s theorems rest on `propext`, `Classical.choice` and
`Quot.sound` only. The bridge is not a default Lake target, so `tools/verify.sh` is unaffected.

## Layout

- `tools/lift_llvm.py`: the lifter. Compiles `upstream/FILE.c`
  (`clang -O0 -Xclang -disable-O0-optnone -emit-llvm`, then
  `opt -passes=mem2reg,instnamer,simplifycfg`) and writes one Lean function per basic block.
  It records the source's SHA-256 and the compiler, and `--check` fails when either changed.
- `Bzip2/Bridge/Semantics.lean`: what the lifted code means. Typed memory regions, pointers as
  region and element index, bounds-checked `getelementptr inbounds`/`load`/`store`, `nsw`/`nuw`
  overflow and oversized shifts as UB, termination by fuel.
- `Bzip2/Bridge/Lifted/`: generated; do not edit.
- `Bzip2/Bridge/Proofs/Ops.lean`: one `run` lemma per operation, under its no-UB conditions.
- `Bzip2/Bridge/Proofs/<Function>.lean`: the refinement proofs.
- `RECIPES.md`: how the proofs are written, for whoever writes the next one.

## Stage 0: which lifter (decided 2026-12-04)

**Option A, upstream lean-mlir: rejected.**
- Its toolchain is `nightly-2025-12-01`, about ten releases behind our Lean 4.36, and the
  repository has 12,800 files.
- Its LLVM dialect (`LeanMLIR/Dialects/LLVM/Basic.lean`) is integer operations, `icmp`, `select`
  and constants on bitvectors: built for peephole rewrites. It has no memory, pointers, branches,
  phis or loops, so it cannot state `BZ2_hbAssignCodes`, and porting it would not change that.

**Option B, a focused lifter: chosen.**
- It covers the cleaned IR Clang 14 emits for bzip2's array code.
- It is shallow: each block is a Lean function, so `simp only [block]` steps through the code
  and the proofs read like the IR.
- It is strict: anything outside the subset stops the lift with the offending line.

### Results on `BZ2_hbAssignCodes` (`huffman.c:152-166`)

| | |
|---|---|
| C | 15 lines; IR 27 instructions in 8 blocks, 2 loops |
| Lifted Lean | 76 lines, generated |
| Proof | ~150 lines for the function (the inner and outer loop, the entry), ~50 of BitVec facts, ~150 relating the loops to `Oracle.Compress.Huffman.assignCodes` (independent of the codes' starting values); plus 52 reusable lines in `Ops.lean` |
| Build | 8 s for the bridge's modules from clean (Mathlib and the oracle prebuilt) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound` only; `bv_decide` and `native_decide` were not needed: the BitVec facts reduce to `Nat`/`Int` arithmetic and `omega` |
| Proved | `hbAssignCodes_refines`: no UB, termination, only the code region written, the oracle loops' codes. `hbAssignCodes_correct`: with every length in `[minLen, maxLen]`, the codes of `assignCodes`, hence of the spec |

### Not yet

- **Pointers into the middle of a region.** The theorems take `code` and `length` at element 0
  of their regions. `sendMTFValues` passes rows of two-dimensional arrays
  (`&(s->code[t][0])`, `compress.c:490`), which in this model are element `t * 258` of one
  region. The proof is the same with an offset; the statement needs generalising first.
- **Tactics.** `mvcgen`, `sym =>` and `grind` were not tried. Fuel and a shallow embedding made
  `simp only` with each block's equation, plus `rw` with the `Ops` lemmas, enough. Worth trying
  on a function with more arithmetic in its loop bodies.
- **Stage 1's second function**, the CRC byte step (`BZ_UPDATE_CRC`, `bzlib_private.h`), is a
  macro. It needs a one-line C wrapper to lift, and table loads (`BZ2_crc32Table`, a global:
  the memory model needs read-only global regions).
- **CN (Stage 3)**, the comparison on the same functions, is not started.
