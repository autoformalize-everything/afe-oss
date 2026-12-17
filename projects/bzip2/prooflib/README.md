# ProofLib experiment: `BZ2_hbAssignCodes` as AArch64 machine code

> **Trial layout (bzip2 trial, phase 1).** This directory now holds the whole library in the
> trial's per-function layout: see `AGENTS.md`. Round 0's files moved:
> `Bzip2ProofLib/{Spec,Bytes,HbAssignCodes}.lean` to `fn/BZ2_hbAssignCodes/{Spec,Bytes,Proof}.lean`,
> the generated `HuffmanAtoms.lean` to `Bzip2ProofLib/Atoms/Huffman.lean` (all seven objects),
> `HbAssignCodesDecomp.lean` to `fn/BZ2_hbAssignCodes/Decomp.lean`, `Implementation/build.sh` to
> `objects/build.sh` (now pinned to clang 22.1.8, which reproduces round 0's `huffman.o`, with
> `-fno-inline`), and `Axioms.lean` into `check-task.sh BZ2_hbAssignCodes`. The text below is
> round 0's report, with its old paths.


An experiment for WS6: the same function as the Lean bridge in PR #62 (`bridge/`) and the
RefinedC experiment in PR #83 (`refinedc/`), verified one level lower: the bytes clang emits for
AArch64, with Google DeepMind's
[code-verification](https://github.com/google-deepmind/code-verification) engine (its trusted
`Arm64` ISA semantics and its untrusted `ProofLib` separation logic, Lean 4.35), at commit
`72cffaefbd014bdc9dea1765251eb851cf02914a`.

```sh
scripts/rebuild.sh     # from scratch: clone and build code-verification, compile, regenerate, prove
```

The script clones code-verification into `vendor/` (or links `$CODE_VERIFICATION`), builds
`ProofLib` and the Rust tools, compiles `upstream/huffman.c`, checks the object's SHA-256, checks
that `Bzip2ProofLib/Generated/` regenerates identically from it, builds the proofs and checks
`#print axioms`. Heavy steps run under a 24 GB memory cap.

```
upstream/huffman.c ──clang -O2 (Implementation/build.sh)──▶ huffman.o (SHA-256 pinned)
   ──rust-obj2lean──▶ Generated/HuffmanAtoms.lean   (the function's 100 bytes, no relocations)
   ──arm64-decompile──▶ Generated/HbAssignCodesDecomp.lean  (9 LowIR blocks + kernel-checked
                                                              certificate that they are the bytes)
   HbAssignCodes.lean: FnV2Ok over the blocks ──liftFn_abiCallOk_decompiled_noRelocs──▶ AbiCallOk
```

## What is proved

`HbAssignCodes.hbAssignCodes_refines` (`Bzip2ProofLib/HbAssignCodes.lean`):

```lean
theorem hbAssignCodes_refines (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {c L : Array Nat} (dq : Dfrac) (a mn mx : Nat)
    (ha : a ≤ 258) (hmn : mn ≤ mx) (hmx : mx ≤ 20)
    (hL : ∀ i < a, L[i]! < 256) (haL : a ≤ L.size) (hac : a ≤ c.size) :
    AbiCallOk onExit (pl.atomAddr bZ2_hbAssignCodesAtom.id)
      (CodeAtomLoaded bZ2_hbAssignCodesAtom pl) (hbAssignCodesSpec c L mn mx a dq).toAbiSpec
```

The object is `huffman.o` from unmodified `upstream/huffman.c`, compiled by clang 23
(`--target=aarch64-linux-gnu -O2`, plus the engine's own C flags: no vectorization, no jump
tables, function sections; `Implementation/build.sh`). `-O1` gives the same bytes for this
function; `-O3` does not (it hoists the `alphaSize < 1` test out of the outer loop).

For every placement `pl` of the function's code in memory, the theorem says the following.
Take a call made by the AAPCS64 rules: any return address in `x30`, an aligned `sp`, and
`x0 = code`, `x1 = length`. The low 32 bits of `x2`, `x3`, `x4` are `minLen`, `maxLen`,
`alphaSize`. Before the call:
- `code` holds `c` as `Int32`s: owned, at any address;
- `length` holds `L` as bytes, under any fraction (read-only is enough).

The two are separate resources, hence disjoint, and the preconditions are PR #62's. Then the
call returns to `x30`, and in between it neither faults nor runs forever (`AbiCallOk` is total
correctness). On return:
- the callee-saved registers and `sp` are preserved;
- no stack was used, and all other memory is unchanged;
- `length` still holds `L`;
- `code` holds `(outerFold L a mn (mx + 1 - mn) (c, 0)).1` (`Spec.lean`): the Oracle's loops,
  started from the array's initial contents `c`, as in PR #62.

`#print axioms` (`Bzip2ProofLib/Axioms.lean`) lists `propext`, `Classical.choice` and
`Quot.sound` only. No `sorry` and no `native_decide`: the decompiler's certificate is
`decide +kernel`.

Not done, as in PR #83: relating `outerFold` to `assignCodes` from zeros (PR #62's
`outerFold_eq_assignCodes`). It is about two pure functions and involves no machine code.
`assignStep`, `innerFold` and `outerFold` are copied from PR #62, not imported. This project is
on Lean 4.35, ProofLib's toolchain; the bzip2 project is on 4.36 with Mathlib, and one Lake
workspace cannot mix them.

## Effort

| | ProofLib (this directory) | RefinedC (PR #83) | Lean bridge (PR #62) |
|---|---|---|---|
| Object verified | clang -O2 AArch64 machine code, 25 instructions, 9 blocks | Cerberus AST of the C | clang -O0 + mem2reg LLVM IR, lifted to Lean |
| Spec written by hand | `Spec.lean`: 30 lines (folds, memory layout, `CallSpec`) | 22 annotation lines in the C | in the proof file |
| Proof written by hand | 375 lines: `HbAssignCodes.lean` 314 (25 of them BitVec facts), `Bytes.lean` 61 (array layout) | 106 lines of Rocq | ~200 lines + 52 in `Ops.lean` |
| Glue | 145 lines: build script, two tool configs, lakefile, `rebuild.sh` | Docker image, `rc.sh` | `lift_llvm.py` (shared) |
| Generated | 402 lines (atom bytes; LowIR and its certificate) | `generated_code.v` | 76 lines |
| Memory, bounds, side conditions | instruction stepping automatic (`wp_steps`); array slices (`iFocus`), flags and 32-bit arithmetic by hand | automatic | by hand |
| Check time | ~9 s for this directory's six modules (certificate 1.9 s, proof 3.5 s), ProofLib prebuilt; peak RSS 2.1 GB | ~14 s | 8 s |
| One-time setup | ~13 min from an empty directory (`rebuild.sh`, 64 cores, 24 GB cap): ProofLib 511 s, its `VDec` 200 s, Rust tools 29 s; peak 1.9 GB per process | 4.6 GB image | Mathlib cache |
| Iterations to a passing proof | 25 `lake build` runs | 8 runs of `refinedc check` | — |

Line counts are non-blank lines outside doc comments. The proof is longer than PR #62's because
every block is entered with its full list of live registers (up to 10), and each loop lemma
restates it.

What needed thought:
- **Finding the workflow.** The upstream README mentions zlib and jemalloc case studies, but this
  commit ships only `CaseStudies/Hashbrown` (Rust). The C model was `VerifiedLibraries/Musl`,
  `Proofs/Memset.lean`: rust-obj2lean, then `arm64-decompile --v2`, then `FnV2Ok`, then
  `liftFn_abiCallOk_decompiled_noRelocs`.
- **Loops without wands.** Each loop lemma (`inner_body`, `inner_loop`, `outer_head`,
  `outer_loop`) takes, as an ordinary Lean hypothesis, what holds where the loop exits: for
  every value of the exit registers, the resources entail the weakest precondition there. The
  loop is then proved by induction on the iterations left, and the lemmas compose with `iApply`.
- **The two fold variables against the registers.** The inner loop counts down `x10` and walks
  `x11` (length) and `x12` (code) as pointers, while the fold counts the symbol index `j` up.
  The invariant ties them: `x11 = length + j`, `x12 = code + 4 j`, `x10 = a - j`.
- **32-bit words.** `vec` lives in `w8`, so the spec stores codes mod `2 ^ 32` (`codeBytes`),
  and no bound on `vec` is needed: the arithmetic is the machine's on both sides. The bounds
  serve the signed compares (`b.le`, `b.lt`, on values `< 2 ^ 31`) and `ldrb`'s byte compare
  (lengths `< 256`). `alphaSize ≤ 258` and `maxLen ≤ 20` are stronger than the proof needs.

## What is trusted

| | ProofLib (this) | RefinedC (PR #83) | Lean bridge (PR #62) |
|---|---|---|---|
| Compiler | **not trusted**: its output is what is verified | trusted (the C semantics stands in for it) | clang and `opt` trusted |
| Source to formal object | rust-obj2lean's ELF extractor (in the engine's TCB) copies the section bytes into Lean; they can be checked against `llvm-objdump` of the pinned object | Cerberus + `ail_to_coq.ml` | `lift_llvm.py` |
| Semantics | `Arm64/Trusted` (about 14,000 lines: decoder and per-instruction semantics from Arm's ASL, differentially tested against Unicorn, Sail and LLVM) | Caesium | `Semantics.lean` |
| Statement's vocabulary | ProofLib's `AbiCallOk`, `Reaches`, `ptsTo`, `CodeAtomLoaded` (see below) | RefinedC's typing judgment, adequacy to Caesium | the lifted functions |
| Decompiler, tactics, separation logic | untrusted, kernel-checked | Lithium untrusted | — |
| Checker | Lean kernel | Rocq kernel | Lean kernel |

The ISA semantics is the strongest base of the three: a published, tested model of the
architecture, and nothing about C. The weak point is the statement's vocabulary. DeepMind keep
`AbiCallOk` and its Iris-style world model in the *untrusted* `ProofLib`. Their trusted
top-level claims are whole-binary `ElfRunsTo` statements over `Arm64.Step`, and they prove the
`AbiCallOk` rules sound down to them. Our theorem is stated in `AbiCallOk` directly, so a reader
must read its definition (`ProofLib/Logic/ABI.lean`, `Reaches` in `Logic/Core.lean`), as for a
contract inside one of their libraries. A single function has no `ElfRunsTo` statement of its
own: that needs a whole program around it.

Unlike PR #62's statement, this one already covers pointers into the middle of an array (`code`
and `length` are arbitrary addresses), which `sendMTFValues`' calls need.

## Costs and open points

- **Toolchain.** ProofLib is 396,000 lines, with Iris vendored, and its build (857 jobs) took 511 s here, with no process above 1.9 GB.
  The decompiler's Lean side (`VDec`) is not a default target and builds on first import. The
  Rust tools need a pinned rustc (1.98.1, fetched by rustup). The checkout and its builds take
  about 2.6 GB.
- **Two Lean versions.** ProofLib is on 4.35, bzip2 on 4.36 + Mathlib. The spec's folds are
  copies; to connect this theorem to the Oracle in Lean, one side has to move toolchains.
- **Tied to the bytes.** The proof follows clang's blocks and register allocation. A different
  compiler version or flag that changes the bytes (as `-O3` does) breaks it. The script catches
  that through the pinned SHA-256 and the regeneration check. The repair is a new proof of the
  same shape, but not a free one.
- **Scaling to bzip2.** Leaf functions with simple loops over arrays are within reach at about
  this cost per loop. The bulk of bzip2 is harder:
  - long functions over the `EState`/`DState` structs (struct layout by hand, as bytes);
  - calls between functions (supported through call specs, untried here);
  - `BZ2_blockSort` and the decoder's state machine (dozens of loops and blocks, each with its
    register list);
  - reads of `BZ2_crc32Table` and the randomization table (read-only data atoms).

  Each would need the same kind of per-block invariants, an order of magnitude more of them,
  redone whenever the compiled code changes.
