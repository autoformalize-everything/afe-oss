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
  proofs. An `Example.lean` runs the lifted function in a small memory (`#guard`s); where a
  statement needs a pointer that may be used (`Usable`), it has the run that is UB without it,
  next to the one that is not (`BZ2_bzCompressEnd`, `BZ2_bz__AssertH__fail`, `myfeof`).
- `results/<f>.toml`: the level each function reached (`trial/CONTRACT.md` §4).
- `Bzip2/Bridge/Semantics.lean`: what the lifted code means (below).
- `Bzip2/Bridge/Link.lean`: globals' initial memory, `Libc` (`malloc`, `free`, `exit`): a new
  heap block has no defined bit, and `free` kills it.
- `Bzip2/Bridge/Lifted/`: generated. `Globals.lean` holds every global of the seven objects;
  `Library.lean` links the 64 functions through an `Env`.
- `Bzip2/Bridge/Proofs/Ops.lean`: the shared lemmas (one `run_` lemma per operation, block
  stepping, byte views of arrays).
- `check-task.sh` (with `tools/check_task.py`), `verify.sh`, `upstream.sha256`: the checks.
- `tests/`: `Rules.lean`, a case for each rule of the semantics where it fires and the nearest
  case where it does not (`run-rules.sh`); and the differential test: the lifted
  `BZ2_bzBuffToBuffCompress` and `BZ2_bzBuffToBuffDecompress`, run by `#eval` in Lean through
  `Library.link`, are compared with the C library on five inputs (`run-library.sh`).
- `RECIPES.md`: how the proofs are written.

## The semantics (`Semantics.lean`)

The semantics is as strict as C: it stops with UB (`Stop.ub`, with a message that names the rule)
wherever C's rules, read strictly, do not say what a program does. There are two parts, which
bits of a value are defined and which pointers are valid. Each rule's doc string in
`Semantics.lean` cites the clause of C11 it follows, or says "stricter than C" (ISO/IEC TS 6010
is C's pointer provenance specification; where it is lenient the semantics is not).
`tests/Rules.lean` has, for each rule, a case where it fires and the nearest case where it does
not (`tests/run-rules.sh`, run by `verify.sh`).

**Blocks.** Each function is an inductive `Label` of its blocks (each constructor carries the
block's phis and live-in values) and one non-recursive definition per block that returns the
next `Step`. `Step.run` runs them with fuel.
- Round 0 used one `mutual` block of definitions instead. That does not scale:
  `BZ2_decompress` has 471 blocks, and the Lean runtime caps an inductive at about 240
  constructors, so `Label` is split into groups of 200.

**Values.**
- An integer (`iN`, `i1` included) is a `Bits N`: its value, a mask with a 1 for each *defined*
  bit, and a tag (the object a `ptrtoint` took it from, or the pointer a byte of it came from).
  `BitVec N` coerces to the fully defined `Bits N` (`↑v`, `Bits.ofBitVec v`).
- A pointer is a `Ptr`: `null`, a function (`fn name`), a byte offset in an object (`mem`), a
  pointer without provenance (`noprov`, what `inttoptr` makes) or an invalid one (`invalid`).
- `float` is `Float32` and `double` is `Float`; they have no mask. Values that cross a call are
  `Val`s.

**Memory.** Byte-addressed objects, after CompCert.
- A byte is `val` (all eight bits defined), `undef` (none), `part` (some) or one of the eight
  fragments of a stored pointer (`frag`), so a stored pointer is its 8 fragments.
- A new object (`alloca`, `Libc.malloc`) starts with no defined bit. Round 1 took the bytes
  of a new object from `Env.junk`; it is gone, and `E.arb`, the value of an `undef` operand,
  has no defined bit either.
- A load gives a value with the mask of the bytes it read, a store keeps the mask: copying
  undefined bits is not UB (`memcpy`, an `i8` load and store, a `load` and `store` of any width).
- Accesses check liveness, bounds and alignment. `getelementptr` checks every partial sum.
- Round 0 had typed regions of one element width; libbz2 needs bytes:
  - `EState.arr1` is used both as `UInt32*` and `UInt16*`, and `arr2` as the `UChar*` block;
  - the structs hold pointers;
  - `memset` writes bytes.

**Undefined bits.** An operation's result bit is defined when:

| Operation | result bit `i` is defined when |
|---|---|
| `and` | both bits `i` are, or either is a defined 0 |
| `or` | both bits `i` are, or either is a defined 1 |
| `xor`, `not`, `trunc`, `zext`, `sext`, `bitcast`, `shl`/`lshr`/`ashr` by a defined amount | the input bit it comes from is (`zext` and the shifts bring in defined zeros; `sext` copies the sign bit's mask; `ashr` brings in copies of the sign bit) |
| `add`, `sub`, `mul`, `udiv`, `sdiv`, `urem`, `srem`, comparisons, the value a `select` or a phi picks | every bit of every input is defined (otherwise no bit of the result is) |

An undefined bit that reaches any of the following is UB:
- a branch, `switch` or `select` condition;
- an address: a `getelementptr` index, or a pointer's offset (a pointer is never made from
  undefined bits: bytes that are not its eight fragments load as an invalid pointer);
- a divisor, or a shift amount;
- a called pointer;
- an argument of an external function (libc, stdio, `bzalloc`/`bzfree`: `callExt`, `callInd`);
- the bytes handed back to code outside the library: the differential test's compressed and
  decompressed buffers must be fully defined (`handBack` in `Semantics.lean`, applied by
  `handBackOutputs` in `tests/RunLibrary.lean`).

`fallbackSort`'s sentinel loop (`blocksort.c:254-257`) passes with no special case. It writes
`SET_BH(nblock + 2*i)` and `CLEAR_BH(nblock + 2*i + 1)` for `i < 32`, which reads and writes `bhtab`
words up to `(nblock + 63) >> 5`, but only words below `2 + nblock/32` were cleared
(`blocksort.c:243-244`): when `nblock % 32 ≠ 0` the word `nblock/32 + 2` is read before it is
written. This is not UB in C (heap memory read as `unsigned int`, never tested) and not here:
`|=` with a defined 1 and `&=` with a defined 0 each define the one bit and copy the other bits'
masks, and no undefined bit reaches a branch, because the scans stop at the sentinels. (Round 1
made any load of an uninitialized byte UB and the test stopped there; that rule was too strict.)

**Pointers.** Pointer arithmetic and comparison follow C11 6.5.6, 6.5.8, 6.5.9 and the lifetime
rule 6.2.4.
- A pointer is null, a function, or an object and a byte offset.
- Arithmetic (`gep`, with or without `inbounds`) must stay within `[0, size]` of the object (C11
  6.5.6p8; LLVM only makes it poison with `inbounds`); on null only `+ 0` (C11 6.5.6p8 gives null
  arithmetic no meaning, so this is more lenient than C11, as C++ is); on a function, a pointer
  without provenance or an invalid one: UB.
- A relational comparison needs two pointers into one object (C11 6.5.8p5); equality may compare
  any two (C11 6.5.9p6).
- `ptrtoint` gives an integer that remembers its object; the difference of two such integers
  needs the same object (C11 6.5.6p9). `inttoptr` gives a pointer without provenance, which can
  be copied and nothing else (stricter than C, whose TS 6010 lets it pick up the provenance of an
  exposed object).
- A pointer changed in place is invalid. A pointer in memory is its 8 fragments; a pointer load
  gives a valid pointer only for fragments 0..7 of one valid pointer in order, and an invalid one
  (copyable, any other use is UB) for anything else, so an integer stored over one of its bytes
  ends its provenance (stricter than C and TS 6010, which let copies of the other bytes keep it).
  An integer load of a pointer's bytes is UB.
- After `free`, or when the function that made it returns, every pointer to an object is
  indeterminate (C11 6.2.4p2): a dereference, arithmetic, a comparison, `ptrtoint`, a call
  and `free` are UB; copying it is not.
- A byte-by-byte copy of all 8 fragments in order (`i8` load and store, `memcpy`) keeps the
  pointer valid; any other use of a fragment is UB.

**Calls.** Every call goes through `Env.call`, by name, so a caller's proof assumes what it needs
of its callees (L3: their proved specs).
- Function pointers (`bzalloc`, `bzfree`) are `Ptr.fn name`.
- External functions (`fprintf`, `fwrite`, `fopen`, ...) are opaque: whatever the `Env` does. A
  call to one (`callExt`) first checks its arguments: no undefined bit, and a usable pointer.
- `Library.link base n` is the library with each call running the callee's lifted code.

**UB** is a stop with a message. Besides the rules above, it covers out-of-bounds, misaligned or
dead accesses, stores to constants, `nsw`/`nuw` overflow, shifts by the width or more, division by
zero and `INT_MIN / -1`, `unreachable`, and bad calls. Poison is treated as UB where it arises,
which is stricter than LLVM.

**Floats** (`sitofp`, `fdiv`, `fmul`, `fpext`, only in verbose-printing paths) are Lean's
`Float32`/`Float`; converting an integer to a float needs every bit defined.

### Where the semantics is stricter than C or LLVM

- Poison (`nsw`/`nuw` overflow, an out-of-range shift) is UB where it arises, as in
  `Semantics.lean`; LLVM carries it until it matters.
- An undefined bit in a `select` condition is UB (LLVM picks either arm).
- `getelementptr` without `inbounds` must stay in the object too (C11 6.5.6p8; LLVM wraps).
- `inttoptr` makes a pointer without provenance (TS 6010 gives an exposed object's).
- A pointer changed in place is invalid (C11 6.2.6.1p4; TS 6010 lets copies of its other
  fragments keep the provenance).
- A byte of a stored pointer may only be copied (`loadByte`, an `i8` load whose result is only
  stored); any other use of it is UB, where C reads an unspecified value through `unsigned char`.
  (An integer load wider than a byte of a pointer's bytes is UB in C too: C11 6.5p7.)

### Where it reads a rule in the narrower way

- `null + 0` is allowed (C11 6.5.6p8 gives null arithmetic no meaning; C++ allows it).
- The input of a `select` or a phi is the value it takes: the arm a `select` chooses, the value a
  phi gets from the block it came from. An undefined bit in the other arm does not reach the
  result (`tests/Rules.lean:158-160`: `select true 9 hi8` is 9). C's `?:` evaluates one operand, and
  `simplifycfg` may turn a branch and a phi into a `select` with both arms computed ahead; reading
  "any input bit" as both arms would make a bit C never reads undefined.
- The object a `ptrtoint` remembers belongs to the integer as a value. Stored and loaded again it
  is a plain integer, which is C's rule: it constrains pointer subtraction, which clang lowers to
  `ptrtoint`, `ptrtoint`, `sub` in one expression, and `(uintptr_t)p - (uintptr_t)q` is none.
- A byte of a stored pointer is UB under `add`, `sub`, `mul`, the shifts and the divisions, and
  under a branch or an address, which need defined bits it does not have. `and`, `or`, `xor`,
  `not`, `trunc`, `zext`, `sext` and `icmp` are functions of the value and the mask and do not look
  at the tag: `and` of such a byte with a defined 0 is a defined 0, and `zext` of it leaves the
  byte undefined (a pointer stored from it is invalid). The lifter keeps them away: it emits
  `loadByte` only for an `i8` load whose every use is the value of a `store` (`copy_only_loads` in
  `tools/lift_llvm.py`), so no lifted code has the byte as an operand.

The cases are in `tests/Rules.lean`: `null + 0` in the section on arithmetic, the `select` where the
rules for bits are, the last two in "Where a rule is read narrowly".

### The IR the library uses, and what the lifter does with it

| IR feature | Where | Lifted as |
|---|---|---|
| struct GEPs, arrays in structs | `EState`, `DState`, `bz_stream`, `bzFile` | constant byte offsets from the x86-64 layout |
| `i8`/`i16`/`i32`/`i64`, `i1` | everywhere | `Bits N` (value and mask) |
| `and`, `or`, `xor`, `trunc`, `zext`, `sext`, shifts | everywhere | the per-bit operations above |
| `switch` (16) | `BZ2_decompress`'s state machine, `BZ2_bzCompress` | a chain of `if`s; duplicate edges share phi values |
| calls between library functions (276 calls) | everywhere | `E.call "g" [Val...]` |
| function pointers through struct fields | `bzalloc`/`bzfree` | `Ptr.fn`, `callInd E p args` |
| varargs (`fprintf` in the assert and verbose paths) | `BZ2_bz__AssertH__fail`, `VPrintf` | an ordinary external call with all arguments (`callExt`) |
| `malloc`/`free`, `FILE*` functions | `bzlib.c` | external calls through `Env`; `Libc` gives `malloc`/`free`/`exit` |
| `llvm.memset` | `bzopen_or_bzdopen` | `memset` |
| `alloca` (32, address-taken locals, local arrays) | sorts, `sendMTFValues`, stdio layer | fresh stack objects with no defined bit, killed on return (`frame`) |
| `ptrtoint` (a pointer difference; null tests that `simplifycfg` made integer compares) | `generateMTFValues`; `BZ2_bzWrite`, `BZ2_bzRead`, `BZ2_bzReadClose` | `E.addr` of the object plus the offset, tagged with the object |
| pointer `icmp` (`eq`, `ne`) | everywhere | `ptrEq`, `ptrNe` |
| globals (CRC table, `BZ2_rNums`, `incs`, strings, `bzerrorstrings`) | all objects | `E.glob`, `Lifted/Globals.lean` |
| `undef` operand (1) | `sendMTFValues`'s `nSelectors` phi | `E.arb`: no defined bit |
| `unreachable` (1) | after `exit` | `ub "unreachable"` |
| floating point | verbose statistics in `BZ2_blockSort`, `sendMTFValues` | `Float32`/`Float` |

Nothing in the 64 functions was left unlifted.

### What the library exercises

`tests/Rules.lean` has a case for every rule, but the library itself reaches only some of them:
`lift_llvm.py` emits no `inttoptr`, no relational pointer comparison (`ptrLt`, `ptrLe`) and no
`llvm.memcpy`, so those rules are checked only by `tests/Rules.lean`. The rest are all run on real
code by the differential test:
- undefined bits: `alloca` and `malloc` objects read and written before they are fully defined
  (`fallbackSort`'s `bhtab`, the `EState` arrays), `and`/`or`/shifts on them;
- pointers: arithmetic (`gep`) on every object, equality (`ptrEq`, `ptrNe`), `ptrtoint` and the
  difference of two (`generateMTFValues`), the eight fragments (`loadPtr`/`storePtr` for
  `strm->state` and the `bzalloc` fields), `free` and the return of a function that has
  `alloca`s;
- argument checks of external calls (`malloc`, `free`, `fprintf`, `fwrite`, ...), and the check of
  the bytes handed back.

### Checked against the C library

`tests/run-library.sh` runs the lifted compressor and decompressor in Lean (`#eval`, about two
minutes) on five inputs: a sentence, the empty input, 2,000 equal bytes, 3,000 random bytes, and
20,000 random bytes over four letters (the last goes through `mainSort`; the others through
`fallbackSort`). The compressed streams are byte-for-byte those of the C library compiled from
`upstream/`, the lifted decompressor gives the inputs back, no run has UB, and both buffers that
the lifted code hands back are fully defined.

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
