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
  next to the one that is not (`BZ2_bzCompressEnd`, `BZ2_bz__AssertH__fail`, `myfeof`). Every
  function at L1 or above has a `Stack.lean`, which proves its stack bound `<f>_stack`
  ("The stack"), and an `Example.lean` that shows the bound tight.
- `results/<f>.toml`: the level each function reached (`trial/CONTRACT.md` §4).
- `Bzip2/Bridge/Semantics.lean`: what the lifted code means (below).
- `Bzip2/Bridge/Quirks.lean`: the quirks, named opt-in definitions of specific undefined
  behaviour; every theorem without one is about strict C ("Quirks", below).
- `Bzip2/Bridge/Link.lean`: globals' initial memory, `Libc` (`malloc`, `free`, `exit`): a new
  heap block has no defined bit, and `free` kills it. `Libc.mallocAt P` is `malloc` with a
  placement `P`: the block records the address `P` gave it, and `Libc.extAt P` links it.
- `Bzip2/Bridge/Lifted/`: generated. `Globals.lean` holds every global of the seven objects;
  `Library.lean` links the 64 functions through an `Env`.
- `Bzip2/Bridge/Proofs/Ops.lean`: the shared lemmas (one `run_` lemma per operation, block
  stepping, byte views of arrays). `Proofs/Layout.lean`: the layout of addresses: on a memory
  with no recorded address it is the bump layout of before (`Env.addr_bump`), `Placement.fresh`
  and `Placement.reuse` meet what C guarantees among live objects (`Placement.Ok`), `reuse`
  gives a new object a dead one's address (`reuse_takes_dead_address`), and it is the default
  placement of stack objects, legal under `Placement.Room` (`Placement.reuse_stackOk`).
  `Proofs/Stack.lean`: what the lifted code does to `Mem.stackUse` (`StackNeutral`, the tactic
  `stack_neutral`), and what `alloca` puts where (`alloca_legal`).
- `check-task.sh` (with `tools/check_task.py`), `verify.sh`, `upstream.sha256`: the checks.
  `tests/run-checks.sh` tests the checker and runs `tests/StackLink.lean`, which composes
  stack bounds through the linked library.
- `tests/`: `Rules.lean`, a case for each rule of the semantics where it fires and the nearest
  case where it does not, the quirk `cmpDeadPtr` off and on, and the placements; and
  `DeadOwner.lean`, the one UB the rules found in the library, on the four lifted functions that
  have it, with the quirk off and on (`run-rules.sh` runs both); and the differential
  test: the lifted `BZ2_bzBuffToBuffCompress` and `BZ2_bzBuffToBuffDecompress`, run by `#eval`
  in Lean through `Library.link`, are compared with the C library on five inputs
  (`run-library.sh`).
- `fuzz/`: the same comparison by libFuzzer, on many inputs ("Fuzzing the lifted code").
- `RECIPES.md`: how the proofs are written.

## The semantics (`Semantics.lean`)

Each basic block is a Lean definition. The constructors of `Label` carry its phi arguments
and live values. `Step.run` follows successors until return or a stop. `Stop.ub` names the
rule that failed. Exhausting fuel and calling `exit` have separate stops.

### Values and defined bits

`Bits N` holds a value, a mask (one for each defined bit) and an optional address tag.
This covers `i1` through `i64` and the bit representations of `float` and `double`.
A `BitVec N` coerces to fully defined bits. An IR `undef` takes its value from `E.arb`
with a zero mask. The environment no longer supplies initial bytes.

Memory is an array of allocations. A byte can be fully defined (`val`), partly defined
(`part`), undefined (`undef`), a byte of a tagged address integer (`address`), or an opaque
pointer fragment (`frag`). New `alloca` and `Libc.malloc` objects start entirely undefined.
Loads and stores move little-endian values and their masks. Copying undefined bits is safe.
Accesses check liveness, bounds and alignment. Stores also check writability.

| Operation | How the mask is computed |
|---|---|
| `and` / `or` | Both bits defined, or either operand a defined zero for `and` or a defined one for `or` |
| `xor` / `not` | Both corresponding bits defined for `xor`, input mask unchanged for `not` |
| `trunc`, `zext`, `sext`, `bitcast`, shifts | Follow the source bits. Incoming zeros are defined. Sign extension and arithmetic right shift replicate the sign bit's mask |
| `select`, phi | Keep the chosen value's own mask, even a partial one. C evaluates only the chosen arm of `?:` (C11 6.5.15p4) |
| Arithmetic, comparisons and numeric float conversions | All bits undefined if any input bit is undefined. Fully defined floating-point operations use Lean's `Float32` or `Float` |

An undefined bit is UB in a branch, `switch` or `select` condition, an address calculation,
a divisor, a shift amount, an external argument or a value handed back to outside code.
A pointer assembled from undefined bytes cannot be used as an address or called.

A check that the defined bits already settle still fires. For example, `add nuw` of two
bytes with their high bits set must overflow even if every low bit is unknown. For partial
`add`, `sub` and `mul`, `forcedOverflow` checks the extremes of each possible sign for
both operands, including the case where no completion satisfies both flags together.
`shl` checks the discarded bits and new sign bit. An out-of-range shift, integer division
or remainder by zero, and signed minimum divided by (or taken modulo) −1 also stop.
The bridge reports these overflow and shift violations immediately, even where LLVM would
propagate poison. It requires a defined `select` condition even if both arms agree.

**Why the sentinel loop works.** In `upstream/blocksort.c:243-245`, `fallbackSort` clears
`2 + nblock/32` words of `bhtab` before marking bucket starts. The 32 pairs of sentinels
at lines 254–257 reach bit `nblock + 63`. For a nonzero remainder modulo 32, this reaches
word `nblock/32 + 2`, beyond the cleared prefix. The macros at lines 205–208 set or clear
one bit with a defined one or zero. The other bits keep their masks through the load,
operation and store. The scans at lines 277–292 stop on the sentinels before an undefined
bit can decide a branch. No special case for this loop is needed.

### Pointers and lifetime

- `Ptr` represents null, a function, or an allocation and byte offset. It also represents
  two states that can only be copied, `invalid` and `noprov`.
- `gep` checks the starting offset and every partial sum against `[0, size]` of the live
  allocation, even without LLVM's `inbounds`. One past is allowed for arithmetic, never
  for dereferencing. The bridge permits only zero steps on null. This is a deliberate
  exception to C11 6.5.6p8. **Member bounds are a gap.** That clause also constrains
  pointers into array members of a struct. The bridge tracks only the enclosing allocation.
- Equality can compare any two usable pointers (C11 6.5.9p6): `ptrEq E`, `ptrNe E`. A pointer
  into a dead object is not usable: comparing it is UB, unless the quirk `cmpDeadPtr` is on
  ("Quirks"). Signed and unsigned ordering
  both require two offsets in the same live object (C11 6.5.8p5). Null and function pointers
  point into no object, so ordering one is UB, `null < null` included: C11 6.5.8p5 gives no
  result for it either.
- `E.addr m b` is the address of object `b`: the one its allocator recorded in it (`Obj.addr`,
  set by `Libc.mallocAt`; it stays after `free`), or else the first free address above the
  objects before it. The first object starts at `addrBase` (default 4096) rounded up to a
  positive multiple of 16. Each allocation of size `n`, even a dead or zero-sized one,
  advances the next base by `16 * (n / 16 + 1)` using integer division. The gap puts
  one past strictly before the next base, excluding adjacency under C11 6.5.9p6.
  `ptrtoint` checks that the range through one past fits the 64-bit address space.
  **C's guarantees about addresses are about live objects** (nonzero, aligned, within the
  64-bit space, no overlap, no adjacency): `Placement.Guarantee`. The address of a dead
  object is free to be a live object's, as an allocator that reuses freed memory does. A
  *placement* (`Placement`, a function of the memory and the size) proposes where an allocator
  puts a new block. `Libc.mallocAt` checks `Placement.Guarantee` for the proposed address on
  every request. It returns null without altering memory if the address fails the check.
  `Placement.Ok E P` guarantees success under its sufficient space condition `Placement.Room`.
  `Libc.malloc` and the differential test use the bump policy `Placement.fresh`.
  `Placement.reuse` places a block just above the highest live one, so a block freed at the top
  can give its address to the next block. `Proofs/Layout.lean` proves `Placement.Ok` for both.
  `Libc.mallocAt` and `Libc.extAt` accept the `addrBase` of the calling environment for looking
  up any positional objects. A stack object (`alloca`) records the address `Env.stackPlace` gave
  it, `Placement.reuse` by default (see "The stack"). Globals and hand-built objects without a
  recorded address still use `Mem.addrOf`'s positional layout above all prior objects.
  `fn/BZ2_bzCompressEnd/Example.lean` and `tests/DeadOwner.lean` allocate the original before
  freeing it and giving its address to the copy with `Placement.reuse`.
- `ptrtoint` tags an integer with its object, or tags zero as coming from null.
  An intact store and reload keeps the tag, including through byte copies. Subtracting
  two tagged integers requires the same non-null object and yields an ordinary integer
  (C11 6.5.6p9). Clang uses this sequence for `upstream/compress.c:205` in
  `fn/generateMTFValues/Lifted.lean:567-569`. `inttoptr` always produces `noprov`,
  even on a round trip. This is stricter than C and the exposed-object rule of TS 6010.
- A stored pointer consists of fragments 0 through 7. `loadPtr` reconstructs it only
  from all eight in order with the same pointer. Replacing a byte with an integer,
  an undefined byte or a mismatched fragment gives `invalid`. Copying this result
  cannot repair it. These rules are stricter than C's handling of object representations.
- `memcpy` and `loadByte` followed by `storeByte` copy fragments intact. The lifter
  uses the byte operations for `i8` loads used only as store values (`copy_only_loads`).
  A raw `Byte` must pass `asInteger` to enter integer operations. Even a one-byte
  integer load rejects a fragment. This restriction on inspecting bytes is stricter
  than C's permission to access an object through a character type.
- `Libc.free` accepts null or the base of a live heap allocation (C11 7.22.3.3p2).
  It ends the allocation's lifetime. `frame` ends the lifetime of the returning
  function's stack allocations, and gives back the room they took ("The stack"). All pointers into those objects become indeterminate
  (C11 6.2.4p2), including previously stored copies. Dereferencing, comparing, doing
  arithmetic, converting to an integer, calling or freeing them is UB. The quirk `cmpDeadPtr`
  defines the equality comparison (`==`, `!=`) of such a pointer, and nothing else.

### Calls and public outputs

`Val` carries arguments and results. Library calls use `E.call` by name. `Library.link`
supplies the lifted bodies, and individual proofs state the assumptions they need about
callees. `callExt` checks each argument before handing it to the environment, including
libc and stdio. `callInd` requires a function pointer and does the same checks for
`bzalloc` and `bzfree`. Numbers must be fully defined and pointers usable, even for an
argument the callee ignores. A callee's unused result can remain undefined, as in the
`ungetc` and `fprintf` examples.

What the stdio functions may assume of `fread`, `fopen` and the other calls they make is stated
once ("C's stdio", below).

The caller specifies the public output ranges. In `tests/RunLibrary.lean`,
`handBackOutputs` checks the return status with `handBackVal` and the four-byte length
and returned prefix of the destination with `handBack`. Both destination buffers start
undefined. Unused capacity is outside the result.

### The IR the library uses, and what the lifter does with it

| IR feature | Where | Lifted as |
|---|---|---|
| struct GEPs, arrays in structs | `EState`, `DState`, `bz_stream`, `bzFile` | constant byte offsets from the x86-64 layout |
| `i8`/`i16`/`i32`/`i64`, `i1` | everywhere | `Bits N` (value and mask) |
| `and`, `or`, `xor`, `trunc`, `zext`, `sext`, shifts | everywhere | the per-bit operations above |
| `switch` (16) | `BZ2_decompress`'s state machine, `BZ2_bzCompress` | a chain of `if`s; duplicate edges share phi values |
| calls between library functions | everywhere | `E.call "g" [Val...]` |
| function pointers through struct fields | `bzalloc`/`bzfree` | `Ptr.fn`, `callInd E p args` |
| varargs (`fprintf` in the assert and verbose paths) | `BZ2_bz__AssertH__fail`, `VPrintf` | an ordinary external call with all arguments (`callExt`) |
| `malloc`/`free`, `FILE*` functions | `bzlib.c` | external calls through `Env`; `Libc` gives `malloc`/`free`/`exit` |
| `llvm.memset` | `bzopen_or_bzdopen` | `memset` |
| `alloca` (32, address-taken locals, local arrays) | sorts, `sendMTFValues`, stdio layer | `alloca E n`: fresh stack objects with no defined bit, taking room from `E.stack` (`Stop.stack` past it), killed on return (`frame`) |
| `ptrtoint` (a pointer difference; null tests that `simplifycfg` made integer compares) | `generateMTFValues`; `BZ2_bzWrite`, `BZ2_bzRead`, `BZ2_bzReadClose` | `E.addr` of the object plus the offset, tagged with the object |
| pointer `icmp` (`eq`, `ne`) | everywhere | `ptrEq E`, `ptrNe E` (the `Env` carries the quirks) |
| globals (CRC table, `BZ2_rNums`, `incs`, strings, `bzerrorstrings`) | all objects | `E.glob`, `Lifted/Globals.lean` |
| `undef` operand (1) | `sendMTFValues`'s `nSelectors` phi | `E.arb`: no defined bit |
| `unreachable` (1) | after `exit` | `ub "unreachable"` |
| floating point | verbose statistics in `BZ2_blockSort`, `sendMTFValues` | `Bits 32`/`Bits 64` |

Nothing in the 64 functions was left unlifted.

### Checked against the C library

`tests/run-library.sh` compares the lifted compressor's streams with the C library built
from `upstream/` and checks that the lifted decompressor recovers the original inputs.
It covers a sentence, empty input,
2,000 identical bytes and two deterministic sequences (3,000 bytes over 256 symbols and
20,000 over four). It checks the output masks on both calls in each run.

These runs cover the allocation callbacks, pointer fields, the pointer difference in
`generateMTFValues` and both sorting paths. They run at zero verbosity. The stdio examples
exercise separate models of external calls. `tests/Rules.lean` pairs failing and passing
cases, including operations absent from the 64 lifted functions such as `inttoptr`,
relational pointer comparisons and `memcpy`. `verify.sh` runs both suites.

The rules found one UB in the library, and C has it too: the check `s->strm != strm`
(`upstream/bzlib.c:414`, `474`, `815`, `868`) compares a pointer to a dead object when a
copied stream outlives the original (C11 6.2.4p2). `fn/BZ2_bzCompressEnd/Example.lean:73`
runs it for one function, `tests/DeadOwner.lean` for all four, and `trial/bugs.toml` has the
entry (`bzip2-owner-check-dangling-pointer`). No other new stop comes from a rule that is
stricter than C. The quirk `cmpDeadPtr` defines this one comparison. `Example.lean` and
`tests/DeadOwner.lean` run it with the quirk on, with the dead owner at another address than the
stream's (the check returns `BZ_PARAM_ERROR`) and at the stream's (it passes).

## Quirks (`Bzip2/Bridge/Quirks.lean`)

The semantics is strict C: where C leaves behaviour undefined, a run stops with `Stop.ub`. A
*quirk* is a named, opt-in definition of one specific piece of that undefined behaviour, for code
that real compilers run with a definite meaning. It is a `Bool` field of `structure Quirks`, all
`false` by default (`Quirks.strict`), in `Env.quirks`; the semantics reads it where the UB is.
The definition of the quirk (its doc string, `Quirks.lean`) gives the C clause, what it defines, why
that is reasonable, the code of libbz2 that needs it (`file:line`) and the `trial/bugs.toml` entry;
a `Stop.ub` that a quirk would define says so in its message.

**With every quirk off the semantics is the strict one.** `ptrEq E`/`ptrNe E` accept exactly the
pointers that may be used (`Comparable.iff_usable`, `Proofs/Ops.lean`), compare two of them as
before (`run_ptrEq`, `run_ptrNe`: provenance and offset) and stop with UB on any other
(`ptrEq_strict`, `ptrNe_strict`); `tests/Rules.lean` runs the same cases with the quirk off and on.

**Every theorem without a quirk is a result about strict C.** It holds for every `E.quirks`
(`E` is universally quantified, quirks included), and it never says anything about them: no
`E.quirks = Quirks.strict`, no quirk `= false`, as a hypothesis. A theorem that relies on a quirk
has the hypothesis `E.quirks.<name> = true`, one for each quirk it needs, and no other assumption
about quirks. A results record lists such theorems after the strict ones, and `quirks = [...]`
names exactly the quirks its theorems' statements mention. Its level is the strict theorems'; a
theorem under a quirk is extra, never a substitute. `tools/check_task.py` enforces it: every name
is a field of `Quirks`; the list is the set of quirks whose constant `Bzip2.Bridge.Quirks.<name>`
occurs in a statement (a record that needs one it does not list fails, and so does one that lists
one no theorem needs). The statement checker requires a quantified environment in applications
of `lifted` and `entry` and checks each quirk hypothesis against that environment. The level
checks (a theorem, the oracle, a `Bzip2.Spec` constant) look at the strict theorems only.
`tests/run-checks.sh` exercises the record checker and the Lean analysis of theorem statements.
A function task never adds a quirk (`AGENTS.md`).

| Quirk | The UB it defines | Definition | Why it is reasonable | The code that needs it | `bugs.toml` entry |
|---|---|---|---|---|---|
| `cmpDeadPtr` | `==` or `!=` with an operand that points into an object whose lifetime ended: the pointer is indeterminate (C11 6.2.4p2), and using its value is UB (6.5.9) | `ptrEq E`, `ptrNe E` accept such a pointer (a dead `.mem b o`, the object exists) and compare addresses: the object's address plus `o`, as `ptrtoint` computes it, without its other checks. It is unequal to null and to a function pointer, and equal to a pointer into any object, dead or live, at the same address. Two usable pointers compare as before (provenance and offset), and only a comparison with a dead pointer looks at addresses | compilers compare the addresses: gcc 12.2 and clang 14, at `-O0` and `-O2`, return `BZ_PARAM_ERROR` from all four checks on a copy whose original was freed, and clang's check passes when the copy sits at the original's address (`trial/bugs.toml`). The address of a dead object is what it was, and an allocator may give it to a new object (`Placement.reuse`). WG14 has proposals to drop the rule ("pointer zap", N2369) | `upstream/bzlib.c:414`, `474`, `815`, `868`: the owner check `s->strm != strm` of `BZ2_bzCompress`, `BZ2_bzCompressEnd`, `BZ2_bzDecompress`, `BZ2_bzDecompressEnd`, when a copied stream outlives the original | `bzip2-owner-check-dangling-pointer` |

What `cmpDeadPtr` leaves undefined (`tests/Rules.lean` runs each with the quirk on): a relational
comparison of a dead pointer, `ptrtoint`, a dereference, arithmetic, a call, `free`, and the
pointer as an argument of an external function (`callExt`). A pointer without provenance or an
invalid one stays UB in every use but copying, comparisons included. So under the quirk
`BZ2_bzCompressEnd` compares a dead owner (`fn/BZ2_bzCompressEnd/Proof.lean`, last section: a
dead owner at another address gets `BZ_PARAM_ERROR`; at the stream's address the check passes and
the teardown frees the workspaces and the state, which is the hazard), and a dead workspace or
`opaque` pointer is still UB at the call of `bzfree`.

## The stack

`Env.stack` is the budget for live stack objects, in bytes (default 8 MiB). `Mem.stackUse m`
adds up `Mem.reserve n = 16 * (n / 16 + 1)` for each live stack object of size `n`, using integer
division. The next multiple of 16 strictly above `n` leaves a gap after the object. These are
**bytes of the semantics' objects**. Compiled frames can also hold saved registers, return
addresses and spills, or omit an object kept in a register.

`StackRoom E m X` means `Mem.stackUse m + X ≤ E.stack`. An `alloca E n` with insufficient room
for `Mem.reserve n` stops with **`Stop.stack`**. Like `Stop.fuel`, this is a resource stop.
Running out of stack says nothing about undefined behaviour in the program. With room, the
allocation succeeds. Returning from a `frame` ends the lifetimes of its stack objects and
restores the caller's room.

**Placement.** Each stack object records the address chosen by `E.stackPlace m n`. The
placement owes a proof of `Placement.StackOk`. Given both the byte budget and address space
(`Placement.Room E m n`), it must satisfy `Placement.Guarantee` among the live objects,
however the heap blocks are arranged. The default `Placement.reuse` puts the object above
the highest live one. It can reuse a returned frame's address. See `Placement.reuse_stackOk`
and `Env.stackOk_default` in `Proofs/Layout.lean`, and `alloca_legal` in `Proofs/Stack.lean`.
The function theorems take only the byte budget and hold for every placement. For example,
`hbMakeCodeLengths_refines` records the three arrays at their actual addresses (`aH`, `aW`,
`aP` in `fn/BZ2_hbMakeCodeLengths/Mem.lean`), dead on return. A heap allocation still may
return null. `tests/Rules.lean` exercises both reuse and the budget.

**Bounds.** Each function at L1 or above records `stack = X` and proves `<f>_stack` in
`fn/<f>/Stack.lean` (`assertHFail_stack` for `BZ2_bz__AssertH__fail`, whose double underscores
the naming linter rejects). Every theorem in its record takes `StackRoom E m X`. The stack
theorem covers **all inputs**, including UB, and all fuel values. The run cannot stop with
`Stop.stack`. On return it preserves the live stack objects and their sizes (`Mem.Same`),
hence also `Mem.stackUse`. Quantifying over the budget bounds the extra stack used by the
call. Each `Example.lean` demonstrates the specified outcome with exactly `X` bytes free,
including `exit(3)` for the assertion handler. At 5216 bytes `BZ2_hbMakeCodeLengths` returns,
and at 5200 it stops with `Stop.stack`. Zero is already the least possible bound.

**Calls.** An arbitrary `E.call` can itself stop with `Stop.stack`. Only a caller's stack
theorem takes the extra hypothesis `E.CallsFit B`. Each pair `(f, Y)` in `B` says that a call
of `f` with `StackRoom E m Y` avoids `Stop.stack` and restores the live stack objects on return.
A library call uses the callee's proved bound. External functions such as `fprintf` use
zero bytes of the model's stack. The single wildcard entry `("*", 0)` for indirect calls
covers every possible target. **This is an assumption about user code**, including the
`bzalloc` and `bzfree` callbacks.

The caller needs its own frame plus the **largest** callee bound. Successive calls can
reuse that space. `Env.CallFits.of_stack` turns a lifted callee's stack theorem into the
corresponding guarantee for `E.call`. In `tests/StackLink.lean`, `send_calls` proves the full
`CallsFit` list for `sendMTFValues` through `Library.link` at any fuel, assuming only the two
external bounds on `fprintf` and `exit`. The test also checks the entry block's 96 bytes
and the block calling `BZ2_hbMakeCodeLengths` with 5216 bytes left. `tools/check_task.py`
checks the callee names against the lifted operations, the bounds against the records, and
the total against the frame plus the maximum (`RECIPES.md`).

The table lists all 64 functions. The eleven marked **yes** have proofs. For the others,
the numbers are computed from the lifted allocations and calls with zero-byte callbacks.
The sizes in parentheses are the original allocation sizes before rounding.

| Function | Own objects | Largest callee | Bound `X` | Proved |
|---|---|---|---|---|
| `BZ2_bzBuffToBuffCompress` | 96 | `BZ2_bzCompress` 5312 | 5408 | |
| `BZ2_bzclose` | 16 | `BZ2_bzWriteClose` 5312 | 5328 | |
| `BZ2_bzwrite` | 16 | `BZ2_bzWrite` 5312 | 5328 | |
| `BZ2_bzWriteClose` | 0 | `BZ2_bzWriteClose64` 5312 | 5312 | |
| `BZ2_bzWrite`, `BZ2_bzWriteClose64` | 0 | `BZ2_bzCompress` 5312 | 5312 | |
| `BZ2_bzCompress` | 0 | `handle_compress` 5312 | 5312 | |
| `handle_compress` | 0 | `BZ2_compressBlock` 5312 | 5312 | |
| `BZ2_compressBlock` | 0 | `sendMTFValues` 5312 | 5312 | |
| `sendMTFValues` | 96 (12, 24, 6, 16) | `BZ2_hbMakeCodeLengths` 5216 | 5312 | |
| `BZ2_hbMakeCodeLengths` | 5216 (1040, 2064, 2064) | `BZ2_bz__AssertH__fail` 0 | 5216 | yes |
| `BZ2_bzopen`, `BZ2_bzdopen` | 0 | `bzopen_or_bzdopen` 5040 | 5040 | |
| `bzopen_or_bzdopen` | 5040 (4, 5000, 10) | | 5040 | |
| `BZ2_blockSort` | 16 | `mainSort` 4688 | 4704 | |
| `mainSort` | 3392 (1024, 256, 1024, 1024) | `mainQSort3` 1296 | 4688 | |
| `fallbackSort` | 2080 (1028, 1024) | `fallbackQSort3` 832 | 2912 | |
| `mainQSort3` | 1296 (400, 400, 400, 12, 12, 12) | | 1296 | |
| `fallbackQSort3` | 832 (400, 400) | | 832 | |
| `generateMTFValues` | 272 (256) | | 272 | |
| `BZ2_bzBuffToBuffDecompress` | 96 | `BZ2_bzDecompress` 16 | 112 | |
| `BZ2_bzread` | 16 | `BZ2_bzRead` 16 | 32 | |
| `BZ2_bzRead` | 0 | `BZ2_bzDecompress` 16 | 16 | |
| `BZ2_bzDecompress` | 0 | `BZ2_decompress` 16 | 16 | |
| `BZ2_decompress` | 16 (6) | | 16 | |
| `BZ2_bzCompressEnd`, `BZ2_bz__AssertH__fail`, `BZ2_bzlibVersion`, `BZ2_hbAssignCodes`, `BZ2_hbCreateDecodeTables`, `add_pair_to_block`, `bsW`, `mainGtU`, `myfeof`, `unRLE_obuf_to_output_FAST` | 0 | | 0 | yes |
| `BZ2_bsInitWrite`, `BZ2_bzCompressInit`, `BZ2_bzDecompressEnd`, `BZ2_bzDecompressInit`, `BZ2_bzReadClose`, `BZ2_bzReadGetUnused` | 0 | | 0 | |
| `BZ2_bzReadOpen`, `BZ2_bzWriteOpen`, `BZ2_bzerror`, `BZ2_bzflush`, `BZ2_indexIntoF`, `bsFinishWrite` | 0 | | 0 | |
| `bsPutUChar`, `bsPutUInt32`, `bz_config_ok`, `copy_input_until_stop`, `copy_output_until_stop`, `default_bzalloc` | 0 | | 0 | |
| `default_bzfree`, `fallbackSimpleSort`, `flush_RL`, `init_RL`, `isempty_RL`, `mainSimpleSort` | 0 | | 0 | |
| `makeMaps_d`, `makeMaps_e`, `mmed3`, `prepare_new_block`, `unRLE_obuf_to_output_SMALL` | 0 | | 0 | |

## C's stdio (`Bzip2/Bridge/Stdio.lean`)

`Contract E L` is what a proof may assume of the C library behind `E` for `fread`, `fwrite`,
`fgetc`, `ungetc`, `ferror`, `fflush`, `fclose`, `fopen`, `fdopen`, `strcat`, `strcmp` and
`__ctype_b_loc`, as `callExt` calls them. `L : Lib` is the environment's own reading of memory:
`L.Holds d f F m` says that the stream pointer `f` stands for the oracle's `File` `F`, open in
direction `d` (`.read` or `.write`), and `L.Own m` is the *footprint*, the bytes that belong to
the C library. Nothing is said about where a `FILE` is or what it contains.

- **Each call** returns what the function on `File` returns, and leaves `f` holding the next
  file. It changes only the footprint and, for `fread` and `strcat`, the bytes they deliver
  (`L.Step`), and every other stream holds what it held (`L.Others`). It may allocate, and only
  new objects may join the footprint.
- **A change outside the footprint** (a store, a new object, `free`) keeps all of that (`frame`).
  The footprint lies in the objects there are (`own_lt`) and is apart from the globals of libbz2
  (`own_globals`). That it is apart from the buffers and handles of the caller is a hypothesis of
  each theorem about them.
- **What a call needs**: an open stream of its direction, `n` writable bytes for `fread`, `n`
  defined ones for `fwrite`, C strings for `fopen` and the string functions, all outside the
  footprint. `ungetc` is only for the byte the call of `fgetc` just before it returned.
- **`fopen` and `fdopen`** answer what `L.Opens` says of the source and direction, with the mode
  string `"rb"` or `"wb"`. `L.HostIs` relates a memory to the oracle's `Host`.

The module doc gives the reason for each choice. The contract can be met: `Stdio/Model.lean`
is a C library that keeps its files in memory as plain bytes, `Meets.contract` proves every clause
for it, and `Meets.hostIs_start` gives a memory for every `Host` whose file to open is not
already closed.

## Fuzzing the lifted code

Nothing proves that `tools/lift_llvm.py` and `Semantics.lean` mean what Clang and LLVM mean. The
harnesses in `fuzz/` test it: the lifted library, compiled by Lean's compiler and run by the
semantics through `Library.link` (`fuzz/ffi/Bzip2/BridgeFfi.lean`), against `upstream/` compiled by
Clang with ASan and UBSan. From `projects/bzip2`, in the image:

```
sh bridge/fuzz/build.sh                         # into bridge/fuzz/build/, ignored by git
sh bridge/fuzz/self-test.sh                     # a minute of each harness, then planted mistakes
sh bridge/fuzz/run.sh decompress_lifted 600     # or compress_lifted; the corpus is kept
sh bridge/fuzz/coverage.sh decompress_lifted    # the code of upstream/*.c the corpus reaches
```

| Harness | Function | From the input |
|---|---|---|
| `decompress_lifted` | `BZ2_bzBuffToBuffDecompress` | `small`, the size of the destination, the stream |
| `compress_lifted` | `BZ2_bzBuffToBuffCompress` | level, work factor, the size of the destination, the data |

**Compared:** the return value, `*destLen`, and every byte of the destination, after an error too:
a byte the lifted run wrote has the same value in C, and one it did not write is untouched in C.
A lifted run that stops (`Stop.ub`, `Stop.stack`, `Stop.fuel`, `Stop.exit`) is a failure and
prints the stop's message, and so is an undefined bit in what the function hands back.

**Not compared:**
- the other public functions, the stdio layer, verbosity above 0, and an allocation that fails;
- memory other than the destination and `*destLen`;
- a missing sign extension: the only values these functions sign-extend are indices and sizes
  given to `malloc`, never negative in a run without UB, so planting that mistake changes nothing;
- inputs past the size limits below.

**Limits.** The lifted code needs microseconds for a basic block. A stream has at most 8192 bytes,
its destination at most 20000, and the data to compress at most 12000 (`mainSort` starts at 10000).
A stream is left out if it has a block of more than 100000 bytes, all that level 1 allows: 40 bytes
of input can hold a block of 900000, which took from 35 seconds to more than 100.
`fuzz/block_size.c` finds the size with a libbz2 of its own that is not instrumented, so these
inputs count in no coverage.

**Fuel and stack.** The fuel is 20000000 blocks for each call of a function. The most any input
needed, by bisection, was 5.1 million for decompression (8192 bytes of one-bit codes that each move
a symbol from the end of the list to its front) and 3.2 million for compression (12000 bytes of
noise: `generateMTFValues` moves up to 256 entries for each). The stack is exactly the bound the
table in "The stack" computes, 112 and 5408 bytes, so a `Stop.stack` would refute the table.

**Speed and coverage.** One process of each harness, ten minutes from the seeds, nothing found:

| Harness | Inputs per second | `blocksort.c` | `huffman.c` | `compress.c` | `decompress.c` | `bzlib.c` |
|---|---|---|---|---|---|---|
| `decompress_lifted` | 16 (9843 inputs) | 0 | 24.7% | 0 | 96.2% | 33.6% |
| `compress_lifted` | 1.5 (890 inputs) | 98.5% | 67.5% | 96.6% | 0 | 24.2% |

These are lines (`coverage.sh` prints branches too). What is missing of `bzlib.c` and
`huffman.c` is mostly the stdio layer, which neither reaches, and the code of the other direction.
`decompress_lifted` prints how many streams it left out for a large block: 1 to 2 in 100.

**A longer campaign.** One process runs on one core, so start one for each core. libFuzzer writes a
log for each job into the current directory:

```
cd bridge/fuzz/build && sh ../run.sh compress_lifted 28800 -jobs=32 -workers=32
```

A failure is saved in `build/artifacts/<harness>/`, and `build/<harness> FILE` runs it again. Reduce
it (`-minimize_crash=1`), save it in `fuzz/findings/`, and record which side is wrong in
`trial/bugs.toml`.

## Stage 0: which lifter (decided 2026-12-04)

**Option A, upstream lean-mlir: rejected.**
- Its toolchain is `nightly-2025-12-01`, about ten releases behind our Lean 4.36.
- Its LLVM dialect is integer operations on bitvectors, with no memory, pointers, branches or
  loops.

**Option B, a focused lifter: chosen.** It is shallow (each block a Lean definition, so `simp`
steps through the code and proofs read like the IR) and strict (anything outside the subset
stops the lift with the offending line).

## From round 0 to L4

`fn/BZ2_hbAssignCodes/Proof.lean` proves safety, termination and the oracle loops' codes
in `hbAssignCodes_refines`. With every length in `[minLen, maxLen]`, `hbAssignCodes_correct`
gives the codes of `Oracle.Compress.Huffman.assignCodes`. The arrays may now be at
offsets in the same allocation if their byte ranges are disjoint. `entry_spec` gives
the specification at the call boundary.

## Linking proofs

`Bzip2/Bridge/Linked/` proves `linked_spec` for all 64 lifted libbz2 functions, including
`BZ2_bzBuffToBuffCompress` and `BZ2_bzBuffToBuffDecompress`. From each theorem's stated
depth onward, calling that function through `Library.link base n` meets its existing `Spec`.
At depth `fuel + 1`, the dispatcher runs the entry with fuel `fuel` in `Library.link base fuel`.
The bound covers the entry, its linked callees and one dispatch step. The buffer functions'
proofs use the linked stream functions and the default free callback. Their allocator
contracts rely on the base environment's `malloc` and `free`; the decompressor's parser
also relies on its `fprintf` clause, and the compressor requires an address-fitting stack
placement for its MTF array.

These are call-boundary specifications, with the argument and memory preconditions in
`fn/<function>/Spec.lean`. `Bzip2/Bridge/Closed.lean` proves `compress_closed` and
`decompress_closed` from the initial globals and the bridge's default allocator. On
`BZ_OK`, compression produces a valid bzip2 stream and decompression identifies the
output with the decoded format stream. `decompress_closed_ok` proves that any valid first
stream returns `BZ_OK` when its decoded output fits the destination, including at equal size.
`roundtrip_closed_ok` composes the two linked calls: if compression returns `BZ_OK` and the
third buffer holds the input, decompression returns `BZ_OK` and the third buffer holds the
original input. Its third buffer and length word are checked in the initial memory and must occupy
objects separate from compression's output and length word. The compressed source bytes
follow from the compressor postcondition, and format validity ensures that the stream is
nonempty. For the sequential call, heap allocation uses `Placement.reuse`. Its next
address depends only on live objects, and the compressor leaves every new object dead;
the caller's initial address bound therefore suffices after compression. The guarded
stack placement uses reuse wherever the address fits in 64 bits. Plain reuse alone
does not satisfy the compressor's unconditional MTF address bound when memory reaches
the top of the address space.
`sample_closed_premises` checks that one concrete stdio environment, memory, and pair of
empty-buffer calls satisfy every premise of both closed theorems at a common link depth.
`round_ok_premises` checks a separate concrete layout and a reuse allocator against every
premise of the sequential theorem, including the third buffer's room; its empty input reaches `BZ_STREAM_END` in the Oracle
with 100 bytes of compression output space.
`compress_roundtrip_stream` also proves that, when the linked compressor returns `BZ_OK`,
the one-stream decoder reads its output back to the input bytes; the compressed bytes and
their length are present in the caller's memory. The sequential library call theorem also
requires a third output buffer and length word that compression leaves untouched.
Showing that the first call returns `BZ_OK` from a destination size alone remains a followup:
the compressor needs a bound on the size of its compressed stream.

## What a caller must do

Use valid, live buffers for every byte the call reads or writes. Keep input and output byte
regions disjoint, including the output length word. Keep a stream and its state in place and
unchanged between calls, and use allocation and free callbacks that honor their contracts.
Pass an open `FILE *` in the direction required by the read or write operation. Pass a
non-null handle to `BZ2_bzread` and `BZ2_bzerror`.

After `BZ_DATA_ERROR`, `BZ_DATA_ERROR_MAGIC`, or `BZ_MEM_ERROR`, close the affected stream;
do not make another decompress or read call on it. See the
[call-after-error note](../docs/upstream-bugs/stream-vm-call-after-error.md).

These proofs cover corrupt input, out-of-range parameters, and calls in the wrong order
through their specified error codes. They do not cover verbosity 2 through 4 where a
function's record requires less than 2, more than about 21 GB of input to one
decompression, or a failing `malloc` in either buffer function. They also do not model
threads or files modified concurrently by another actor.

`tests/linked-specs.sh` discovers and builds the linked modules. Each `<f>.lean` except
`Basic.lean` must itself declare the theorem `Bzip2.Bridge.Linked.<f>.linked_spec`.
The script prints each theorem's axioms and rejects any outside `propext`, `Classical.choice`
and `Quot.sound`.
`verify.sh` runs this audit through `tests/run-checks.sh`. See `AGENTS.md` for the recipe
for later linking proofs.
