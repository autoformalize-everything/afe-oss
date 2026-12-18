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
  function with a results record has a `Stack.lean`, which proves its stack bound `<f>_stack`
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
  placement of stack objects, legal whatever the heap holds (`Placement.reuse_stackOk`).
  `Proofs/Stack.lean`: what the lifted code does to `Mem.stackUse` (`StackNeutral`, the tactic
  `stack_neutral`), and what `alloca` puts where (`alloca_legal`).
- `check-task.sh` (with `tools/check_task.py`), `verify.sh`, `upstream.sha256`: the checks.
  `tests/run-checks.sh` tests the check's rules about quirks and about the stack (below).
- `tests/`: `Rules.lean`, a case for each rule of the semantics where it fires and the nearest
  case where it does not, the quirk `cmpDeadPtr` off and on, and the placements; and
  `DeadOwner.lean`, the one UB the rules found in the library, on the four lifted functions that
  have it, with the quirk off and on (`run-rules.sh` runs both); and the differential
  test: the lifted `BZ2_bzBuffToBuffCompress` and `BZ2_bzBuffToBuffDecompress`, run by `#eval`
  in Lean through `Library.link`, are compared with the C library on five inputs
  (`run-library.sh`).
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

## The stack (`Env.stack`, `Stop.stack`)

The stack is a resource, and a theorem about a function that has stack objects says how much of it
the function needs. C does not define running out of stack, so a run that stops for it says
nothing about the program: the semantics gives it a stop of its own, and each function's need is a
theorem.

- **The budget.** `Mem.stackUse m` adds up what the live stack objects of `m` take, each as the
  layout reserves it: `Mem.reserve n = 16 * (n / 16 + 1)`, the size rounded up to a multiple of 16
  with a gap of at least one byte (the gap that keeps a one-past pointer from equalling the next
  object's address). A dead object (a frame that returned: `frame`'s `killStack`) takes nothing;
  heap blocks and globals are not stack objects. `Env.stack` (default 8 MiB) is the bytes
  available to stack objects: what is left of the thread's stack. **These are bytes of the
  semantics' objects, not of the machine stack.** A compiled frame also holds a return address,
  saved registers and spills, and can keep an object in a register: a bound here says nothing about
  how deep the machine's stack gets.
- **Running out.** `alloca E n` stops with `Stop.stack` when `stackUse m + reserve n` would pass
  `E.stack`: a resource stop, like `Stop.fuel`, and never `Stop.ub` (running out of stack is not a
  property of the program's values, and C does not define it); no `fires`/`ubMsg` test sees it.
  Within the room `alloca` always succeeds. `tests/RunLibrary.lean` reports it as "out of stack".
- **Where the object goes.** `alloca` puts the object where `E.stackPlace m n` says, records the
  address in the object (`Obj.addr`; a dead object keeps it) and does not check it: the placement
  must give a legal address (`Placement.Guarantee`) to every allocation that keeps `stackUse` within
  `E.stack`, whatever the heap holds (`Placement.StackOk`), as an operating system reserves a
  thread's stack, so the room is the `Env`'s to provide. The default `Placement.reuse` puts the
  object above every live one, wherever they lie, and so meets it while the memory has room
  (`Placement.Room`, as the heap's placements): `Placement.reuse_stackOk`, `Env.stackOk_default`,
  and `alloca_legal` for the object `alloca` pushes (`Proofs/Layout.lean`, `Proofs/Stack.lean`).
  Heap allocation is unchanged: `malloc` may return null (`Libc.mallocAt`). A frame that returned
  left dead objects, so the next frame's objects take their addresses (`tests/Rules.lean` runs it,
  with a heap block that was freed too); `Placement.fresh` is the placement that never reuses one.
  No theorem needs more of the placement than the room (`StackRoom`): where a postcondition gives
  the final memory exactly, the stack objects of the run carry the addresses the placement gave
  them, dead after the return (`BZ2_hbMakeCodeLengths_refines`: `aH`, `aW`, `aP` in
  `fn/BZ2_hbMakeCodeLengths/Mem.lean`, which are `E.stackPlace` of the memory each was placed in),
  so a theorem holds for every placement that meets C's guarantees, reuse included.
- **`StackRoom E m X`** is `stackUse m + X ≤ E.stack`: room for `X` more bytes of stack objects. Every
  theorem of a results record takes `StackRoom E m X` with its function's `X`, and nothing else
  about the stack. The record says it (`stack = X`), and `tools/check_task.py` checks that
  (`tests/run-checks.sh` tests the check).
- **`<f>_stack`** (in `fn/<f>/Stack.lean`; `assertHFail_stack` for `BZ2_bz__AssertH__fail`,
  whose `__` the naming linter rejects in a declaration name) is the bound: in any `Env`, from any
  memory `m` with `StackRoom E m X`, on any arguments and with any fuel, `(entry E fuel args).run
  m` never stops with `Stop.stack`, and when it returns `stackUse` of the final memory is
  `stackUse m`: the frame's objects are dead. It holds on every input, undefined behaviour
  included, so it needs nothing of the arguments or the memory. As `E.stack` is quantified, it says the run never takes
  more than `X` bytes beyond what was in use at the call. `X` is a numeral (libbz2 has no
  recursion and no variable-length array, so it does not depend on the input). Each function's
  `Example.lean` shows `X` is the least bound: it runs the function in a memory where it returns
  with `StackRoom E m X` and nothing to spare, and, for `BZ2_hbMakeCodeLengths`, stops with
  `Stop.stack` with one 16-byte step less room. A function whose bound is 0 has no step to
  take: its run returns with `E.stack = 0`, the least room there is. The proof (`Proofs/Stack.lean`)
  is one lemma per block, `StackNeutral` (a block that makes no `alloca`: the tactic
  `stack_neutral`, or `stack_neutral_calls hc` when its calls fit) or, for
  `BZ2_hbMakeCodeLengths`, `StackWithin` (the three `alloca`s of its entry block, then neutral
  blocks).
- **Calls.** A caller's bound is its own objects plus the largest bound of any callee at any call
  site (`RECIPES.md`). The callee is the `Env`'s (`E.call`), and an arbitrary `E.call` can stop with
  `Stop.stack` itself (`fun _ _ => throw .stack`), so no statement about a caller alone is true for
  every `E`. **The `<f>_stack` theorems of the four functions that make calls take one more
  hypothesis, `E.CallsFit P`**: the calls of `E` to the functions `P` names never stop with
  `Stop.stack` from a memory with room (`StackRoom E m 0`) and leave the live stack objects as
  they were (`Mem.Same`). The callees of these four all have bound 0 (the other library
  functions among them have their own `_stack` theorems, which give `CallsFit` for their entries by
  `Env.CallsFit.of_neutral`, as `fn/BZ2_bz__AssertH__fail/Example.lean` does for
  `BZ2_bzlibVersion`; an `Env`'s stub that changes nothing gives it by `Env.CallsFit.of_unchanged`):
  `myfeof` (`fgetc`, `ungetc`), `BZ2_bz__AssertH__fail` (`BZ2_bzlibVersion`, `fprintf`, `exit`),
  `BZ2_bzCompressEnd` (the `bzfree` callback, through `callInd`) and `BZ2_hbMakeCodeLengths`
  (`BZ2_bz__AssertH__fail`). The other seven functions with records make no call, and their
  `<f>_stack` theorems take `StackRoom E m X` and nothing else. A caller whose callee needs `Y`
  bytes assumes the same of the call with room `Y` instead of 0 and has `X = own + Y`.

The bound of each function that allocates, or calls one that does. It is computed from the lifted
code by the rule above (the sizes in `alloca E n`, `Mem.reserve` of each, and the callees named in
`E.call`; calls outside the library, `callExt` and `callInd`, add nothing): **only the eleven
functions that have a results record are proved**, the rest are the number a function task would
prove. The other functions, 39 in all with the ten at the end of the table, allocate nothing and
call nothing that does: 0.

| Function | Own objects | Largest callee | Bound `X` | Proved |
|---|---|---|---|---|
| `BZ2_bzBuffToBuffCompress` | 96 | `BZ2_bzCompress` 5312 | 5408 | |
| `BZ2_bzclose` | 16 | `BZ2_bzWriteClose` 5312 | 5328 | |
| `BZ2_bzwrite` | 16 | `BZ2_bzWrite` 5312 | 5328 | |
| `BZ2_bzCompress`, `BZ2_bzWrite`, `BZ2_bzWriteClose`, `BZ2_bzWriteClose64`, `BZ2_compressBlock`, `handle_compress` | 0 | `sendMTFValues` 5312 (down the chain) | 5312 | |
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
| `BZ2_bzDecompress`, `BZ2_bzRead` | 0 | `BZ2_decompress` 16 | 16 | |
| `BZ2_decompress` | 16 (6) | | 16 | |
| `BZ2_bzCompressEnd`, `BZ2_bz__AssertH__fail`, `BZ2_bzlibVersion`, `BZ2_hbAssignCodes`, `BZ2_hbCreateDecodeTables`, `add_pair_to_block`, `bsW`, `mainGtU`, `myfeof`, `unRLE_obuf_to_output_FAST` | 0 | | 0 | yes |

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

There is no general lemma that `Library.link base n` meets the callees' specifications
for large `n`. L3 theorems quantify over environments meeting these specifications
(see `AGENTS.md`).
