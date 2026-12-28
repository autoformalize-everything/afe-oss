import fn.BZ2_decompress.Lifted
import fn.BZ2_decompress.StateMem
import fn.BZ2_decompress.OwnedBlocks
import fn.BZ2_bzDecompressInit.Spec
import fn.makeMaps_d.Spec
import fn.BZ2_indexIntoF.Spec
import Bzip2.Oracle.Stream.Decompress.Parser

/-!
# `BZ2_decompress`: the state relation and the shape of the proof

The function (`decompress.c:106-647`) is a parser resumed by label: `s->state` says where a call
stopped, and a `switch` (`decompress.c:195`) goes back there. The proof is cut the same way. An
*arm* is the code from one label to the next one, or to a `return`. This file states the relation
between the lifted code's memory and the Oracle's parsing state, and what an arm proves. It
includes the Oracle correspondence `arm_eq_armF`. The companion files prove the lifted blocks.

## What to prove for a label

`ArmSpec E pc bound`, for your label `pc`: from `labelBlock L x pc`, on a memory `m` with
`Rep L g pc x s m` for a state with `Inv pc s`, after at most `bound` blocks the run is at a
block `l` with memory `m'` satisfying `ArmPost E pc L g s m r s' l m'`. This protects old bytes
outside `Own L s` and gives `Post` in the same layout except that `magic4` can allocate the
block arrays, record their locations in a new layout (`Workspaces`) and let the allocator
change its own bytes, `L.heap`. Here
`(r, s')` is what `armF pc` does with `s`. `armF` is `Parser.arm` but that the six labels of the
symbols end with `.finish` where `Parser.arm` calls `finishBlock` (`arm_eq_armF`).

`Post` says, by `r`:
- a label `next`: `l = labelBlock L x' next`, and `Inv next s'` and `Rep .. next x' s' m'`;
- `.finish`: `AtFinish` (the run is at the block of `decompress.c:497`);
- `needInput`: `l = exitBlock L x' 0`, `Rep` and `Inv` at `s'.pc`, and `s->state` is its code;
- `streamEnd`: the exit with 4, the stored combined CRC and `s->state = BZ_X_IDLE`;
- another return: only `l = exitBlock L x' (retCode e)`.

The layout records the input's starting position and the eight original bytes of `next_in`.
Keep these fixed across arms. Use `Cursor.change` on the readers before and after `GET_BITS`,
or `ArmPost.nextIn` for the whole arm. The slot advances even on the last byte
(`decompress.c:60`) and stays byte-for-byte unchanged when the position is unchanged.

On a continuing result it also carries `currBlockNo`: the value is unchanged except after
`blkhdr6`, which increments it (`decompress.c:237`). The `inUse16` array has 16 entries at every
label. During the RUNA/RUNB loop, `N` is a power of two; `runDigit_bounds` preserves its bound.

`ArmSpec` takes `StackRoom E m 0`, `Callees E` (the specs of `makeMaps_d`,
`BZ2_hbCreateDecodeTables`, `BZ2_indexIntoF`, `default_bzalloc` and the `fprintf` contract),
and `ArmEnv`.
The latter supplies the globals for verbose output and, at `magic4`, the allocation
outcomes for the stream callback in `Body.allocator` with the separation of the allocator's
bytes `L.heap` from the regions the function reads (`HeapApart`). `blkhdr6` also needs
`g.currBlockNo ≠ BitVec.intMax 32`, because `s->currBlockNo++` (`decompress.c:237`) is a signed
increment that the lifted code leaves undefined at the maximum.

## The lemmas to use

`StateArm.lean` (and `StateBits.lean`, `StateMem.lean` under it):
- `label_bits`: from the label's block through `s->state = ..` and the loop of `GET_BITS`. Give it
  the block's equation with `gbSet` and a `GbLoop` for the loop's six blocks (both by `rfl`); it
  ends with `Filled`, at the taking block or at the exit for want of input.
- `gbTake_run` (a constant `n`), `gbTakeVar_run` (`n = zn`): the taking block; then `Filled.take`.
- `post_needInput`: the `needInput` case. `run_getBits_bind`: the Oracle's side of `getBits`.
- `gb_const`, `gb_var` (`StateBits.lean`): `GET_BITS` alone, from its loop's head, as
  `Machine.getBits`, for both ways it ends; `nnn` a constant or `zn`.
- `Core.frame`, `Reader.frame`, `Body.frame`: what a write keeps.
- `Failed`: what an error return leaves for `BZ2_bzDecompressEnd`. `Filled.failed` and
  `Mid.failed` give it at an arm's error exit, `Failed.frame` keeps it over later writes, and
  `Failed.save` (`StateEntry.lean`) over the common exit.
- `Body.header`, `Inv.header`: from one label of the header (`idx` 4 to 9) to another.

`StateBlkhdr2.lean` (`armSpec_blkhdr2`) is the model of a straight-line arm, `StateMapping1.lean`
(`armSpec_mapping1`) of an arm with loops and a callee. `StateMtf5.lean` (`mtf5_first_bits`) takes
the first bits of a symbol and stops at `lookupBlock`, where `Parser.lookup` begins.
`StateCoding2.lean` (`armSpec_coding2`) is an arm with nested loops; `StateTables.lean`
(`tableOk_create`) has `TableOk` for the tables the Oracle makes.
`StateEntry.lean` has the two ends of a call (`entry_run`, `exit_run`, `lifted_run`, and
`Between`, the memory between two calls). `StateInit.lean` has `allocatorFields_installed` and
`between_initialized`. In `StateEnv.lean`, use `AllocatorFields.loads` for the two stream
loads and `ArmEnv.fastAlloc` or `ArmEnv.smallAlloc` for the indirect calls.
They give a `GrowingFrame` over `Reach L s`; combine it with stores using `Frame.growing`,
`GrowingFrame.mono` and `GrowingFrame.trans`. `Placed.apart` separates a new array from the
`DState`, the stream, `pos` and the unread input, as `Core` and `Input` need.
`allocates_malloc` and `allocates_arena` show two allocators that meet the contract. Use
`PrintGlobals.frame` (`PrintGlobals.magic4` across the allocations), `print_header_run` and
`print_output_run` for verbose output. At the end of the symbol loop, use `atFinish_of_eob` to
establish the finish phase of `Inv` and `AtFinish.topOfLoop` to enter the Oracle's `finishBlock`.
For the second small-mode allocation, `ArmEnv.smallAlloc` gives `IntStorage` (use
`intStorage_arena` for an arena). Carry it as `Core.ll4Bits` through the parser using
`Core.frame_ll4` or `IntBytes.frame`. This justifies the old-byte load in SET_LL
(`decompress.c:538`, `AtFinish.load_ll4`).

## The relation

`Rep L g pc x s m`: `L` says where the objects are, `x` holds the locals as the label's block
takes them, `g` what the memory has and the Oracle's state does not. `Core` is what stays from
call to call, `Reader` the bit reader and the stream's input, `Body` what is read from the label
`pc` on: each clause of `Body` and of `Inv` names the labels it is for by `idx pc`.

## Labels

`labelBlock` follows the `switch` (block `bb399` of `Lifted.lean`):

| label | `s->state` | block |
|---|---|---|
| `magic1` | 10 | `bb450` |
| `magic2` | 11 | `bb522` |
| `magic3` | 12 | `bb594` |
| `magic4` | 13 | `bb666` |
| `blkhdr1` | 14 | `bb806` |
| `blkhdr2` | 15 | `bb882` |
| `blkhdr3` | 16 | `bb954` |
| `blkhdr4` | 17 | `bb1026` |
| `blkhdr5` | 18 | `bb1098` |
| `blkhdr6` | 19 | `bb1170` |
| `bcrc1` | 20 | `bb1255` |
| `bcrc2` | 21 | `bb1329` |
| `bcrc3` | 22 | `bb1403` |
| `bcrc4` | 23 | `bb1477` |
| `randbit` | 24 | `bb1551` |
| `origptr1` | 25 | `bb1621` |
| `origptr2` | 26 | `bb1695` |
| `origptr3` | 27 | `bb1769` |
| `mapping1` | 28 | `bb1860` |
| `mapping2` | 29 | `bb1963` |
| `selector1` | 30 | `bb2055` |
| `selector2` | 31 | `bb2127` |
| `selector3` | 32 | `bb2201` |
| `coding1` | 33 | `bb2333` |
| `coding2` | 34 | `bb2409` |
| `coding3` | 35 | `bb2481` |
| `mtf1` | 36 | `bb2701` |
| `mtf2` | 37 | `bb2781` |
| `mtf3` | 38 | `bb2924` |
| `mtf4` | 39 | `bb3004` |
| `mtf5` | 40 | `bb3397` |
| `mtf6` | 41 | `bb3477` |
| `endhdr2` | 42 | `bb4122` |
| `endhdr3` | 43 | `bb4194` |
| `endhdr4` | 44 | `bb4266` |
| `endhdr5` | 45 | `bb4338` |
| `endhdr6` | 46 | `bb4410` |
| `ccrc1` | 47 | `bb4483` |
| `ccrc2` | 48 | `bb4557` |
| `ccrc3` | 49 | `bb4631` |
| `ccrc4` | 50 | `bb4705` |
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Decompress.Huffman (Tables createDecodeTables)
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret getBits)
open Bzip2.Oracle.Stream.Decompress.Parser

/-- The Oracle's parser monad (`M` here is the bridge's). -/
abbrev OM := Bzip2.Oracle.Stream.Decompress.Machine.M

/-- The Oracle's parsing state. -/
abbrev PState := Bzip2.Oracle.Stream.Decompress.Machine.State

/-! ## Labels -/

/-- The position of a label: `s->state` at `pc` is `10 + idx pc` (`bzlib_private.h:294-334`). -/
abbrev idx (pc : Pc) : Nat := pc.ctorIdx

/-- `s->state` at the label `pc`. -/
def pcCode (pc : Pc) : BitVec 32 := BitVec.ofNat 32 (10 + idx pc)

/-! ## The C locals -/

/-- The 24 locals of `BZ2_decompress` that are kept in `save_*` (`decompress.c:113-139`), in
the order of `save_*`. A local that a label does not read holds anything, undefined bits
included. -/
structure Locals where
  i : Bits 32
  j : Bits 32
  t : Bits 32
  alphaSize : Bits 32
  nGroups : Bits 32
  nSelectors : Bits 32
  EOB : Bits 32
  groupNo : Bits 32
  groupPos : Bits 32
  nextSym : Bits 32
  nblockMAX : Bits 32
  nblock : Bits 32
  es : Bits 32
  N : Bits 32
  curr : Bits 32
  zt : Bits 32
  zn : Bits 32
  zvec : Bits 32
  zj : Bits 32
  gSel : Bits 32
  gMinlen : Bits 32
  gLimit : Ptr
  gBase : Ptr
  gPerm : Ptr
  deriving Inhabited

/-! ## Where things are -/

/-- Where the function's memory is: the `DState` at byte `d` of object `db`, the `bz_stream` at
byte `s` of `sb`, the input buffer (`inp[0]` of the Oracle's state is byte `io` of `ib`), the
6-byte array `pos` of `decompress.c:310` (object `pb`), `s->tt` or `s->ll16` at byte `t` of
`tb`, and `s->ll4` at byte `l` of `lb`. The stream supplies
`allocName` and `context` until the level byte has been read. `heap` holds the bytes the
allocator may change or hand out: the free part of its arena and the state it keeps, for
instance behind `opaque`. It may name objects that do not exist yet. For `malloc` it is empty.
`owns` is what the allocator says of the objects it returns, by block, offset, kind, size and
address (`OwnedRegion`): for `malloc`, offset 0 of a `heap` object; an arena may take `True`. -/
structure Layout where
  db : Nat
  d : Nat
  sb : Nat
  s : Nat
  ib : Nat
  io : Nat
  /-- Position and raw next_in slot when the caller supplied this input. -/
  inputStart : Nat
  initialNext : List Byte
  pb : Nat
  tb : Nat
  t : Nat
  lb : Nat
  l : Nat
  allocName : String
  context : Ptr
  heap : Nat → Nat → Prop
  owns : Nat → Nat → Kind → Nat → Option Nat → Prop

/-- The `DState` pointer. -/
def Layout.dp (L : Layout) : Ptr := .mem L.db L.d

/-- The `bz_stream` pointer. -/
def Layout.sp (L : Layout) : Ptr := .mem L.sb L.s

/-- The pointer to the local `pos` array. -/
def Layout.pp (L : Layout) : Ptr := .mem L.pb 0

/-- What the memory holds that the Oracle's parsing state does not: `s->currBlockNo`,
`s->verbosity`, `s->calculatedCombinedCRC` (`BZ2_bzDecompress`'s, `bzlib.c:832-835`, which this
function never writes), and `total_in` less the bytes taken from this call's input. -/
structure Ghost where
  currBlockNo : BitVec 32
  verbosity : BitVec 32
  combinedCRC : BitVec 32
  totalIn : BitVec 64

/-! ## The lifted blocks of the labels -/

/-- The lifted block where the label `pc` begins: the targets of the `switch` of
`decompress.c:195` (block `bb399` of `Lifted.lean`). -/
def labelBlock (L : Layout) (x : Locals) : Pc → Label
| .magic1 => .g0 (.bb450 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
      x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
      x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)
| .magic2 => .g0 (.bb522 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
      x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
      x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)
| .magic3 => .g0 (.bb594 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
      x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
      x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)
| .magic4 => .g0 (.bb666 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
      x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
      x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)
| .blkhdr1 => .g0 (.bb806 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
      x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
      x.gMinlen x.gLimit x.gBase x.gPerm)
| .blkhdr2 => .g0 (.bb882 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
      x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
      x.gMinlen x.gLimit x.gBase x.gPerm)
| .blkhdr3 => .g0 (.bb954 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
      x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
      x.gMinlen x.gLimit x.gBase x.gPerm)
| .blkhdr4 => .g0 (.bb1026 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
      x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
      x.gMinlen x.gLimit x.gBase x.gPerm)
| .blkhdr5 => .g0 (.bb1098 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
      x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
      x.gMinlen x.gLimit x.gBase x.gPerm)
| .blkhdr6 => .g0 (.bb1170 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
      x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
      x.gMinlen x.gLimit x.gBase x.gPerm)
| .bcrc1 => .g0 (.bb1255 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
      x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
      x.gMinlen x.gLimit x.gBase x.gPerm)
| .bcrc2 => .g0 (.bb1329 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
      x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
      x.gMinlen x.gLimit x.gBase x.gPerm)
| .bcrc3 => .g0 (.bb1403 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
      x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
      x.gMinlen x.gLimit x.gBase x.gPerm)
| .bcrc4 => .g0 (.bb1477 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
      x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
      x.gMinlen x.gLimit x.gBase x.gPerm)
| .randbit => .g0 (.bb1551 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
      x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
      x.gMinlen x.gLimit x.gBase x.gPerm)
| .origptr1 => .g0 (.bb1621 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
      x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
      x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)
| .origptr2 => .g0 (.bb1695 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
      x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
      x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)
| .origptr3 => .g0 (.bb1769 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
      x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
      x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)
| .mapping1 => .g0 (.bb1860 (Bits.phi x.i) L.dp L.pp x.j x.t x.alphaSize x.nGroups x.nSelectors
      x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec
      x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)
| .mapping2 => .g0 (.bb1963 (Bits.phi x.j) (Bits.phi x.i) L.dp L.pp x.t x.alphaSize x.nGroups
      x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt
      x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)
| .selector1 => .g0 (.bb2055 (Bits.phi x.alphaSize) (Bits.phi x.j) (Bits.phi x.i) L.dp L.pp x.t
      x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N
      x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)
| .selector2 => .g0 (.bb2127 (Bits.phi x.nGroups) (Bits.phi x.alphaSize) (Bits.phi x.j) (Bits.phi
      x.i) L.dp L.pp x.t x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock
      x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)
| .selector3 => .g0 (.bb2201 (Bits.phi x.nSelectors) (Bits.phi x.nGroups) (Bits.phi x.alphaSize)
      (Bits.phi x.j) (Bits.phi x.i) L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX
      x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)
| .coding1 => .g1 (.bb2333 (Bits.phi x.curr) (Bits.phi x.nSelectors) (Bits.phi x.nGroups) (Bits.phi
      x.alphaSize) (Bits.phi x.t) (Bits.phi x.j) (Bits.phi x.i) L.dp x.EOB x.groupNo x.groupPos
      x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
      x.gBase x.gPerm)
| .coding2 => .g1 (.bb2409 (Bits.phi x.curr) (Bits.phi x.nSelectors) (Bits.phi x.nGroups) (Bits.phi
      x.alphaSize) (Bits.phi x.t) (Bits.phi x.j) (Bits.phi x.i) L.dp x.EOB x.groupNo x.groupPos
      x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
      x.gBase x.gPerm)
| .coding3 => .g1 (.bb2481 (Bits.phi x.curr) (Bits.phi x.nSelectors) (Bits.phi x.nGroups) (Bits.phi
      x.alphaSize) (Bits.phi x.t) (Bits.phi x.j) (Bits.phi x.i) L.dp x.EOB x.groupNo x.groupPos
      x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
      x.gBase x.gPerm)
| .mtf1 => .g1 (.bb2701 x.gPerm x.gBase x.gLimit (Bits.phi x.gMinlen) (Bits.phi x.gSel) (Bits.phi
      x.zn) (Bits.phi x.curr) (Bits.phi x.nblock) (Bits.phi x.nblockMAX) (Bits.phi x.groupPos)
      (Bits.phi x.groupNo) (Bits.phi x.EOB) (Bits.phi x.nSelectors) (Bits.phi x.nGroups) (Bits.phi
      x.alphaSize) (Bits.phi x.t) (Bits.phi x.j) (Bits.phi x.i) L.dp x.nextSym x.es x.N x.zt x.zvec
      x.zj)
| .mtf2 => .g1 (.bb2781 x.gPerm x.gBase x.gLimit (Bits.phi x.gMinlen) (Bits.phi x.gSel) (Bits.phi
      x.zj) (Bits.phi x.zvec) (Bits.phi x.zn) (Bits.phi x.curr) (Bits.phi x.nblock) (Bits.phi
      x.nblockMAX) (Bits.phi x.groupPos) (Bits.phi x.groupNo) (Bits.phi x.EOB) (Bits.phi
      x.nSelectors) (Bits.phi x.nGroups) (Bits.phi x.alphaSize) (Bits.phi x.t) (Bits.phi x.j)
      (Bits.phi x.i) L.dp x.nextSym x.es x.N x.zt)
| .mtf3 => .g1 (.bb2924 x.gPerm x.gBase x.gLimit (Bits.phi x.gMinlen) (Bits.phi x.gSel) (Bits.phi
      x.zj) (Bits.phi x.zvec) (Bits.phi x.zn) (Bits.phi x.curr) (Bits.phi x.N) (Bits.phi x.es)
      (Bits.phi x.nblock) (Bits.phi x.nblockMAX) (Bits.phi x.nextSym) (Bits.phi x.groupPos)
      (Bits.phi x.groupNo) (Bits.phi x.EOB) (Bits.phi x.nSelectors) (Bits.phi x.nGroups) (Bits.phi
      x.alphaSize) (Bits.phi x.t) (Bits.phi x.j) (Bits.phi x.i) L.dp x.zt)
| .mtf4 => .g1 (.bb3004 x.gPerm x.gBase x.gLimit (Bits.phi x.gMinlen) (Bits.phi x.gSel) (Bits.phi
      x.zj) (Bits.phi x.zvec) (Bits.phi x.zn) (Bits.phi x.curr) (Bits.phi x.N) (Bits.phi x.es)
      (Bits.phi x.nblock) (Bits.phi x.nblockMAX) (Bits.phi x.nextSym) (Bits.phi x.groupPos)
      (Bits.phi x.groupNo) (Bits.phi x.EOB) (Bits.phi x.nSelectors) (Bits.phi x.nGroups) (Bits.phi
      x.alphaSize) (Bits.phi x.t) (Bits.phi x.j) (Bits.phi x.i) L.dp x.zt)
| .mtf5 => .g1 (.bb3397 x.gPerm x.gBase x.gLimit (Bits.phi x.gMinlen) (Bits.phi x.gSel) (Bits.phi
      x.zj) (Bits.phi x.zvec) (Bits.phi x.zn) (Bits.phi x.curr) (Bits.phi x.N) (Bits.phi x.es)
      (Bits.phi x.nblock) (Bits.phi x.nblockMAX) (Bits.phi x.nextSym) (Bits.phi x.groupPos)
      (Bits.phi x.groupNo) (Bits.phi x.EOB) (Bits.phi x.nSelectors) (Bits.phi x.nGroups) (Bits.phi
      x.alphaSize) (Bits.phi x.t) (Bits.phi x.j) (Bits.phi x.i) L.dp x.zt)
| .mtf6 => .g1 (.bb3477 x.gPerm x.gBase x.gLimit (Bits.phi x.gMinlen) (Bits.phi x.gSel) (Bits.phi
      x.zj) (Bits.phi x.zvec) (Bits.phi x.zn) (Bits.phi x.curr) (Bits.phi x.N) (Bits.phi x.es)
      (Bits.phi x.nblock) (Bits.phi x.nblockMAX) (Bits.phi x.nextSym) (Bits.phi x.groupPos)
      (Bits.phi x.groupNo) (Bits.phi x.EOB) (Bits.phi x.nSelectors) (Bits.phi x.nGroups) (Bits.phi
      x.alphaSize) (Bits.phi x.t) (Bits.phi x.j) (Bits.phi x.i) L.dp x.zt)
| .endhdr2 => .g2 (.bb4122 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
      x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
      x.gMinlen x.gLimit x.gBase x.gPerm)
| .endhdr3 => .g2 (.bb4194 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
      x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
      x.gMinlen x.gLimit x.gBase x.gPerm)
| .endhdr4 => .g2 (.bb4266 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
      x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
      x.gMinlen x.gLimit x.gBase x.gPerm)
| .endhdr5 => .g2 (.bb4338 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
      x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
      x.gMinlen x.gLimit x.gBase x.gPerm)
| .endhdr6 => .g2 (.bb4410 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
      x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
      x.gMinlen x.gLimit x.gBase x.gPerm)
| .ccrc1 => .g2 (.bb4483 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
      x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
      x.gMinlen x.gLimit x.gBase x.gPerm)
| .ccrc2 => .g2 (.bb4557 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
      x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
      x.gMinlen x.gLimit x.gBase x.gPerm)
| .ccrc3 => .g2 (.bb4631 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
      x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
      x.gMinlen x.gLimit x.gBase x.gPerm)
| .ccrc4 => .g2 (.bb4705 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo
      x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel
      x.gMinlen x.gLimit x.gBase x.gPerm)

/-- The common exit, `save_state_and_return` (`decompress.c:619-646`), with `retVal = ret`. -/
def exitBlock (L : Layout) (x : Locals) (ret : BitVec 32) : Label :=
.g2 (.bb4782 x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es x.nblock
    x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize x.t x.j x.i
    (Bits.ofBitVec ret) L.dp x.zt)

/-- The head of the loop of `GET_MTF_VAL` after the first bits (`decompress.c:90`), for the use
with the labels `mtf5` and `mtf6`. -/
def lookupBlock (L : Layout) (x : Locals) : Label :=
.g1 (.bb3466 x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es x.nblock
    x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize x.t x.j x.i
    L.dp x.zt)

/-- Where `decompress.c:497` begins: the end-of-block symbol has been read. -/
def finishLabel (L : Layout) (x : Locals) : Label :=
.g1 (.bb3567 L.dp x.zt x.gPerm x.gBase x.gLimit x.gMinlen x.gSel x.zj x.zvec x.zn x.curr x.N x.es
    x.nblock x.nblockMAX x.nextSym x.groupPos x.groupNo x.EOB x.nSelectors x.nGroups x.alphaSize
    x.t x.j x.i)

/-! ## The invariant -/

/-- A decoding table that `GET_MTF_VAL` (`decompress.c:74-102`) can use with `alpha` symbols
without UB. `index`: a code of `z` bits that extends one that was too large for `z - 1`, and is at
most `limit[z]`, indexes an entry of `perm` that was written. -/
structure TableOk (t : Tables) (alpha : Nat) : Prop where
  minLen_pos : 1 ≤ t.minLen
  minLen_le : t.minLen ≤ 20
  limit_size : t.limit.size = 23
  base_size : t.base.size = 23
  perm_size : t.perm.size = 258
  limit_bound : ∀ z < 23, -(2 ^ 30 : Int) ≤ t.limit[z]! ∧ t.limit[z]! < 2 ^ 30
  base_bound : ∀ z < 23, -(2 ^ 30 : Int) ≤ t.base[z]! ∧ t.base[z]! < 2 ^ 30
  perm_lt : ∀ k < alpha, t.perm[k]! < alpha
  index : ∀ (z : Nat) (v : Int), t.minLen ≤ z → z ≤ 20 →
    (z = t.minLen → 0 ≤ v) → (t.minLen < z → 2 * (t.limit[z - 1]! + 1) ≤ v) →
    v ≤ t.limit[z]! → 0 ≤ v - t.base[z]! ∧ v - t.base[z]! < alpha

/-- The bytes in use are in increasing order. -/
def Increasing (u : Array UInt8) : Prop :=
  ∀ a b, a < b → b < u.size → u[a]!.toNat < u[b]!.toNat

/-- The invariant of the symbol loop (`decompress.c:355-492`). -/
structure SymInv (s : PState) : Prop where
  tables_size : s.tables.size = s.nGroups
  tables_ok : ∀ t < s.nGroups, TableOk s.tables[t]! (s.usedBytes.size + 2)
  groupsUsed_pos : 1 ≤ s.groupsUsed
  groupsUsed_le : s.groupsUsed ≤ s.nSelectors
  groupPos_lt : s.groupPos < 50
  gSel : s.gSel = s.selector[s.groupsUsed - 1]!
  nblockMAX : s.nblockMAX = 100000 * s.blockSize100k
  nblock_le : s.tt.size ≤ s.nblockMAX
  tt_lt : ∀ k < s.tt.size, s.tt[k]!.toNat < 256
  unzftab_size : s.unzftab.size = 256
  unzftab_le : ∀ k < 256, s.unzftab[k]!.toNat ≤ s.tt.size
  histogram : ∀ k < 256, s.unzftab[k]!.toNat = s.tt.toList.count k.toUInt32
  mtf_size : s.mtf.size = 256
  mtf_onto : ∀ v < 256, ∃ k < 256, (s.mtf.get! k).toNat = v
  mtf_used : ∀ k < s.usedBytes.size, (s.mtf.get! k).toNat < s.usedBytes.size

/-- What holds at the label `pc`, but for the code being read (`zn`, `zvec`). Each clause is
for the labels whose `idx` it names: `magic4` is 3, `bcrc1` 10, `randbit` 14, `mapping1` 18,
`selector1` 20, `coding1` 23, `mtf1` 26, `mtf6` 31. -/
structure InvCommon (pc : Pc) (s : PState) : Prop where
  pos_le : s.pos ≤ s.inEnd
  inEnd_le : s.inEnd ≤ s.inp.size
  avail : s.inEnd - s.pos < 2 ^ 32
  bsLive : s.bsLive < 32
  inUse16_size : s.inUse16.size = 16
  level : 4 ≤ idx pc → 1 ≤ s.blockSize100k ∧ s.blockSize100k ≤ 9
  noArrays : idx pc ≤ 3 → s.hasTt = false ∧ s.hasLl16 = false ∧ s.hasLl4 = false
  arrays : 4 ≤ idx pc → s.hasTt = !s.small ∧ s.hasLl16 = s.small ∧ s.hasLl4 = s.small
  origPtrRead : 15 ≤ idx pc → idx pc ≤ 17 → s.origPtr < 256 ^ (idx pc - 15)
  origPtr : 18 ≤ idx pc → idx pc ≤ 31 → s.origPtr ≤ 10 + 100000 * s.blockSize100k
  map1 : idx pc = 18 → s.i < 16 ∧ s.inUse16.size = 16
  map2 : idx pc = 19 → s.i < 16 ∧ s.j < 16 ∧ s.inUse16.size = 16 ∧ s.inUse16[s.i]! = true ∧
    Increasing s.usedBytes ∧ ∀ k < s.usedBytes.size, s.usedBytes[k]!.toNat < 16 * s.i + s.j
  used : 20 ≤ idx pc → idx pc ≤ 31 →
    1 ≤ s.usedBytes.size ∧ s.usedBytes.size ≤ 256 ∧ Increasing s.usedBytes
  nGroups : 21 ≤ idx pc → idx pc ≤ 31 → 2 ≤ s.nGroups ∧ s.nGroups ≤ 6
  nSelectorsRead : idx pc = 22 → 1 ≤ s.nSelectors ∧ s.nSelectors < 2 ^ 15
  nSelectors : 23 ≤ idx pc → idx pc ≤ 31 → 1 ≤ s.nSelectors ∧ s.nSelectors ≤ 18002
  selectorMtf : idx pc = 22 → s.i < s.nSelectors ∧ s.j < s.nGroups ∧
    s.selectorMtf.size = min s.i 18002 ∧ ∀ k < s.selectorMtf.size, s.selectorMtf[k]! < s.nGroups
  selector : 23 ≤ idx pc → idx pc ≤ 31 →
    s.selector.size = s.nSelectors ∧ ∀ k < s.selector.size, s.selector[k]! < s.nGroups
  coding : 23 ≤ idx pc → idx pc ≤ 25 → s.t < s.nGroups ∧ s.tables.size = s.t ∧
    ∀ t < s.t, TableOk s.tables[t]! (s.usedBytes.size + 2)
  row : 24 ≤ idx pc → idx pc ≤ 25 → s.i < s.usedBytes.size + 2 ∧ s.row.size = s.i ∧
    (∀ k < s.i, 1 ≤ s.row[k]!.toNat ∧ s.row[k]!.toNat ≤ 20) ∧ 1 ≤ s.curr ∧ s.curr ≤ 20
  symbols : 26 ≤ idx pc → idx pc ≤ 31 → SymInv s
  run : idx pc = 28 ∨ idx pc = 29 →
    (∃ k, 1 ≤ k ∧ k ≤ 21 ∧ s.N = 2 ^ k) ∧ 0 ≤ s.es ∧ s.es ≤ 2 * s.N

/-- A successful `runDigit` (`decompress.c:392-400`) preserves the run bounds. The check for
`N ≥ 2^21` handles the last power of two before the multiplication. -/
theorem runDigit_bounds (N : Nat) (es : Int) (sym : Nat)
    (hN : ∃ k, 1 ≤ k ∧ k ≤ 21 ∧ N = 2 ^ k)
    (hcheck : N < 2 ^ 21) (hes : 0 ≤ es ∧ es ≤ 2 * N) (hsym : sym < 2) :
    (∃ k, 1 ≤ k ∧ k ≤ 21 ∧ N * 2 = 2 ^ k) ∧
      0 ≤ es + ((sym + 1) * N : Nat) ∧
      es + ((sym + 1) * N : Nat) ≤ 2 * (N * 2) := by
  obtain ⟨k, hk, hk21, rfl⟩ := hN
  have hklt : k < 21 := by
    by_contra h
    have : k = 21 := by omega
    subst k
    omega
  constructor
  · refine ⟨k + 1, by omega, by omega, ?_⟩
    simp [pow_succ, Nat.mul_comm]
  · interval_cases sym <;> omega

/-- After the final symbol there is no next code to read. -/
inductive Phase where
  | reading
  | finish

/-- **`Inv`**: the bounds that make the accesses from the label `pc` on safe. `first`: at the
first bits of a symbol (`mtf1`, `mtf3`, `mtf5`), `zn` is the table's shortest code length.
`further`: at a further bit (`mtf2`, `mtf4`, `mtf6`), `zvec`, of `zn - 1` bits, was above the
limit. At the finish cut we use the common symbol facts of `mtf1`, but the last code may
have been longer than the minimum. -/
structure Inv (pc : Pc) (s : PState) (phase : Phase := .reading) : Prop extends InvCommon pc s where
  first : idx pc = 26 ∨ idx pc = 28 ∨ idx pc = 30 → phase = .reading →
    s.zn = s.tables[s.gSel]!.minLen
  further : idx pc = 27 ∨ idx pc = 29 ∨ idx pc = 31 → s.tables[s.gSel]!.minLen < s.zn ∧
    s.zn ≤ 21 ∧ s.zvec < 2 ^ (s.zn - 1) ∧ s.tables[s.gSel]!.limit[s.zn - 1]! < s.zvec
  finish : phase = .finish → pc = .mtf1 ∧ s.nextSym = s.usedBytes.size + 1 ∧
    s.tables[s.gSel]!.minLen ≤ s.zn ∧ s.zn ≤ 20 ∧ s.zvec < 2 ^ s.zn

/-! ## The relation with memory -/

/-- The number of entries of the block arrays: `100000 * blockSize100k`. -/
def cap (s : PState) : Nat := 100000 * s.blockSize100k

/-- **The block arrays that exist can be freed**: each is a region of a live, writable object of
`m` that meets what the allocator says of its objects, `L.owns`, and `ll16` and `ll4` share no
byte. `BZ2_bzDecompressEnd` frees them (`bzlib.c:870-874`), after an error too. -/
structure Blocks (L : Layout) (s : PState) (m : Mem) : Prop where
  tt : s.hasTt = true → OwnedRegion L.owns m L.tb L.t (4 * cap s)
  ll16 : s.hasLl16 = true → OwnedRegion L.owns m L.tb L.t (2 * cap s)
  ll4 : s.hasLl4 = true → OwnedRegion L.owns m L.lb L.l ((1 + cap s) / 2)
  apart : s.hasLl16 = true → s.hasLl4 = true →
    Disj L.lb L.l ((1 + cap s) / 2) L.tb L.t (2 * cap s)

/-- Writes and allocations keep them. -/
theorem Blocks.preserves {L s m m' W} (h : Blocks L s m) (F : Preserves W m m') : Blocks L s m' :=
  ⟨fun e => (h.tt e).preserves F, fun e => (h.ll16 e).preserves F, fun e => (h.ll4 e).preserves F,
    h.apart⟩

/-- Only the allocator's predicate, the arrays' places, which there are and the level matter. -/
theorem Blocks.like {L L' s s' m} (h : Blocks L s m)
    (e : (L'.owns, L'.tb, L'.t, L'.lb, L'.l, s'.hasTt, s'.hasLl16, s'.hasLl4, s'.blockSize100k) =
      (L.owns, L.tb, L.t, L.lb, L.l, s.hasTt, s.hasLl16, s.hasLl4, s.blockSize100k)) :
    Blocks L' s' m := by
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := e
  have hc : cap s' = cap s := by unfold cap; rw [e9]
  constructor
  · rw [e1, e2, e3, e6, hc]; exact h.tt
  · rw [e1, e2, e3, e7, hc]; exact h.ll16
  · rw [e1, e4, e5, e8, hc]; exact h.ll4
  · rw [e2, e3, e4, e5, e7, e8, hc]; exact h.apart

/-- Without arrays there is nothing to say. -/
theorem Blocks.none {L s m} (h : s.hasTt = false ∧ s.hasLl16 = false ∧ s.hasLl4 = false) :
    Blocks L s m := by
  obtain ⟨a, b, c⟩ := h
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> simp_all

/-- The arrays that exist are not empty, and `tt` exists only without the other two (`tt` and `ll16`
have one place in the layout). This is of the Oracle's state alone, and holds after an error too. -/
structure Shape (s : PState) : Prop where
  level : s.hasTt = true ∨ s.hasLl16 = true ∨ s.hasLl4 = true → 1 ≤ s.blockSize100k
  one : s.hasTt = true → s.hasLl16 = false ∧ s.hasLl4 = false

theorem InvCommon.shape {pc s} (h : InvCommon pc s) : Shape s := by
  by_cases c : 4 ≤ idx pc
  · obtain ⟨a, b, d⟩ := h.arrays c
    refine ⟨fun _ => (h.level c).1, fun e => ?_⟩
    rw [a] at e
    rw [b, d]
    simpa using e
  · obtain ⟨a, b, d⟩ := h.noArrays (by omega)
    exact ⟨by simp [a, b, d], by simp [a]⟩

/-- A byte of the `DState` that holds `b`. -/
def boolByte (b : Bool) : Byte := .val (if b then 1 else 0)

/-- The regions, the separations, and what stays the same from the block size byte to the end of
the stream. -/
structure Core (L : Layout) (g : Ghost) (s : PState) (m : Mem) : Prop where
  dreg : Reg m L.db L.d 64144
  sreg : Reg m L.sb L.s 80
  preg : Reg m L.pb 0 6
  dalign : L.d % 8 = 0
  salign : L.s % 8 = 0
  talign : L.t % 8 = 0
  ds : Disj L.db L.d 64144 L.sb L.s 80
  pd : Disj L.pb 0 6 L.db L.d 64144
  ps : Disj L.pb 0 6 L.sb L.s 80
  ttReg : s.hasTt = true → Reg m L.tb L.t (4 * cap s) ∧ Disj L.tb L.t (4 * cap s) L.db L.d 64144 ∧
    Disj L.tb L.t (4 * cap s) L.sb L.s 80 ∧ Disj L.tb L.t (4 * cap s) L.pb 0 6
  llReg : s.hasLl16 = true → Reg m L.tb L.t (2 * cap s) ∧ Disj L.tb L.t (2 * cap s) L.db L.d 64144 ∧
    Disj L.tb L.t (2 * cap s) L.sb L.s 80 ∧ Disj L.tb L.t (2 * cap s) L.pb 0 6
  ll4Reg : s.hasLl4 = true → Reg m L.lb L.l ((1 + cap s) / 2) ∧
    Disj L.lb L.l ((1 + cap s) / 2) L.db L.d 64144 ∧
    Disj L.lb L.l ((1 + cap s) / 2) L.sb L.s 80 ∧ Disj L.lb L.l ((1 + cap s) / 2) L.pb 0 6 ∧
    Disj L.lb L.l ((1 + cap s) / 2) L.tb L.t (2 * cap s)
  /-- SET_LL preserves the other nibble, even on its first write (decompress.c:538). -/
  ll4Bits : s.hasLl4 = true → IntBytes m L.lb L.l ((1 + cap s) / 2)
  strm : At m L.db L.d (encodePtr L.sp)
  currBlockNo : At m L.db (L.d + 48) (encode 32 g.currBlockNo)
  verbosity : At m L.db (L.d + 52) (encode 32 g.verbosity)
  combinedCRC : At m L.db (L.d + 3188) (encode 32 g.combinedCRC)
  small : At m L.db (L.d + 44) [boolByte s.small]
  tt : At m L.db (L.d + 3152) (encodePtr (if s.hasTt then .mem L.tb L.t else .null))
  ll16 : At m L.db (L.d + 3160) (encodePtr (if s.hasLl16 then .mem L.tb L.t else .null))
  ll4 : At m L.db (L.d + 3168) (encodePtr (if s.hasLl4 then .mem L.lb L.l else .null))

/-- Writes confined to the stream and DState preserve the packed array. -/
theorem Core.frame_ll4 {L g s m m' W} (h : Core L g s m) (F : Frame W m m')
    (inside : ∀ b k, W b k → Bytes L.db L.d 64144 b k ∨ Bytes L.sb L.s 80 b k)
    (has : s.hasLl4 = true) : IntBytes m' L.lb L.l ((1 + cap s) / 2) := by
  obtain ⟨_, hd, hs, _⟩ := h.ll4Reg has
  refine (h.ll4Bits has).frame F.growing fun k lo hi hw => ?_
  have hit := inside _ _ hw
  unfold Disj at hd hs
  unfold Bytes at hit
  omega

/-- The local selector array and only the allocated block regions. -/
def WorkBytes (L : Layout) (s : PState) : Nat → Nat → Prop := fun b k =>
  Bytes L.pb 0 6 b k ∨
    (s.hasTt = true ∧ Bytes L.tb L.t (4 * cap s) b k) ∨
    (s.hasLl16 = true ∧ Bytes L.tb L.t (2 * cap s) b k) ∨
    (s.hasLl4 = true ∧ Bytes L.lb L.l ((1 + cap s) / 2) b k)

/-- The bytes the function may write. The stream changes only in its input fields. -/
def Own (L : Layout) (s : PState) : Nat → Nat → Prop := fun b k =>
  Bytes L.db L.d 64144 b k ∨ Bytes L.sb L.s 20 b k ∨ WorkBytes L s b k

/-- The rest of the input of the call, when there is some: the object it is in, and that the
function writes none of its bytes. -/
structure Input (L : Layout) (s : PState) (m : Mem) : Prop where
  obj : ∃ o, m[L.ib]? = some o ∧ o.live = true ∧ L.io + s.inEnd ≤ o.bytes.size
  bytes : ∀ k, s.pos ≤ k → k < s.inEnd → At m L.ib (L.io + k) [.val (s.inp.get! k).toBitVec]
  d : Disj L.ib (L.io + s.pos) (s.inEnd - s.pos) L.db L.d 64144
  s_ : Disj L.ib (L.io + s.pos) (s.inEnd - s.pos) L.sb L.s 80
  work : ∀ k, s.pos ≤ k → k < s.inEnd → ¬ WorkBytes L s L.ib (L.io + k)

/-- No byte the arm can change belongs to the pending input. -/
theorem Input.outside {L s m} (h : Input L s m) {k : Nat} (lo : s.pos ≤ k) (hi : k < s.inEnd) :
    ¬ Own L s L.ib (L.io + k) := by
  have hd := h.d
  have hs := h.s_
  unfold Disj at hd hs
  rintro (⟨_, _, _⟩ | ⟨_, _, _⟩ | hw)
  · omega
  · omega
  · exact h.work k lo hi hw

/-- The slot may contain arbitrary bytes on entry with empty input. Every refill
writes the advanced pointer, including the one-past pointer (decompress.c:60). -/
def Layout.nextBytes (L : Layout) (pos : Nat) : List Byte :=
  if pos = L.inputStart then L.initialNext else encodePtr (.mem L.ib (L.io + pos : Nat))

/-- Exact slot contents throughout a call. Only a pending input byte requires a usable
buffer. The raw snapshot also handles a call that reads solely from bsBuff. -/
structure Cursor (L : Layout) (pos inEnd : Nat) (m : Mem) : Prop where
  start : L.inputStart ≤ pos
  len : (L.nextBytes pos).length = 8
  slot : At m L.sb L.s (L.nextBytes pos)
  ready : pos < inEnd → L.nextBytes pos = encodePtr (.mem L.ib (L.io + pos : Nat))

/-- Start a new input window. No pointer decoding is needed for an empty window. -/
theorem Cursor.initial {L : Layout} {pos inEnd m}
    (start : L.inputStart = pos) (snapshot : L.initialNext = slotBytes m L.sb L.s)
    (reg : Reg m L.sb L.s 80)
    (ptr : pos < inEnd → At m L.sb L.s (encodePtr (.mem L.ib (L.io + pos : Nat)))) :
    Cursor L pos inEnd m := by
  obtain ⟨slot, len⟩ := (reg.sub (o' := L.s) (n' := 8) le_rfl (by omega)).slotBytes_at
  have eq : L.nextBytes pos = slotBytes m L.sb L.s := by simp [Layout.nextBytes, start, snapshot]
  exact ⟨start.le, by rw [eq, len], by rw [eq]; exact slot,
    fun lt => eq.trans ((ptr lt).slotBytes_eq (encodePtr_length _))⟩

theorem Cursor.keep {L pos inEnd m m'} (h : Cursor L pos inEnd m)
    (keep : ∀ o bs, At m L.sb o bs → L.s ≤ o → o + bs.length ≤ L.s + 80 → At m' L.sb o bs) :
    Cursor L pos inEnd m' :=
  ⟨h.start, h.len, keep _ _ h.slot le_rfl (by rw [h.len]; omega), h.ready⟩

theorem Cursor.refill {L pos inEnd m m'} (h : Cursor L pos inEnd m)
    (slot : At m' L.sb L.s (encodePtr (.mem L.ib (L.io + (pos + 1) : Nat)))) :
    Cursor L (pos + 1) inEnd m' := by
  have lt := Nat.lt_succ_of_le h.start
  have eq : L.nextBytes (pos + 1) = encodePtr (.mem L.ib (L.io + (pos + 1) : Nat)) :=
    ite_eq_right (Ne.symm (Nat.ne_of_lt lt))
  exact ⟨lt.le, by rw [eq, encodePtr_length], by rw [eq]; exact slot, fun _ => eq⟩

/-- Observable change to next_in between any two represented states of a call. -/
def NextInChange (L : Layout) (pos pos' : Nat) (m m' : Mem) : Prop :=
  (pos = pos' → slotBytes m' L.sb L.s = slotBytes m L.sb L.s) ∧
  (pos < pos' → At m' L.sb L.s (encodePtr (.mem L.ib (L.io + pos' : Nat))))

theorem Cursor.change {L pos pos' inEnd inEnd' m m'} (h : Cursor L pos inEnd m)
    (h' : Cursor L pos' inEnd' m') : NextInChange L pos pos' m m' := by
  constructor
  · intro e
    rw [h'.slot.slotBytes_eq h'.len, h.slot.slotBytes_eq h.len, e]
  · intro lt
    have slot := h'.slot
    rw [Layout.nextBytes, ite_eq_right (Nat.ne_of_gt (lt_of_le_of_lt h.start lt))] at slot
    exact slot

/-- The bit reader and the stream's input fields (decompress.c:43-65). -/
structure Reader (L : Layout) (g : Ghost) (s : PState) (m : Mem) : Prop where
  buff : At m L.db (L.d + 32) (encode 32 s.bsBuff.toBitVec)
  live : At m L.db (L.d + 36) (encode 32 (BitVec.ofNat 32 s.bsLive))
  availIn : At m L.sb (L.s + 8) (encode 32 (BitVec.ofNat 32 (s.inEnd - s.pos)))
  totalLo : At m L.sb (L.s + 12)
    (encode 32 ((g.totalIn + BitVec.ofNat 64 s.pos).extractLsb' 0 32))
  totalHi : At m L.sb (L.s + 16)
    (encode 32 ((g.totalIn + BitVec.ofNat 64 s.pos).extractLsb' 32 32))
  cursor : Cursor L s.pos s.inEnd m
  input : s.pos < s.inEnd → Input L s m

theorem Reader.nextIn {L g s m} (h : Reader L g s m) (lt : s.pos < s.inEnd) :
    At m L.sb L.s (encodePtr (.mem L.ib (L.io + s.pos : Nat))) := by
  rw [← h.cursor.ready lt]
  exact h.cursor.slot

/-- The decoding table of group `t` (`decompress.c:346-352`): `limit`, `base`, the `alpha`
entries of `perm` that `BZ2_hbCreateDecodeTables` sets, and `minLens`. -/
structure TableMem (L : Layout) (m : Mem) (t : Nat) (tb : Tables) (alpha : Nat) : Prop where
  limit : ∀ z < 23, At m L.db (L.d + 45436 + 1032 * t + 4 * z)
    (encode 32 (BitVec.ofInt 32 tb.limit[z]!))
  base : ∀ z < 23, At m L.db (L.d + 51628 + 1032 * t + 4 * z)
    (encode 32 (BitVec.ofInt 32 tb.base[z]!))
  perm : ∀ k < alpha, At m L.db (L.d + 57820 + 1032 * t + 4 * k)
    (encode 32 (BitVec.ofNat 32 tb.perm[k]!))
  minLen : At m L.db (L.d + 64012 + 4 * t) (encode 32 (BitVec.ofNat 32 tb.minLen))

/-- The move-to-front list in the C's 16 segments (`decompress.c:365-376`, `427-487`): entry `k`
is `mtfa[mtfbase[k / 16] + k % 16]`, with `mtfbase[i] = base i`. The segments are in order,
do not overlap, and `mtfa[0]` is free, so that the next move has room. -/
structure MtfMem (L : Layout) (m : Mem) (mtf : ByteArray) (base : Nat → Nat) : Prop where
  base_at : ∀ i < 16, At m L.db (L.d + 7820 + 4 * i) (encode 32 (BitVec.ofNat 32 (base i)))
  pos : 1 ≤ base 0
  apart : ∀ i < 15, base i + 16 ≤ base (i + 1)
  le : base 15 + 16 ≤ 4096
  entries : ∀ k < 256, At m L.db (L.d + 3724 + base (k / 16) + k % 16) [.val (mtf.get! k).toBitVec]

/-- The code lengths of the groups that are complete (`s->len`), from which the Oracle's tables
were made. -/
structure Rows (L : Layout) (m : Mem) (s : PState) (rows : Nat → Array UInt8) : Prop where
  size : ∀ t < s.t, (rows t).size = s.usedBytes.size + 2
  range : ∀ t < s.t, ∀ k < s.usedBytes.size + 2, 1 ≤ (rows t)[k]!.toNat ∧ (rows t)[k]!.toNat ≤ 20
  table : ∀ t < s.t, s.tables[t]! = createDecodeTables (rows t)
    ((rows t).foldl (fun a l => min a l.toNat) 32) ((rows t).foldl (fun a l => max a l.toNat) 0)
  bytes : ∀ t < s.t, ∀ k < s.usedBytes.size + 2,
    At m L.db (L.d + 43888 + 258 * t + k) [.val (rows t)[k]!.toBitVec]

/-- What the symbol loop reads (`decompress.c:381-492`). -/
structure Symbols (L : Layout) (x : Locals) (s : PState) (m : Mem) : Prop where
  eob : x.EOB = BitVec.ofNat 32 (s.usedBytes.size + 1)
  nblockMAX : x.nblockMAX = BitVec.ofNat 32 s.nblockMAX
  nblock : x.nblock = BitVec.ofNat 32 s.tt.size
  groupNo : x.groupNo = BitVec.ofNat 32 (s.groupsUsed - 1)
  groupPos : x.groupPos = BitVec.ofNat 32 s.groupPos
  gSel : x.gSel = BitVec.ofNat 32 s.gSel
  gMinlen : x.gMinlen = BitVec.ofNat 32 s.tables[s.gSel]!.minLen
  gLimit : x.gLimit = .mem L.db (L.d + 45436 + 1032 * s.gSel : Nat)
  gBase : x.gBase = .mem L.db (L.d + 51628 + 1032 * s.gSel : Nat)
  gPerm : x.gPerm = .mem L.db (L.d + 57820 + 1032 * s.gSel : Nat)
  zn : x.zn = BitVec.ofNat 32 s.zn
  tables : ∀ t < s.nGroups, TableMem L m t s.tables[t]! (s.usedBytes.size + 2)
  unzftab : ∀ k < 256, At m L.db (L.d + 68 + 4 * k) (encode 32 s.unzftab[k]!.toBitVec)
  mtf : ∃ base, MtfMem L m s.mtf base
  tt : s.small = false → ∀ k < s.tt.size, At m L.tb (L.t + 4 * k) (encode 32 s.tt[k]!.toBitVec)
  ll16 : s.small = true → ∀ k < s.tt.size,
    At m L.tb (L.t + 2 * k) (encode 16 (s.tt[k]!.toBitVec.setWidth 16))

/-- The two stream fields read by `BZALLOC` at `decompress.c:212`, `decompress.c:213`
and `decompress.c:218`. -/
structure AllocatorFields (L : Layout) (m : Mem) : Prop where
  alloc : At m L.sb (L.s + 56) (encodePtr (.fn L.allocName))
  context : At m L.sb (L.s + 72) (encodePtr L.context)
  usable : Usable m L.context

/-- What the label `pc` and the code after it read from the `DState` (beyond `Core` and
`Reader`), from the block arrays and from the locals. The clauses are by `idx pc`, as in
`InvCommon`. -/
structure Body (L : Layout) (g : Ghost) (pc : Pc) (x : Locals) (s : PState) (m : Mem) : Prop where
  allocator : idx pc ≤ 3 → AllocatorFields L m
  level : 4 ≤ idx pc → At m L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 s.blockSize100k))
  blockCrc : 10 ≤ idx pc → idx pc ≤ 31 →
    At m L.db (L.d + 3176) (encode 32 s.storedBlockCRC.toBitVec)
  randomised : 15 ≤ idx pc → idx pc ≤ 31 → At m L.db (L.d + 20) [boolByte s.blockRandomised]
  origPtr : 15 ≤ idx pc → idx pc ≤ 31 →
    At m L.db (L.d + 56) (encode 32 (BitVec.ofNat 32 s.origPtr))
  combinedCrc : 37 ≤ idx pc → At m L.db (L.d + 3180) (encode 32 s.storedCombinedCRC.toBitVec)
  map1 : idx pc = 18 → x.i = BitVec.ofNat 32 s.i ∧
    ∀ k < s.i, At m L.db (L.d + 3452 + k) [boolByte s.inUse16[k]!]
  map2 : idx pc = 19 → x.i = BitVec.ofNat 32 s.i ∧ x.j = BitVec.ofNat 32 s.j ∧
    (∀ k < 16, At m L.db (L.d + 3452 + k) [boolByte s.inUse16[k]!]) ∧
    ∀ k < 256, At m L.db (L.d + 3196 + k) [boolByte (s.usedBytes.contains k.toUInt8)]
  seqToUnseq : 20 ≤ idx pc → idx pc ≤ 31 →
    ∀ k < s.usedBytes.size, At m L.db (L.d + 3468 + k) [.val s.usedBytes[k]!.toBitVec]
  nInUse : 20 ≤ idx pc → idx pc ≤ 25 →
    At m L.db (L.d + 3192) (encode 32 (BitVec.ofNat 32 s.usedBytes.size)) ∧
    x.alphaSize = BitVec.ofNat 32 (s.usedBytes.size + 2)
  nGroups : 21 ≤ idx pc → idx pc ≤ 25 → x.nGroups = BitVec.ofNat 32 s.nGroups
  nSelectors : 22 ≤ idx pc → idx pc ≤ 31 → x.nSelectors = BitVec.ofNat 32 s.nSelectors
  selectorMtf : idx pc = 22 → x.i = BitVec.ofNat 32 s.i ∧ x.j = BitVec.ofNat 32 s.j ∧
    ∀ k < s.selectorMtf.size,
      At m L.db (L.d + 25886 + k) [.val (BitVec.ofNat 8 s.selectorMtf[k]!)]
  selector : 23 ≤ idx pc → idx pc ≤ 31 → ∀ k < s.selector.size,
    At m L.db (L.d + 7884 + k) [.val (BitVec.ofNat 8 s.selector[k]!)]
  coding : 23 ≤ idx pc → idx pc ≤ 25 → x.t = BitVec.ofNat 32 s.t ∧ ∃ rows, Rows L m s rows
  row : 24 ≤ idx pc → idx pc ≤ 25 → x.i = BitVec.ofNat 32 s.i ∧
    x.curr = BitVec.ofNat 32 s.curr ∧
    ∀ k < s.i, At m L.db (L.d + 43888 + 258 * s.t + k) [.val s.row[k]!.toBitVec]
  symbols : 26 ≤ idx pc → idx pc ≤ 31 → Symbols L x s m
  run : idx pc = 28 ∨ idx pc = 29 → x.es = BitVec.ofInt 32 s.es ∧ x.N = BitVec.ofNat 32 s.N
  zvec : idx pc = 27 ∨ idx pc = 29 ∨ idx pc = 31 → x.zvec = BitVec.ofNat 32 s.zvec

/-- **`Rep`**: at the label `pc`, with the locals `x`, the memory `m` represents the Oracle's
state `s`. It says nothing of `s->state` or of `save_*`: see `Between` in
`StateEntry.lean`. -/
structure Rep (L : Layout) (g : Ghost) (pc : Pc) (x : Locals) (s : PState) (m : Mem) : Prop where
  core : Core L g s m
  reader : Reader L g s m
  body : Body L g pc x s m

/-- The `save_*` fields hold the locals `x` (`decompress.c:167-191`, `decompress.c:621-644`). -/
structure Saved (L : Layout) (x : Locals) (m : Mem) : Prop where
  i : At m L.db (L.d + 64036) x.i.bytes
  j : At m L.db (L.d + 64040) x.j.bytes
  t : At m L.db (L.d + 64044) x.t.bytes
  alphaSize : At m L.db (L.d + 64048) x.alphaSize.bytes
  nGroups : At m L.db (L.d + 64052) x.nGroups.bytes
  nSelectors : At m L.db (L.d + 64056) x.nSelectors.bytes
  EOB : At m L.db (L.d + 64060) x.EOB.bytes
  groupNo : At m L.db (L.d + 64064) x.groupNo.bytes
  groupPos : At m L.db (L.d + 64068) x.groupPos.bytes
  nextSym : At m L.db (L.d + 64072) x.nextSym.bytes
  nblockMAX : At m L.db (L.d + 64076) x.nblockMAX.bytes
  nblock : At m L.db (L.d + 64080) x.nblock.bytes
  es : At m L.db (L.d + 64084) x.es.bytes
  N : At m L.db (L.d + 64088) x.N.bytes
  curr : At m L.db (L.d + 64092) x.curr.bytes
  zt : At m L.db (L.d + 64096) x.zt.bytes
  zn : At m L.db (L.d + 64100) x.zn.bytes
  zvec : At m L.db (L.d + 64104) x.zvec.bytes
  zj : At m L.db (L.d + 64108) x.zj.bytes
  gSel : At m L.db (L.d + 64112) x.gSel.bytes
  gMinlen : At m L.db (L.d + 64116) x.gMinlen.bytes
  gLimit : At m L.db (L.d + 64120) (encodePtr x.gLimit)
  gBase : At m L.db (L.d + 64128) (encodePtr x.gBase)
  gPerm : At m L.db (L.d + 64136) (encodePtr x.gPerm)

/-! ## The environment -/

/-- What is assumed of `fprintf`, called when `verbosity >= 2` (`decompress.c:239-240`,
`decompress.c:528`): it returns an `int` and leaves the memory the bridge sees as it was. -/
def Fprintf (E : Env) : Prop :=
  ∀ args m, (∀ a ∈ args, ArgOk m a) →
    ∃ v : BitVec 32, (E.call "fprintf" args).run m = .ok (.int 32 v, m)

/-- The contracts for `makeMaps_d` (`decompress.c:282`), `BZ2_hbCreateDecodeTables`
(`decompress.c:345-351`), `BZ2_indexIntoF` (`decompress.c:557`, `decompress.c:560`), the
default allocator and `fprintf`. The 41 parser labels avoid the default case at
`decompress.c:614`. -/
structure Callees (E : Env) : Prop where
  makeMaps : Fn.makeMaps_d.Spec E (E.call "makeMaps_d")
  hbCreate : Fn.BZ2_hbCreateDecodeTables.Spec E (E.call "BZ2_hbCreateDecodeTables")
  fprintf : Fprintf E
  indexIntoF : Fn.BZ2_indexIntoF.Spec E (E.call "BZ2_indexIntoF")
  defaultAlloc : Fn.default_bzalloc.Spec E (E.call "default_bzalloc")

open Bzip2.Bridge.Fn.BZ2_bzDecompressInit (Allocation Region)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)

/-- Arguments of `BZALLOC(n)`. -/
def allocArgs (L : Layout) (n : Nat) : List Val :=
  [.ptr L.context, .int 32 (Bits.ofBitVec (BitVec.ofNat 32 n)),
    .int 32 (Bits.ofBitVec (1 : BitVec 32))]

/-- The `n` bytes from `o` of object `b` are in an object that is new since `m`, or are bytes
of the allocator. -/
def Placed (L : Layout) (m : Mem) (b o n : Nat) : Prop :=
  m.size ≤ b ∨ ∀ k, o ≤ k → k < o + n → L.heap b k

/-- One call, following `Allocation.Call` for a stream with its callbacks already installed.
The logical outcome follows `Alloc.take`. A successful allocation supplies an aligned region
at any offset, in a new object or in the allocator's arena (as `Allocation.Room` allows). Its
object meets `L.owns`.
In either outcome the allocator changes only its own bytes, `L.heap`, and the objects it
creates: old objects stay live with the same size, and stack usage stays the same. -/
structure Allocates (E : Env) (L : Layout) (a : Bzip2.Oracle.Stream.Alloc) (n : Nat)
    (m : Mem) (r : Allocation) : Prop where
  name : Callback.Alloc L.allocName
  call : if L.allocName = "default_bzalloc" then
      Fn.default_bzalloc.Malloc E (BitVec.ofNat 32 n) 1 m r.ptr r.memory
    else (E.call L.allocName (allocArgs L n)).run m = .ok (.ptr r.ptr, r.memory)
  matchesOracle : r.Matches a
  frame : GrowingFrame L.heap m r.memory
  region : ∀ d, r.target = some d → Region r.memory d n ∧ Placed L m d.block d.offset n
  owned : ∀ d, r.target = some d → ∀ obj, r.memory[d.block]? = some obj →
    L.owns d.block d.offset obj.kind obj.bytes.size obj.addr

/-- The region a successful allocation gives, with what the allocator says of its object. -/
theorem Allocates.ownedRegion {E L a n m r d} (h : Allocates E L a n m r)
    (hd : r.target = some d) : OwnedRegion L.owns r.memory d.block d.offset n := by
  obtain ⟨⟨_, obj, hb, hl, hw, hs⟩, _⟩ := h.region d hd
  exact ⟨obj, hb, hl, hw, hs, h.owned d hd obj hb⟩

/-- Only the second small-mode allocation needs an integer read before the first
write. A null result supplies no bytes. -/
def IntStorage (r : Allocation) (n : Nat) : Prop :=
  ∀ d, r.target = some d → IntBytes r.memory d.block d.offset n

/-- The allocator's bytes are none of those the function still reads after an allocation: the
`DState`, the stream, `pos` and the unread input. -/
structure HeapApart (L : Layout) (s : PState) : Prop where
  d : ∀ k, L.heap L.db k → ¬ (L.d ≤ k ∧ k < L.d + 64144)
  s_ : ∀ k, L.heap L.sb k → ¬ (L.s ≤ k ∧ k < L.s + 80)
  p : ∀ k, L.heap L.pb k → ¬ k < 6
  input : ∀ k, s.pos ≤ k → k < s.inEnd → ¬ L.heap L.ib (L.io + k)

/-- Only the reader, label and level may change before the first allocation. -/
def BeforeAlloc (L : Layout) : Nat → Nat → Prop := fun b k =>
  Bytes L.db (L.d + 8) 4 b k ∨ Bytes L.db (L.d + 32) 12 b k ∨ Bytes L.sb L.s 20 b k

/-- Only the accepted level read on this call needs an allocation outcome. -/
def ReadsLevel (s : PState) (level : Nat) : Prop :=
  ∃ v f, (getBits .magic4 8).run.run s = (.ok v, f) ∧ level = v.toNat - 48

/-- At the level byte, the two small-mode calls are consecutive even if the first returns
null (`decompress.c:211-220`). The second sees the first result stored in `ll16`, uses
the advanced logical allocator, and returns a region apart from the first. -/
def AllocationCalls (E : Env) (L : Layout) (s : PState) (m : Mem) : Prop :=
  ∀ m₁ level, Frame (BeforeAlloc L) m m₁ → ReadsLevel s level → 1 ≤ level → level ≤ 9 →
    At m₁ L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 level)) →
    let n := 100000 * level
    if s.small then
      ∃ r₁ r₂, Allocates E L s.alloc (2 * n) m₁ r₁ ∧
        Allocates E L r₁.after ((1 + n) / 2)
          (putBytes r₁.memory L.db (L.d + 3160) (encodePtr r₁.ptr)) r₂ ∧
        IntStorage r₂ ((1 + n) / 2) ∧
        ∀ d₁ d₂, r₁.target = some d₁ → r₂.target = some d₂ →
          Disj d₂.block d₂.offset ((1 + n) / 2) d₁.block d₁.offset (2 * n)
    else ∃ r, Allocates E L s.alloc (4 * n) m₁ r

/-! ## Where the new objects come from -/

/-- `m'` comes from `m` by stores and by calls of the caller's allocator, each for at most
3,600,000 bytes (`4 * 900000`, `tt` at level 9, `decompress.c:218`). `bs` are the objects of the
blocks it returned, the last one first. Nothing else makes an object. -/
inductive Supplied (E : Env) (L : Layout) (m : Mem) : List Nat → Mem → Prop
  | start : Supplied E L m [] m
  | store {bs : List Nat} {m₁ m₂ : Mem} {W : Nat → Nat → Prop} :
      Supplied E L m bs m₁ → Frame W m₁ m₂ → Supplied E L m bs m₂
  | alloc {bs : List Nat} {m₁ : Mem} {a : Bzip2.Oracle.Stream.Alloc} {n : Nat} {r : Allocation} :
      Supplied E L m bs m₁ → n ≤ 3600000 → Allocates E L a n m₁ r →
      Supplied E L m (r.target.elim bs fun d => d.block :: bs) r.memory

/-- The object `b` holds a block array of `s`. -/
def ArrayObj (L : Layout) (s : PState) (b : Nat) : Prop :=
  (b = L.tb ∧ (s.hasTt = true ∨ s.hasLl16 = true)) ∨ (b = L.lb ∧ s.hasLl4 = true)

/-- **The objects made between `m` and `m'`** by a run from the label `pc` to the state `s'`: from
a label after `magic4` none; from the others at most two blocks, by the allocator, and each one is
the object of an array that `s'` has, an error included. So no block is lost. -/
structure NewObjects (E : Env) (pc : Pc) (L L' : Layout) (m : Mem) (s' : PState) (m' : Mem) :
    Prop where
  late : 4 ≤ idx pc → Frame (fun _ _ => True) m m'
  early : idx pc ≤ 3 → ∃ bs, Supplied E L m bs m' ∧ bs.length ≤ 2 ∧ ∀ b ∈ bs, ArrayObj L' s' b

/-- A run that only stores makes none. -/
theorem NewObjects.of_frame {E pc L L' m s' m'} {W : Nat → Nat → Prop} (F : Frame W m m') :
    NewObjects E pc L L' m s' m' :=
  ⟨fun _ => F.mono fun _ _ _ => trivial, fun _ => ⟨[], .store .start F, by simp, by simp⟩⟩

theorem Supplied.after {E L m m₁ bs m'} {W : Nat → Nat → Prop} (F : Frame W m m₁)
    (h : Supplied E L m₁ bs m') : Supplied E L m bs m' := by
  induction h with
  | start => exact .store .start F
  | store _ G ih => exact .store ih G
  | alloc _ hn ha ih => exact .alloc ih hn ha

/-- Stores before and after. -/
theorem NewObjects.stores {E pc L L' m m₁ m₂ s' m'} {W W' : Nat → Nat → Prop} (F : Frame W m m₁)
    (h : NewObjects E pc L L' m₁ s' m₂) (G : Frame W' m₂ m') : NewObjects E pc L L' m s' m' :=
  ⟨fun c => ((F.mono fun _ _ _ => trivial).trans (h.late c)).trans (G.mono fun _ _ _ => trivial),
    fun c =>
      have ⟨bs, sup, two, arr⟩ := h.early c
      ⟨bs, .store (sup.after F) G, two, arr⟩⟩

/-! ## The arms -/

/-- What an arm goes on with: a label, or the end of the block's symbols
(`decompress.c:497`). -/
inductive Next where
  | label (pc : Pc)
  | finish

/-- `topOfLoop`, stopping where it would call `finishBlock`. -/
def topF : OM Next := do
  let (sym, eob) ← Machine.gets fun m => (m.nextSym, m.usedBytes.size + 1)
  if sym == eob then pure .finish
  else if sym < 2 then
    modify fun m => { m with es := -1, N := 1 }
    Next.label <$> runDigit
  else Next.label <$> byteSym

/-- `afterSym`, the same way. -/
def afterSymF (label2 : Pc) (sym : Nat) : OM Next := do
  modify fun m => { m with nextSym := sym }
  if label2 == .mtf4 then
    if sym < 2 then Next.label <$> runDigit
    else
      runEnd
      topF
  else topF

/-- `lookup`, the same way. -/
def lookupF (label2 : Pc) : OM Next := do
  let (zn, zvec, t) ← Machine.gets fun m => (m.zn, (m.zvec : Int), m.tables[m.gSel]!)
  if zn > Bzip2.Oracle.Decompress.Huffman.longestCode then Machine.stop .dataError
  else if zvec ≤ t.limit[zn]! then
    let idx := zvec - t.base[zn]!
    if idx < 0 || idx ≥ Bzip2.Oracle.Decompress.Huffman.maxAlphaSize then Machine.stop .dataError
    else afterSymF label2 t.perm[idx.toNat]!
  else
    modify fun m => { m with zn := m.zn + 1 }
    pure (.label label2)

/-- `symBits`, the same way. -/
def symBitsF (label1 label2 : Pc) : OM Next := do
  let v ← getBits label1 (← Machine.gets (·.zn))
  modify fun m => { m with zvec := v.toNat }
  lookupF label2

/-- `symBit`, the same way. -/
def symBitF (label2 : Pc) : OM Next := do
  let zj ← getBits label2 1
  modify fun m => { m with zvec := m.zvec * 2 + zj.toNat }
  lookupF label2

/-- **`Parser.arm`, up to `AtFinish`**: the arm of the label `pc`, but that the six arms of
the symbols end with `.finish` where `Parser.arm` calls `finishBlock` (`arm_eq_armF`). -/
def armF : Pc → OM Next
  | .mtf1 => symBitsF .mtf1 .mtf2
  | .mtf2 => symBitF .mtf2
  | .mtf3 => symBitsF .mtf3 .mtf4
  | .mtf4 => symBitF .mtf4
  | .mtf5 => symBitsF .mtf5 .mtf6
  | .mtf6 => symBitF .mtf6
  | pc => Next.label <$> arm pc

/-- What `Parser.arm` does with what `armF` ends with. -/
def finishNext : Next → OM Pc
  | .label pc => pure pc
  | .finish => finishBlock

theorem arm_eq_armF (pc : Pc) : arm pc = armF pc >>= finishNext := by
  have h0 : ∀ x : OM Pc, x = (Next.label <$> x) >>= finishNext := by
    intro x
    rw [map_eq_pure_bind, bind_assoc]
    simp only [pure_bind, finishNext]
    exact (bind_pure x).symm
  have hrd : runDigit = (Next.label <$> runDigit) >>= finishNext := h0 _
  have htop : topOfLoop = topF >>= finishNext := by
    unfold topOfLoop topF
    simp only [bind_assoc]
    refine bind_congr fun p => ?_
    split
    · simp [finishNext]
    · split
      · simp only [bind_assoc]
        exact bind_congr fun _ => h0 _
      · exact h0 _
  have hafter : ∀ l s, afterSym l s = afterSymF l s >>= finishNext := by
    intro l s
    unfold afterSym afterSymF
    simp only [bind_assoc]
    refine bind_congr fun _ => ?_
    split
    · split
      · exact h0 _
      · simp only [bind_assoc]
        exact bind_congr fun _ => htop
    · exact htop
  have hlook : ∀ l, lookup l = lookupF l >>= finishNext := by
    intro l
    unfold lookup lookupF
    simp only [bind_assoc]
    refine bind_congr fun p => ?_
    split
    · simp [Machine.stop]
    · split
      · split
        · simp [Machine.stop]
        · exact hafter _ _
      · simp [finishNext]
  cases pc
  case mtf1 | mtf3 | mtf5 =>
    all_goals
      simp only [arm, armF, symBits, symBitsF, bind_assoc]
      exact bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => hlook _
  case mtf2 | mtf4 | mtf6 =>
    all_goals
      simp only [arm, armF, symBit, symBitF, bind_assoc]
      exact bind_congr fun _ => bind_congr fun _ => hlook _
  all_goals exact h0 _

/-- `retVal` of a call that ends with `r` (`bzlib.h:36-47`). -/
def retCode : Ret → BitVec 32
  | .needInput => 0
  | .block _ => 0
  | .streamEnd => 4
  | .dataError => BitVec.ofInt 32 (-4)
  | .dataErrorMagic => BitVec.ofInt 32 (-5)
  | .memError => BitVec.ofInt 32 (-3)

/-- The global pointer slot is readable and outside the writable regions. The format
addresses and the loaded file pointer must pass the external argument checks. -/
structure PrintGlobals (E : Env) (W : Nat → Nat → Prop) (m : Mem) : Prop where
  stderr : ∃ b o p obj, E.glob "stderr" = .mem b (o : Nat) ∧ o % 8 = 0 ∧
    m[b]? = some obj ∧ obj.live = true ∧ At m b o (encodePtr p) ∧ Usable m p ∧
    ∀ k, o ≤ k → k < o + 8 → ¬ W b k
  header : Usable m (E.glob "decompress.c:.str")
  output : Usable m (E.glob "decompress.c:.str.1")

/-- The bytes that the function or its allocator may change. -/
def Reach (L : Layout) (s : PState) : Nat → Nat → Prop := fun b k => Own L s b k ∨ L.heap b k

/-- Environment assumptions at a label. The allocator may not change the `stderr` slot either,
so that `PrintGlobals` passes from `magic4` to the later labels (`PrintGlobals.magic4`). -/
structure ArmEnv (E : Env) (pc : Pc) (L : Layout) (g : Ghost) (s : PState) (m : Mem) : Prop where
  alloc : pc = .magic4 → AllocationCalls E L s m
  apart : pc = .magic4 → HeapApart L s
  printing : (pc = .blkhdr6 ∨ 26 ≤ idx pc ∧ idx pc ≤ 31) →
    2 ≤ g.verbosity.toInt → PrintGlobals E (Reach L s) m

/-- **`AtFinish`**, between the parts `symbols` and `output`: the run is at the block where
`decompress.c:497` begins, and the memory represents a state on which the Oracle calls
`finishBlock` (its `nextSym` is the end-of-block symbol). -/
structure AtFinish (L : Layout) (g : Ghost) (s : PState) (l : Label) (m : Mem) : Prop where
  at_ : ∃ x, l = finishLabel L x ∧ Rep L g .mtf1 x s m
  inv : Inv .mtf1 s .finish
  state : At m L.db (L.d + 8) (encode 32 (pcCode s.pc))

/-- Assemble the finish cut after decoding an end-of-block symbol of any legal length. -/
theorem atFinish_of_eob {L g s m} (x : Locals) (hr : Rep L g .mtf1 x s m)
    (hi : InvCommon .mtf1 s) (he : s.nextSym = s.usedBytes.size + 1)
    (hmin : s.tables[s.gSel]!.minLen ≤ s.zn) (hmax : s.zn ≤ 20) (hv : s.zvec < 2 ^ s.zn)
    (st : At m L.db (L.d + 8) (encode 32 (pcCode s.pc))) :
    AtFinish L g s (finishLabel L x) m :=
  ⟨⟨x, rfl, hr⟩, ⟨hi, fun _ h => (by cases h), fun h => absurd h (by decide),
    fun _ => ⟨rfl, he, hmin, hmax, hv⟩⟩, st⟩

/-- The old packed byte for SET_LL (decompress.c:538) is readable even when
the allocator left both nibbles undefined. -/
theorem AtFinish.load_ll4 {L g s l m} (h : AtFinish L g s l m) (small : s.small = true)
    {i : Nat} (hi : i < cap s) :
    ∃ v, (load 8 (.mem L.lb (L.l + i / 2 : Nat)) 1).run m = .ok (v, m) := by
  obtain ⟨_, _, hr⟩ := h.at_
  have has := (h.inv.arrays (by decide)).2.2.trans small
  exact (hr.core.ll4Bits has).load8 (hr.core.ll4Reg has).1 (by omega)

/-- The cut really is where the Oracle enters `finishBlock`. -/
theorem AtFinish.topOfLoop {L g s l m} (h : AtFinish L g s l m) :
    Parser.topOfLoop.run.run s = finishBlock.run.run s := by
  have e := (h.inv.finish rfl).2.1
  have gets_run (f : Nat × Nat → OM Pc) :
      ((Machine.gets fun m => (m.nextSym, m.usedBytes.size + 1)) >>= f).run.run s =
        (f (s.nextSym, s.usedBytes.size + 1)).run.run s := rfl
  unfold Parser.topOfLoop
  rw [gets_run]
  simp only [e, BEq.rfl, ↓reduceIte]

/-- What an error return leaves for the cleanup. After an error the caller may only call
`BZ2_bzDecompressEnd`, which reads the back pointer and the three workspace pointers and frees
the ones that are not null (`bzlib.c:862-877`); and `BZ2_bzDecompress` looks at `s->state` to
see that no block is ready (`bzlib.c:851`). The parser's other fields are not described: the
Oracle's state is not the memory's after an error. -/
structure Failed (L : Layout) (s : PState) (m : Mem) : Prop where
  dreg : Reg m L.db L.d 64144
  sreg : Reg m L.sb L.s 80
  strm : At m L.db L.d (encodePtr L.sp)
  tt : At m L.db (L.d + 3152) (encodePtr (if s.hasTt then .mem L.tb L.t else .null))
  ll16 : At m L.db (L.d + 3160) (encodePtr (if s.hasLl16 then .mem L.tb L.t else .null))
  ll4 : At m L.db (L.d + 3168) (encodePtr (if s.hasLl4 then .mem L.lb L.l else .null))
  state : At m L.db (L.d + 8) (encode 32 (pcCode s.pc))

theorem Core.failed {L g s m} (h : Core L g s m)
    (st : At m L.db (L.d + 8) (encode 32 (pcCode s.pc))) : Failed L s m :=
  ⟨h.dreg, h.sreg, h.strm, h.tt, h.ll16, h.ll4, st⟩

/-- Only the label and which arrays there are matter. -/
theorem Failed.congr {L s s' m} (h : Failed L s m) (tt : s'.hasTt = s.hasTt)
    (ll16 : s'.hasLl16 = s.hasLl16) (ll4 : s'.hasLl4 = s.hasLl4) (pc : s'.pc = s.pc) :
    Failed L s' m :=
  ⟨h.dreg, h.sreg, h.strm, tt ▸ h.tt, ll16 ▸ h.ll16, ll4 ▸ h.ll4, pc ▸ h.state⟩

/-- Writes outside the four pointers and `s->state` keep it. -/
theorem Failed.frame {L s m m' W} (h : Failed L s m) (F : Frame W m m')
    (out : ∀ k, W L.db k → k < L.d ∨ L.d + 12 ≤ k ∧ (k < L.d + 3152 ∨ L.d + 3176 ≤ k)) :
    Failed L s m' := by
  have keep : ∀ o p, At m L.db o (encodePtr p) →
      o = L.d ∨ L.d + 3152 ≤ o ∧ o + 8 ≤ L.d + 3176 → At m' L.db o (encodePtr p) := by
    intro o p ha ho
    refine F.at_ ha fun k k1 k2 c => ?_
    rw [encodePtr_length] at k2
    have := out k c
    omega
  refine ⟨F.reg h.dreg, F.reg h.sreg, keep _ _ h.strm (Or.inl rfl),
    keep _ _ h.tt (Or.inr (by omega)), keep _ _ h.ll16 (Or.inr (by omega)),
    keep _ _ h.ll4 (Or.inr (by omega)), F.at_ h.state fun k k1 k2 c => ?_⟩
  rw [enc32_length] at k2
  have := out k c
  omega

/-- The code left in `s->state` is a label's: never `BZ_X_IDLE` (1) or `BZ_X_OUTPUT` (2). -/
theorem pcCode_ne (pc : Pc) : pcCode pc ≠ 1 ∧ pcCode pc ≠ 2 := by
  cases pc <;> decide

/-- Where the run of an arm ends: `l` and `m'`, for the Oracle's result `r` and state `s'`. -/
def Post (pc : Pc) (L : Layout) (g : Ghost) (r : Except Ret Next) (s' : PState)
    (l : Label) (m' : Mem) :
    Prop :=
  match r with
  | .ok (.label next) => ∃ g' x',
      g'.currBlockNo = (if pc = .blkhdr6 then g.currBlockNo + 1 else g.currBlockNo) ∧
      g'.verbosity = g.verbosity ∧ g'.totalIn = g.totalIn ∧ g'.combinedCRC = g.combinedCRC ∧
      l = labelBlock L x' next ∧ Inv next s' ∧ Rep L g' next x' s' m'
  | .ok .finish => ∃ g',
      g'.currBlockNo = (if pc = .blkhdr6 then g.currBlockNo + 1 else g.currBlockNo) ∧
      g'.verbosity = g.verbosity ∧ g'.totalIn = g.totalIn ∧ g'.combinedCRC = g.combinedCRC ∧
      AtFinish L g' s' l m'
  | .error .needInput => ∃ g' x', g'.currBlockNo = g.currBlockNo ∧
      g'.verbosity = g.verbosity ∧ g'.totalIn = g.totalIn ∧ g'.combinedCRC = g.combinedCRC ∧
      l = exitBlock L x' 0 ∧ Inv s'.pc s' ∧ Rep L g' s'.pc x' s' m' ∧
      At m' L.db (L.d + 8) (encode 32 (pcCode s'.pc))
  | .error .streamEnd => ∃ g' x', g'.currBlockNo = g.currBlockNo ∧
      g'.verbosity = g.verbosity ∧ g'.totalIn = g.totalIn ∧ g'.combinedCRC = g.combinedCRC ∧
      l = exitBlock L x' 4 ∧ Inv .ccrc4 s' ∧ Rep L g' .ccrc4 x' s' m' ∧
      At m' L.db (L.d + 8) (encode 32 (1 : BitVec 32))
  | .error (.block _) => False
  | .error e => ∃ x', l = exitBlock L x' (retCode e) ∧ Failed L s' m'

/-- Only the block array locations can change. A present workspace in the new layout is in a
new object or in the allocator's bytes; where `Post` gives `Rep`, that also separates it from
the function's other regions and the unread input. The error cases of `Post` say
nothing of its bytes. -/
def Workspaces (L L' : Layout) (m : Mem) (s' : PState) : Prop :=
  L' = { L with tb := L'.tb, t := L'.t, lb := L'.lb, l := L'.l } ∧
  (s'.hasTt = true → Placed L m L'.tb L'.t (4 * cap s')) ∧
  (s'.hasLl16 = true → Placed L m L'.tb L'.t (2 * cap s')) ∧
  (s'.hasLl4 = true → Placed L m L'.lb L'.l ((1 + cap s') / 2))

/-- Only `magic4` may allocate. Even on `memError` an earlier successful allocation may
remain: the arrays there are, in either case, are `Blocks`, and there is no other new object
(`NewObjects`). The frame always protects all
pre-existing bytes outside `Own L s` and, at `magic4`,
outside the allocator's. -/
def ArmPost (E : Env) (pc : Pc) (L : Layout) (g : Ghost) (s : PState) (m : Mem)
    (r : Except Ret Next) (s' : PState) (l : Label) (m' : Mem) : Prop :=
  match pc with
  | .magic4 => GrowingFrame (Reach L s) m m' ∧
      ∃ L', Workspaces L L' m s' ∧ (Shape s' ∧ Blocks L' s' m') ∧
        NewObjects E .magic4 L L' m s' m' ∧ Post pc L' g r s' l m'
  | _ => Frame (Own L s) m m' ∧ Post pc L g r s' l m'

/-- All continuing arms and both normal returns retain the exact input slot. -/
theorem Post.cursor {pc L g r s' l m'} (h : Post pc L g r s' l m')
    (ok : (∃ n, r = .ok n) ∨ r = .error .needInput ∨ r = .error .streamEnd) :
    Cursor L s'.pos s'.inEnd m' := by
  rcases ok with ⟨n, rfl⟩ | rfl | rfl
  · cases n with
    | label =>
      obtain ⟨_, _, _, _, _, _, _, _, hr⟩ := h
      exact hr.reader.cursor
    | finish =>
      obtain ⟨_, _, _, _, _, hf⟩ := h
      obtain ⟨_, _, hr⟩ := hf.at_
      exact hr.reader.cursor
  all_goals
    obtain ⟨_, _, _, _, _, _, _, _, hr, _⟩ := h
    exact hr.reader.cursor

/-- Even at zero availability, the caller sees the advanced pointer or the unchanged
slot if no byte was taken (bzlib.c:1239-1240). Workspace allocation preserves the input layout. -/
theorem ArmPost.nextIn {E pc L g x s m r s' l m'} (h : ArmPost E pc L g s m r s' l m')
    (hr : Rep L g pc x s m)
    (ok : (∃ n, r = .ok n) ∨ r = .error .needInput ∨ r = .error .streamEnd) :
    NextInChange L s.pos s'.pos m m' := by
  unfold ArmPost at h
  split at h
  · obtain ⟨_, L', hw, _, _, hp⟩ := h
    have c := hp.cursor ok
    rw [hw.1] at c
    exact hr.reader.cursor.change ⟨c.start, c.len, c.slot, c.ready⟩
  · exact hr.reader.cursor.change (h.2.cursor ok)

/-- **`ArmSpec`**, the statement each arm's theorem has: from the lifted block where the label
`pc` begins, on a memory that meets `Rep` for a state that meets `Inv`, after at most `bound`
blocks the run is where `Post` says for what `armF pc` gives, having written only the
function's own bytes.

The clause on `blkhdr6`: `s->currBlockNo++` (`decompress.c:237`) is signed, so it is UB after
`2^31 - 1` blocks; the Oracle does not count blocks. -/
def ArmSpec (E : Env) (pc : Pc) (bound : Nat) : Prop :=
  Callees E → ∀ (L : Layout) (g : Ghost) (x : Locals) (s : PState) (m : Mem),
    StackRoom E m 0 → Inv pc s → Rep L g pc x s m →
    ArmEnv E pc L g s m → (pc = .blkhdr6 → g.currBlockNo ≠ BitVec.intMax 32) →
    ∃ k ≤ bound, ∃ l m',
      (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x pc)).run m =
        (Step.run (step E) fuel l).run m') ∧
      ArmPost E pc L g s m ((armF pc).run.run s).1 ((armF pc).run.run s).2 l m'

end Bzip2.Bridge.Fn.BZ2_decompress
