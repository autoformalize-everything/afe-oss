import Bzip2.Oracle.Stream
import Bzip2.Oracle.Stream.Compress.Block

/-!
# Oracle: the resumable compressor, call for call

`BZ2_bzCompressInit`, `BZ2_bzCompress` and `BZ2_bzCompressEnd` (`bzlib.c:148-211`,
`bzlib.c:407-464`, `bzlib.c:468-484`) as a state machine: every call answers as libbz2's does,
with the same status, input consumed, output reported and live allocations (`Bzip2.Oracle.Stream`
has `Status`, `Action`, `Step` and `Alloc`). `init`, `step` and `close` are the calls, `run` a
driver that makes a list of them. The block compressor is the oracle's own
(`Bzip2.Oracle.Compress`, through `Stream.Compress.Block`), so a stream that is cut into calls
any way is the stream `compress` writes, except where libbz2 itself closes a block differently
(below).

What the library does, and so what is modelled:

* **Init** checks `blockSize100k` in 1..9 and `workFactor` in 0..250 (`bzlib.c:159-162`) and
  replaces a work factor of 0 by 30 (`bzlib.c:164`). It makes four allocations, in this order:
  the `EState`, `arr1`, `arr2`, `ftab` (`bzlib.c:168`, `bzlib.c:177-179`). If the first fails it
  returns `BZ_MEM_ERROR` at once (`bzlib.c:169`); if one of the arrays fails, the other two are
  still allocated, and then everything obtained is freed (`bzlib.c:181-187`). Sizes are not
  modelled, only the count. `bz_config_ok` (`bzlib.c:157`) only checks the sizes of the C
  types, and is true.
* **The modes** (`bzlib_private.h:178-181`) and which action is an error in which
  (`bzlib.c:407-464`): `BZ_RUN` while running is `BZ_RUN_OK` if the call made progress, else
  `BZ_PARAM_ERROR`; an action that is none of the three is `BZ_PARAM_ERROR` while running
  (`bzlib.c:439-440`); in the other modes every action but the mode's own is `BZ_SEQUENCE_ERROR`
  (`bzlib.c:420`, `bzlib.c:443`, `bzlib.c:453`), and idle has none of its own. `BZ_FLUSH` and
  `BZ_FINISH` while running record `avail_in` as `avail_in_expect`, change the mode and then go on
  as in that mode, in the same call (`goto preswitch`, `bzlib.c:428-438`). In the modes that
  follow, `avail_in` must stay what `avail_in_expect` says (it is lowered by the input consumed,
  `bzlib.c:325`), else `BZ_SEQUENCE_ERROR` (`bzlib.c:444-445`, `bzlib.c:454-455`); `BZ_FINISH`
  with no progress is `BZ_SEQUENCE_ERROR` too (`bzlib.c:456-457`). An error leaves the state as
  the call made it: once `handle_compress` has run, the flush or finish it began stays begun and
  blocks it closed stay closed; the checks before it change nothing.
* **`handle_compress`** (`bzlib.c:360-403`): the input goes through the run-length stage into the
  block (`copy_input_until_stop`, `bzlib.c:289-329`; one byte at a time) until the block holds
  `nblockMAX = 100000 * level - 19` bytes (`bzlib.c:194`), the check made before each byte, so a
  block can end up to 4 bytes over. Then the block is closed: under `BZ_RUN` at once, and the run
  that is pending stays for the next block (`bzlib.c:390-393`); under `BZ_FLUSH` and `BZ_FINISH`,
  when all the input promised has been taken (`avail_in_expect = 0`), the pending run is written
  to the block first (`flush_RL`, `bzlib.c:385`), and the block is the last one when the mode is
  `BZ_M_FINISHING` (`bzlib.c:386`). That test comes before the one for a full block
  (`bzlib.c:384-393`), so a block that the last promised byte fills is closed with the pending run
  in it under `BZ_FLUSH` and `BZ_FINISH`, whereas under `BZ_RUN` a full block is closed without
  it. The compressed block is copied out as `avail_out` allows (`copy_output_until_stop`,
  `bzlib.c:334-356`), also in later calls. A call makes progress if it consumed or reported a
  byte (`bzlib.c:402`).
* **Closing a block** (`BZ2_compressBlock`, `compress.c:602-667`) is `Compress.Block`: the bytes
  it releases, with the bits the library keeps back, and the combined CRC.
* **End** frees the four allocations, in any mode (`bzlib.c:476-479`).

Choices: a call is `step s action input availOut alloc`, where `input` holds the `avail_in`
bytes `next_in` points at, and `availOut` is `avail_out`; the bytes it reports are the ones
`next_out` is advanced over. A stream without state (never initialised, or whose Init failed) is
not a `State`: libbz2 answers `BZ_PARAM_ERROR` to every call on it (`bzlib.c:413`,
`bzlib.c:473`), and `run` does so. The input is cut by the caller, so `step` never looks at what
`input` holds beyond what it consumes, and the work of a call is that of the bytes it consumes,
the bytes it reports and the blocks it closes.
-/

namespace Bzip2.Oracle.Stream.Compress

open Bzip2.Oracle.BitIO
open Bzip2.Oracle.Compress

/-- `s->mode`: what the stream is doing (`bzlib_private.h:178-181`). -/
inductive Mode where
  /-- `BZ_M_IDLE`: the stream has ended; only `BZ2_bzCompressEnd` is of use. -/
  | idle
  /-- `BZ_M_RUNNING`. -/
  | running
  /-- `BZ_M_FLUSHING`: `BZ_FLUSH` has been asked for and is not done. -/
  | flushing
  /-- `BZ_M_FINISHING`: `BZ_FINISH` has been asked for and is not done. -/
  | finishing
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The compressor's `EState` as far as a call can tell: everything `BZ2_bzCompress` reads or
sets, and no buffer sizes. The block being filled and the run pending are those of
`Compress.Blocks`. -/
structure State where
  /-- `s->blockSize100k` (`bzlib.c:193`). -/
  level : Nat
  /-- `s->workFactor`, after the replacement of 0 by 30 (`bzlib.c:164`, `bzlib.c:196`). -/
  workFactor : Nat
  /-- `s->mode` (`bzlib.c:191`). -/
  mode : Mode := .running
  /-- Whether `s->state` is `BZ_S_OUTPUT` (a closed block is being copied out) rather than
  `BZ_S_INPUT` (`bzlib_private.h:183-184`, `bzlib.c:190`). -/
  outputting : Bool := false
  /-- `s->avail_in_expect`: `avail_in` as of the call that began a flush or a finish, less what
  has been consumed since (`bzlib.c:429`, `bzlib.c:435`, `bzlib.c:325`). -/
  availInExpect : Nat := 0
  /-- `s->blockNo`: the number of the block being filled or copied out (`bzlib.c:125`; Init
  makes the first block, `bzlib.c:209`). -/
  blockNo : Nat := 1
  /-- `s->combinedCRC` (`bzlib.c:192`, `compress.c:607-608`). -/
  combinedCRC : UInt32 := 0
  /-- The block being filled (`s->block`, `s->nblock`, `s->blockCRC`, `s->inUse`) and the run
  pending (`s->state_in_ch`, `s->state_in_len`). -/
  rl : Blocks.State := {}
  /-- The bit buffer (`s->bsBuff`, `s->bsLive`): the bits that earlier closings have not
  released (`Block.closeBlock`). -/
  bits : BitWriter := {}
  /-- `s->zbits[0 .. numZ-1]`: the closed block's bytes, to be copied out. -/
  zbits : ByteArray := .empty
  /-- `s->state_out_pos`: how many of the `zbits` have been copied out (`bzlib.c:122`). -/
  stateOutPos : Nat := 0

/-- `isempty_RL` (`bzlib.c:139-144`): no run is pending. -/
def State.rlEmpty (s : State) : Bool := s.rl.ch.isNone || s.rl.len == 0

/-- `flush_RL` (`bzlib.c:252-256`): writes the pending run, if any, to the block. -/
def State.flushRL (s : State) : State :=
  { s with rl := { Blocks.addPairToBlock s.rl with ch := none, len := 0 } }

/-- `prepare_new_block` (`bzlib.c:116-126`) and the change of `s->state` that follows it
(`bzlib.c:375-376`): an empty block, the next block number, nothing left to copy out. The pending
run stays. -/
def State.prepareNewBlock (s : State) : State :=
  { s with rl := s.rl.next, zbits := .empty, stateOutPos := 0, blockNo := s.blockNo + 1,
           outputting := false }

/-- `BZ2_compressBlock s isLast` (`compress.c:602-667`) and the change of `s->state` after it
(`bzlib.c:387`, `bzlib.c:392`): the block is compressed and waits to be copied out. -/
def State.compressBlock (s : State) (isLast : Bool) : State :=
  let closed := Block.closeBlock s.level s.workFactor s.blockNo s.combinedCRC s.bits s.rl isLast
  { s with zbits := closed.zbits, bits := closed.bits, combinedCRC := closed.combinedCRC,
           outputting := true }

/-- `copy_input_until_stop` (`bzlib.c:289-329`): takes bytes of `input` from `pos` on into the
block while it holds fewer than `nblockMAX`, and, in the modes that are not running, while
`avail_in_expect` allows. Returns the number of bytes taken and the state. -/
def State.copyInput (s : State) (input : ByteArray) (pos : Nat) : Nat × State := Id.run do
  let max := Blocks.nblockMax s.level
  let stop := if s.mode == .running then input.size else min input.size (pos + s.availInExpect)
  let mut s := s
  let mut i := pos
  while i < stop && s.rl.block.size < max do
    s := { s with rl := Blocks.addCharToBlock s.rl input[i]! }
    i := i + 1
  if s.mode != .running then
    s := { s with availInExpect := s.availInExpect - (i - pos) }
  return (i - pos, s)

/-- `handle_compress` (`bzlib.c:360-403`) for `avail_in = input.size` and `avail_out = availOut`:
alternately copies the compressed block out and takes input into the next block, closing blocks,
until the input or the room for output is used up. Returns whether it made progress, the input
bytes consumed, the output bytes copied and the state. -/
def State.handleCompress (s : State) (input : ByteArray) (availOut : Nat) :
    Bool × Nat × ByteArray × State := Id.run do
  let mut s := s
  let mut used := 0
  let mut out := ByteArray.empty
  let mut progress := false
  repeat
    if s.outputting then
      let n := min (availOut - out.size) (s.zbits.size - s.stateOutPos)
      if 0 < n then
        out := out ++ s.zbits.extract s.stateOutPos (s.stateOutPos + n)
        s := { s with stateOutPos := s.stateOutPos + n }
        progress := true
      if s.stateOutPos < s.zbits.size then break
      if s.mode == .finishing && s.availInExpect == 0 && s.rlEmpty then break
      s := s.prepareNewBlock
      if s.mode == .flushing && s.availInExpect == 0 && s.rlEmpty then break
    if !s.outputting then
      let (n, taken) := s.copyInput input used
      s := taken
      used := used + n
      if 0 < n then progress := true
      if s.mode != .running && s.availInExpect == 0 then
        s := s.flushRL.compressBlock (s.mode == .finishing)
      else if Blocks.nblockMax s.level ≤ s.rl.block.size then
        s := s.compressBlock false
      else if used == input.size then break
  return (progress, used, out, s)

/-- What a call of `BZ2_bzCompress` does to the state while it flushes (`bzlib.c:442-450`):
the status, the input consumed, the output copied and the state. -/
def State.flushing (s : State) (action : Action) (input : ByteArray) (availOut : Nat) :
    Status × Nat × ByteArray × State :=
  if action != .flush || s.availInExpect != input.size then (.sequenceError, 0, .empty, s)
  else
    let (_, used, out, s) := s.handleCompress input availOut
    if 0 < s.availInExpect || !s.rlEmpty || s.stateOutPos < s.zbits.size then
      (.flushOk, used, out, s)
    else (.runOk, used, out, { s with mode := .running })

/-- What a call of `BZ2_bzCompress` does to the state while it finishes (`bzlib.c:452-461`). -/
def State.finishing (s : State) (action : Action) (input : ByteArray) (availOut : Nat) :
    Status × Nat × ByteArray × State :=
  if action != .finish || s.availInExpect != input.size then (.sequenceError, 0, .empty, s)
  else
    let (progress, used, out, s) := s.handleCompress input availOut
    if !progress then (.sequenceError, used, out, s)
    else if 0 < s.availInExpect || !s.rlEmpty || s.stateOutPos < s.zbits.size then
      (.finishOk, used, out, s)
    else (.streamEnd, used, out, { s with mode := .idle })

/-- One `BZALLOC`: whether it succeeded, and the allocator after it. -/
private def allocate (a : Alloc) : Bool × Alloc :=
  match a.take with
  | some a' => (true, a')
  | none => (false, a.afterFailure)

/-- `BZ2_bzCompressInit(strm, level, 0, workFactor)` (`bzlib.c:148-211`): the status, the state
if it is `BZ_OK`, and the allocator after the four allocations (and the frees, if one failed). -/
def init (level workFactor : Nat) (alloc : Alloc) : Status × Option State × Alloc :=
  if level < 1 || 9 < level || 250 < workFactor then (.paramError, none, alloc)
  else
    let (gotState, a) := allocate alloc
    if !gotState then (.memError, none, a)
    else
      let (gotArr1, a) := allocate a
      let (gotArr2, a) := allocate a
      let (gotFtab, a) := allocate a
      if gotArr1 && gotArr2 && gotFtab then
        (.ok, some { level, workFactor := if workFactor == 0 then 30 else workFactor }, a)
      else
        let a := if gotArr1 then a.give else a
        let a := if gotArr2 then a.give else a
        let a := if gotFtab then a.give else a
        (.memError, none, a.give)

/-- `BZ2_bzCompress(strm, action)` (`bzlib.c:407-464`) with `avail_in = input.size` and
`avail_out = availOut`: what the call shows its caller, the state after it and the allocator
(unchanged: no call allocates). -/
def step (s : State) (action : Action) (input : ByteArray) (availOut : Nat) (alloc : Alloc) :
    Step × State × Alloc :=
  let (status, used, out, s) : Status × Nat × ByteArray × State :=
    match s.mode with
    | .idle => (.sequenceError, 0, .empty, s)
    | .flushing => s.flushing action input availOut
    | .finishing => s.finishing action input availOut
    | .running =>
      match action with
      | .run =>
        let (progress, used, out, s) := s.handleCompress input availOut
        (if progress then .runOk else .paramError, used, out, s)
      | .flush =>
        { s with availInExpect := input.size, mode := .flushing }.flushing action input availOut
      | .finish =>
        { s with availInExpect := input.size, mode := .finishing }.finishing action input availOut
      | .invalid => (.paramError, 0, .empty, s)
  ({ status, consumed := used, produced := out, allocs := alloc.live }, s, alloc)

/-- `BZ2_bzCompressEnd(strm)` (`bzlib.c:468-484`) on a stream with state: frees the four
allocations `init` made, in any mode. -/
def close (_ : State) (alloc : Alloc) : Alloc :=
  alloc.give.give.give.give

/-- The calls of `run` after Init: one `BZ2_bzCompress` per request, the input cut as the
requests ask; the steps, the state and the allocator at the end. -/
private def calls (input : ByteArray) :
    List (Action × Nat × Nat) → Nat → State → Alloc → Array Step →
      Array Step × State × Alloc
  | [], _, s, alloc, steps => (steps, s, alloc)
  | (action, availIn, availOut) :: rest, pos, s, alloc, steps =>
    let (r, s, alloc) :=
      step s action (input.extract pos (pos + min availIn (input.size - pos))) availOut alloc
    calls input rest (pos + r.consumed) s alloc (steps.push r)

/-- `run level workFactor input requests failAt` makes `BZ2_bzCompressInit(level, 0, workFactor)`,
then one `BZ2_bzCompress` per request `(action, availIn, availOut)` with `next_in` at the first
byte of `input` not consumed yet and `avail_in` the smaller of `availIn` and what is left, then
`BZ2_bzCompressEnd`; one `Step` per call, Init's first and End's last. With `failAt = some n`
the allocation number `n`, from 0 at Init, fails. After an Init that failed, every call is
refused with `BZ_PARAM_ERROR`, as libbz2 does on a stream without state (`bzlib.c:413`,
`bzlib.c:473`). Every other call is made, also after errors. -/
def run (level workFactor : Nat) (input : ByteArray) (requests : List (Action × Nat × Nat))
    (failAt : Option Nat := none) : List Step :=
  let (status, state, alloc) := init level workFactor { failIn := failAt }
  let opened : Step := { status, allocs := alloc.live }
  match state with
  | none =>
    let refused : Step := { status := .paramError, allocs := alloc.live }
    opened :: (requests.map fun _ => refused) ++ [refused]
  | some s =>
    let (steps, s, alloc) := calls input requests 0 s alloc #[]
    opened :: steps.toList ++ [{ status := .ok, allocs := (close s alloc).live }]

end Bzip2.Oracle.Stream.Compress
