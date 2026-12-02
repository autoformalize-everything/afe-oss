import Bzip2.Oracle.Crc
import Bzip2.Oracle.Stream
import Bzip2.Oracle.Stream.Decompress.Machine
import Bzip2.Oracle.Stream.Decompress.Output
import Bzip2.Oracle.Stream.Decompress.Parser

/-!
# Oracle: the resumable decompressor, call for call

libbz2's streaming decompressor is `BZ2_bzDecompressInit`, any number of `BZ2_bzDecompress` calls
and `BZ2_bzDecompressEnd` (`bzlib.c:492-528`, `808-858`, `862-878`). A call gets `avail_in`
bytes of input and `avail_out` bytes of room, and the caller sees four things of it: the
return value, how much input it took, which output bytes it reports, and (through its own
`bzalloc` and `bzfree`) how many allocations are live. `init`, `step` and `close` answer each of
them as libbz2 does, for `small` 0 and 1; `run` makes a list of calls on one input.

`step` is the loop of `BZ2_bzDecompress` (`bzlib.c:817-853`) over the three parts of its state,
which `Stage` tells apart as `s->state` does: parsing (`BZ2_decompress`, `Decompress.Parser`),
output (`unRLE_obuf_to_output_*`, `Decompress.Output`) and idle. The parts do not know about
each other; this module is where they meet:
* A call parses until the input runs out or a block is decoded, writes the block out until the
  room runs out or it is done, then checks the block CRC (`bzlib.c:824-835`) and goes on to
  parse the next block in the same call (`bzlib.c:836`). So a call can finish several blocks,
  and with room for none it still parses up to the end of the first (`docs/surface-area.md`,
  §2.2).
* At the end of the stream, the combined CRC is compared with the one computed from the block CRCs
  (`bzlib.c:843-849`) and the stage is idle (`decompress.c:611`); every later call is
  `BZ_SEQUENCE_ERROR` (`bzlib.c:818`), also after a combined CRC mismatch.
* Allocations: `DState` at `init` (`bzlib.c:508-509`); the block arrays when the header's
  level has been read (`decompress.c:211-220`, in `Decompress.Parser`); `close` frees what
  exists (`bzlib.c:870-875`). The allocator is the caller's, `Alloc`, which can fail one
  allocation. The failed `init` gives no state, and then every call is `BZ_PARAM_ERROR`, as
  libbz2 answers on a stream without state (`bzlib.c:813-814`).
* Corrupt data is reported differently by the two modes (`Decompress.Output`).

After `BZ_DATA_ERROR`, `BZ_DATA_ERROR_MAGIC` or `BZ_MEM_ERROR` (`Status.stopsDecompress`)
libbz2 does not stop: a further call resumes the decoder where the error left it, with
undefined behaviour (`docs/upstream-bugs/stream-vm-call-after-error.md`). Here the state is
`Stage.halted`, and `step` on it answers that status again, with nothing consumed or produced;
nothing here relies on that choice, and `run` makes no such call.

Choices: the output of a call is a `ByteArray` of what the call reports, so the fast mode's
unreported bytes are simply not in it. A call takes its input as a `ByteArray` of the
`avail_in` bytes at `next_in`, and returns the number it consumed; `stepAt` takes the bytes as
a window of a longer buffer instead, which is not copied. `step` does work in proportion to the
bytes it consumes and produces, plus a block's set-up when one ends: the state keeps everything
a block needs between calls, and nothing is decoded twice. `run` offers a call all that is left
of the input, up to its request, and so uses `stepAt`: a call offered a megabyte that takes ten
bytes does not touch the rest.
-/

namespace Bzip2.Oracle.Stream.Decompress

open Bzip2.Oracle

/-- What libbz2's `s->state` says apart from the label of the parser: where the decompressor is. -/
inductive Stage where
  /-- Reading headers, tables and symbols (`s->state` is at least `BZ_X_MAGIC_1`). -/
  | parsing
  /-- Writing out a decoded block (`BZ_X_OUTPUT`). -/
  | output
  /-- The stream has ended (`BZ_X_IDLE`). -/
  | idle
  /-- A call has ended with `BZ_DATA_ERROR`, `BZ_DATA_ERROR_MAGIC` or `BZ_MEM_ERROR`; the
  status is what a later call answers (the choice described in the module doc). -/
  | halted (status : Status)

/-- A decompressor between calls: libbz2's `DState`. -/
structure State where
  /-- Where it is. -/
  stage : Stage
  /-- The parser's state (`BZ2_decompress`), which also holds the mode and the arrays that exist. -/
  parser : Machine.State
  /-- The block being written out, in the output stage. -/
  out : Output.State
  /-- The CRC of the blocks written out so far (`calculatedCombinedCRC`). -/
  combinedCrc : UInt32

/-- `BZ2_bzDecompressInit(strm, 0, small)` (`bzlib.c:492-528`) with the caller's allocator `a`:
`BZ_OK` and the state, or `BZ_MEM_ERROR` and none if allocating `DState` fails
(`bzlib.c:508-509`). -/
def init (small : Bool) (a : Alloc) : Status × Option State × Alloc :=
  match a.take with
  | none => (.memError, none, a.afterFailure)
  | some a =>
    (.ok, some
      { stage := .parsing, parser := Machine.State.init small, out := Output.State.empty,
        combinedCrc := 0 }, a)

/-- The state after a call has ended with the error `status`. -/
def State.halt (s : State) (status : Status) : State := { s with stage := .halted status }

/-- The `while (True)` of `BZ2_bzDecompress` (`bzlib.c:817-853`): with `avail` bytes of room
left and `produced` reported so far, the call's status, the state it leaves and the bytes it
reports. At most `fuel` passes; every pass but the last of a call that continues has finished
a block, which takes input. -/
def loop : Nat → State → Nat → ByteArray → Status × State × ByteArray
  | 0, s, _, produced => (.ok, s, produced)
  | fuel + 1, s, avail, produced =>
    match s.stage with
    | .halted status => (status, s, produced)
    | .idle => (.sequenceError, s, produced)
    | .output =>
      let r := Output.run s.parser.small s.out avail
      let produced := produced ++ r.bytes
      let s := { s with out := r.state }
      if r.corrupt then (.dataError, s.halt .dataError, produced)
      else if r.state.finished then
        -- the block is written: its CRC, then the next block, `bzlib.c:824-836`
        let crc := Crc.finalise r.state.crc
        if crc != r.state.storedCrc then (.dataError, s.halt .dataError, produced)
        else
          loop fuel
            { s with
              stage := .parsing, combinedCrc := Crc.combine s.combinedCrc crc,
              parser := { s.parser with pc := .blkhdr1 } } r.avail produced
      else (.ok, s, produced)
    | .parsing =>
      let { stage, parser, out, combinedCrc } := s
      let (ret, parser) := Parser.run parser
      let s : State := { stage, parser, out, combinedCrc }
      match ret with
      | .needInput => (.ok, s, produced)
      | .block o => loop fuel { s with stage := .output, out := o } avail produced
      | .streamEnd =>
        let s := { s with stage := .idle }
        if s.combinedCrc != s.parser.storedCombinedCRC then (.dataError, s, produced)
        else (.streamEnd, s, produced)
      | .dataError => (.dataError, s.halt .dataError, produced)
      | .dataErrorMagic => (.dataErrorMagic, s.halt .dataErrorMagic, produced)
      | .memError => (.memError, s.halt .memError, produced)

/-- One `BZ2_bzDecompress` call (`bzlib.c:808-858`) with the `avail` bytes of `buf` from index
`start` on as the input (`next_in` and `avail_in`), `availOut` bytes of room and the caller's
allocator `a`; the window is not copied. Returns what the call shows its caller, the state after
it and the allocator; `consumed` counts from `start`. -/
def stepAt (s : State) (buf : ByteArray) (start avail availOut : Nat) (a : Alloc) :
    Step × State × Alloc :=
  match s.stage with
  | .halted status => ({ status, allocs := a.live }, s, a)
  | _ =>
    let { stage, parser, out, combinedCrc } := s
    let inEnd := min (start + avail) buf.size
    let s : State :=
      { stage, parser := { parser with inp := buf, pos := start, inEnd, alloc := a }, out,
        combinedCrc }
    -- the passes: one to finish a block that an earlier call left, two for each block parsed
    -- in this one (each takes input), and one that stops
    let (status, s, produced) := loop (2 * (inEnd - start) + 4) s availOut ByteArray.empty
    let { stage, parser, out, combinedCrc } := s
    let a := parser.alloc
    ({ status, consumed := parser.pos - start, produced, allocs := a.live },
      { stage,
        parser := { parser with inp := ByteArray.empty, pos := 0, inEnd := 0, alloc := {} }, out,
        combinedCrc }, a)

/-- `stepAt` with all of `inp` as the input: one `BZ2_bzDecompress` call with `inp` as the
`avail_in` bytes at `next_in`. -/
def step (s : State) (inp : ByteArray) (availOut : Nat) (a : Alloc) : Step × State × Alloc :=
  stepAt s inp 0 inp.size availOut a

/-- `BZ2_bzDecompressEnd` (`bzlib.c:862-878`): frees the block arrays that exist and `DState`. -/
def close (s : State) (a : Alloc) : Alloc :=
  let a := if s.parser.hasTt then a.give else a
  let a := if s.parser.hasLl16 then a.give else a
  let a := if s.parser.hasLl4 then a.give else a
  a.give

/-- The calls after `Init`, one `stepAt` per request `(availIn, availOut)`, on the input from
byte `pos` on, then `close`; `stopped` is the status that ended the decompression, if any, which
the requests after it repeat. The steps are collected in `acc`, latest first. -/
def runFrom (input : ByteArray) (s : State) (a : Alloc) (pos : Nat) (stopped : Option Status)
    (acc : List Step) : List (Nat × Nat) → List Step
  | [] => ({ status := .ok, allocs := (close s a).live } : Step) :: acc
  | (availIn, availOut) :: rest =>
    match stopped with
    | some status => runFrom input s a pos stopped ({ status, allocs := a.live } :: acc) rest
    | none =>
      let n := min availIn (input.size - pos)
      let (st, s, a) := stepAt s input pos n availOut a
      let stopped := if st.status.stopsDecompress then some st.status else none
      runFrom input s a (pos + st.consumed) stopped (st :: acc) rest

/-- `BZ2_bzDecompressInit(small)`, then one `BZ2_bzDecompress` per request `(availIn, availOut)`
with `next_in` at the first input byte not yet consumed and `avail_in` at most what is left,
then `BZ2_bzDecompressEnd`: one `Step` per call, `Init`'s first and `End`'s last. With
`failAt = some n`, allocation number `n` (from 0, from `Init` on) fails. After `BZ_DATA_ERROR`,
`BZ_DATA_ERROR_MAGIC` or `BZ_MEM_ERROR` no further call is made, and the later requests repeat
that status with nothing consumed or produced. After a failed `Init`, every request and `End`
get `BZ_PARAM_ERROR`. -/
def run (small : Bool) (input : ByteArray) (requests : List (Nat × Nat))
    (failAt : Option Nat := none) : List Step :=
  match init small { failIn := failAt } with
  | (status, none, a) =>
    ({ status, allocs := a.live } : Step) ::
      (requests.map fun _ => ({ status := .paramError, allocs := a.live } : Step)) ++
        [({ status := .paramError, allocs := a.live } : Step)]
  | (status, some s, a) =>
    (runFrom input s a 0 none [({ status, allocs := a.live } : Step)] requests).reverse

end Bzip2.Oracle.Stream.Decompress
