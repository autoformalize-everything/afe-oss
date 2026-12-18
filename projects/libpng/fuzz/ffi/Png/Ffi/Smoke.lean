import Png.Oracle.Zlib
import Png.Decoder.Zlib
import Png.Ffi.Zlib
import Png.Ffi.Unit.Bytes

/-!
# The FFI smoke test, Lean side

`fuzz/ffi_smoke.c` runs zlib on a stream with a *schedule* of calls, once directly from C and once
through each of the Lean interfaces below, and requires the same record of every call. This module
runs a schedule on an interface and writes the records; it is the Lean half of that comparison,
and the module whose initializer `ffi_smoke` starts (`png_ffi_init`).

## The schedule

The words (`Png.Ffi.Unit.Bytes`) of a `ByteArray`, in pairs: the length of the input window the
call is offered and the room for its output. Call `i` is offered `z[pos, pos + n)` of the stream
`z` (as much of that as there is), where `pos` is the sum of the input the earlier calls used: what
a call leaves unused is offered again. The default progressive reader also loops while it has
IDAT input and the stream has yet to end (`pngpread.c:515-516`). The smoke schedule continues
on `Z_OK` or `Z_BUF_ERROR`, both of which map to the decoder's `needMore`.

## The records

One record per call, appended to the log (numbers are 32-bit little-endian words):

* the oracle's interface (`Png.Oracle.Zlib.Impl`): the return code as a byte (`Code.toInt` modulo
  256), the input used, the length of the output and the output, then `0` if `z_stream.msg` is
  `NULL`, else `1`, the length of the text and the text;
* the decoder's interface (`Png.Decoder.Zlib.Inflate`): the status as a byte (`0` for
  `streamEnd`, `1` for `needMore`, `2` for `dataError`), the input used, the length of the output
  and the output.

`fuzz/ffi_smoke.c` writes the same records from zlib's own return code, `avail_in`, `avail_out` and
`msg`; for the decoder's it uses the rule of `Png.Ffi.Zlib`.

## The interfaces run

* `png_smoke_lean_real` and `png_smoke_lean_inflate`: `Png.Ffi.Zlib.real` and
  `Png.Ffi.Zlib.inflate`, zlib behind the oracle's and the decoder's interfaces;
* `png_smoke_lean_oracle_stored` and `png_smoke_lean_decoder_stored`: the stored-blocks
  references `Png.Oracle.Zlib.stored` and `Png.Decoder.Zlib.stored`, which must agree with zlib on
  a stream made of stored blocks;
* `png_smoke_lean_reset`: `reset` on the state a run ends in, and the same schedule again;
* `png_smoke_lean_branch_real` and `png_smoke_lean_branch_inflate`: two schedules that share their
  first calls, continued from *one* state after those: the interfaces are pure, so the second
  continuation must not see what the first did (the shim copies the stream when it is shared).
-/

namespace Png.Ffi.Smoke

open Png.Ffi.Unit

/-- The calls of a schedule: for each pair of words of `b`, the length of the input window and
the room for output. -/
def calls (b : ByteArray) : Array (Nat × Nat) :=
  let ws := Bytes.words b
  Array.ofFn (n := ws.size / 2) fun i => (ws[2 * i.val]!, ws[2 * i.val + 1]!)

/-- The record of a call in the oracle's terms: the return code, the input used, the output, and
`msg` (`none`, or the length and the text). -/
def oracleRecord (r : Png.Oracle.Zlib.Step) : ByteArray :=
  let rec' := (ByteArray.empty.push (r.code.toInt % 256).toNat.toUInt8)
  let rec' := Bytes.pushWord (Bytes.pushWord rec' r.used) r.out.size
  let rec' := rec' ++ r.out
  match r.msg with
  | none => rec'.push 0
  | some m => Bytes.pushWord (rec'.push 1) m.utf8ByteSize ++ m.toUTF8

/-- The record of a decoder call includes the status, the input used and the output. -/
def decoderRecord (r : Png.Decoder.Zlib.Inflated) : ByteArray :=
  let status : UInt8 :=
    match r.status with
    | .streamEnd => 0
    | .needMore => 1
    | .dataError => 2
  let rec' := Bytes.pushWord (Bytes.pushWord (ByteArray.empty.push status) r.used) r.out.length
  r.out.foldl (fun acc b => acc.push b) rec'

/-- A run of a schedule so far, over states of type `σ`. -/
structure Run (σ : Type) where
  /-- The records of the calls made. -/
  log : ByteArray
  /-- The state after them. -/
  state : σ
  /-- How much of the stream the calls used. -/
  pos : Nat
  /-- Whether the next call is made: no call has ended the stream or failed. -/
  going : Bool

/-- The calls `start` to `stop - 1` of `cs` on the stream `z`, continuing the run `r`. `call s
input room` makes one call from the state `s` and gives its record, the input it used, whether
the run goes on, and the next state. The state is taken out of `r` before the first call, so that
a run nobody else holds makes every call on a state that only it holds. -/
def Run.calls {σ : Type} (call : σ → ByteArray → Nat → ByteArray × Nat × Bool × σ)
    (z : ByteArray) (cs : Array (Nat × Nat)) (start stop : Nat) (r : Run σ) : Run σ :=
  Id.run do
    let mut log := r.log
    let mut s := r.state
    let mut pos := r.pos
    let mut going := r.going
    for i in [start:min stop cs.size] do
      if !going then break
      let (n, room) := cs[i]!
      let (record, used, more, s') := call s (z.extract pos (pos + n)) room
      log := log ++ record
      s := s'
      pos := pos + used
      going := more
    return { log, state := s, pos, going }

/-- One call of the oracle's interface `I`: its record, the input used, and whether the run goes
on (`Z_OK` or `Z_BUF_ERROR`). -/
def oracleCall (I : Png.Oracle.Zlib.Impl) (s : I.State) (input : ByteArray) (room : Nat) :
    ByteArray × Nat × Bool × I.State :=
  let (r, s') := I.inflate s input room
  (oracleRecord r, r.used, r.code == .ok || r.code == .bufError, s')

/-- One call of the decoder's interface `I` gives a record, the input used and whether the run
goes on (`needMore`), along with the new state. -/
def decoderCall (I : Png.Decoder.Zlib.Inflate) (s : I.State) (input : ByteArray) (room : Nat) :
    ByteArray × Nat × Bool × I.State :=
  let (r, s') := I.step s input.toList room
  (decoderRecord r, r.used, r.status == .needMore, s')

/-- A run of no calls on a new stream of the oracle's interface `I`. -/
def oracleStart (I : Png.Oracle.Zlib.Impl) : Run I.State :=
  { log := ByteArray.empty, state := I.init, pos := 0, going := true }

/-- A run of no calls on a new stream of the decoder's interface `I`. -/
def decoderStart (I : Png.Decoder.Zlib.Inflate) : Run I.State :=
  { log := ByteArray.empty, state := I.init, pos := 0, going := true }

/-- The log of the schedule `schedule` run on the stream `z` through the oracle's interface `I`. -/
def oracleLog (I : Png.Oracle.Zlib.Impl) (z schedule : ByteArray) : ByteArray :=
  let cs := calls schedule
  (Run.calls (oracleCall I) z cs 0 cs.size (oracleStart I)).log

/-- The log of `schedule` run on stream `z` through the decoder's interface `I`. -/
def decoderLog (I : Png.Decoder.Zlib.Inflate) (z schedule : ByteArray) : ByteArray :=
  let cs := calls schedule
  (Run.calls (decoderCall I) z cs 0 cs.size (decoderStart I)).log

/-- `schedule` through `Png.Ffi.Zlib.real`. -/
@[export png_smoke_lean_real]
def smokeReal (z schedule : ByteArray) : ByteArray :=
  oracleLog Png.Ffi.Zlib.real z schedule

/-- `schedule` through `Png.Oracle.Zlib.stored`. -/
@[export png_smoke_lean_oracle_stored]
def smokeOracleStored (z schedule : ByteArray) : ByteArray :=
  oracleLog Png.Oracle.Zlib.stored z schedule

/-- `schedule` through `Png.Ffi.Zlib.inflate`. -/
@[export png_smoke_lean_inflate]
def smokeInflate (z schedule : ByteArray) : ByteArray :=
  decoderLog Png.Ffi.Zlib.inflate z schedule

/-- `schedule` through `Png.Decoder.Zlib.stored`. -/
@[export png_smoke_lean_decoder_stored]
def smokeDecoderStored (z schedule : ByteArray) : ByteArray :=
  decoderLog Png.Decoder.Zlib.stored z schedule

/-- `schedule` through `Png.Ffi.Zlib.real`; then `reset` on the state it ends in, and `schedule`
again from the start of the stream: the two logs, one after the other. -/
@[export png_smoke_lean_reset]
def smokeReset (z schedule : ByteArray) : ByteArray :=
  let I := Png.Ffi.Zlib.real
  let cs := calls schedule
  let first := Run.calls (oracleCall I) z cs 0 cs.size (oracleStart I)
  let log := first.log
  let again : Run I.State := { oracleStart I with state := I.reset first.state }
  log ++ (Run.calls (oracleCall I) z cs 0 cs.size again).log

/-- The two schedules `a` and `b`, whose first `k` calls are the same, on the stream `z` through
the oracle's interface `I`: the first `k` calls once, and each schedule's other calls from that
one state. The result is the log of `a` (the first `k` calls, then the others) as `4` bytes of its
length and the log, then the log of `b`. -/
def oracleBranch (I : Png.Oracle.Zlib.Impl) (z a b : ByteArray) (k : Nat) : ByteArray :=
  let ca := calls a
  let cb := calls b
  let base := Run.calls (oracleCall I) z ca 0 k (oracleStart I)
  let ra := Run.calls (oracleCall I) z ca k ca.size base
  let rb := Run.calls (oracleCall I) z cb k cb.size base
  Bytes.pushWord ByteArray.empty ra.log.size ++ ra.log ++ rb.log

/-- As `oracleBranch`, through the decoder's interface `I`. -/
def decoderBranch (I : Png.Decoder.Zlib.Inflate) (z a b : ByteArray) (k : Nat) : ByteArray :=
  let ca := calls a
  let cb := calls b
  let base := Run.calls (decoderCall I) z ca 0 k (decoderStart I)
  let ra := Run.calls (decoderCall I) z ca k ca.size base
  let rb := Run.calls (decoderCall I) z cb k cb.size base
  Bytes.pushWord ByteArray.empty ra.log.size ++ ra.log ++ rb.log

/-- `oracleBranch` on `Png.Ffi.Zlib.real`. -/
@[export png_smoke_lean_branch_real]
def smokeBranchReal (z a b : ByteArray) (k : UInt32) : ByteArray :=
  oracleBranch Png.Ffi.Zlib.real z a b k.toNat

/-- `decoderBranch` on `Png.Ffi.Zlib.inflate`. -/
@[export png_smoke_lean_branch_inflate]
def smokeBranchInflate (z a b : ByteArray) (k : UInt32) : ByteArray :=
  decoderBranch Png.Ffi.Zlib.inflate z a b k.toNat

end Png.Ffi.Smoke
