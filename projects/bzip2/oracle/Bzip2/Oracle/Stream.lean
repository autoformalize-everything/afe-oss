/-!
# Oracle: the streaming API's shared vocabulary

What the resumable compressor (`Bzip2.Oracle.Stream.Compress`), the resumable decompressor
(`Bzip2.Oracle.Stream.Decompress`) and the stream VM (`Bzip2.Oracle.StreamVM`) have in common:
libbz2's status codes (`bzlib.h:42-51`), the compression actions (`bzlib.h:38-40`), the
allocator model and the observable result of one call.

The allocator stands for the caller's `bzalloc`/`bzfree` (`bzlib.h:71-72`): it counts live
allocations and can be told to fail one. Sizes are not modelled; only how many allocations a
call makes, in what order, and which it frees.

This module is written by hand, not by a task: both stream tasks import it, and neither edits it.
-/

namespace Bzip2.Oracle.Stream

/-- A libbz2 return code (`bzlib.h:42-51`), of those the streaming calls return. -/
inductive Status where
  /-- `BZ_OK` (0). -/
  | ok
  /-- `BZ_RUN_OK` (1). -/
  | runOk
  /-- `BZ_FLUSH_OK` (2). -/
  | flushOk
  /-- `BZ_FINISH_OK` (3). -/
  | finishOk
  /-- `BZ_STREAM_END` (4). -/
  | streamEnd
  /-- `BZ_SEQUENCE_ERROR` (-1). -/
  | sequenceError
  /-- `BZ_PARAM_ERROR` (-2). -/
  | paramError
  /-- `BZ_MEM_ERROR` (-3). -/
  | memError
  /-- `BZ_DATA_ERROR` (-4). -/
  | dataError
  /-- `BZ_DATA_ERROR_MAGIC` (-5). -/
  | dataErrorMagic
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The status's value in `bzlib.h:42-51`. -/
def Status.code : Status → Int
  | .ok => 0
  | .runOk => 1
  | .flushOk => 2
  | .finishOk => 3
  | .streamEnd => 4
  | .sequenceError => -1
  | .paramError => -2
  | .memError => -3
  | .dataError => -4
  | .dataErrorMagic => -5

/-- The status's macro name in `bzlib.h:42-51`, as the stream VM's fingerprints print it. -/
def Status.name : Status → String
  | .ok => "BZ_OK"
  | .runOk => "BZ_RUN_OK"
  | .flushOk => "BZ_FLUSH_OK"
  | .finishOk => "BZ_FINISH_OK"
  | .streamEnd => "BZ_STREAM_END"
  | .sequenceError => "BZ_SEQUENCE_ERROR"
  | .paramError => "BZ_PARAM_ERROR"
  | .memError => "BZ_MEM_ERROR"
  | .dataError => "BZ_DATA_ERROR"
  | .dataErrorMagic => "BZ_DATA_ERROR_MAGIC"

/-- A negative status. Not all of them end a stream: `BZ_SEQUENCE_ERROR` and `BZ_PARAM_ERROR`
refuse the call and leave the state as it was, so the caller can go on; see `stopsDecompress`
for the ones that do end it. -/
def Status.isError (s : Status) : Bool := s.code < 0

/-- The statuses after which `BZ2_bzDecompress` must not be called again on the stream, only
`BZ2_bzDecompressEnd`: `BZ_DATA_ERROR`, `BZ_DATA_ERROR_MAGIC` and `BZ_MEM_ERROR`. libbz2's
behaviour on a further call is undefined (`docs/upstream-bugs/stream-vm-call-after-error.md`);
`Decompress.run` makes no such call and the stream VM prints `skip:after-error` instead. -/
def Status.stopsDecompress : Status → Bool
  | .dataError | .dataErrorMagic | .memError => true
  | _ => false

/-- What `BZ2_bzCompress` is asked to do: `BZ_RUN`, `BZ_FLUSH` or `BZ_FINISH`
(`bzlib.h:38-40`), or `invalid`, any other value (the stream VM passes 99). -/
inductive Action where
  /-- `BZ_RUN` (0). -/
  | run
  /-- `BZ_FLUSH` (1). -/
  | flush
  /-- `BZ_FINISH` (2). -/
  | finish
  /-- Any other value. -/
  | invalid
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The caller's allocator: `live` allocations not yet freed; with `failIn = some n`, the next
`n` allocations succeed and the one after fails, once (then `failIn` is `none`). -/
structure Alloc where
  /-- Allocations made and not yet freed. -/
  live : Nat := 0
  /-- How many allocations succeed before one fails, if one is to fail. -/
  failIn : Option Nat := none
  deriving Repr, BEq, DecidableEq, Inhabited

/-- One allocation: `some` the allocator after it succeeds, `none` if it fails (the failure
uses up `failIn`, see `Alloc.afterFailure`). -/
def Alloc.take (a : Alloc) : Option Alloc :=
  match a.failIn with
  | some 0 => none
  | some (n + 1) => some { a with live := a.live + 1, failIn := some n }
  | none => some { a with live := a.live + 1 }

/-- The allocator after an allocation failed: no further failure is pending. -/
def Alloc.afterFailure (a : Alloc) : Alloc := { a with failIn := none }

/-- One free of an allocation `take` made. -/
def Alloc.give (a : Alloc) : Alloc := { a with live := a.live - 1 }

/-- What one call shows its caller: the status, how many input bytes it consumed, the output
bytes it reports (`next_out`/`avail_out` advanced over them), and the live allocations after it. -/
structure Step where
  /-- The return value. -/
  status : Status
  /-- Input bytes consumed (`avail_in` before less `avail_in` after). -/
  consumed : Nat := 0
  /-- Output bytes reported, in order. -/
  produced : ByteArray := .empty
  /-- Live allocations after the call. -/
  allocs : Nat := 0
  deriving Inhabited

/-- The step as plain data, for comparing and printing. -/
def Step.view (s : Step) : String × Nat × List UInt8 × Nat :=
  (s.status.name, s.consumed, s.produced.toList, s.allocs)

/-- Everything a sequence of calls reported, in order. -/
def output (steps : List Step) : ByteArray :=
  steps.foldl (fun acc s => acc ++ s.produced) .empty

/-- How many input bytes a sequence of calls consumed. -/
def used (steps : List Step) : Nat :=
  (steps.map Step.consumed).sum

end Bzip2.Oracle.Stream
