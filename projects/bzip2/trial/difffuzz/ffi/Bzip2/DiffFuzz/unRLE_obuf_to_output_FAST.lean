import Bzip2.Oracle.Stream.Decompress.Output
import Bzip2.Ffi.Unit.Bytes

/-!
The Oracle function of `unRLE_obuf_to_output_FAST` (`bzlib.c:535-682`),
`Bzip2.Oracle.Stream.Decompress.Output.run` with `small = false`, and the table its
randomisation mask reads, `Bzip2.Oracle.Decompress.Block.Rand.rNums`, for
`trial/difffuzz/unRLE_obuf_to_output_FAST.c`, which compares them with their Rocq copies
(`rocqspec/theories/OutputRun.v`, extracted to OCaml).
-/

namespace Bzip2.DiffFuzz.unRLE_obuf_to_output_FAST

open Bzip2.Ffi.Unit
open Bzip2.Oracle.Stream.Decompress.Output (State Result run)

/-- A `Result` as 32-bit little-endian words: `corrupt` (1 for `true`), `avail`, the number of
`bytes`; then the state: `randomised` (1 for `true`), `nblock`, `walk.tPos`, `walk.used`,
`walk.rand.rNToGo`, `walk.rand.rTPos`, `k0`, `stateOutLen`, `stateOutCh`, `crc`, `storedCrc`,
the size of `tt`; then `tt`, one word per entry, and `bytes`, one word per byte. Every number is
below `2 ^ 32` in the harness (`avail` is a `UInt32` and only falls), so each word is the number
itself. -/
def resultWords (r : Result) : ByteArray :=
  let s := r.state
  Bytes.ofNats (#[if r.corrupt then 1 else 0, r.avail, r.bytes.size,
      if s.randomised then 1 else 0, s.nblock, s.walk.tPos, s.walk.used, s.walk.rand.rNToGo,
      s.walk.rand.rTPos, s.k0.toNat, s.stateOutLen, s.stateOutCh.toNat, s.crc.toNat,
      s.storedCrc.toNat, s.tt.size] ++
    s.tt.map (·.toNat) ++ r.bytes.data.map (·.toNat))

/-- `run false o avail`, the Oracle function of `unRLE_obuf_to_output_FAST`, on the state `o`
with `tt` (32-bit little-endian words) and the twelve words of `fields`: `randomised` (nonzero
for `true`), `nblock`, `walk.tPos`, `walk.used`, `walk.rand.rNToGo`, `walk.rand.rTPos`, `k0`,
`stateOutLen`, `stateOutCh`, `crc`, `storedCrc` and `avail`; in the format of `resultWords`. -/
@[export bzip2_difffuzz_lean_output_run]
def outputRun (tt fields : ByteArray) : ByteArray :=
  let f := Bytes.words fields
  let o : State :=
    { tt := (Bytes.words tt).map (·.toUInt32), randomised := f[0]! != 0, nblock := f[1]!,
      walk := { tPos := f[2]!, used := f[3]!, rand := { rNToGo := f[4]!, rTPos := f[5]! } },
      k0 := f[6]!.toUInt8, stateOutLen := f[7]!, stateOutCh := f[8]!.toUInt8,
      crc := f[9]!.toUInt32, storedCrc := f[10]!.toUInt32 }
  resultWords (run false o f[11]!)

/-- `Rand.rNums`, one word per entry. The argument is ignored: it makes the export a function,
which the harness calls once. -/
@[export bzip2_difffuzz_lean_rand_nums]
def randNums (_ : Unit) : ByteArray :=
  Bytes.ofNats Bzip2.Oracle.Decompress.Block.Rand.rNums

end Bzip2.DiffFuzz.unRLE_obuf_to_output_FAST
