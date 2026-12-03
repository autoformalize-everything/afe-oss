import Bzip2.Oracle.Compress.ExactBwt
import Bzip2.Oracle.Compress.FallbackSort
import Bzip2.Oracle.Compress.MainSort
import Bzip2.Ffi.Unit.Bytes

/-!
The block sorts of the oracle, for `fuzz/unit/bwt_diff.c`, which compares them with
`BZ2_blockSort` (`blocksort.c:1031-1089`) called directly on a block. Arguments and results
are in `Bzip2.Ffi.Unit.Bytes`' format: a block is its bytes, a sort map is one word per
rotation, a work factor is a word.
-/

namespace Bzip2.Ffi.Unit.Bwt

open Bzip2.Ffi.Unit
open Bzip2.Oracle.Compress

/-- `FallbackSort.sort` of the block `block` (`blocksort.c:208-329`): one word per rotation,
the sort map `s->ptr` of `BZ2_blockSort` below 10000 bytes (`blocksort.c:1044-1045`). -/
@[export bzip2_unit_lean_fallback_sort]
def fallbackSort (block : ByteArray) : ByteArray :=
  Bytes.ofNats (FallbackSort.sort block)

/-- `MainSort.sort?` of the block `block` for the work factor `workFactor` (as `s->workFactor`,
1..250): its sort map, one word per rotation, or no bytes at all when the budget ran out
(`none`; the block is never empty, so the two cannot be mixed up). -/
@[export bzip2_unit_lean_main_sort]
def mainSort (block : ByteArray) (workFactor : UInt32) : ByteArray :=
  match MainSort.sort? block workFactor.toNat with
  | some map => Bytes.ofNats map
  | none => ByteArray.empty

/-- `ExactBwt.bwt` of the block `block` for the work factor `workFactor`: the last column, one
byte per rotation, then `origPtr` as a word. -/
@[export bzip2_unit_lean_exact_bwt]
def exactBwt (block : ByteArray) (workFactor : UInt32) : ByteArray :=
  let (last, origPtr) := ExactBwt.bwt block workFactor.toNat
  Bytes.pushWord last origPtr

end Bzip2.Ffi.Unit.Bwt
