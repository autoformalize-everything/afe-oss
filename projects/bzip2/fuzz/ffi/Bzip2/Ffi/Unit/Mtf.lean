import Bzip2.Oracle.Compress.Mtf
import Bzip2.Ffi.Unit.Bytes

/-!
The symbol map and move-to-front functions of the oracle, for `fuzz/unit/mtf_diff.c`, which
compares them with `makeMaps_e` and `generateMTFValues` (`compress.c:106-231`). Arguments and
results are in `Bzip2.Ffi.Unit.Bytes`' format. A symbol map is 256 bytes, one per byte value,
nonzero where the value is in use, as the C's `Bool inUse[256]`.
-/

namespace Bzip2.Ffi.Unit.Mtf

open Bzip2.Ffi.Unit

/-- The symbol map `inUse` (256 bytes, nonzero where in use) as the oracle's 256 flags; missing
bytes are not in use. -/
def inUseOfBytes (inUse : ByteArray) : Array Bool :=
  Array.ofFn (n := 256) fun i => inUse.get! i.val != 0

/-- `Compress.Mtf.makeMaps` of the symbol map `inUse`: `nInUse`, then `unseqToSeq` (256 words,
0 for the values not in use). -/
@[export bzip2_unit_lean_make_maps]
def makeMaps (inUse : ByteArray) : ByteArray :=
  let (unseqToSeq, nInUse) := Bzip2.Oracle.Compress.Mtf.makeMaps (inUseOfBytes inUse)
  Bytes.ofNats (#[nInUse] ++ unseqToSeq.map (·.toNat))

/-- `Compress.Mtf.generateMtf` of the last column `bwt` and the symbol map `inUse`: `nInUse`,
`nMTF` (the number of symbols), the symbols, then their frequencies (`nInUse + 2` words), all
as words. Every byte of `bwt` must be in use, as in the C. -/
@[export bzip2_unit_lean_generate_mtf]
def generateMtf (bwt inUse : ByteArray) : ByteArray :=
  let r := Bzip2.Oracle.Compress.Mtf.generateMtf bwt (inUseOfBytes inUse)
  Bytes.ofNats #[r.nInUse, r.syms.size] ++ Bytes.ofNats (r.syms.map (·.toNat)) ++
    Bytes.ofNats r.freq

end Bzip2.Ffi.Unit.Mtf
