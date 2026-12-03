import Bzip2.Oracle.Crc
import Bzip2.Ffi.Unit.Bytes

/-!
The CRC functions of the oracle (`Bzip2.Oracle.Crc`), for `fuzz/unit/crc_diff.c`, which compares
them with `BZ2_crc32Table` (`crctable.c:31-99`), the macros `BZ_UPDATE_CRC` and
`BZ_FINALISE_CRC` (`bzlib_private.h:162-172`) and the combined CRC step of the compressor
(`compress.c:607-608`).

The table goes out in `Bzip2.Ffi.Unit.Bytes`' format, one word per entry, so the harness sees
its size as well as its entries. The CRC values themselves are `UInt32`s, which cross the FFI
unboxed, as the C's `UInt32`; the slice bounds are `UInt32`s too, widened to the `Nat`s
`Crc.update` takes.
-/

namespace Bzip2.Ffi.Unit.Crc

open Bzip2.Ffi.Unit

/-- `Crc.table`, one word per entry. The argument is ignored: an exported function takes one, and
an exported constant would be a C global instead. -/
@[export bzip2_unit_lean_crc_table]
def table (_ : Unit) : ByteArray :=
  Bytes.ofNats (Bzip2.Oracle.Crc.table.map (·.toNat))

/-- `Crc.update` of the state `c` over `data[start, stop)`, not finalised. -/
@[export bzip2_unit_lean_crc_update]
def update (c : UInt32) (data : ByteArray) (start stop : UInt32) : UInt32 :=
  Bzip2.Oracle.Crc.update c data start.toNat stop.toNat

/-- `Crc.finalise` of the state `c`. -/
@[export bzip2_unit_lean_crc_finalise]
def finalise (c : UInt32) : UInt32 :=
  Bzip2.Oracle.Crc.finalise c

/-- `Crc.crc32` of `data[start, stop)`: the update from `Crc.init`, finalised. -/
@[export bzip2_unit_lean_crc32]
def crc32 (data : ByteArray) (start stop : UInt32) : UInt32 :=
  Bzip2.Oracle.Crc.crc32 data start.toNat stop.toNat

/-- `Crc.combine` of the combined CRC `combined` and the block CRC `blockCrc`. -/
@[export bzip2_unit_lean_crc_combine]
def combine (combined blockCrc : UInt32) : UInt32 :=
  Bzip2.Oracle.Crc.combine combined blockCrc

end Bzip2.Ffi.Unit.Crc
