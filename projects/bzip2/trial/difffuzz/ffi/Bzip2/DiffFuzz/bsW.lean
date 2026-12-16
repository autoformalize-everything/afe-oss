import Bzip2.Oracle.BitIO
import Bzip2.Ffi.Unit.Bytes

/-!
The Oracle function of `bsW` (`compress.c:71-78`), `Bzip2.Oracle.BitIO.BitWriter.writeBits`, for
`trial/difffuzz/bsW.c`, which compares it with its Rocq copy (`rocqspec/theories/WriteBits.v`,
extracted to OCaml).
-/

namespace Bzip2.DiffFuzz.bsW

open Bzip2.Ffi.Unit
open Bzip2.Oracle.BitIO

/-- `w.writeBits n v` for the writer `w` with the bytes `buf`, `acc = accHi * 2 ^ 32 + accLo`
and `nbits`, as 32-bit little-endian words: `nbits`, the low and the high word of `acc`, the size
of `buf`, then one word per byte of `buf`. Every word is the value itself while `nbits` and the
size of `buf` are below `2 ^ 32` (the harness's are below 300). -/
@[export bzip2_difffuzz_lean_write_bits]
def writeBits (buf : ByteArray) (accLo accHi nbits n v : UInt32) : ByteArray :=
  let w : BitWriter :=
    { buf, acc := (accHi.toUInt64 <<< 32) ||| accLo.toUInt64, nbits := nbits.toNat }
  let r := w.writeBits n.toNat v
  Bytes.ofNats (#[r.nbits, r.acc.toNat % 2 ^ 32, r.acc.toNat / 2 ^ 32, r.buf.size] ++
    r.buf.data.map (·.toNat))

end Bzip2.DiffFuzz.bsW
