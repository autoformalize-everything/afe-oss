import Bzip2.Oracle.TODO
import Bzip2.Ffi.Unit.Bytes

/-!
The Oracle function of `FUNCTION` (`TODO.c:LINES`), `Bzip2.Oracle.TODO`, for
`trial/difffuzz/FUNCTION.c`, which compares it with its Rocq copy (`rocqspec/theories/TODO.v`,
extracted to OCaml). Copy to `trial/difffuzz/ffi/Bzip2/DiffFuzz/FUNCTION.lean`.
-/

namespace Bzip2.DiffFuzz.FUNCTION

open Bzip2.Ffi.Unit

/-- TODO: the Oracle function on the harness's arguments, in the format of
`Bzip2.Ffi.Unit.Bytes` (numbers as 32-bit little-endian words). -/
@[export bzip2_difffuzz_lean_TODO]
def todo (input : ByteArray) (n : UInt32) : ByteArray :=
  Bytes.ofNats (Bzip2.Oracle.TODO (input.toList.map (·.toNat)).toArray n.toNat)

end Bzip2.DiffFuzz.FUNCTION
