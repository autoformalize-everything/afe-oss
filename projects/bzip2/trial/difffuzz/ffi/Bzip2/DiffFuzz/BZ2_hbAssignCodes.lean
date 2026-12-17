import Bzip2.Oracle.Compress.Huffman
import Bzip2.Ffi.Unit.Bytes

/-!
The Oracle function of `BZ2_hbAssignCodes` (`huffman.c:152-166`),
`Bzip2.Oracle.Compress.Huffman.assignCodes`, for `trial/difffuzz/BZ2_hbAssignCodes.c`, which
compares it with its Rocq copy (`rocqspec/theories/AssignCodes.v`, extracted to OCaml).
-/

namespace Bzip2.DiffFuzz.BZ2_hbAssignCodes

open Bzip2.Ffi.Unit

/-- `assignCodes` of the code lengths `length` (one byte each): one code per 32-bit
little-endian word. Codes are below `2 ^ 30` when `maxLen ≤ 20` and there are at most 258
symbols, so the word is the code itself. -/
@[export bzip2_difffuzz_lean_assign_codes]
def assignCodes (length : ByteArray) (minLen maxLen : UInt32) : ByteArray :=
  Bytes.ofNats (Bzip2.Oracle.Compress.Huffman.assignCodes
    (length.toList.map (·.toNat)).toArray minLen.toNat maxLen.toNat)

end Bzip2.DiffFuzz.BZ2_hbAssignCodes
