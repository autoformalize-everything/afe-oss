import Bzip2.Oracle.Compress.Huffman
import Bzip2.Oracle.Decompress.Huffman
import Bzip2.Ffi.Unit.Bytes

/-!
The Huffman functions of the oracle, for `fuzz/unit/huffman_diff.c`, which compares them with
`BZ2_hbMakeCodeLengths`, `BZ2_hbAssignCodes` and `BZ2_hbCreateDecodeTables`
(`huffman.c:63-200`). Arguments and results are in `Bzip2.Ffi.Unit.Bytes`' format; code
lengths are one byte each, as the C's `UChar` arrays.
-/

namespace Bzip2.Ffi.Unit.Huffman

open Bzip2.Ffi.Unit

/-- `Compress.Huffman.makeCodeLengths` of the frequencies `freq` (words): one length per byte.
Loops forever unless `maxLen` is at least `⌈log₂ alphaSize⌉`, as the C does. -/
@[export bzip2_unit_lean_make_code_lengths]
def makeCodeLengths (freq : ByteArray) (maxLen : UInt32) : ByteArray :=
  Bytes.ofSmallNats
    (Bzip2.Oracle.Compress.Huffman.makeCodeLengths (Bytes.words freq) maxLen.toNat)

/-- `Compress.Huffman.assignCodes` of the lengths `length` (bytes): one code per word. -/
@[export bzip2_unit_lean_assign_codes]
def assignCodes (length : ByteArray) (minLen maxLen : UInt32) : ByteArray :=
  Bytes.ofNats (Bzip2.Oracle.Compress.Huffman.assignCodes (length.toList.map (·.toNat)).toArray
    minLen.toNat maxLen.toNat)

/-- `Decompress.Huffman.createDecodeTables` of the lengths `length` (bytes): `limit` and `base`
(23 words each, two's complement), then `perm` (258 words). -/
@[export bzip2_unit_lean_create_decode_tables]
def createDecodeTables (length : ByteArray) (minLen maxLen : UInt32) : ByteArray :=
  let t := Bzip2.Oracle.Decompress.Huffman.createDecodeTables (length.toList.toArray)
    minLen.toNat maxLen.toNat
  Bytes.ofInts t.limit ++ Bytes.ofInts t.base ++ Bytes.ofNats t.perm

end Bzip2.Ffi.Unit.Huffman
