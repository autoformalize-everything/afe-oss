import Bzip2.Oracle.Decompress.Huffman
import Bzip2.Ffi.Unit.Bytes

/-!
The Oracle function of `BZ2_hbCreateDecodeTables` (`huffman.c:170-200`),
`Bzip2.Oracle.Decompress.Huffman.createDecodeTables`, for
`trial/difffuzz/BZ2_hbCreateDecodeTables.c`, which compares it with its Rocq copy
(`rocqspec/theories/CreateDecodeTables.v`, extracted to OCaml).
-/

namespace Bzip2.DiffFuzz.BZ2_hbCreateDecodeTables

open Bzip2.Ffi.Unit

/-- `createDecodeTables` of the code lengths `length` (one byte each; `alphaSize` is their
number), as 32-bit little-endian words: the sizes of `limit`, `base` and `perm`, then `minLen`,
then `limit` and `base` (two's complement) and `perm`. Within the harness's preconditions (at
most 258 lengths, each at most 21, `minLen` and `maxLen` at most 21) every entry of `limit` and
`base` is between `-258` and `258 * 2 ^ 21`, so each word is the value itself. -/
@[export bzip2_difffuzz_lean_create_decode_tables]
def createDecodeTables (length : ByteArray) (minLen maxLen : UInt32) : ByteArray :=
  let t := Bzip2.Oracle.Decompress.Huffman.createDecodeTables length.toList.toArray
    minLen.toNat maxLen.toNat
  Bytes.ofNats #[t.limit.size, t.base.size, t.perm.size, t.minLen] ++ Bytes.ofInts t.limit ++
    Bytes.ofInts t.base ++ Bytes.ofNats t.perm

end Bzip2.DiffFuzz.BZ2_hbCreateDecodeTables
