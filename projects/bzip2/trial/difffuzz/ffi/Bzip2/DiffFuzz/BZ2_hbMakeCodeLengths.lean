import Bzip2.Oracle.Compress.Huffman
import Bzip2.Ffi.Unit.Bytes

/-!
The Oracle function of `BZ2_hbMakeCodeLengths` (`huffman.c:63-148`),
`Bzip2.Oracle.Compress.Huffman.makeCodeLengths`, for `trial/difffuzz/BZ2_hbMakeCodeLengths.c`,
which compares it with its Rocq copy (`rocqspec/theories/MakeCodeLengths.v`, extracted to OCaml).
-/

namespace Bzip2.DiffFuzz.BZ2_hbMakeCodeLengths

open Bzip2.Ffi.Unit

/-- `makeCodeLengths` of the frequencies `freq` (one per 32-bit little-endian word): one code
length per word, not per byte as the C's `UChar`s, so that the harness sees the Oracle's `Nat`s
whole (they are below `2 ^ 32`: a length is at most the number of symbols). Loops forever unless
`maxLen` is at least `⌈log₂ alphaSize⌉`, as the C does. -/
@[export bzip2_difffuzz_lean_make_code_lengths]
def makeCodeLengths (freq : ByteArray) (maxLen : UInt32) : ByteArray :=
  Bytes.ofNats (Bzip2.Oracle.Compress.Huffman.makeCodeLengths (Bytes.words freq) maxLen.toNat)

end Bzip2.DiffFuzz.BZ2_hbMakeCodeLengths
