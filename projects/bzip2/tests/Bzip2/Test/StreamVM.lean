import Bzip2.Oracle.StreamVM

/-!
# Stream VM tests: the wire format and the hash

Tests for `Bzip2.Oracle.StreamVM.Program` (how an input becomes operations,
`fuzz/VM_FORMAT.md`, "Input") and `Bzip2.Oracle.StreamVM.Crc32`, and the few properties of
`Bzip2.Oracle.StreamVM.trace` that need no golden lines. Every check is a `#guard`, so building
this module runs them. The traces of whole programs, against the C VM's, are in
`Bzip2.Test.StreamVMTrace`.
-/

open Bzip2.Oracle.StreamVM
open Bzip2.Oracle.StreamVM.Program

namespace Bzip2.Test.StreamVM

/-- The header with operation count `n`. -/
def header (n : Nat) : ByteArray := magic ++ ⟨#[n.toUInt8, (n / 256).toUInt8]⟩

/-! ## Sizes: the first and last byte of each class, clamping, and `ALL` -/

#guard [0x00, 0x1f, 0x20, 0x3f, 0x40, 0x5f, 0x60, 0x7f].map Size.ofByte ==
  [.bytes 0, .bytes 31, .bytes 32, .bytes 280, .bytes 512, .bytes 4480, .bytes 4096, .bytes 67584]
#guard [0x80, 0x8a, 0x94, 0x95, 0x9f].map Size.ofByte ==
  [.bytes 1, .bytes 1024, .bytes 1048576, .bytes 1048576, .bytes 1048576]
#guard [0xa0, 0xab, 0xbf, 0xc0, 0xdf, 0xe0, 0xff].map Size.ofByte ==
  [.bytes 99970, .bytes 99981, .bytes 100001, .all, .all, .all, .all]
#guard (Size.bytes 10).clamp 4 == 4 && (Size.bytes 3).clamp 4 == 3 && Size.all.clamp 7 == 7
#guard (Size.all.orElse 300).clamp 1000 == 300 && (Size.all.orElse 300).clamp 100 == 100
#guard (Size.bytes 5).orElse 300 == .bytes 5

/-! ## The header and legacy inputs -/

-- with the header, ids are taken modulo the count
#guard ops (header 12 ++ ⟨#[4, 7, 16]⟩) == #[.cEnd, .dEnd, .cEnd]
#guard ops (header 1 ++ ⟨#[5, 2, 7, 8]⟩) == #[.plainBytes ⟨#[7, 8]⟩]
-- a count of 0 or above 256, a count cut short, or no count: nothing runs
#guard ops (header 0 ++ ⟨#[4]⟩) == #[]
#guard ops (header 257 ++ ⟨#[4]⟩) == #[]
#guard ops (magic ++ ⟨#[12]⟩) == #[]
#guard ops magic == #[]
#guard ops (header 12) == #[]
#guard trace (header 0 ++ ⟨#[2, 1, 0]⟩) == #[]
-- without it, all is program, ids modulo 12; so is a prefix of the magic, or a near miss
#guard ops ⟨#[4, 16, 19]⟩ == #[.cEnd, .cEnd, .dEnd]
#guard ops ⟨#[0x42, 0x5A, 0x32]⟩ == #[.dStep (.bytes 3840) (.bytes 176)]
#guard (ops (⟨#[0x42, 0x5A, 0x32, 0x56, 0x4D, 0x02, 0x00]⟩ ++ ⟨#[1, 0]⟩)).size == 3
#guard ops ByteArray.empty == #[]

/-! ## Operands, unknown ids, and the end of the program -/

#guard ops ⟨#[2, 21, 255]⟩ == #[.cInit 10 255]
#guard ops ⟨#[3, 7, 0, 0xc0]⟩ == #[.cStep .invalid (.bytes 0) .all]
#guard ops ⟨#[3, 4, 0x21, 0x22]⟩ == #[.cStep .run (.bytes 40) (.bytes 48)]
#guard ops ⟨#[5, 3, 5, 4]⟩ == #[.dInit true, .dInit false]
#guard ops ⟨#[9, 3, 1, 2, 0xff]⟩ == #[.flip true 1 2 0xff]
#guard ops ⟨#[10, 5, 15]⟩ == #[.oom 2 7]
#guard ops ⟨#[11, 7, 0x0f, 0x83]⟩ == #[.plainNoise 7 0x0f (.bytes 8)]
#guard ops ⟨#[1, 0x41, 0xe0]⟩ == #[.plainRun 0x41 .all]
-- ids from 12 on, under a header count above 12: no operands
#guard ops (header 256 ++ ⟨#[200, 12, 4]⟩) == #[.unknown 200, .unknown 12, .cEnd]
#guard trace (header 13 ++ ⟨#[12]⟩) == #["step=0 op=unknown skip:unknown-op"]

/-! ## Slices -/

-- the length byte is taken modulo 256: 0 is an empty slice
#guard ops ⟨#[0, 0, 4]⟩ == #[.plainBytes .empty, .cEnd]
#guard ops (⟨#[8, 255]⟩ ++ ⟨Array.replicate 255 9⟩ ++ ⟨#[4]⟩) ==
  #[.rawBytes ⟨Array.replicate 255 9⟩, .cEnd]
-- fewer bytes than the length: the program ends, the slice is not taken
#guard ops ⟨#[4, 8, 5, 1, 2]⟩ == #[.cEnd]
#guard trace ⟨#[0, 3, 97, 98, 99, 8, 5, 1, 2]⟩ == #["step=0 op=plain_bytes len=3 total=3"]

/-! ## A program cut off mid-operation, and the step limit -/

#guard ops ⟨#[4, 3, 2, 0xe0]⟩ == #[.cEnd]
#guard ops ⟨#[9, 0, 1, 2]⟩ == #[]
#guard ops ⟨#[11, 1]⟩ == #[]
#guard (ops ⟨Array.replicate 300 4⟩).size == 256
#guard (trace ⟨Array.replicate 300 4⟩).size == 256
#guard (trace ⟨Array.replicate 300 4⟩)[255]! ==
  "step=255 op=c_end lane=c ret=BZ_PARAM_ERROR in=0 out=0 crc=00000000 allocs=0"

/-! ## The hash: CRC-32 (IEEE), not bzip2's CRC -/

#guard Crc32.ofBytes "123456789".toUTF8 == 0xCBF43926
#guard Crc32.ofBytes ByteArray.empty == 0
#guard Crc32.ofBytes "The quick brown fox jumps over the lazy dog".toUTF8 == 0x414FA339
-- a buffer hashed as it grows, and again after a flip, is hashed as a whole
#guard
  let b : Buffer := ({} : Buffer).append "The quick ".toUTF8 |>.append "brown fox".toUTF8
  b.hash == Crc32.ofBytes "The quick brown fox".toUTF8 &&
    (b.xorAt 4 0x20).hash == Crc32.ofBytes "The Quick brown fox".toUTF8
#guard hex 8 0 == "00000000" && hex 8 0xCBF43926 == "cbf43926" && hex 2 10 == "0a"

end Bzip2.Test.StreamVM
