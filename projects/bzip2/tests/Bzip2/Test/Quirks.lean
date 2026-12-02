import Bzip2.Spec.Format
import Bzip2.Oracle.Compress

/-!
# The decoder's leniencies as switches: unit tests

`Bzip2.Spec.Format.decode` takes a `Quirks` (`Bzip2.Spec.Quirks`, `docs/DEVIATIONS.md`): each
field switched off adds one check. These tests run each check at its edge, on the parser that
makes it and on whole streams:

* the selector count: 18002 selectors pass the strict check and 18003 do not
  (`BZ_MAX_SELECTORS`, `bzlib_private.h:125`), while C's own check of at least one selector
  (`decompress.c:290`) holds in every mode;
* the Kraft sum of each table, below 1 and above 1 each under its own field, and a complete table
  that uses the longest length, 20;
* the RLE1 count bytes (`countBytes`): which bytes are counts, and the bound 251, which the
  compressor reaches on a run of 255 bytes and more;
* the padding bits after the combined CRC: only the bits up to the byte boundary;
* trailing garbage: a magic error after a complete stream, but not an EOF, and not before one.

The witnesses of `checks/spec/quirks.lean` that are short enough to repeat here break exactly
one rule: each decodes with every leniency off but its own. And the streams that the oracle's
compressor writes are strict: they decode with every leniency off.

The bits of the fields are built as the C writer sends them: the number of tables in 3 bits and
of selectors in 15, then each selector in unary (`compress.c:519-524`); each table as its first
length in 5 bits, then the steps between lengths (`compress.c:531-539`).
-/

namespace Bzip2.Test.Quirks

open Bzip2.Spec Bzip2.Spec.Format

/-- The low `width` bits of `n`, most significant first: what `readNat width` reads as `n`. -/
def natBits (n width : Nat) : List Bool := (List.range width).reverse.map fun i => n.testBit i

/-! ### The selector count -/

/-- A selector field: 2 tables and `count` selectors, each naming the first table. -/
def selectorBits (count : Nat) : List Bool :=
  natBits 2 3 ++ natBits count 15 ++ List.replicate count false

#guard readSelectors .strict (selectorBits 18002) = .ok ((2, List.replicate 18002 0), [])
#guard readSelectors .strict (selectorBits 18003) = .error .data
-- C reads all of them and keeps 18002.
#guard readSelectors .upstream (selectorBits 18003) = .ok ((2, List.replicate 18002 0), [])
#guard readSelectors { Quirks.strict with ignoreExcessSelectors := true } (selectorBits 18003) =
  .ok ((2, List.replicate 18002 0), [])
#guard readSelectors .upstream (selectorBits 0) = .error .data

/-! ### The Kraft sums -/

/-- The steps from the length `curr` to each length of `lens` in turn: `10` for each step up,
`11` for each step down, and a `0` after each length. -/
def stepBits (curr : Nat) : List Nat → List Bool
  | [] => []
  | l :: ls =>
    (List.replicate (l - curr) [true, false] ++ List.replicate (curr - l) [true, true]).flatten ++
      [false] ++ stepBits l ls

/-- One table of code lengths: the first length in 5 bits, then the steps. -/
def tableBits (lens : List Nat) : List Bool :=
  natBits (lens.headD 0) 5 ++ stepBits (lens.headD 0) lens

/-- Two tables of three lengths each, the first complete, read with the quirks `q`. -/
def readSecond (q : Quirks) (second : List Nat) :
    Except Error (List Huffman.Lens × List Bool) :=
  readTables q 2 3 (tableBits [1, 2, 2] ++ tableBits second)

#guard kraftSum [1, 2, 2] = 2 ^ 20 ∧ kraftSum [2, 2, 2] < 2 ^ 20 ∧ 2 ^ 20 < kraftSum [1, 1, 1]
#guard readSecond .strict [2, 1, 2] = .ok ([[1, 2, 2], [2, 1, 2]], [])
-- Incomplete: lengths 2, 2, 2 leave the code `11` unassigned.
#guard readSecond .strict [2, 2, 2] = .error .data
#guard readSecond { Quirks.strict with allowIncompleteHuffman := true } [2, 2, 2] =
  .ok ([[1, 2, 2], [2, 2, 2]], [])
#guard readSecond { Quirks.strict with allowOversubscribedHuffman := true } [2, 2, 2] =
  .error .data
-- Over-subscribed: three codes of length 1.
#guard readSecond .strict [1, 1, 1] = .error .data
#guard readSecond { Quirks.strict with allowOversubscribedHuffman := true } [1, 1, 1] =
  .ok ([[1, 2, 2], [1, 1, 1]], [])
#guard readSecond { Quirks.strict with allowIncompleteHuffman := true } [1, 1, 1] = .error .data
#guard readSecond .upstream [1, 1, 1] = .ok ([[1, 2, 2], [1, 1, 1]], [])
-- A complete table with every length from 1 to 20, and 20 twice.
#guard readTables .strict 1 21 (tableBits ((List.range 20).map (· + 1) ++ [20])) =
  .ok ([(List.range 20).map (· + 1) ++ [20]], [])

/-! ### The RLE1 count bytes -/

#guard countBytes {} [] = []
#guard countBytes {} [7, 7, 7, 8, 8, 8] = []
-- A block that ends after four equal bytes has no count (`Rle1.Truncated` rejects it).
#guard countBytes {} [7, 7, 7, 7] = []
#guard countBytes {} [7, 7, 7, 7, 0] = [0]
-- The count may equal the run's byte, and the byte after it starts a new run.
#guard countBytes {} [7, 7, 7, 7, 7, 7, 7, 7, 7] = [7]
#guard countBytes {} [1, 7, 7, 7, 7, 252, 7, 2, 2, 2, 2, 251] = [252, 251]

/-! ### The padding bits -/

#guard discardPadding .strict [false, false, false] = .ok ((), [])
#guard discardPadding .strict [false, true, false] = .error .data
#guard discardPadding .upstream [false, true, false] = .ok ((), [])
-- Whole bytes are not padding: they are the next stream.
#guard discardPadding .strict (List.replicate 8 true) = .ok ((), List.replicate 8 true)
#guard discardPadding .strict (false :: List.replicate 8 true) = .ok ((), List.replicate 8 true)

/-- `printf x | bzip2 -c`, whose last byte holds the last three bits of the combined CRC and
five zero bits of padding. -/
def oneByte : List UInt8 :=
  [0x42, 0x5a, 0x68, 0x39, 0x31, 0x41, 0x59, 0x26, 0x53, 0x59, 0x77, 0x4b, 0xb0, 0x14, 0x00,
   0x00, 0x00, 0x00, 0x80, 0x00, 0x40, 0x20, 0x00, 0x21, 0x18, 0x46, 0x82, 0xee, 0x48, 0xa7,
   0x0a, 0x12, 0x0e, 0xe9, 0x76, 0x02, 0x80]

#guard decode oneByte .strict = .ok [0x78]
#guard decode (oneByte.set 36 0x81) = .ok [0x78]
#guard decode (oneByte.set 36 0x81) .strict = .error .data
#guard decode (oneByte.set 36 0x90) { Quirks.strict with ignorePaddingBits := true } =
  .ok [0x78]
-- The bit above the padding is the CRC's.
#guard decode (oneByte.set 36 0xa0) = .error .data

/-! ### Trailing garbage -/

/-- An empty stream, as `bzip2 -c < /dev/null` writes it. -/
def emptyStream : List UInt8 :=
  [0x42, 0x5a, 0x68, 0x39, 0x17, 0x72, 0x45, 0x38, 0x50, 0x90, 0, 0, 0, 0]

#guard decode (emptyStream ++ [0x0a]) = .ok []
#guard decode (emptyStream ++ [0x0a]) .strict = .error .magic
#guard decode (emptyStream ++ [0x0a]) { Quirks.strict with allowTrailingGarbage := true } =
  .ok []
-- A bad level is a bad header too.
#guard decode (emptyStream ++ [0x42, 0x5a, 0x68, 0x30]) = .ok []
#guard decode (emptyStream ++ [0x42, 0x5a, 0x68, 0x30]) .strict = .error .magic
-- Several streams are the format, not a leniency.
#guard decode (emptyStream ++ oneByte) .strict = .ok [0x78]
-- Garbage before any stream is complete is a magic error in every mode.
#guard decode ([0x0a] ++ emptyStream) = .error .magic
-- A later header that ends early is an EOF error in every mode.
#guard decode (emptyStream ++ [0x42, 0x5a, 0x68]) = .error .eof
#guard decode (emptyStream ++ [0x42, 0x5a, 0x68]) .strict = .error .eof

/-! ### The witnesses break one rule each -/

/-- `checks/spec/quirks.lean`'s `wAllowIncompleteHuffman`, `ab` with an incomplete table. -/
def wAllowIncompleteHuffman : List UInt8 :=
  [0x42, 0x5a, 0x68, 0x31, 0x31, 0x41, 0x59, 0x26, 0x53, 0x59, 0xe9, 0x93, 0xfd, 0xcd, 0x00,
   0x00, 0x00, 0x01, 0x00, 0x30, 0x00, 0x20, 0x00, 0x22, 0x37, 0xa1, 0x1b, 0xd0, 0x85, 0xdc,
   0x91, 0x4e, 0x14, 0x24, 0x3a, 0x64, 0xff, 0x73, 0x40]

/-- `checks/spec/quirks.lean`'s `wAllowOversubscribedHuffman`, `a` with an over-subscribed
table. -/
def wAllowOversubscribedHuffman : List UInt8 :=
  [0x42, 0x5a, 0x68, 0x31, 0x31, 0x41, 0x59, 0x26, 0x53, 0x59, 0x19, 0x93, 0x9b, 0x6b, 0x00,
   0x00, 0x00, 0x01, 0x00, 0x20, 0x00, 0x20, 0x00, 0x20, 0xa6, 0x0a, 0x64, 0x5d, 0xc9, 0x14,
   0xe1, 0x42, 0x40, 0x66, 0x4e, 0x6d, 0xac]

/-- `checks/spec/quirks.lean`'s `wAllowLongRuns`, 259 bytes `a` as one RLE1 run. -/
def wAllowLongRuns : List UInt8 :=
  [0x42, 0x5a, 0x68, 0x31, 0x31, 0x41, 0x59, 0x26, 0x53, 0x59, 0x4b, 0xad, 0x94, 0x6c, 0x00,
   0x00, 0x00, 0x01, 0x00, 0xa0, 0x00, 0x00, 0x00, 0xa0, 0x00, 0x21, 0x27, 0xa8, 0x24, 0xf5,
   0x0a, 0xe2, 0xee, 0x48, 0xa7, 0x0a, 0x12, 0x09, 0x75, 0xb2, 0x8d, 0x80]

/-- `checks/spec/quirks.lean`'s `wIgnorePaddingBits`, `pad` with padding bits that are ones. -/
def wIgnorePaddingBits : List UInt8 :=
  [0x42, 0x5a, 0x68, 0x31, 0x31, 0x41, 0x59, 0x26, 0x53, 0x59, 0x14, 0x72, 0xd0, 0x52, 0x00,
   0x00, 0x01, 0x01, 0x80, 0x24, 0x00, 0x40, 0x00, 0x20, 0x00, 0x21, 0x98, 0x19, 0x84, 0x61,
   0x77, 0x24, 0x53, 0x85, 0x09, 0x01, 0x47, 0x2d, 0x05, 0x2f]

/-- `checks/spec/quirks.lean`'s `wAllowTrailingGarbage`, `hi` and a newline. -/
def wAllowTrailingGarbage : List UInt8 :=
  [0x42, 0x5a, 0x68, 0x31, 0x31, 0x41, 0x59, 0x26, 0x53, 0x59, 0x9a, 0x89, 0xb4, 0x22, 0x00,
   0x00, 0x00, 0x01, 0x00, 0x00, 0x60, 0x20, 0x00, 0x21, 0x9e, 0x83, 0x3d, 0x08, 0x5d, 0xc9,
   0x14, 0xe1, 0x42, 0x42, 0x6a, 0x26, 0xd0, 0x88, 0x0a]

#guard decode wAllowIncompleteHuffman { Quirks.strict with allowIncompleteHuffman := true } =
  .ok [0x61, 0x62]
#guard decode wAllowIncompleteHuffman .strict = .error .data
#guard decode wAllowOversubscribedHuffman
    { Quirks.strict with allowOversubscribedHuffman := true } = .ok [0x61]
#guard decode wAllowOversubscribedHuffman .strict = .error .data
#guard decode wAllowLongRuns { Quirks.strict with allowLongRuns := true } =
  .ok (List.replicate 259 0x61)
#guard decode wAllowLongRuns .strict = .error .data
#guard decode wIgnorePaddingBits { Quirks.strict with ignorePaddingBits := true } =
  .ok [0x70, 0x61, 0x64]
#guard decode wIgnorePaddingBits .strict = .error .data
#guard decode wAllowTrailingGarbage { Quirks.strict with allowTrailingGarbage := true } =
  .ok [0x68, 0x69]
#guard decode wAllowTrailingGarbage .strict = .error .magic

/-! ### What the compressor writes is strict -/

/-- The oracle compresses `input` at `level` to a stream that decodes to it with every leniency
off. -/
def strictRoundTrip (level : Nat) (input : List UInt8) : Bool :=
  match Oracle.compress level ⟨input.toArray⟩ with
  | .ok z => decode z.data.toList .strict == .ok input
  | .error _ => false

#guard strictRoundTrip 1 []
#guard strictRoundTrip 1 "hello, hello, hello".toUTF8.toList
-- Runs of 255 and 300 bytes: count bytes 251, the largest, then 41.
#guard strictRoundTrip 1 (List.replicate 255 0x61)
#guard strictRoundTrip 5 (List.replicate 300 0x61)
#guard strictRoundTrip 9 ((List.range 256).map UInt8.ofNat)

end Bzip2.Test.Quirks
