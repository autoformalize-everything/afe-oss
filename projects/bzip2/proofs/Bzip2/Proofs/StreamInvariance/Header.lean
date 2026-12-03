import Bzip2.Proofs.StreamInvariance.Machine
import Bzip2.Proofs.StreamInvariance.Header.Ends
import Bzip2.Proofs.StreamInvariance.Header.Step
import Bzip2.Oracle.Decompress.Stream
import Bzip2.Oracle.Decompress.Header

/-!
# Stream invariance: the parser's header arms read what `Header.parse` reads (STUB)

STUB: `block_header` is a statement only, owned by the fork that proves it (`stream_header` and
`trailer` are in `Bzip2.Proofs.StreamInvariance.Header.Ends`, owned by another fork). `SymStart` is
final: it is what the
parser holds when it has read a block's header and is about to read its first symbol, which is
where this module ends and `Bzip2.Proofs.StreamInvariance.Symbols` begins.
-/

namespace Bzip2.Proofs.StreamInvariance.Header

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Stream.Decompress
  Bzip2.Oracle.Stream.Decompress.Machine Bzip2.Oracle.Decompress.Huffman
  Bzip2.Proofs.StreamInvariance.Machine

/-- The parser at the label `.mtf1`, just after `startSymbols` (`decompress.c:354-379`): it holds
the header `hdr`, which was read from the stream up to the reader `r` that `m` reads
(`Reads m r`), for a stream of level `level`, and it is about to read the first symbol of the
block. -/
structure SymStart (level : Nat) (hdr : Bzip2.Oracle.Decompress.Header.Header) (r : BitReader)
    (m : State) : Prop where
  /-- The parser has taken the bits `r` has taken. -/
  reads : Reads m r
  /-- The stream's level. -/
  blockSize : m.blockSize100k = level
  /-- The level is one of the library's. -/
  levelOk : 1 ≤ level ∧ level ≤ 9
  /-- `storedBlockCRC`. -/
  crc : m.storedBlockCRC = hdr.storedBlockCRC
  /-- `blockRandomised`. -/
  rand : m.blockRandomised = hdr.blockRandomised
  /-- `origPtr`. -/
  origPtr : m.origPtr = hdr.origPtr
  /-- The bytes in use. -/
  used : m.usedBytes = hdr.usedBytes
  /-- The alphabet is the bytes in use, RUNA/RUNB aside, and the end of block. -/
  alpha : hdr.alphaSize = hdr.usedBytes.size + 2
  /-- At least one byte is in use (`decompress.c:282-284`). -/
  usedPos : 0 < hdr.usedBytes.size
  /-- At most 256 bytes are in use. -/
  usedLe : hdr.usedBytes.size ≤ 256
  /-- The number of tables. -/
  nGroups : m.nGroups = hdr.tables.size
  /-- Two to six tables (`decompress.c:288`). -/
  groups : 2 ≤ hdr.tables.size ∧ hdr.tables.size ≤ 6
  /-- The number of selectors kept. -/
  nSel : m.nSelectors = hdr.selectors.size
  /-- At least one selector (`decompress.c:292`). -/
  selPos : 0 < hdr.selectors.size
  /-- The selectors. -/
  selector : m.selector = hdr.selectors
  /-- Every selector names a table. -/
  selLt : ∀ x ∈ hdr.selectors.toList, x < hdr.tables.size
  /-- The decoding tables. -/
  tables : m.tables = hdr.tables
  /-- Every table starts reading at 1 to 20 bits (`decompress.c:327`). -/
  minLen : ∀ t ∈ hdr.tables.toList, 1 ≤ t.minLen ∧ t.minLen ≤ 20
  /-- `nblockMAX`. -/
  nblockMAX : m.nblockMAX = 100000 * level
  /-- The first selector has been taken. -/
  groupsUsed : m.groupsUsed = 1
  /-- Symbols left in its group. -/
  groupPos : m.groupPos = 49
  /-- The table of the first group. -/
  gSel : m.gSel = hdr.selectors[0]!
  /-- The bits of the first symbol's first read. -/
  zn : m.zn = (hdr.tables[hdr.selectors[0]!]!).minLen
  /-- No byte counted yet. -/
  unzftab : m.unzftab = Array.replicate 256 0
  /-- The move-to-front list in its initial order. -/
  mtf : m.mtf = ByteArray.mk ((Array.range 256).map Nat.toUInt8)
  /-- No byte of the block yet. -/
  tt : m.tt = #[]

/-- The arms from `.magic1` to `.blkhdr1` read the stream header as `readHeader` does
(`decompress.c:197-209`); proved in `Bzip2.Proofs.StreamInvariance.Header.Ends`. -/
theorem stream_header (r : BitReader) (m₀ m₁ : State) (hR : Reads m₀ r)
    (hs : Steps .magic1 m₀ .blkhdr1 m₁) :
    ∃ (level : Nat) (r₁ : BitReader),
      Bzip2.Oracle.Decompress.Stream.readHeader r = .ok (level, r₁) ∧ Reads m₁ r₁ ∧
      m₁.blockSize100k = level ∧ 1 ≤ level ∧ level ≤ 9 :=
  Ends.stream_header r m₀ m₁ hR hs

/-- The arms from `.blkhdr1` to `.mtf1` read a block's magic and `Header.parse`'s fields
(`decompress.c:222-352`), when the parser's flags of the groups of bytes in use, `inUse16`, are
its 16 (they are, in every state the parser reaches: the state it starts in has 16, and the arms
only `set!` them; without it the arm of a flag past the last would do nothing). -/
theorem block_header (level : Nat) (hl : 1 ≤ level ∧ level ≤ 9) (r : BitReader)
    (m₀ m₁ : State) (hR : Reads m₀ r) (hlev : m₀.blockSize100k = level)
    (hI : m₀.inUse16.size = 16) (hs : Steps .blkhdr1 m₀ .mtf1 m₁) :
    ∃ (r₁ ra r' : BitReader) (hdr : Bzip2.Oracle.Decompress.Header.Header),
      r.readByte = .ok (0x31, r₁) ∧
      Bzip2.Oracle.Decompress.Stream.expectBytes Bzip2.Oracle.Decompress.Stream.blockMagic r₁ =
        .ok ra ∧
      Bzip2.Oracle.Decompress.Header.parse level ra = .ok (hdr, r') ∧ SymStart level hdr r' m₁ := by
  sorry

/-- The arms from `.blkhdr1` through the end-of-stream magic and the stored combined CRC read
what `blocks` reads at the end of a stream (`decompress.c:588-612`); proved in
`Bzip2.Proofs.StreamInvariance.Header.Ends`. -/
theorem trailer (r : BitReader) (m₀ m₁ m₂ : State) (hR : Reads m₀ r)
    (hs : Steps .blkhdr1 m₀ .ccrc4 m₁) (hh : Halts .ccrc4 m₁ .streamEnd m₂) :
    ∃ (r₁ r₂ r₃ : BitReader) (stored : UInt32), r.readByte = .ok (0x17, r₁) ∧
      Bzip2.Oracle.Decompress.Stream.expectBytes Bzip2.Oracle.Decompress.Stream.endMagic r₁ =
        .ok r₂ ∧
      r₂.readBits 32 = .ok (stored, r₃) ∧ m₂.storedCombinedCRC = stored ∧ Reads m₂ r₃ :=
  Ends.trailer r m₀ m₁ m₂ hR hs hh

end Bzip2.Proofs.StreamInvariance.Header
