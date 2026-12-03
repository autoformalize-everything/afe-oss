import Bzip2.Proofs.StreamInvariance.BlockBits

/-!
# Stream invariance: what closing a block appends to the stream

`Block.closeBlock` (`compress.c:602-667`) is the resumable compressor's closing of a block: it
writes the stream header if it is the first closing, the block if it holds bytes, and, if it is
the last, the trailer, and it hands out the whole bytes it can, keeping back the bits of the last
write (`bsW`). Whatever it hands out and keeps, together they are the bits written: so the bytes
released by all the closings, then those the last one releases with its padding, are the stream.

The proof cuts `closeBlock` in two (`closeBlock_eq`): `beforeTail` writes the header and the
block, which append their bits to the writer (`writes_beforeTail`, from
`BlockBits.writes_writeBlockW`); `closeTail` writes the trailer and finishes (`closeTail_true`)
or hands out whole bytes and keeps the rest (`closeTail_false`). How many bytes it hands out does
not matter for the bits: whatever the count, the bytes handed out and the writer kept hold the
bits of the writer, in order (`bits_release`).
-/

namespace Bzip2.Proofs.StreamInvariance.Closing

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Compress Bzip2.Proofs.Compress.Writer
  Bzip2.Proofs.Compress.StreamBits Bzip2.Proofs.Huffman.Tables
  Bzip2.Proofs.StreamInvariance.BlockBits Bzip2.Oracle.Stream.Compress.Block
open Bzip2.Oracle.Compress.Stream (writeBytes writeUInt32)

/-- The bits of two byte lists one after the other. -/
theorem bits_append (a b : List UInt8) :
    Bzip2.Spec.Format.bits (a ++ b) = Bzip2.Spec.Format.bits a ++ Bzip2.Spec.Format.bits b := by
  simp [Bzip2.Spec.Format.bits, List.flatMap_append]

/-- Handing out the first `r` whole bytes of a writer and keeping the rest keeps its bits, in
order: the bytes handed out, then the writer kept. (Past the end, `extract` stops at the end, so
this holds for every `r`.) -/
theorem bits_release (w : BitWriter) (r : Nat) :
    Bzip2.Spec.Format.bits (w.buf.extract 0 r).data.toList ++
      view { w with buf := w.buf.extract r w.buf.size } = view w := by
  unfold view
  simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  rw [← List.append_assoc, ← bits_append]
  have h : List.take (w.buf.size - r) (List.drop r w.buf.data.toList) =
      List.drop r w.buf.data.toList :=
    List.take_of_length_le (by rw [List.length_drop, Array.length_toList]; exact Nat.le_refl _)
  simp only [Nat.sub_zero, List.drop_zero, h, List.take_append_drop]

/-- The end of a closing, from the writer `w` after the header and the block and the number
`lastBits` of bits of its last `bsW`: the trailer and `bsFinishWrite` at the last closing
(`compress.c:657-666`), otherwise the whole bytes before the last `bsW` handed out and the rest
kept (`bsNEEDW`, `compress.c:58-67`). This is the end of `closeBlock`, with the combined CRC
`combined`. -/
def closeTail (w : BitWriter) (lastBits : Nat) (isLast : Bool) (combined : UInt32) : Closed :=
  if isLast then
    { zbits := (writeUInt32 (writeBytes w #[0x17, 0x72, 0x45, 0x38, 0x50, 0x90]) combined).finish,
      bits := {}, combinedCRC := combined }
  else if lastBits == 0 then { zbits := .empty, bits := w, combinedCRC := combined }
  else
    { zbits := w.buf.extract 0 ((w.bitLen - lastBits) / 8)
      bits := { w with buf := w.buf.extract ((w.bitLen - lastBits) / 8) w.buf.size }
      combinedCRC := combined }

/-- The writer after the stream header, if `blockNo = 1` (`compress.c:622-628`), and the block,
if it has bytes (`compress.c:630-653`), from the writer `bits`, with the number of bits of its
last `bsW` (0 if it wrote nothing): the beginning of `closeBlock`. -/
def beforeTail (level wf blockNo : Nat) (bits : BitWriter) (rl : Blocks.State) :
    BitWriter × Nat :=
  if 0 < rl.block.size then
    writeBlock wf (if blockNo = 1 then writeBytes bits #[0x42, 0x5a, 0x68, (0x30 + level).toUInt8]
      else bits) rl.toBlock
  else if blockNo = 1 then (writeBytes bits #[0x42, 0x5a, 0x68, (0x30 + level).toUInt8], 8)
  else (bits, 0)

/-- `closeBlock` is `beforeTail`, then `closeTail` with the combined CRC of the block. -/
theorem closeBlock_eq (level wf blockNo : Nat) (combined : UInt32) (bits : BitWriter)
    (rl : Blocks.State) (isLast : Bool) :
    closeBlock level wf blockNo combined bits rl isLast =
      closeTail (beforeTail level wf blockNo bits rl).1 (beforeTail level wf blockNo bits rl).2
        isLast (if 0 < rl.block.size then Crc.combine combined rl.toBlock.crc else combined) := by
  unfold closeBlock closeTail beforeTail
  simp only [Id.run]
  by_cases h1 : blockNo = 1 <;> by_cases hn : 0 < rl.block.size <;>
    simp only [h1, hn, beq_self_eq_true, beq_iff_eq, ↓reduceIte] <;> rfl

/-- A closing that is not the last hands out and keeps, together, the bits of the writer, and
keeps it well formed. -/
theorem closeTail_false (w : BitWriter) (hw : WF w) (lastBits : Nat) (combined : UInt32) :
    WF (closeTail w lastBits false combined).bits ∧
      Bzip2.Spec.Format.bits (closeTail w lastBits false combined).zbits.data.toList ++
        view (closeTail w lastBits false combined).bits = view w := by
  unfold closeTail
  by_cases h0 : lastBits = 0
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    exact ⟨hw, rfl⟩
  · have h0' : (lastBits == 0) = false := by simpa using h0
    simp only [h0', Bool.false_eq_true, ↓reduceIte]
    exact ⟨hw, bits_release w _⟩

/-- The stream header appends `headerBits` (`compress.c:622-628`). -/
theorem writes_header (level : Nat) (hl : level ≤ 9) :
    Writes (fun w => writeBytes w #[0x42, 0x5a, 0x68, (0x30 + level).toUInt8])
      (headerBits level) := by
  have h := writes_writeBytes #[0x42, 0x5a, 0x68, (0x30 + level).toUInt8]
  have hlevel : ((0x30 + level).toUInt8).toNat = 0x30 + level := by
    simp [Nat.toUInt8]
    omega
  have e1 : (#[0x42, 0x5a, 0x68, (0x30 + level).toUInt8] : Array UInt8).toList.flatMap
      (fun b => written 8 b.toNat) = headerBits level := by
    simp only [headerBits, bytesBits, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hlevel]
    rfl
  rw [e1] at h
  exact h

/-- The trailer appends the end-of-stream magic and the combined CRC (`compress.c:659-662`). -/
theorem writes_trailer (combined : UInt32) :
    Writes (fun w => writeUInt32 (writeBytes w #[0x17, 0x72, 0x45, 0x38, 0x50, 0x90]) combined)
      (trailerMagic ++ written 32 combined.toNat) := by
  have h := (writes_writeBytes #[0x17, 0x72, 0x45, 0x38, 0x50, 0x90]).comp
    (writes_writeUInt32 combined)
  have e3 : (#[0x17, 0x72, 0x45, 0x38, 0x50, 0x90] : Array UInt8).toList.flatMap
      (fun b => written 8 b.toNat) = trailerMagic := by
    decide
  rw [e3] at h
  exact h

/-- The last closing keeps nothing and hands out the bits of the writer, the trailer and fewer
than 8 zero bits of padding (`bsFinishWrite`, `compress.c:46-54`). -/
theorem closeTail_true (w : BitWriter) (hw : WF w) (lastBits : Nat) (combined : UInt32) :
    (closeTail w lastBits true combined).bits = {} ∧ ∃ pad, pad < 8 ∧
      Bzip2.Spec.Format.bits (closeTail w lastBits true combined).zbits.data.toList =
        view w ++ (trailerMagic ++ written 32 combined.toNat) ++ List.replicate pad false := by
  obtain ⟨hw', hv⟩ := writes_trailer combined w hw
  simp only at hw' hv
  have h2 := bits_finish_view _ hw' _ hv
  unfold closeTail
  rw [ite_eq_left rfl]
  refine ⟨rfl, ?_⟩
  simp only
  exact h2

/-- The beginning of a closing appends the header at the first closing and the bits of the
block if it has bytes. -/
theorem writes_beforeTail (level wf blockNo : Nat) (hl : level ≤ 9) (rl : Blocks.State)
    (hgood : 0 < rl.block.size → GoodW wf level rl.toBlock) :
    Writes (fun w => (beforeTail level wf blockNo w rl).1)
      ((if blockNo = 1 then headerBits level else []) ++
        (if 0 < rl.block.size then blockBitsW wf rl.toBlock else [])) := by
  unfold beforeTail
  by_cases h1 : blockNo = 1 <;> by_cases hn : 0 < rl.block.size <;>
    simp only [h1, hn, ↓reduceIte, List.append_nil, List.nil_append]
  · exact (writes_header level hl).comp (writes_writeBlockW wf level _ (hgood hn))
  · exact writes_header level hl
  · exact writes_writeBlockW wf level _ (hgood hn)
  · exact Writes.nil

/-- The combined CRC after a closing is the one it is given. -/
theorem closeTail_combinedCRC (w : BitWriter) (lastBits : Nat) (isLast : Bool)
    (combined : UInt32) : (closeTail w lastBits isLast combined).combinedCRC = combined := by
  unfold closeTail
  split
  · rfl
  · split <;> rfl

/-- The bits one closing appends to the stream: the header at the first, the block if it has
bytes, and the trailer at the last. -/
def appended (wf level blockNo : Nat) (combined' : UInt32) (rl : Blocks.State) (isLast : Bool) :
    List Bool :=
  (if blockNo = 1 then headerBits level else []) ++
    (if 0 < rl.block.size then blockBitsW wf rl.toBlock else []) ++
    (if isLast then trailerMagic ++ written 32 combined'.toNat else [])

/-- Closing the block `rl` as number `blockNo` of a stream of level `level` with the bit buffer
`bits` (well formed): the combined CRC takes the block's if it has bytes, and the bytes released
and the bits kept are the bits of `bits` followed by `appended`; the last closing keeps nothing
and releases the padded last byte too. -/
theorem closeBlock_spec (level wf blockNo : Nat) (hl : 1 ≤ level ∧ level ≤ 9)
    (combined : UInt32) (bits : BitWriter) (hbits : WF bits) (rl : Blocks.State) (isLast : Bool)
    (hgood : 0 < rl.block.size → GoodW wf level rl.toBlock) :
    let c := Bzip2.Oracle.Stream.Compress.Block.closeBlock level wf blockNo combined bits rl isLast
    c.combinedCRC =
      (if 0 < rl.block.size then Crc.combine combined rl.toBlock.crc else combined) ∧
    (isLast = false → WF c.bits ∧
      Bzip2.Spec.Format.bits c.zbits.data.toList ++ view c.bits =
        view bits ++ appended wf level blockNo c.combinedCRC rl false) ∧
    (isLast = true → c.bits = {} ∧ ∃ pad, pad < 8 ∧
      Bzip2.Spec.Format.bits c.zbits.data.toList =
        view bits ++ appended wf level blockNo c.combinedCRC rl true ++
          List.replicate pad false) := by
  dsimp only
  rw [closeBlock_eq, closeTail_combinedCRC]
  obtain ⟨hW, hv⟩ := writes_beforeTail level wf blockNo hl.2 rl hgood bits hbits
  refine ⟨rfl, ?_, ?_⟩
  · rintro rfl
    obtain ⟨h1, h2⟩ := closeTail_false _ hW (beforeTail level wf blockNo bits rl).2
      (if 0 < rl.block.size then Crc.combine combined rl.toBlock.crc else combined)
    refine ⟨h1, ?_⟩
    rw [h2, hv]
    simp only [appended, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  · rintro rfl
    obtain ⟨h1, pad, hpad, h2⟩ := closeTail_true _ hW (beforeTail level wf blockNo bits rl).2
      (if 0 < rl.block.size then Crc.combine combined rl.toBlock.crc else combined)
    refine ⟨h1, pad, hpad, ?_⟩
    rw [h2, hv]
    simp only [appended, ↓reduceIte, List.append_assoc]

end Bzip2.Proofs.StreamInvariance.Closing
