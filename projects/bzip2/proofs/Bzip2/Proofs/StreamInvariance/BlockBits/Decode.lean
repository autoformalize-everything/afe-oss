import Bzip2.Proofs.Decompress.Concat

/-!
# Stream invariance: a stream read to its end by the specification is all of the input

`Bzip2.Proofs.Decompress.Stream.sim_decode` says that the oracle's `Decompress.Stream.decode` and
the specification's `readStream` agree, and that the oracle's next stream starts at the bits the
specification leaves. When it leaves none, the stream took at least all of the input; that it
took no more (`decode_used_le`) is a fact about the oracle's reader: the last read of a stream is
the 32 bits of the stored combined CRC (`decompress.c:601-609`), and a read succeeds only with
the bits there (`BitReader.readBits`), so the stream ends within the input. `decode_eq` puts the
two together for `decompressStream`.
-/

namespace Bzip2.Proofs.StreamInvariance.BlockBits.Decode

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Decompress.Stream Bzip2.Proofs.Huffman.Bits
  Bzip2.Proofs.Decompress.Read Bzip2.Proofs.Decompress.Stream

/-- A read of `0 < n ≤ 32` bits that succeeds leaves the reader within its input. -/
theorem readBits_pos_le (r r' : BitReader) (n : Nat) (v : UInt32) (h0 : 0 < n) (h32 : n ≤ 32)
    (h : r.readBits n = .ok (v, r')) : r'.pos ≤ r'.data.size * 8 := by
  by_cases hn : n ≤ r.remaining
  · obtain ⟨v', hv, -⟩ := readBits_ok r n h0 h32 hn
    rw [hv] at h
    cases h
    simp only [BitReader.remaining] at hn
    show r.pos + n ≤ r.data.size * 8
    omega
  · rw [readBits_eof r n h32 (by omega)] at h
    cases h

/-- The reader `blocks` returns is within its input: its last read is the stored combined CRC
(`readBits 32`), which succeeds only with the bits there. -/
theorem blocks_pos_le (level : Nat) : ∀ (fuel : Nat) (r : BitReader) (out : ByteArray)
    (c : UInt32) (o : ByteArray) (r' : BitReader),
    blocks level r out c fuel = .ok (o, r') → r'.pos ≤ r'.data.size * 8 := by
  intro fuel
  induction fuel with
  | zero =>
    intro r out c o r' h
    rw [blocks_zero] at h
    cases h
  | succ fuel ih =>
    intro r out c o r' h
    rw [blocks_succ] at h
    rcases h1 : r.readByte with e | ⟨first, r1⟩
    · rw [h1] at h; cases h
    rw [h1] at h
    simp only [bind, Except.bind] at h
    split at h
    · rcases h2 : expectBytes endMagic r1 with e | r2
      · rw [h2] at h; cases h
      rw [h2] at h
      simp only at h
      rcases h3 : r2.readBits 32 with e | ⟨stored, r3⟩
      · rw [h3] at h; cases h
      rw [h3] at h
      simp only at h
      split at h
      · cases h
      · cases h
        exact readBits_pos_le r2 r' 32 stored (by omega) (by omega) h3
    · split at h
      · cases h
      · rcases h2 : expectBytes blockMagic r1 with e | r2
        · rw [h2] at h; cases h
        rw [h2] at h
        simp only at h
        rcases h3 : Decompress.Block.decodeBlock level r2 with e | ⟨blk, r3⟩
        · rw [h3] at h; cases h
        rw [h3] at h
        exact ih _ _ _ _ _ h

/-- A stream header that is read leaves the input of the reader alone and has a level from 1 to
9 (`Stream.sim_readHeader`). -/
theorem readHeader_data (r : BitReader) (level : Nat) (r1 : BitReader)
    (h : readHeader r = .ok (level, r1)) : r1.data = r.data ∧ 1 ≤ level ∧ level ≤ 9 := by
  have hs := sim_readHeader r r.data rfl
  rw [h] at hs
  revert hs
  cases specLevel (bits r) with
  | error e => intro hs; exact hs.elim
  | ok x =>
    rintro ⟨⟨hx, h1, h9, -⟩, hd, -⟩
    simp only at hx hd
    subst hx
    exact ⟨hd, h1, h9⟩

/-- The blocks of a stream, read from the start, leave the input of the reader alone
(`Stream.sim_blocks`). -/
theorem blocks_data (level : Nat) (hl : 1 ≤ level ∧ level ≤ 9) (r : BitReader) (fuel : Nat)
    (hf : r.remaining < 48 * fuel) (o : ByteArray) (r' : BitReader)
    (h : blocks level r ByteArray.empty 0 fuel = .ok (o, r')) : r'.data = r.data := by
  have hs := sim_blocks level hl r.data fuel r ByteArray.empty 0 (bits r).length [] 0 rfl hf
    le_rfl rfl rfl
  rw [h] at hs
  revert hs
  cases Bzip2.Spec.Format.readBlocks .upstream level (bits r).length [] 0 (bits r) with
  | error e => intro hs; exact hs.elim
  | ok x =>
    rintro ⟨-, hd, -⟩
    exact hd

/-- A stream that `decode` reads from the start of an input takes no more bytes than the input
has. -/
theorem decode_used_le (input out : ByteArray) (used : Nat)
    (h : Decompress.Stream.decode input 0 = .ok (out, used)) : used ≤ input.size := by
  unfold Decompress.Stream.decode at h
  rcases h1 : readHeader { data := input, pos := 0 * 8 } with e | ⟨level, r1⟩
  · rw [h1] at h; cases h
  rw [h1] at h
  simp only [bind, Except.bind] at h
  rcases h2 : blocks level r1 ByteArray.empty 0 (r1.remaining / 48 + 1) with e | ⟨o, r2⟩
  · rw [h2] at h; cases h
  rw [h2] at h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  obtain ⟨hd1, hl1, hl9⟩ := readHeader_data _ _ _ h1
  have hd2 := blocks_data level ⟨hl1, hl9⟩ r1 _ (by omega) o r2 h2
  have hp := blocks_pos_le level _ r1 _ _ o r2 h2
  rw [hd2, hd1] at hp
  simp only [BitReader.bytePos]
  simp only at hp
  omega

/-- If the specification's `readStream` reads all the bits of `z` and returns `l`, the oracle's
`decompressStream` returns `l` and takes all of `z` (`Stream.sim_decode`, `decode_used_le`). -/
theorem decode_eq (z : ByteArray) (l : List UInt8) (level : Nat)
    (hr : Bzip2.Spec.Format.readStream .upstream (Bzip2.Spec.Format.bits z.data.toList) =
      .ok ((level, l), [])) :
    decompressStream z = .ok (ByteArray.mk l.toArray, z.size) := by
  have hs := sim_decode z 0
  rw [Bzip2.Proofs.Decompress.Concat.bits_readerAt_zero, hr] at hs
  unfold decompressStream
  rcases hd : Decompress.Stream.decode z 0 with e | ⟨out, used⟩
  · rw [hd] at hs; exact hs.elim
  rw [hd] at hs
  obtain ⟨⟨hl, -⟩, -, hb⟩ := hs
  have hle := decode_used_le z out used hd
  have hlen := congrArg List.length hb
  rw [bits_length] at hlen
  simp only [BitReader.remaining, readerAt, List.length_nil] at hlen
  have hu : used = z.size := by omega
  subst hu
  rcases out with ⟨d⟩
  simp only at hl
  subst hl
  simp

end Bzip2.Proofs.StreamInvariance.BlockBits.Decode
