import Bzip2.Proofs.Compress.Block
import Bzip2.Proofs.Crc

/-!
# The whole stream: what `Stream.compress` writes and what `readStream` reads

`Stream.compress` writes the stream header, the blocks of `Blocks.split` one after the other, the
end-of-stream magic with the combined CRC, and pads the last byte with zero bits (the stream
header, `compress.c:624-627`, each block, `compress.c:632-652`, and the trailer,
`compress.c:659-662`, of `BZ2_compressBlock`, `compress.c:602-667`; `bsFinishWrite`,
`compress.c:46-54`). This module puts the block lemmas of `Bzip2.Proofs.Compress.Block` together
into the lemmas about the whole stream:

* `headerBits`, `trailerMagic`, `combinedCrc`, `streamBits`: the bits of a stream made of a list
  of blocks, before the padding.
* `streamWriter`, `compress_eq`: `Stream.compress` is `finish` of the writer that writes the
  header, the blocks of `Blocks.split` in turn, the trailer magic and the combined CRC (its loop
  over the blocks carries the writer and the CRC together, which `foldl_pair` splits into two
  folds). `writes_stream`: that writer appends `streamBits`, when every block is `Block.Good`.
* `bits_compress`: the bits of the result are `streamBits` of the blocks and fewer than 8 zero
  padding bits.
* `reads_readBlocks`, `reads_readStream`: the specification's `readStream` reads `streamBits`
  and the padding, and returns the level and the concatenated decoding of the blocks (with an
  empty list of blocks the stream is the header and the trailer, which the lemmas cover: C writes
  a block `if (s->nblock > 0)`, `compress.c:630`, the header for the first block,
  `compress.c:622`, and the trailer for the last, `compress.c:657`).
* `readStream_compress`: the two put together, for `Stream.compress`.

The combined CRC the specification checks is the fold of `Spec.Crc.combineCrc` over the CRCs
of the blocks it read; `Bzip2.Proofs.Crc.combine_eq_spec` is why that is the oracle's
`Crc.combine` fold, which the writer put in the trailer. The lemmas are about the specification
with `Quirks.upstream`, as `Compress.valid` is; in that mode the padding bits' values are not
checked (`discardPadding`), only their number matters.
-/

namespace Bzip2.Proofs.Compress.StreamBits

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Compress Bzip2.Proofs.Compress.Writer
  Bzip2.Proofs.Compress.Parse Bzip2.Proofs.Compress.Block Bzip2.Proofs.Huffman.Tables

/-- The bits of the bytes `bs`, each most significant bit first. -/
def bytesBits (bs : List Nat) : List Bool := bs.flatMap (written 8)

/-- The stream header: `BZh` and the block size digit (`compress.c:624-627`). -/
def headerBits (level : Nat) : List Bool := bytesBits [0x42, 0x5a, 0x68, 0x30 + level]

/-- The magic that ends the blocks, `0x177245385090` (`compress.c:659-661`). -/
def trailerMagic : List Bool := bytesBits [0x17, 0x72, 0x45, 0x38, 0x50, 0x90]

/-- The combined CRC of a list of blocks: from 0 (`bzlib.c:192`), the running value rotated left
by one bit and XORed with the CRC of each block in turn (`compress.c:607-608`). -/
def combinedCrc (bs : List Blocks.Block) : UInt32 :=
  bs.foldl (fun c b => Crc.combine c b.crc) 0

/-- The bits of a stream made of the blocks `bs`, before the padding of its last byte: header
(`compress.c:624-627`), blocks (`compress.c:632-652`), end-of-stream magic (`compress.c:659-661`)
and combined CRC (`compress.c:662`). -/
def streamBits (level : Nat) (bs : List Blocks.Block) : List Bool :=
  headerBits level ++ bs.flatMap blockBits ++ trailerMagic ++ written 32 (combinedCrc bs).toNat

/-! ### The writer -/

/-- A loop that carries a pair of states is the pair of the two folds. -/
theorem foldl_pair {α : Type} (l : List α) (f : BitWriter → α → BitWriter)
    (g : UInt32 → α → UInt32) (s : BitWriter × UInt32) :
    l.foldl (fun (s : BitWriter × UInt32) a => (f s.1 a, g s.2 a)) s =
      (l.foldl f s.1, l.foldl g s.2) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons]; rw [ih]

/-- The writer of `Stream.compress` up to `finish`: the header, the blocks in turn, the
end-of-stream magic and the combined CRC, from the writer `w`. -/
def streamWriter (level : Nat) (bs : List Blocks.Block) (w : BitWriter) : BitWriter :=
  Stream.writeUInt32
    (Stream.writeBytes (bs.foldl (fun w b => Stream.writeBlock w b)
      (Stream.writeBytes w #[0x42, 0x5a, 0x68, (0x30 + level).toUInt8]))
      #[0x17, 0x72, 0x45, 0x38, 0x50, 0x90])
    (bs.foldl (fun c b => Crc.combine c b.crc) 0)

/-- `Stream.compress` is the stream writer from an empty writer over the blocks of the split,
then `finish`. -/
theorem compress_eq (level : Nat) (input : ByteArray) :
    Stream.compress level input =
      (streamWriter level (Blocks.split level input).toList BitWriter.empty).finish := by
  unfold Stream.compress streamWriter
  simp only [Id.run]
  rw [← Array.forIn_toList]
  rw [Bzip2.Proofs.Rle.Split.forIn_eq_foldl _ _ _
    (fun (s : BitWriter × UInt32) b => (Stream.writeBlock s.1 b, Crc.combine s.2 b.crc))
    (fun _ _ => rfl)]
  rw [foldl_pair _ (fun w b => Stream.writeBlock w b) (fun c b => Crc.combine c b.crc)]
  rfl

/-- The stream writer, from the header to the combined CRC, appends `streamBits`. -/
theorem writes_stream (level : Nat) (hl : level ≤ 9) (bs : List Blocks.Block)
    (hbs : ∀ b ∈ bs, Good level b) : Writes (streamWriter level bs) (streamBits level bs) := by
  have h1 := writes_writeBytes #[0x42, 0x5a, 0x68, (0x30 + level).toUInt8]
  have h2 := writes_foldl bs (fun b w => Stream.writeBlock w b) blockBits
    (fun b hb => writes_writeBlock (hbs b hb))
  have h3 := writes_writeBytes #[0x17, 0x72, 0x45, 0x38, 0x50, 0x90]
  have h4 := writes_writeUInt32 (bs.foldl (fun c b => Crc.combine c b.crc) 0)
  have h := ((h1.comp h2).comp h3).comp h4
  have hlevel : ((0x30 + level).toUInt8).toNat = 0x30 + level := by
    simp [Nat.toUInt8]
    omega
  have e1 : (#[0x42, 0x5a, 0x68, (0x30 + level).toUInt8] : Array UInt8).toList.flatMap
      (fun b => written 8 b.toNat) = headerBits level := by
    simp only [headerBits, bytesBits, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hlevel]
    rfl
  have e3 : (#[0x17, 0x72, 0x45, 0x38, 0x50, 0x90] : Array UInt8).toList.flatMap
      (fun b => written 8 b.toNat) = trailerMagic := by
    decide
  rw [e1, e3] at h
  exact h

/-- `finish` appends fewer than 8 zero bits (`bsFinishWrite`, `compress.c:46-54`) to what the
writer holds. -/
theorem bits_finish_view (w : BitWriter) (hw : WF w) (bits : List Bool) (hv : view w = bits) :
    ∃ pad, pad < 8 ∧ Spec.Format.bits w.finish.data.toList = bits ++ List.replicate pad false :=
  ⟨(8 - w.nbits) % 8, Nat.mod_lt _ (by omega), by rw [bits_finish w hw, hv]⟩

/-- The bits of the stream `Stream.compress` returns are `streamBits` of the blocks and fewer
than 8 padding bits. -/
theorem bits_compress (level : Nat) (hl : level ≤ 9) (input : ByteArray)
    (hbs : ∀ b ∈ (Blocks.split level input).toList, Good level b) :
    ∃ pad, pad < 8 ∧ Spec.Format.bits (Stream.compress level input).data.toList =
      streamBits level (Blocks.split level input).toList ++ List.replicate pad false := by
  have h := writes_stream level hl (Blocks.split level input).toList hbs BitWriter.empty wf_empty
  rw [compress_eq]
  exact bits_finish_view _ h.1 _ (by rw [h.2, view_empty, List.nil_append])

/-! ### The reader -/

/-- A byte the reader expects: `readByte` reads the 8 bits of any number below 256. -/
theorem reads_byte (n : Nat) (hn : n < 256) (rest : List Bool) :
    Reads Spec.Format.readByte (written 8 n ++ rest) n rest :=
  reads_readNat 8 n (by omega) rest

/-- A `for` loop over a list whose steps each read their own bits and continue. -/
theorem reads_forIn {α : Type} (g : α → List Bool)
    (f : α → PUnit → Spec.Format.Parser (ForInStep PUnit)) :
    ∀ (l : List α), (∀ x ∈ l, ∀ rest, Reads (f x ()) (g x ++ rest) (ForInStep.yield ()) rest) →
      ∀ rest, Reads (forIn l PUnit.unit f) (l.flatMap g ++ rest) PUnit.unit rest := by
  intro l
  induction l with
  | nil =>
    intro _ rest
    simpa using Reads.pure PUnit.unit rest
  | cons x xs ih =>
    intro hx rest
    rw [List.forIn_cons, List.flatMap_cons, List.append_assoc]
    refine Reads.bind (hx x (List.mem_cons_self ..) _) ?_
    exact ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) rest

open Spec.Format in
/-- The loop `for expected in l do require ((← readByte) == expected) e` of the stream reader:
it reads the bytes of `l`. -/
theorem reads_expect (e : Spec.Format.Error) (l : List Nat) (hl : ∀ x ∈ l, x < 256)
    (rest : List Bool) :
    Reads (forIn l PUnit.unit fun expected (_ : PUnit) => do
        let r ← readByte
        require (r == expected) e
        pure (ForInStep.yield PUnit.unit) : Parser PUnit)
      (bytesBits l ++ rest) PUnit.unit rest := by
  refine reads_forIn (written 8) _ l (fun x hx rest => ?_) rest
  exact Reads.bind (reads_byte x (hl x hx) rest)
    (Reads.bind (reads_require _ (by simp) _ _) (Reads.pure _ _))

theorem blockMagic_eq :
    blockMagic = written 8 0x31 ++ bytesBits [0x41, 0x59, 0x26, 0x53, 0x59] := by
  decide

theorem trailerMagic_eq :
    trailerMagic = written 8 0x17 ++ bytesBits [0x72, 0x45, 0x38, 0x50, 0x90] := by
  decide

/-- Fewer than 8 bits are left to `discardPadding`: it reads them all. -/
theorem reads_discardPadding (pad : Nat) (hpad : pad < 8) :
    Reads (Spec.Format.discardPadding .upstream) (List.replicate pad false) () [] := by
  unfold Spec.Format.discardPadding
  refine Reads.get ?_
  have hlen : (List.replicate pad false).length % 8 = pad := by
    rw [List.length_replicate]
    omega
  dsimp only
  rw [hlen]
  have h := reads_readNat pad 0 (Nat.two_pow_pos pad) []
  rw [written_zero, List.append_nil] at h
  exact Reads.bind h (reads_require _ (by simp) _ _)

/-- Reading the blocks after the header: the blocks, the end-of-stream magic, the combined CRC and
fewer than 8 padding bits. The reader returns what it had read before, followed by what the
blocks decode to, and leaves nothing. -/
theorem reads_readBlocks (level : Nat) (pad : Nat) (hpad : pad < 8) :
    ∀ (bs : List Blocks.Block), (∀ b ∈ bs, Good level b) → ∀ (fuel : Nat), bs.length < fuel →
      ∀ (output : List UInt8) (c : UInt32),
      Reads (Spec.Format.readBlocks .upstream level fuel output c.toBitVec)
        (bs.flatMap blockBits ++ trailerMagic ++
          written 32 (bs.foldl (fun c b => Crc.combine c b.crc) c).toNat ++
          List.replicate pad false)
        (output ++ (bs.map fun b => Spec.Rle1.decodeRle1 b.data.data.toList).flatten) [] := by
  intro bs
  induction bs with
  | nil =>
    intro _ fuel hfuel output c
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    unfold Spec.Format.readBlocks
    simp only [List.flatMap_nil, List.nil_append, List.foldl_nil, List.map_nil, List.flatten_nil,
      List.append_nil]
    rw [trailerMagic_eq]
    simp only [List.append_assoc]
    refine Reads.bind (reads_byte 0x17 (by omega) _) ?_
    simp only [ite_true]
    refine Reads.bind (reads_expect .data [0x72, 0x45, 0x38, 0x50, 0x90] (by decide) _) ?_
    refine Reads.bind (reads_readNat 32 c.toNat c.toNat_lt _) ?_
    refine Reads.bind (reads_require _ (by simp) _ _) ?_
    refine Reads.bind (reads_discardPadding pad hpad) ?_
    exact Reads.pure _ _
  | cons b bs ih =>
    intro hbs fuel hfuel output c
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    have hb : Good level b := hbs b (List.mem_cons_self ..)
    have hf : bs.length < f := by simp at hfuel; omega
    unfold Spec.Format.readBlocks
    simp only [List.flatMap_cons, List.foldl_cons, blockBits, blockMagic_eq, List.append_assoc]
    refine Reads.bind (reads_byte 0x31 (by omega) _) ?_
    simp only [show (0x31 : Nat) = 0x17 ↔ False by decide, ite_false]
    refine Reads.bind (reads_require _ (by simp) _ _) ?_
    refine Reads.bind (reads_expect .data [0x41, 0x59, 0x26, 0x53, 0x59] (by decide) _) ?_
    refine Reads.bind (reads_readBlock hb _) ?_
    have h := ih (fun x hx => hbs x (List.mem_cons_of_mem _ hx)) f hf
      (output ++ Spec.Rle1.decodeRle1 b.data.data.toList) (Crc.combine c b.crc)
    rw [← Bzip2.Proofs.Crc.combine_eq_spec]
    simpa [List.append_assoc] using h

/-- Each block takes at least one bit, so the bits of the blocks are at least as many as they. -/
theorem length_le_flatMap : ∀ bs : List Blocks.Block, bs.length ≤ (bs.flatMap blockBits).length
  | [] => by simp
  | b :: bs => by
    have h := length_le_flatMap bs
    have hb : blockMagic.length = 48 := by decide
    simp only [List.length_cons, List.flatMap_cons, List.length_append, blockBits, hb]
    omega

theorem headerBits_eq (level : Nat) :
    headerBits level = bytesBits [0x42, 0x5a, 0x68] ++ written 8 (0x30 + level) := by
  simp [headerBits, bytesBits]

open Spec.Format in
/-- The specification's `readStream` reads the bits of a stream of good blocks and fewer than 8
bits of padding: it returns the level and the decodings of the blocks in turn, and leaves no
bits. -/
theorem reads_readStream (level : Nat) (hl : 1 ≤ level ∧ level ≤ 9) (bs : List Blocks.Block)
    (hbs : ∀ b ∈ bs, Good level b) (pad : Nat) (hpad : pad < 8) :
    Reads (readStream .upstream) (streamBits level bs ++ List.replicate pad false)
      (level, (bs.map fun b => Spec.Rle1.decodeRle1 b.data.data.toList).flatten) [] := by
  unfold readStream streamBits
  rw [headerBits_eq]
  simp only [List.append_assoc]
  refine Reads.bind (reads_expect .magic [0x42, 0x5a, 0x68] (by decide) _) ?_
  refine Reads.bind (reads_byte (0x30 + level) (by omega) _) ?_
  refine Reads.bind (reads_require _ ?_ _ _) ?_
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  simp only [Nat.add_sub_cancel_left]
  refine Reads.get ?_
  refine Reads.bind ?_ (Reads.pure _ _)
  have hlen := length_le_flatMap bs
  have hmagic : trailerMagic.length = 48 := by decide
  have h := reads_readBlocks level pad hpad bs hbs
    (bs.flatMap blockBits ++ (trailerMagic ++ (written 32 (combinedCrc bs).toNat ++
      List.replicate pad false))).length
    (by simp only [List.length_append]; omega) [] 0
  simp only [List.nil_append, List.append_assoc] at h
  exact h

/-- `readStream` reads what `Stream.compress` writes, when every block of the split is good: it
returns the level and the decodings of the blocks of `Blocks.split` in turn, and leaves no
bits. -/
theorem readStream_compress (level : Nat) (hl : 1 ≤ level ∧ level ≤ 9) (input : ByteArray)
    (hbs : ∀ b ∈ (Blocks.split level input).toList, Good level b) :
    Spec.Format.readStream .upstream
        (Spec.Format.bits (Stream.compress level input).data.toList) =
      .ok ((level, ((Blocks.split level input).toList.map
        fun b => Spec.Rle1.decodeRle1 b.data.data.toList).flatten), []) := by
  obtain ⟨pad, hpad, hbits⟩ := bits_compress level hl.2 input hbs
  have h := reads_readStream level hl _ hbs pad hpad
  rw [← hbits] at h
  exact h

end Bzip2.Proofs.Compress.StreamBits
