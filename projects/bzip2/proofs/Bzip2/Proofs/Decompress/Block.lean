import Bzip2.Proofs.Decompress.Output

/-!
# Decompression proofs: one block

`sim_decodeBlock` says that the oracle's `Block.decodeBlock` and the specification's `readBlock`
agree on a block after its 48-bit magic: both fail with the same class of error, or both succeed
with the same bytes and the same CRC, the oracle's reader being just after the block's
end-of-block symbol. The block is all of `BZ2_decompress` from the stored CRC to the end of the
block's output (`decompress.c:241-580`), with the CRC check of `BZ2_bzDecompress`
(`bzlib.c:824-831`).

`readBlock_eq` writes the specification's `readBlock` with `Quirks.upstream` (the C decoder's
leniencies, so the checks they turn off drop out) as the header (`Header.specHeader`, which
`Header.sim_parse` relates to `Header.parse`) and then `specTail`: the symbols
(`Symbols.sim_symbols`), and the steps of `Block.output` in the order `readBlock` takes them
(`Output.output_spec`). The checks come in the same order on both sides, so the class of the
first failure is the same:
* `origPtr` below the number of bytes decoded (`decompress.c:497-498`), so that an empty block
  is always `Error.data`; the oracle makes this check before it builds the inverse table
  (`Bwt.output_invalid_origPtr`);
* the inverse transform, derandomisation and RLE1 decoding, which fails where the block ends
  right after four equal bytes (`bzlib.c:560-561`, `bzlib.c:633-634`);
* the block CRC (`bzlib.c:824-831`).

A block has at most `100000 * level ≤ 900000` bytes (`decompress.c:358`), below the `2 ^ 24` that
the 24-bit links of the oracle's inverse table (`decompress.c:566-570`) need.
-/

namespace Bzip2.Proofs.Decompress.Block

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Decompress.Block
  Bzip2.Proofs.Huffman.Bits Bzip2.Proofs.Decompress.Read Bzip2.Proofs.Decompress.Header

/-- What the specification's `readBlock` does with `Quirks.upstream` after the header fields
`f`: the symbols, the inverse transforms, and the checks on them. -/
def specTail (level : Nat) (f : Fields) : Spec.Format.Parser (List UInt8 × BitVec 32) := do
  let lastColumn ← Spec.Format.readSymbols level f.used f.selectors f.tables (← get).length 0 []
  Spec.Format.require (f.origPtr < lastColumn.length)
  let rle := Spec.Bwt.decodeBwt lastColumn f.origPtr
  let rle := if f.randomised then Spec.Format.derandomise rle else rle
  Spec.Format.require (match (Spec.Rle1.decState rle).run with
    | some (_, 4) => false
    | _ => true)
  let output := Spec.Rle1.decodeRle1 rle
  let crc := Spec.Crc.blockCrc (output.map fun b => BitVec.ofNat 8 b.toNat)
  Spec.Format.require (crc.toNat == f.storedCrc)
  return (output, crc)

/-- The specification's check that the block does not end inside a run is `!cut`. -/
theorem trunc_eq (rle : List UInt8) :
    (match (Spec.Rle1.decState rle).run with
      | some (_, 4) => false
      | _ => true) = !Rle.Output.cut rle := by
  unfold Rle.Output.cut
  split <;> simp_all

/-- `readBlock` with `Quirks.upstream` is the header, then `specTail`: the check on the RLE1
count bytes drops out. -/
theorem readBlock_eq (level : Nat) :
    Spec.Format.readBlock .upstream level = specHeader level >>= specTail level := by
  unfold Spec.Format.readBlock specHeader specTail
  simp only [Spec.Quirks.upstream_allowLongRuns, Bool.or_true, spec_require_true, bind_assoc,
    pure_bind]
  rfl

/-- The bytes of a block as the specification decodes them agree with the oracle's block
`Block.decodeBlock`: the same bytes and CRC, and the reader after the end-of-block symbol. -/
theorem sim_decodeBlock (level : Nat) (hl : 1 ≤ level ∧ level ≤ 9) (r : BitReader)
    (data : ByteArray) (hd : r.data = data) :
    Sim Prod.snd (fun s p => s.1.bytes.data.toList = p.1 ∧ s.1.blockCRC.toBitVec = p.2) data
      (decodeBlock level r) (Spec.Format.readBlock .upstream level (bits r)) := by
  rw [readBlock_eq]
  unfold decodeBlock
  refine sim_bind (sim_parse level hl r data hd) ?_
  rintro ⟨h, r1⟩ f hrel hd1
  simp only at hrel hd1 ⊢
  unfold specTail
  rw [spec_get_bind]
  refine sim_bind (Symbols.sim_symbols level hl h f hrel r1 data hd1) ?_
  rintro ⟨b, r2⟩ L ⟨hb, hL⟩ hd2
  simp only at hb hd2 hL ⊢
  subst hb
  have hrle : (if f.randomised = true then Spec.Format.derandomise (Spec.Bwt.decodeBwt L f.origPtr)
      else Spec.Bwt.decodeBwt L f.origPtr) = Output.rleOf h.blockRandomised L h.origPtr := by
    rw [hrel.randomised, hrel.origPtr]
    rfl
  rw [hrle]
  by_cases hp : f.origPtr < L.length
  · have hp' : h.origPtr < L.length := by rw [hrel.origPtr]; exact hp
    have h24 : L.length < 2 ^ 24 := by
      have : Spec.MtfRle2.maxBlock level ≤ 900000 := by unfold Spec.MtfRle2.maxBlock; omega
      omega
    rw [Output.output_spec h L h24 hp']
    simp only [hp, decide_true, spec_require_true, pure_bind]
    rw [trunc_eq]
    generalize Output.rleOf h.blockRandomised L h.origPtr = rle
    cases hc : Rle.Output.cut rle
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, spec_require_true, pure_bind]
      rw [← Output.crc_eq, ← hrel.crc]
      generalize Crc.finalise ((Spec.Rle1.decodeRle1 rle).foldl Crc.updateByte Crc.init) = k
      by_cases hk : k = h.storedBlockCRC
      · subst hk
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, UInt32.toNat_toBitVec,
          BEq.rfl, spec_require_true, pure_bind]
        exact ⟨⟨by simp, rfl⟩, hd2, rfl⟩
      · have hk' : (k.toBitVec.toNat == h.storedBlockCRC.toNat) = false := by
          simp only [UInt32.toNat_toBitVec, beq_eq_false_iff_ne, ne_eq]
          exact fun he => hk (UInt32.toNat_inj.mp he)
        simp only [bne_iff_ne, ne_eq, hk, not_false_eq_true, ↓reduceIte, hk',
          spec_require_false, spec_throw_bind]
        rfl
    · simp only [↓reduceIte, Bool.not_true, spec_require_false, spec_throw_bind]
      rfl
  · have hs : (Rle.Symbols.blockOf L).tt.size ≤ h.origPtr := by
      simp only [Rle.Symbols.blockOf, List.size_toArray, List.length_map, hrel.origPtr]
      omega
    rw [Bwt.output_invalid_origPtr h _ hs]
    simp only [hp, decide_false, spec_require_false, spec_throw_bind]
    rfl

end Bzip2.Proofs.Decompress.Block
