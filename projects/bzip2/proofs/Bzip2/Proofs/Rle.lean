import Bzip2.Proofs.Rle.Runs
import Bzip2.Proofs.Rle.Output
import Bzip2.Proofs.Rle.Symbols
import Bzip2.Proofs.Rle.Split
import Bzip2.Proofs.Rle.SplitFacts
import Bzip2.Proofs.Rle.MtfCode
import Bzip2.Proofs.Rle.MtfEncode

/-!
# RLE1 and MTF/RUNA-RUNB: the oracle meets the specification

The headline statements of the proofs about the two run-length stages of bzip2, for the
decompressor and the compressor. The proofs are in the modules under `Bzip2.Proofs.Rle`:

* `Bzip2.Proofs.Rle.Runs`: the specification's RLE1 decoder, run by run, and the roundtrip of
  the specification itself (`decodeRle1_encodeRle1`).
* `Bzip2.Proofs.Rle.Output`: the oracle's RLE1 decoding (`unRLE`, the output loop of
  `unRLE_obuf_to_output_FAST`, `bzlib.c:542-587`) and its whole block output.
* `Bzip2.Proofs.Rle.Symbols`: the oracle's MTF/RUNA-RUNB decoding (`Symbols.decode`, the symbol
  loop of `BZ2_decompress`, `decompress.c:379-490`).
* `Bzip2.Proofs.Rle.Split`: the oracle's block splitting with RLE1 encoding (`Blocks.split`,
  `copy_input_until_stop` with `ADD_CHAR_TO_BLOCK`, `bzlib.c:289-329`).
* `Bzip2.Proofs.Rle.SplitFacts`: what each block of the splitting holds, for the compressor's
  later stages: its CRC, its `inUse`, its size.
* `Bzip2.Proofs.Rle.MtfCode`: the specification's MTF/RUNA-RUNB decoder symbol by symbol, and
  the roundtrip of the specification itself (`decode_encode`).
* `Bzip2.Proofs.Rle.MtfEncode`: the oracle's MTF/RUNA-RUNB encoding (`Mtf.generateMtf`,
  `generateMTFValues`, `compress.c:120-231`).

`rle1_decode_eq_spec`: whatever bytes the inverse-BWT walk yields, `unRLE` writes the
specification's `decodeRle1` of the block's bytes and folds them into the CRC, or fails exactly
when the block ends right after four equal bytes (`Rle1.Truncated`), as `BZ2_bzDecompress` does
(`bzlib.c:560-561`, `bzlib.c:823`).

`split_decode`: decoding each block of `Blocks.split` with `decodeRle1` and concatenating gives
the input back, at every level, and no block ends right after four equal bytes.

`mtf_encode_decode`: decoding the symbols of `Mtf.generateMtf` with `MtfRle2.decode` gives the
BWT output back.

`mtf_decode_eq_spec`: on the symbols it reads, `Symbols.decode` gives what `MtfRle2.decode`
gives: the same block, a data error where it has one, or else the error of the read that fails
(see `Symbols.Agrees`).
-/

namespace Bzip2.Proofs.Rle

open Bzip2.Oracle Bzip2.Oracle.Decompress.Block Bzip2.Spec

/-- The oracle's RLE1 decoding is the specification's, on every block: `unRLE`, from the walk
`w` that has just read the byte `k0` of a block of `nblock` bytes, given one pass of fuel per
byte left, decodes the block's bytes `xs` from `k0` on as `Rle1.decodeRle1` does and folds them
into the CRC state, and fails when `xs` ends right after four equal bytes. -/
theorem rle1_decode_eq_spec (tt : Array UInt32) (randomised : Bool) (nblock : Nat) (w : Walk)
    (k0 : UInt8) (out : ByteArray) (crc : UInt32) (fuel : Nat) (hw : w.used ≤ nblock)
    (hfuel : nblock + 1 - w.used < fuel) :
    let xs := k0 :: Output.walkBytes tt randomised w (nblock - w.used)
    (Rle1.Truncated xs → unRLE tt randomised nblock w k0 out crc fuel =
      .error (.data "Block: run cut off by the block end")) ∧
    (¬ Rle1.Truncated xs → unRLE tt randomised nblock w k0 out crc fuel =
      .ok (⟨out.data ++ (Rle1.decodeRle1 xs).toArray⟩,
        (Rle1.decodeRle1 xs).foldl Crc.updateByte crc)) := by
  intro xs
  have hxs : Output.blockFrom tt randomised nblock w k0 = xs := by
    simp only [Output.blockFrom, hw, ↓reduceIte, xs]
  have h := Output.unRLE_eq tt randomised nblock fuel w k0 out crc (by omega) hfuel
  rw [hxs] at h
  rw [h]
  unfold Output.result
  constructor
  · intro ht
    rw [(Output.cut_eq_true_iff xs).2 ht, ite_eq_left rfl]
  · intro ht
    have hc : Output.cut xs = false := by
      cases hc : Output.cut xs with
      | false => rfl
      | true => exact absurd ((Output.cut_eq_true_iff xs).1 hc) ht
    rw [hc]
    rfl

/-- The oracle's MTF/RUNA-RUNB decoding is the specification's: on the symbols `syms` that
`nextSym` reads from the start of a block, up to the first one at which `MtfRle2.decode` no
longer needs more input, `Symbols.decode` gives the same block, a data error where the
specification has one, and otherwise the error of the read after `syms` (`Symbols.Agrees`). The
header is one that `Header.parse` makes: `1 ≤ nInUse ≤ 256` and `alphaSize = nInUse + 2`. -/
theorem mtf_decode_eq_spec (level : Nat) (h : Decompress.Header.Header)
    (reader : BitIO.BitReader) (syms : List Nat) (c' : Decompress.Symbols.Cursor)
    (hlevel : 1 ≤ level ∧ level ≤ 9) (hpos : 0 < h.usedBytes.size)
    (hu : h.usedBytes.size ≤ 256) (halpha : h.alphaSize = h.usedBytes.size + 2)
    (hread : Symbols.Reads h { reader, groupsUsed := 0, groupPos := 0 } syms c')
    (hlt : ∀ s ∈ syms, s < h.alphaSize)
    (hmin : MtfRle2.decode level h.usedBytes.toList syms.dropLast = .error .needMoreInput) :
    Symbols.Agrees h (Decompress.Symbols.decode level h reader)
      (MtfRle2.decode level h.usedBytes.toList syms) c' :=
  Symbols.decode_agrees level h reader syms c' hlevel hpos hu halpha hread hlt hmin

/-- The oracle's block splitting with RLE1 encoding decodes back to its input: decoding each
block with the specification's `decodeRle1` and concatenating gives the input. -/
theorem split_decode (level : Nat) (input : ByteArray) (oneShot : Bool) :
    ((Compress.Blocks.split level input oneShot).toList.map
      fun b => Rle1.decodeRle1 b.data.toList).flatten = input.toList :=
  Split.split_decode level input oneShot

/-- No block of the oracle's block splitting ends right after four equal bytes. -/
theorem not_truncated_of_mem_split (level : Nat) (input : ByteArray) (oneShot : Bool)
    (b : Compress.Blocks.Block) (hb : b ∈ Compress.Blocks.split level input oneShot) :
    ¬ Rle1.Truncated b.data.toList :=
  Split.not_truncated_of_mem_split level input oneShot b hb

/-- The oracle's MTF/RUNA-RUNB encoding decodes back to the BWT output: decoding the symbols of
`generateMtf bwt inUse` with the bytes marked in `inUse` gives `bwt`, when `inUse` marks every
byte of `bwt` and some byte, and `bwt` fits in `maxBlock level` bytes, level up to 9. -/
theorem mtf_encode_decode (level : Nat) (bwt : ByteArray) (inUse : Array Bool)
    (hin : ∀ b ∈ bwt.toList, inUse[b.toNat]! = true) (hne : MtfEncode.usedOf inUse ≠ [])
    (hlen : bwt.size ≤ MtfRle2.maxBlock level) (hlevel : level ≤ 9) :
    MtfRle2.decode level (MtfEncode.usedOf inUse)
      ((Compress.Mtf.generateMtf bwt inUse).syms.toList.map UInt16.toNat) = .ok bwt.toList := by
  rw [Split.toList_eq] at hin ⊢
  exact MtfEncode.decode_generateMtf level bwt inUse hin hne hlen hlevel

/-- The specification's MTF/RUNA-RUNB roundtrip: decoding `MtfRle2.encode block` with the
block's used bytes gives the block back. -/
theorem mtf_decode_encode (level : Nat) (block : List UInt8) (hne : block ≠ [])
    (hlen : block.length ≤ MtfRle2.maxBlock level) (hlevel : level ≤ 9) :
    MtfRle2.decode level (MtfRle2.used block) (MtfRle2.encode block) = .ok block :=
  MtfCode.decode_encode level block hne hlen hlevel

/-- Decoding what the specification's RLE1 encoder writes gives its input back. -/
theorem decodeRle1_encodeRle1 (x : List UInt8) : Rle1.decodeRle1 (Rle1.encodeRle1 x) = x :=
  Runs.decodeRle1_encodeRle1 x

end Bzip2.Proofs.Rle
