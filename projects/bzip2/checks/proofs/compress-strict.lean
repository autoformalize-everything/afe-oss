import Bzip2.Proofs.Compress.Strict

/-!
What task `bzip2/proofs/compress-strict` provides: the oracle's compressor relies on no
leniency of the C decoder. What `Bzip2.Oracle.compress` writes is a strict stream
(`Quirks.strict`, `docs/DEVIATIONS.md`): every code table a Huffman code, at most 18002
selectors, RLE1 counts at most 251, zero padding, nothing after the stream. This strengthens
`Bzip2.Proofs.Compress.valid`, which is the same statement under `Quirks.upstream`.
-/

open Bzip2

/-- `valid_strict`: `Compress.valid` with the strict decoder. -/
example : ∀ (level : Nat) (input z : ByteArray), Oracle.compress level input = .ok z →
    Spec.Format.ValidCompression level input.toList z.toList .strict :=
  @Bzip2.Proofs.Compress.Strict.valid_strict

/-- `decodes_strict`: and so a strict decoder decompresses it back to the input. -/
example : ∀ (level : Nat) (input z : ByteArray), Oracle.compress level input = .ok z →
    Spec.Format.Decodes z.toList input.toList .strict :=
  @Bzip2.Proofs.Compress.Strict.decodes_strict
