import Png.Proofs.Crc

/-! What task `libpng/proofs/crc` proves: the decoder's and the oracle's CRC-32 are the spec's. -/

open Png.Proofs.Crc

example (l : List UInt8) : Png.Decoder.Crc.crc32 l = Png.Spec.Crc.crc32 l := decoder_crc32_eq_spec l

example (t d : List UInt8) :
    Png.Decoder.Crc.chunkCrc t d = Png.Spec.Crc.chunkCrc t d := decoder_chunk_crc_eq_spec t d

example (b : ByteArray) :
    Png.Oracle.Chunk.crc32 0 b = Png.Spec.Crc.crc32 b.toList := oracle_crc32_eq_spec b

example (a b : ByteArray) :
    Png.Oracle.Chunk.crc32 (Png.Oracle.Chunk.crc32 0 a) b = Png.Oracle.Chunk.crc32 0 (a ++ b) :=
  oracle_crc32_append a b
