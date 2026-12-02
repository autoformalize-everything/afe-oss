import Bzip2.Proofs.StreamInvariance

/-!
What task `bzip2/proofs/stream-invariance` provides: the resumable compressor and decompressor
(`Bzip2.Oracle.Stream.Compress`, `Bzip2.Oracle.Stream.Decompress`) agree with the one-shot
oracle however the calls cut the input and the output. Each `example` is the statement a
theorem of `Bzip2.Proofs.StreamInvariance` must have, under the name given.

`Decompress.run` and `Compress.run` are the drivers that `checks/oracle/stream/decompress.lean`
and `checks/oracle/stream/compress.lean` describe; `output` and `used` (in
`Bzip2.Oracle.Stream`) concatenate what the calls reported and add up what they consumed.
`take k` stops after the first `k` calls (Init is the first).
-/

open Bzip2.Oracle Bzip2.Oracle.Stream

/-- Decompressing in any chunks, up to `BZ_STREAM_END`, gives what one-shot decompression of
the first stream gives: its bytes, and how much of the input it takes. -/
example : ∀ (small : Bool) (input : ByteArray) (requests : List (Nat × Nat)) (k : Nat),
    ((Decompress.run small input requests).take k).getLast?.map Step.status = some .streamEnd →
    decompressStream input =
      .ok (output ((Decompress.run small input requests).take k),
        used ((Decompress.run small input requests).take k)) :=
  @Bzip2.Proofs.StreamInvariance.decompress_chunks

/-- Small and fast mode answer every call the same way (status, consumed, output) unless the
data is corrupt: only `BZ_DATA_ERROR` tells them apart (`docs/surface-area.md`, "On corrupt
data, fast mode does not report its last output"). -/
example : ∀ (input : ByteArray) (requests : List (Nat × Nat)),
    (∀ s ∈ Decompress.run true input requests, s.status ≠ .dataError) →
    (Decompress.run true input requests).map (fun s => (s.status, s.consumed, s.produced.toList)) =
      (Decompress.run false input requests).map
        (fun s => (s.status, s.consumed, s.produced.toList)) :=
  @Bzip2.Proofs.StreamInvariance.decompress_small_agrees

/-- Whatever the calls, a compressed stream that reaches `BZ_STREAM_END` decompresses to the
bytes it consumed, and is exactly one stream. -/
example : ∀ (level workFactor : Nat) (input : ByteArray) (requests : List (Action × Nat × Nat))
    (k : Nat),
    ((Compress.run level workFactor input requests).take k).getLast?.map Step.status =
      some .streamEnd →
    decompressStream (output ((Compress.run level workFactor input requests).take k)) =
      .ok (input.extract 0 (used ((Compress.run level workFactor input requests).take k)),
        (output ((Compress.run level workFactor input requests).take k)).size) :=
  @Bzip2.Proofs.StreamInvariance.compress_roundtrip

/-- With `BZ_RUN` calls, then `BZ_FINISH` with no input left to give, and the default work
factor, the stream is the oracle's `compress` of the bytes consumed, however input and output
are cut. That is `compress`'s convention, the one `BZ2_bzWrite` and `BZ2_bzWriteClose` follow
(`bzlib.c:990`, `bzlib.c:1052`). A single `BZ_FINISH` with all the input, as
`BZ2_bzBuffToBuffCompress` makes, can end differently: a block that fills exactly takes the
pending run with it (`bzlib.c:384-393`), where under `BZ_RUN` it is closed first. -/
example : ∀ (level : Nat) (input : ByteArray) (requests : List (Action × Nat × Nat)) (k : Nat),
    (∀ r ∈ requests, r.1 = .run ∨ (r.1 = .finish ∧ r.2.1 = 0)) →
    ((Compress.run level 0 input requests).take k).getLast?.map Step.status = some .streamEnd →
    compress level (input.extract 0 (used ((Compress.run level 0 input requests).take k))) =
      .ok (output ((Compress.run level 0 input requests).take k)) :=
  @Bzip2.Proofs.StreamInvariance.compress_run_chunks
