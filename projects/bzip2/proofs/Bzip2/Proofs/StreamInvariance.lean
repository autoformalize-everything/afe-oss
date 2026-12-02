import Bzip2.Proofs.StreamInvariance.Chunks
import Bzip2.Proofs.StreamInvariance.Single
import Bzip2.Proofs.StreamInvariance.Small
import Bzip2.Proofs.StreamInvariance.Roundtrip
import Bzip2.Proofs.StreamInvariance.RunChunks

/-!
# The resumable compressor and decompressor agree with the one-shot oracle (STUB)

STUB: the root of the proofs of `bzip2/proofs/stream-invariance`; the statements are final.
-/

namespace Bzip2.Proofs.StreamInvariance

open Bzip2.Oracle Bzip2.Oracle.Stream

/-- Decompressing in any chunks, up to `BZ_STREAM_END`, gives what one-shot decompression of
the first stream gives: its bytes, and how much of the input it takes. -/
theorem decompress_chunks : ∀ (small : Bool) (input : ByteArray) (requests : List (Nat × Nat))
    (k : Nat),
    ((Decompress.run small input requests).take k).getLast?.map Step.status = some .streamEnd →
    decompressStream input =
      .ok (output ((Decompress.run small input requests).take k),
        used ((Decompress.run small input requests).take k)) := by
  intro small input requests k h
  obtain ⟨fuel, room, s', produced, hl, hp, hu⟩ := Chunks.chunks_ref small input requests k h
  rw [Single.single_ref small input fuel room s' produced hl, hp, hu]

/-- Small and fast mode answer every call the same way (status, consumed, output) as long as
neither reports `BZ_DATA_ERROR`. -/
theorem decompress_small_agrees : ∀ (input : ByteArray) (requests : List (Nat × Nat)),
    (∀ s ∈ Decompress.run true input requests, s.status ≠ .dataError) →
    (∀ s ∈ Decompress.run false input requests, s.status ≠ .dataError) →
    (Decompress.run true input requests).map (fun s => (s.status, s.consumed, s.produced.toList)) =
      (Decompress.run false input requests).map
        (fun s => (s.status, s.consumed, s.produced.toList)) :=
  Small.small_agrees

/-- Whatever the calls, a compressed stream that reaches `BZ_STREAM_END` decompresses to the
bytes it consumed, and is exactly one stream. -/
theorem compress_roundtrip : ∀ (level workFactor : Nat) (input : ByteArray)
    (requests : List (Action × Nat × Nat)) (k : Nat),
    ((Compress.run level workFactor input requests).take k).getLast?.map Step.status =
      some .streamEnd →
    decompressStream (output ((Compress.run level workFactor input requests).take k)) =
      .ok (input.extract 0 (used ((Compress.run level workFactor input requests).take k)),
        (output ((Compress.run level workFactor input requests).take k)).size) :=
  Roundtrip.compress_roundtrip

/-- With `BZ_RUN` calls, then `BZ_FINISH` with no input left to give, and the default work
factor, the stream is the oracle's `compress` of the bytes consumed, however input and output
are cut. -/
theorem compress_run_chunks : ∀ (level : Nat) (input : ByteArray)
    (requests : List (Action × Nat × Nat)) (k : Nat),
    (∀ r ∈ requests, r.1 = .run ∨ (r.1 = .finish ∧ r.2.1 = 0)) →
    ((Compress.run level 0 input requests).take k).getLast?.map Step.status = some .streamEnd →
    compress level (input.extract 0 (used ((Compress.run level 0 input requests).take k))) =
      .ok (output ((Compress.run level 0 input requests).take k)) :=
  RunChunks.compress_run_chunks

end Bzip2.Proofs.StreamInvariance
