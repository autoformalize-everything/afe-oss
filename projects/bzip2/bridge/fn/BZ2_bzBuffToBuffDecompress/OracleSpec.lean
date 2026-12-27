import Bzip2.Proofs.StreamInvariance
import Bzip2.Proofs.Decompress.Concat

/-!
# The Oracle side of `BZ2_bzBuffToBuffDecompress`, down to the format

`BZ2_bzBuffToBuffDecompress` (`bzlib.c:1302-1351`) is the Oracle's
`Stream.Decompress.run small source [(sourceLen, *destLen)]`: Init, one call, End.

`readStream_of_streamEnd`: when that one call reports `BZ_STREAM_END`, which is when the C returns
`BZ_OK` (`bzlib.c:1334-1337`), the bytes it reports are what the specification's `readStream` gives
for the first stream of `source`. It chains `StreamInvariance.decompress_chunks` (a run of calls
gives `decompressStream`) with `Decompress.Stream.sim_decode` (`decompressStream` is `readStream`).

It is about the first stream only. What follows it in `source` is `rest`, which nothing is said of.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress

open Bzip2.Oracle Bzip2.Oracle.Stream
open Bzip2.Proofs.Huffman.Bits (bits)
open Bzip2.Proofs.Decompress.Stream (readerAt sim_decode)
open Bzip2.Proofs.Decompress.Read (Sim)

/-- The state after `BZ2_bzDecompressInit`, when its allocation succeeds. -/
def start (small : Bool) : Decompress.State :=
  { stage := .parsing, parser := Decompress.Machine.State.init small,
    out := Decompress.Output.State.empty, combinedCrc := 0 }

/-- The allocator after `BZ2_bzDecompressInit`, when no allocation fails. -/
def startAlloc : Alloc := { live := 1, failIn := none }

/-- The one call that the function makes (`bzlib.c:1330`), on all of `source` with `room` bytes. -/
def call (small : Bool) (source : ByteArray) (room : Nat) : Step × Decompress.State × Alloc :=
  Decompress.stepAt (start small) source 0 source.size room startAlloc

/-- The wrapper's call uses the `sourceLen` bytes available from `source`.
The Oracle's `runFrom` clips a request to the supplied byte array. -/
def callWindow (small : Bool) (source : ByteArray) (sourceLen room : Nat) :
    Step × Decompress.State × Alloc :=
  Decompress.stepAt (start small) source 0 (min sourceLen source.size) room startAlloc

/-- **Init, one bounded call, End**, including an empty input window. This is the
Oracle run requested by the wrapper for an arbitrary `sourceLen`. -/
theorem run_window_eq (small : Bool) (source : ByteArray) (sourceLen room : Nat) :
    Decompress.run small source [(sourceLen, room)] =
      [{ status := .ok, allocs := 1 }, (callWindow small source sourceLen room).1,
        { status := .ok, allocs := (Decompress.close
          (callWindow small source sourceLen room).2.1
          (callWindow small source sourceLen room).2.2).live }] := by
  simp only [Decompress.run, Decompress.init, Alloc.take, Decompress.runFrom,
    Nat.sub_zero]
  rfl

/-- The wrapper's first terminal branch is exactly the Oracle's `BZ_OK` case. -/
theorem status_code_ok (status : Status) :
    (BitVec.ofInt 32 status.code = (0 : BitVec 32)) ↔ status = .ok := by
  cases status <;> decide

/-- The wrapper's stream-end branch is exactly the Oracle's `BZ_STREAM_END` case. -/
theorem status_code_streamEnd (status : Status) :
    (BitVec.ofInt 32 status.code = (4 : BitVec 32)) ↔ status = .streamEnd := by
  cases status <;> decide

/-- **Init, the call, End**: the three steps of the Oracle's run. -/
theorem run_eq (small : Bool) (source : ByteArray) (room : Nat) :
    Decompress.run small source [(source.size, room)] =
      [{ status := .ok, allocs := 1 }, (call small source room).1,
        { status := .ok, allocs := (Decompress.close (call small source room).2.1
          (call small source room).2.2).live }] := by
  simp only [Decompress.run, Decompress.init, Alloc.take, Decompress.runFrom, Nat.sub_zero,
    Nat.min_self]
  rfl

/-- **The call that ends the stream reports what `readStream` decodes.** -/
theorem readStream_of_streamEnd (small : Bool) (source : ByteArray) (room : Nat)
    (h : (call small source room).1.status = .streamEnd) :
    ∃ level rest, Spec.Format.readStream .upstream (Spec.Format.bits source.data.toList) =
      .ok ((level, (call small source room).1.produced.data.toList), rest) := by
  have chunks := Bzip2.Proofs.StreamInvariance.decompress_chunks small source
    [(source.size, room)] 2 (by rw [run_eq]; simp [h])
  rw [run_eq] at chunks
  have out : output (List.take 2 [({ status := .ok, allocs := 1 } : Step),
      (call small source room).1, { status := .ok, allocs := (Decompress.close
        (call small source room).2.1 (call small source room).2.2).live }]) =
      (call small source room).1.produced := by
    simp [output]
  rw [out] at chunks
  have sim := sim_decode source 0
  rw [Bzip2.Proofs.Decompress.Concat.bits_readerAt_zero] at sim
  unfold decompressStream at chunks
  rw [chunks] at sim
  revert sim
  cases Spec.Format.readStream .upstream (Spec.Format.bits source.data.toList) with
  | error e => intro sim; exact sim.elim
  | ok r =>
    obtain ⟨⟨level, bytes⟩, rest⟩ := r
    rintro ⟨⟨e, -⟩, -⟩
    exact ⟨level, rest, by rw [show bytes = _ from e.symm]⟩

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress
