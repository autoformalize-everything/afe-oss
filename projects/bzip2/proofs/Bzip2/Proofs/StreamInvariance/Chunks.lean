import Bzip2.Proofs.StreamInvariance.Whole
import Bzip2.Proofs.StreamInvariance.Resume
import Bzip2.Proofs.StreamInvariance.Output
import Bzip2.Proofs.StreamInvariance.Chunks.Run

/-!
# Stream invariance: a chunked decompression is one call with all the input

Any run of `BZ2_bzDecompress` calls that reaches `BZ_STREAM_END` has reported, in all, what a
single call that is offered all the input and room enough for all the output reports, and has
consumed what it consumes: the loop `Decompress.loop` on the state `Whole.whole`, for some number
of passes and some room, ends in `BZ_STREAM_END` with the same bytes and the same position. The
parser's calls are cut by `Resume.run_extend` and `Resume.run_resume`, the output's by
`Output.run_spec`.

The proof is a simulation, from the last call to the first. A decompressor between calls is at
the same point of the stream as a decompressor `w` that has all the input (`Chunks.Relation`):
their parses from there end alike, and what they have to write is the same. A parse pass of a
call (`Chunks.Pass`) takes the part of the parse that `w`'s takes, and stops for more input where
it has to (`Resume.run_resume`); the passes of a call are the loop (`Chunks.Loop`), the call is
its window and its report (`Chunks.Call`), and the calls of a run are `Decompress.runFrom`
(`Chunks.Run`), whose step that ends the stream is the last of those that `chunks_ref` takes.
-/

namespace Bzip2.Proofs.StreamInvariance.Chunks

open Bzip2.Oracle Bzip2.Oracle.Stream Bzip2.Oracle.Stream.Decompress
  Bzip2.Proofs.StreamInvariance.Whole Bzip2.Proofs.StreamInvariance.Chunks.Relation
  Bzip2.Proofs.StreamInvariance.Chunks.Run

/-- A run of calls that reaches `BZ_STREAM_END` at its `k`-th step is one run of the loop on all
the input: it reports its bytes in all, and takes the bytes it takes, up to the same position. -/
theorem chunks_ref (small : Bool) (input : ByteArray) (requests : List (Nat × Nat)) (k : Nat)
    (h : ((Decompress.run small input requests).take k).getLast?.map Step.status =
      some .streamEnd) :
    ∃ (fuel room : Nat) (s' : State) (produced : ByteArray),
      loop fuel (whole small input) room ByteArray.empty = (.streamEnd, s', produced) ∧
        produced = output ((Decompress.run small input requests).take k) ∧
        s'.parser.pos = used ((Decompress.run small input requests).take k) := by
  rw [run_eq] at h ⊢
  obtain ⟨k', rfl, hk⟩ := last_cons h
  rcases hk with ⟨-, hs⟩ | ⟨-, hk'⟩
  · simp at hs
  · obtain ⟨fuel, room, s', hl, hpos⟩ :=
      steps_go input requests _ _ 0 k' (whole small input) (rel_init small input)
        (Nat.zero_le _) rfl hk'
    refine ⟨fuel, room, s', _, hl, ?_, ?_⟩
    · rw [List.take_succ_cons, output_cons]
      simp [ByteArray.empty_append]
    · rw [hpos, List.take_succ_cons, used_cons]

end Bzip2.Proofs.StreamInvariance.Chunks
