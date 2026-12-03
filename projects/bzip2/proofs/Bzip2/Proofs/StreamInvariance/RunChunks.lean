import Bzip2.Proofs.StreamInvariance.RunChunks.Calls

/-!
# Stream invariance: `BZ_RUN` calls then `BZ_FINISH` write the stream `compress` writes

With `BZ_RUN` calls, then `BZ_FINISH` with no input left to give, and the default work factor,
the resumable compressor closes the blocks `Blocks.split` makes of the bytes it has consumed (a
block is closed as soon as it is full, and `split` closes it before the next byte, or at the end
if it is full then; the last block, with the pending run, is closed at `BZ_FINISH`), and writes
them as `Stream.compress` does.

The proof keeps `RunChunks.Step.G` between the calls (`RunChunks.Calls.calls_spec`): the blocks
the stream has closed are those of the eager loop over the bytes it consumed
(`RunChunks.Eager.efold`), and the bytes it has handed out, then the closed block's bytes not yet
copied out, then its bit buffer are the one-shot writer after them (`RunChunks.Close.Emits`).
Each call keeps this (`RunChunks.Step.step_g`: `RunChunks.Handle.handle_running` for `BZ_RUN`,
`RunChunks.Handle.handle_finishing` for `BZ_FINISH`); when `BZ_FINISH` returns `BZ_STREAM_END`
the last block is closed, and all that was handed out is the stream (`RunChunks.Core.core_last`).
-/

namespace Bzip2.Proofs.StreamInvariance.RunChunks

open Bzip2.Oracle Bzip2.Oracle.Stream Bzip2.Proofs.StreamInvariance.RunChunks.Step
  Bzip2.Proofs.StreamInvariance.RunChunks.Calls

/-- If the level is not one of the library's, Init fails and every call answers
`BZ_PARAM_ERROR` (`bzlib.c:159-162`, `bzlib.c:413`). -/
theorem status_of_bad_level (level : Nat) (hl : ¬ (1 ≤ level ∧ level ≤ 9)) (input : ByteArray)
    (requests : List (Action × Nat × Nat)) :
    ∀ x ∈ Compress.run level 0 input requests, x.status = .paramError := by
  intro x hx
  have hinit : Compress.init level 0 { failIn := none } =
      (.paramError, none, { failIn := none }) := by
    unfold Compress.init
    rw [ite_eq_left (by simp; omega)]
  unfold Compress.run at hx
  rw [hinit] at hx
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hx
  rcases hx with (rfl | ⟨_, _, rfl⟩) | rfl <;> rfl

/-- With `BZ_RUN` calls, then `BZ_FINISH` with no input left to give, and the default work
factor, the stream is the oracle's `compress` of the bytes consumed, however input and output are
cut. -/
theorem compress_run_chunks : ∀ (level : Nat) (input : ByteArray)
    (requests : List (Action × Nat × Nat)) (k : Nat),
    (∀ r ∈ requests, r.1 = .run ∨ (r.1 = .finish ∧ r.2.1 = 0)) →
    ((Compress.run level 0 input requests).take k).getLast?.map Step.status = some .streamEnd →
    compress level (input.extract 0 (used ((Compress.run level 0 input requests).take k))) =
      .ok (output ((Compress.run level 0 input requests).take k)) := by
  intro level input requests k hreq hk
  by_cases hl : 1 ≤ level ∧ level ≤ 9
  swap
  · exfalso
    obtain ⟨x, hx, hxs⟩ := Option.map_eq_some_iff.1 hk
    have := status_of_bad_level level hl input requests x
      (List.mem_of_mem_take (List.mem_of_getLast? hx))
    rw [this] at hxs
    cases hxs
  obtain ⟨a, steps, e, hrun, he, hspec⟩ := run_spec level hl input requests hreq
  rw [hrun] at hk ⊢
  cases k with
  | zero => simp at hk
  | succ j =>
    rw [List.take_succ_cons] at hk ⊢
    by_cases hj0 : j = 0
    · subst hj0
      simp at hk
    · by_cases hjl : j ≤ steps.length
      · rw [List.take_append_of_le_length hjl] at hk ⊢
        have hne : steps.take j ≠ [] := by
          intro h
          have := congrArg List.length h
          simp only [List.length_take, List.length_nil] at this
          omega
        cases hg : (steps.take j).getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.1 hg) hne
        | some y =>
          rw [List.getLast?_cons, hg] at hk
          simp only [Option.getD_some, Option.map_some] at hk
          have hspec' := hspec j (by omega) hjl (by rw [hg]; exact hk)
          have hu : used ({ status := .ok, allocs := a.live } :: steps.take j) =
              used (steps.take j) := by simp [used]
          have ho : output ({ status := .ok, allocs := a.live } :: steps.take j) =
              output (steps.take j) := by simp [output]
          rw [hu, ho, extract_zero]
          unfold Bzip2.Oracle.compress
          rw [ite_eq_right (by simp; omega), hspec']
      · rw [List.take_of_length_le (by simp; omega), ← List.cons_append,
          List.getLast?_concat] at hk
        simp [he] at hk

end Bzip2.Proofs.StreamInvariance.RunChunks
