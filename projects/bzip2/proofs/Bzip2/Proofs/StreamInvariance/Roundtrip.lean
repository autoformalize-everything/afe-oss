import Batteries.Tactic.OpenPrivate
import Bzip2.Oracle.Stream.Compress
import Bzip2.Proofs.StreamInvariance.Closing
import Bzip2.Proofs.StreamInvariance.Roundtrip.Calls

/-!
# Stream invariance: whatever the calls, a compressed stream decompresses to what it consumed

The resumable compressor (`Bzip2.Oracle.Stream.Compress`) closes a block as soon as it is full,
and on `BZ_FLUSH` and `BZ_FINISH` when all the input promised has been taken; it keeps the bits of
the last write of each closing until the next. Whatever the calls, the bytes it has reported when a
call returns `BZ_STREAM_END` are the bits of the header, the blocks it closed and the trailer, and
those blocks decode (run-length stage, `Bzip2.Proofs.Rle.Split`) to the input it has consumed:
`Closing.closeBlock_spec` for each closing, and `BlockBits.decompressStream_stream` for the
whole stream.

The proof is an induction over the calls. `Roundtrip.Step.step_spec` says that one call keeps the
invariant `Roundtrip.Inv.SInv` for the input consumed and the bytes reported, and that a call that
returns `BZ_STREAM_END` leaves a finished stream with everything copied out. `Roundtrip.Calls`
puts the calls of `Compress.run` after Init together (`Calls.calls_good`): every prefix of them is
`Calls.Good`, which says that a prefix whose last call returned `BZ_STREAM_END` reported a stream
that decompresses to the input it consumed (`Inv.decompressStream_of_fin`). Here, Init
(`init_eq`) either makes the state `Inv.sInv_init` describes or refuses the call and then no call
ends a stream; the reports of Init and of End around the calls change neither the bytes reported
nor the input consumed (`good_wrap`).
-/

open private allocate from Bzip2.Oracle.Stream.Compress

namespace Bzip2.Proofs.StreamInvariance.Roundtrip

open Bzip2.Oracle Bzip2.Oracle.Stream Bzip2.Oracle.Stream.Compress
  Bzip2.Proofs.StreamInvariance.Roundtrip.Inv Bzip2.Proofs.StreamInvariance.Roundtrip.Calls

/-- Init with an allocator that never fails: it refuses a level or a work factor out of range
(`bzlib.c:159-162`), and otherwise makes the state of the level and the work factor, 30 for 0
(`bzlib.c:164`). -/
theorem init_eq (level workFactor : Nat) :
    Compress.init level workFactor { failIn := none } =
      if level < 1 || 9 < level || 250 < workFactor then
        (.paramError, none, { failIn := none })
      else
        (.ok, some { level := level, workFactor := if workFactor == 0 then 30 else workFactor },
          { live := 4, failIn := none }) := by
  unfold Compress.init
  split
  · rfl
  · simp [allocate, Alloc.take]

/-- No call of the calls in `L` returned `BZ_STREAM_END`: the calls are good. -/
theorem good_of_status {input : ByteArray} {L : List Step}
    (h : ∀ x ∈ L, x.status ≠ .streamEnd) : Good input L := by
  intro hlast
  cases hL : L.getLast? with
  | none => rw [hL] at hlast; exact absurd hlast (by simp)
  | some x =>
    rw [hL] at hlast
    exact absurd (Option.some.inj hlast) (h x (List.mem_of_getLast? hL))

/-- Init's report, which consumed and reported nothing and did not end the stream, in front of
good calls is good. -/
theorem good_cons {input : ByteArray} {opened : Step} (hop : opened.status ≠ .streamEnd)
    (hopc : opened.consumed = 0) (hopp : opened.produced = .empty) {L : List Step}
    (h : Good input L) : Good input (opened :: L) := by
  intro hlast
  rw [List.getLast?_cons, Option.map_some, Option.some.injEq] at hlast
  cases hL : L.getLast? with
  | none => rw [hL] at hlast; exact absurd hlast hop
  | some x =>
    rw [hL] at hlast
    have hdec := h (by rw [hL]; exact congrArg some hlast)
    have hempty : ByteArray.empty ++ ByteArray.empty = ByteArray.empty := by
      apply ByteArray.ext
      simp
    have ho : output (opened :: L) = output L := by
      simp only [output, List.foldl_cons, hopp, hempty]
    have hu : used (opened :: L) = used L := by simp [used, hopc]
    rw [ho, hu]
    exact hdec

/-- The calls of `run` with the report of Init in front and the report of End behind. -/
theorem good_wrap {input : ByteArray} {opened final : Step} (hop : opened.status ≠ .streamEnd)
    (hopc : opened.consumed = 0) (hopp : opened.produced = .empty)
    (hfin : final.status ≠ .streamEnd) {L : List Step} (h : ∀ j, Good input (L.take j))
    (k : Nat) : Good input ((opened :: L ++ [final]).take k) := by
  cases k with
  | zero => intro h'; simp at h'
  | succ k =>
    rw [List.cons_append, List.take_succ_cons]
    by_cases hk : k ≤ L.length
    · rw [List.take_append_of_le_length hk]
      exact good_cons hop hopc hopp (h k)
    · have hlen : (L ++ [final]).length ≤ k := by
        simp only [List.length_append, List.length_singleton]
        omega
      rw [List.take_of_length_le hlen]
      intro hlast
      rw [List.getLast?_cons, Option.map_some, Option.some.injEq, List.getLast?_concat] at hlast
      exact absurd hlast hfin

/-- Whatever the calls, a compressed stream that reaches `BZ_STREAM_END` decompresses to the
bytes it consumed, and is exactly one stream. -/
theorem compress_roundtrip : ∀ (level workFactor : Nat) (input : ByteArray)
    (requests : List (Action × Nat × Nat)) (k : Nat),
    ((Compress.run level workFactor input requests).take k).getLast?.map Step.status =
      some .streamEnd →
    decompressStream (output ((Compress.run level workFactor input requests).take k)) =
      .ok (input.extract 0 (used ((Compress.run level workFactor input requests).take k)),
        (output ((Compress.run level workFactor input requests).take k)).size) := by
  intro level workFactor input requests k
  show Good input ((Compress.run level workFactor input requests).take k)
  unfold Compress.run
  rw [init_eq]
  by_cases hp : (level < 1 || 9 < level || 250 < workFactor) = true
  · simp only [hp, ↓reduceIte]
    apply good_of_status
    intro x hx
    have hx := List.mem_of_mem_take hx
    simp only [List.mem_cons, List.mem_append, List.mem_map] at hx
    rcases hx with (rfl | ⟨_, _, rfl⟩) | rfl | h
    · decide
    · decide
    · decide
    · exact absurd h List.not_mem_nil
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hp
    have hl : 1 ≤ level ∧ level ≤ 9 := by omega
    have hgood := calls_good (wf := if (workFactor == 0) = true then 30 else workFactor)
      (lv := level) input requests 0 { level := level, workFactor := if (workFactor == 0) = true
        then 30 else workFactor } { live := 4 } #[] [] false
      (sInv_init level _ hl) (fun _ => by
        have h0 : 0 < Bzip2.Oracle.Compress.Blocks.nblockMax level := by
          unfold Bzip2.Oracle.Compress.Blocks.nblockMax
          omega
        exact h0) rfl (Nat.zero_le _)
      (fun j => good_of_status (by simp))
    exact good_wrap (by decide) rfl rfl (by simp) hgood k

end Bzip2.Proofs.StreamInvariance.Roundtrip
