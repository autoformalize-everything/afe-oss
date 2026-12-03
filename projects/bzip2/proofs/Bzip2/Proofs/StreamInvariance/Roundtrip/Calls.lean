import Batteries.Tactic.OpenPrivate
import Bzip2.Proofs.StreamInvariance.Roundtrip.Step

/-!
# Stream invariance, roundtrip: the calls of `Compress.run`

`calls_good`: the calls `Compress.run` makes after Init (`Stream.Compress.calls`, one
`BZ2_bzCompress` per request, `bzlib.c:407-464`) keep the invariant `Inv.SInv` for the input
consumed (`input.data.toList.take pos`) and the bytes reported (`output steps`), by induction
over the requests with `Step.step_spec` for each call; so a prefix of the calls whose last call
returned `BZ_STREAM_END` reported a stream that decompresses to the input it consumed
(`good_end`, with `Inv.decompressStream_of_fin`).
-/

open private calls from Bzip2.Oracle.Stream.Compress

namespace Bzip2.Proofs.StreamInvariance.Roundtrip.Calls

open Bzip2.Oracle Bzip2.Oracle.Stream Bzip2.Oracle.Compress Bzip2.Oracle.Stream.Compress
  Bzip2.Proofs.StreamInvariance.Roundtrip.Inv Bzip2.Proofs.StreamInvariance.Roundtrip.Step

/-! ### What the calls reported and consumed -/

/-- The bytes `output` collects are those of the reports, in order. -/
theorem output_data (L : List Step) :
    (output L).data.toList = L.flatMap (fun s => s.produced.data.toList) := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L r ih =>
    simp only [output, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    simp [ByteArray.data_append, List.flatMap_append, ih]

/-- The reports of calls, one more call after them. -/
theorem output_append (L : List Step) (r : Step) :
    output (L ++ [r]) = output L ++ r.produced := by
  simp [output, List.foldl_append]

/-- The input consumed by calls, one more call after them. -/
theorem used_append (L : List Step) (r : Step) : used (L ++ [r]) = used L + r.consumed := by
  simp [used]

/-- The first `e` bytes of a byte array, as the list of its first `e` bytes. -/
theorem extract_zero (input : ByteArray) (e : Nat) :
    input.extract 0 e = ByteArray.mk (input.data.toList.take e).toArray := by
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  apply Array.ext'
  simp [Array.toList_extract, List.extract_eq_take_drop]

/-- The bytes of a call's input that it consumed, after those the calls before it consumed. -/
theorem take_slice (input : ByteArray) (pos k c : Nat)
    (hc : c ≤ (input.extract pos (pos + k)).size) :
    input.data.toList.take pos ++ (input.extract pos (pos + k)).data.toList.take c =
      input.data.toList.take (pos + c) := by
  have hck : c ≤ k := by
    rw [ByteArray.size_extract] at hc
    omega
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
    Nat.add_sub_cancel_left, List.take_take, Nat.min_eq_left hck, List.take_add]

/-- The size of the input of a call. -/
theorem size_slice (input : ByteArray) (pos a : Nat) (hpos : pos ≤ input.size) :
    (input.extract pos (pos + min a (input.size - pos))).size = min a (input.size - pos) := by
  rw [ByteArray.size_extract]
  omega

/-! ### A prefix of the calls -/

/-- A prefix of the calls is good for `input` when, if its last call returned `BZ_STREAM_END`,
what the prefix reported decompresses to the bytes it consumed, as exactly one stream. -/
def Good (input : ByteArray) (L : List Step) : Prop :=
  L.getLast?.map Step.status = some .streamEnd →
    decompressStream (output L) = .ok (input.extract 0 (used L), (output L).size)

/-- The call `r` after the calls `steps` leaves the invariant for the input consumed and the
bytes reported, and ends the stream with all copied out if it returns `BZ_STREAM_END`: the calls
are good. -/
theorem good_end {wf lv : Nat} {input : ByteArray} {steps : List Step} {r : Step} {s : State}
    {bs : List Blocks.Block} {fin : Bool}
    (h : SInv wf lv s bs (input.data.toList.take (used steps + r.consumed))
      ((output steps).data.toList ++ r.produced.data.toList) fin)
    (hend : r.status = .streamEnd → fin = true ∧ pend s = []) : Good input (steps ++ [r]) := by
  intro hlast
  rw [List.getLast?_concat, Option.map_some, Option.some.injEq] at hlast
  obtain ⟨rfl, hpend⟩ := hend hlast
  have hdec := decompressStream_of_fin wf lv s bs _ _ h hpend
  have hout : output (steps ++ [r]) =
      ByteArray.mk ((output steps).data.toList ++ r.produced.data.toList).toArray := by
    rw [output_append]
    apply ByteArray.ext
    apply Array.ext'
    simp only [ByteArray.data_append, Array.toList_append]
  have hsz : (ByteArray.mk ((output steps).data.toList ++ r.produced.data.toList).toArray).size =
      ((output steps).data.toList ++ r.produced.data.toList).length :=
    List.size_toArray
  rw [hout, used_append, extract_zero, hdec, hsz]

/-! ### The calls -/

/-- The calls `Compress.run` makes after Init keep the invariant, for the input consumed and the
bytes reported, and every prefix of the calls they make is good: by induction over the requests,
with `step_spec` for the call of each. The calls so far are `steps`; the next call's input starts
at `pos`, the input consumed so far. -/
theorem calls_good {wf lv : Nat} (input : ByteArray) :
    ∀ (rest : List (Action × Nat × Nat)) (pos : Nat) (s : State) (alloc : Alloc)
      (steps : Array Step) (bs : List Blocks.Block) (fin : Bool),
      SInv wf lv s bs (input.data.toList.take pos) (output steps.toList).data.toList fin →
      (s.outputting = false → s.rl.block.size < Blocks.nblockMax lv) →
      pos = used steps.toList → pos ≤ input.size →
      (∀ j, Good input (steps.toList.take j)) →
      ∀ j, Good input ((calls input rest pos s alloc steps).1.toList.take j) := by
  intro rest
  induction rest with
  | nil =>
    intro pos s alloc steps bs fin hs hnf hpos hle hgood
    simpa [calls] using hgood
  | cons x rest ih =>
    intro pos s alloc steps bs fin hs hnf hpos hle hgood
    obtain ⟨action, availIn, availOut⟩ := x
    simp only [calls]
    have hco := step_spec hs hnf action
      (input.extract pos (pos + min availIn (input.size - pos))) availOut alloc
    rcases hres : step s action (input.extract pos (pos + min availIn (input.size - pos)))
      availOut alloc with ⟨r, s', alloc'⟩
    rw [hres] at hco
    simp only at hco ⊢
    obtain ⟨hcons, bs', fin', hs', hnf', hend⟩ := hco
    have hcons' : r.consumed ≤ min availIn (input.size - pos) := by
      have h := hcons
      rwa [size_slice input pos availIn hle] at h
    have hP := take_slice input pos (min availIn (input.size - pos)) r.consumed
      (by rw [size_slice input pos availIn hle]; exact hcons')
    have hO : (output (steps.push r).toList).data.toList =
        (output steps.toList).data.toList ++ r.produced.data.toList := by
      rw [Array.toList_push, output_append, ByteArray.data_append, Array.toList_append]
    have hs'' : SInv wf lv s' bs' (input.data.toList.take (used steps.toList + r.consumed))
        ((output steps.toList).data.toList ++ r.produced.data.toList) fin' := by
      rw [← hpos, ← hP]
      exact hs'
    have hend' := good_end (input := input) hs'' hend
    refine ih (pos + r.consumed) s' alloc' (steps.push r) bs' fin' ?_ hnf' ?_ ?_ ?_
    · rw [hO, ← hP]
      exact hs'
    · rw [Array.toList_push, used_append, hpos]
    · omega
    · intro j
      rw [Array.toList_push]
      by_cases hj : j ≤ steps.toList.length
      · rw [List.take_append_of_le_length hj]
        exact hgood j
      · have hlen : (steps.toList ++ [r]).length ≤ j := by
          simp only [List.length_append, List.length_singleton]
          omega
        rw [List.take_of_length_le hlen]
        exact hend'

end Bzip2.Proofs.StreamInvariance.Roundtrip.Calls
