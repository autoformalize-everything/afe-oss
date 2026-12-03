import Bzip2.Proofs.StreamInvariance.RunChunks.Step
import Bzip2.Proofs.Rle.Private

/-!
# Stream invariance, `BZ_RUN` then `BZ_FINISH`: the calls of a driver

`Compress.run` makes one `BZ2_bzCompress` per request, the input cut as the request asks and
`next_in` after what the calls before consumed (`calls`, private in the oracle). `calls_spec`
says that after any call that returns `BZ_STREAM_END`, the bytes the calls up to it reported are
`Compress.Stream.compress` of the bytes they consumed, from any state between calls (`Step.G`)
and requests that are `BZ_RUN`s and `BZ_FINISH`s with no input: it applies `Step.step_g` to each
call, and a call's window `input.extract pos (pos + min availIn (input.size - pos))` is cut at
the position the calls before reached (`extract_take`).

The C code is `BZ2_bzCompressInit` (`bzlib.c:148-211`) for the state the calls start from, and
`BZ2_bzCompress` (`bzlib.c:407-464`) for each call (`Step`).
-/

namespace Bzip2.Proofs.StreamInvariance.RunChunks.Calls

open Bzip2.Oracle Bzip2.Oracle.Stream Bzip2.Oracle.Stream.Compress Bzip2.Proofs.Rle.Private
  Bzip2.Proofs.StreamInvariance.RunChunks.Step

/-- `calls` of `Compress.run`, which is private in the oracle. -/
local macro "ocalls" : term => `(oraclePrivate% Bzip2.Oracle.Stream.Compress.calls)

/-- The bytes of a call's window that it took, after those taken before. -/
theorem extract_take (input : ByteArray) (pos n c : Nat) (hc : c ≤ n) :
    input.data.toList.take pos ++ ((input.extract pos (pos + n)).data.toList.take c) =
      input.data.toList.take (pos + c) := by
  simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  rw [show pos + n - pos = n by omega, List.take_take, Nat.min_eq_left hc, ← List.take_add]

/-- The size of a call's window. -/
theorem size_extract_window (input : ByteArray) (pos availIn : Nat) (hpos : pos ≤ input.size) :
    (input.extract pos (pos + min availIn (input.size - pos))).size =
      min availIn (input.size - pos) := by
  simp only [ByteArray.size_extract]
  omega

/-- The input consumed by the steps so far, with one more step. -/
theorem used_append_one (steps : List Step) (r : Step) :
    used (steps ++ [r]) = used steps + r.consumed := by
  simp [used]

/-- The output of the steps so far, with one more step. -/
theorem output_append_one (steps : List Step) (r : Step) :
    output (steps ++ [r]) = output steps ++ r.produced := by
  simp [output, List.foldl_append]

/-- The calls only add steps. -/
theorem calls_extends (input : ByteArray) : ∀ (requests : List (Action × Nat × Nat))
    (pos : Nat) (s : State) (alloc : Alloc) (steps : Array Step),
    ∃ extra : List Step, (ocalls input requests pos s alloc steps).1.toList = steps.toList ++ extra
  | [], pos, s, alloc, steps => ⟨[], by
    rw [oraclePrivate% Bzip2.Oracle.Stream.Compress.calls.eq_1]
    simp⟩
  | (action, availIn, availOut) :: rest, pos, s, alloc, steps => by
    rw [oraclePrivate% Bzip2.Oracle.Stream.Compress.calls.eq_2]
    rcases hx : step s action (input.extract pos (pos + min availIn (input.size - pos)))
      availOut alloc with ⟨r, s₁, a₁⟩
    simp only
    obtain ⟨e, he⟩ := calls_extends input rest (pos + r.consumed) s₁ a₁ (steps.push r)
    exact ⟨r :: e, by rw [he]; simp⟩

/-- After any call that returns `BZ_STREAM_END`, the bytes the calls up to it reported are
`Compress.Stream.compress` of the bytes they consumed: `calls` from a state between calls, for
`BZ_RUN` requests and `BZ_FINISH` requests with no input (`steps` are the steps before, `j` counts
the steps up to the one that returns `BZ_STREAM_END`). -/
theorem calls_spec {level : Nat} (input : ByteArray) (requests : List (Action × Nat × Nat)) :
    (∀ r ∈ requests, r.1 = .run ∨ (r.1 = .finish ∧ r.2.1 = 0)) →
    ∀ (pos : Nat) (s : State) (alloc : Alloc) (steps : Array Step) (O : ByteArray),
      pos ≤ input.size → G level s (input.data.toList.take pos) O →
      used steps.toList = pos → output steps.toList = O →
      ∀ j, steps.size < j → j ≤ (ocalls input requests pos s alloc steps).1.size →
        ((ocalls input requests pos s alloc steps).1.toList.take j).getLast?.map Step.status =
            some .streamEnd →
          Compress.Stream.compress level
              ⟨⟨input.data.toList.take
                (used ((ocalls input requests pos s alloc steps).1.toList.take j))⟩⟩ =
            output ((ocalls input requests pos s alloc steps).1.toList.take j) := by
  induction requests with
  | nil =>
    intro _ pos s alloc steps O _ _ _ _ j hj hj'
    rw [oraclePrivate% Bzip2.Oracle.Stream.Compress.calls.eq_1] at hj'
    dsimp only at hj'
    omega
  | cons q rest ih =>
    obtain ⟨action, availIn, availOut⟩ := q
    intro hreq pos s alloc steps O hpos hG hu ho j hj hj' hlast
    have hwin := size_extract_window input pos availIn hpos
    have hact : action = .run ∨ (action = .finish ∧
        (input.extract pos (pos + min availIn (input.size - pos))).size = 0) := by
      rcases hreq (action, availIn, availOut) (List.mem_cons_self ..) with h | ⟨h1, h2⟩
      · exact Or.inl h
      · refine Or.inr ⟨h1, ?_⟩
        rw [hwin]
        simp only at h2
        omega
    rcases hx : step s action (input.extract pos (pos + min availIn (input.size - pos)))
      availOut alloc with ⟨r, s₁, a₁⟩
    have key : ocalls input ((action, availIn, availOut) :: rest) pos s alloc steps =
        ocalls input rest (pos + r.consumed) s₁ a₁ (steps.push r) := by
      rw [oraclePrivate% Bzip2.Oracle.Stream.Compress.calls.eq_2, hx]
    rw [key] at hj' hlast ⊢
    obtain ⟨hc1, hG1, hend⟩ := step_g hG hact availOut alloc r s₁ a₁ hx
    have hc1' : r.consumed ≤ min availIn (input.size - pos) := by omega
    have hP := extract_take input pos (min availIn (input.size - pos)) r.consumed hc1'
    rw [hP] at hG1 hend
    by_cases hj1 : j = steps.size + 1
    · subst hj1
      obtain ⟨e, he⟩ := calls_extends input rest (pos + r.consumed) s₁ a₁ (steps.push r)
      rw [he] at hlast ⊢
      have hlen : (steps.push r).toList.length = steps.size + 1 := by simp
      rw [List.take_left' hlen] at hlast ⊢
      simp only [Array.toList_push, List.getLast?_concat, Option.map_some, Option.some.injEq]
        at hlast
      rw [Array.toList_push, used_append_one, output_append_one, hu, ho]
      exact (hend hlast).symm
    · refine ih (fun q hq => hreq q (List.mem_cons_of_mem _ hq)) (pos + r.consumed) s₁ a₁
        (steps.push r) (O ++ r.produced) (by omega) hG1 ?_ ?_ j (by simp; omega) hj' hlast
      · rw [Array.toList_push, used_append_one, hu]
      · rw [Array.toList_push, output_append_one, ho]

/-- `BZ2_bzCompressInit` with a level of 1 to 9 and the work factor 0 succeeds, with the work
factor 30 (`bzlib.c:159-164`, `bzlib.c:189-209`) when no allocation fails. -/
theorem init_ok (level : Nat) (hl : 1 ≤ level ∧ level ≤ 9) :
    ∃ a, init level 0 { failIn := none } =
      (.ok, some ({ level, workFactor := 30 } : State), a) := by
  refine ⟨{ live := 4 }, ?_⟩
  unfold init
  rw [ite_eq_right (by simp; omega)]
  rfl

/-- The steps of `Compress.run` after a successful Init: Init's, those of the calls, End's. -/
theorem run_eq (level : Nat) (input : ByteArray) (requests : List (Action × Nat × Nat))
    (s : State) (a : Alloc) (hinit : init level 0 { failIn := none } = (.ok, some s, a)) :
    Compress.run level 0 input requests =
      { status := .ok, allocs := a.live } ::
        ((ocalls input requests 0 s a #[]).1.toList ++
          [{ status := .ok, allocs := (close (ocalls input requests 0 s a #[]).2.1
            (ocalls input requests 0 s a #[]).2.2).live }]) := by
  unfold Compress.run
  rw [hinit]
  rfl

/-- An extract from the start is the bytes before it. -/
theorem extract_zero (input : ByteArray) (u : Nat) :
    input.extract 0 u = ⟨⟨input.data.toList.take u⟩⟩ := by
  apply ByteArray.ext
  apply Array.toList_inj.1
  simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
    List.drop_zero, Nat.sub_zero]

/-- The steps of `Compress.run` for a level of 1 to 9 and the work factor 0, `BZ_RUN` requests and
`BZ_FINISH` requests with no input: Init's step, those of the calls, End's; and after any call up
to one that returns `BZ_STREAM_END`, what the calls reported is `Compress.Stream.compress` of the
bytes they consumed. -/
theorem run_spec (level : Nat) (hl : 1 ≤ level ∧ level ≤ 9) (input : ByteArray)
    (requests : List (Action × Nat × Nat))
    (hreq : ∀ r ∈ requests, r.1 = .run ∨ (r.1 = .finish ∧ r.2.1 = 0)) :
    ∃ (a : Alloc) (steps : List Step) (e : Step),
      Compress.run level 0 input requests =
        { status := .ok, allocs := a.live } :: (steps ++ [e]) ∧ e.status = .ok ∧
      ∀ j, 0 < j → j ≤ steps.length → (steps.take j).getLast?.map Step.status = some .streamEnd →
        Compress.Stream.compress level ⟨⟨input.data.toList.take (used (steps.take j))⟩⟩ =
          output (steps.take j) := by
  obtain ⟨a, hinit⟩ := init_ok level hl
  refine ⟨a, (ocalls input requests 0 { level, workFactor := 30 } a #[]).1.toList,
    { status := .ok, allocs :=
      (close (ocalls input requests 0 { level, workFactor := 30 } a #[]).2.1
        (ocalls input requests 0 { level, workFactor := 30 } a #[]).2.2).live },
    run_eq level input requests _ a hinit, rfl, ?_⟩
  intro j hj hjl hlast
  exact calls_spec input requests hreq 0 _ a #[] .empty (Nat.zero_le _)
    (Or.inl ⟨rfl, Core.core_init level hl⟩) rfl rfl j hj (by simpa using hjl) hlast

end Bzip2.Proofs.StreamInvariance.RunChunks.Calls
