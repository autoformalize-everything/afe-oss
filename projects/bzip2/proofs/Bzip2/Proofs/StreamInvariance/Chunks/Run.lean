import Bzip2.Proofs.StreamInvariance.Chunks.Call

/-!
# Stream invariance: the calls of a run against the decompressor that has all the input

`Decompress.run` makes one `Decompress.stepAt` per request (`Decompress.runFrom`), between the
step of `Init` and the one of `End`, and stops making them after `BZ_DATA_ERROR`,
`BZ_DATA_ERROR_MAGIC` or `BZ_MEM_ERROR`. `steps_go` goes through the requests from the last to the
first, with `Call.call_sim` for each call: if the last of the first `k` steps of the calls from a
decompressor `c` ends the stream, every decompressor `w` that has all the input and that `c` is
related to (`Relation.Rel`) ends it with the bytes of those steps, at the byte they consumed up
to. The step that ends the stream is also the first that does: after it the decompressor is idle,
and every call is `BZ_SEQUENCE_ERROR`; after a call that stops decompression the later steps
repeat its status.
-/

namespace Bzip2.Proofs.StreamInvariance.Chunks.Run

open Bzip2.Oracle Bzip2.Oracle.Stream Bzip2.Oracle.Stream.Decompress
  Bzip2.Proofs.StreamInvariance.Resume Bzip2.Proofs.StreamInvariance.Whole
  Bzip2.Proofs.StreamInvariance.Chunks.Relation Bzip2.Proofs.StreamInvariance.Chunks.Call

/-! ### The steps of a run -/

/-- The steps that `Decompress.runFrom` has collected stay as they are, at the end. -/
theorem runFrom_acc (input : ByteArray) (requests : List (Nat × Nat)) :
    ∀ (s : State) (a : Alloc) (pos : Nat) (stopped : Option Status) (acc : List Step),
      runFrom input s a pos stopped acc requests =
        runFrom input s a pos stopped [] requests ++ acc := by
  induction requests with
  | nil => intro s a pos stopped acc; simp [runFrom]
  | cons r rest ih =>
    obtain ⟨availIn, availOut⟩ := r
    intro s a pos stopped acc
    cases stopped with
    | some status =>
      simp only [runFrom]
      rw [ih _ _ _ _ ({ status, allocs := a.live } :: acc),
        ih _ _ _ _ [({ status, allocs := a.live } : Step)]]
      simp
    | none =>
      rcases hst : stepAt s input pos (min availIn (input.size - pos)) availOut a with
        ⟨st, c₂, a₂⟩
      simp only [runFrom, hst]
      rw [ih _ _ _ _ (st :: acc), ih _ _ _ _ [st]]
      simp

/-- The steps of the calls from a decompressor that is to be called, in order: the step of the
first request, and the steps of the rest from the decompressor it leaves. -/
theorem steps_cons {input : ByteArray} {c : State} {a : Alloc} {pos availIn availOut : Nat}
    {rest : List (Nat × Nat)} {st : Step} {c₂ : State} {a₂ : Alloc}
    (hst : stepAt c input pos (min availIn (input.size - pos)) availOut a = (st, c₂, a₂)) :
    (runFrom input c a pos none [] ((availIn, availOut) :: rest)).reverse =
      st :: (runFrom input c₂ a₂ (pos + st.consumed)
        (if st.status.stopsDecompress then some st.status else none) [] rest).reverse := by
  simp only [runFrom, hst]
  rw [runFrom_acc _ _ _ _ _ _ [st]]
  simp

/-- After a call that stops decompression, no step reports `BZ_STREAM_END`: the later requests
repeat its status. -/
theorem runFrom_stopped_ne (input : ByteArray) {status : Status} (hs : status ≠ .streamEnd) :
    ∀ (requests : List (Nat × Nat)) (s : State) (a : Alloc) (pos : Nat) (acc : List Step),
      (∀ x ∈ acc, x.status ≠ .streamEnd) →
        ∀ x ∈ runFrom input s a pos (some status) acc requests, x.status ≠ .streamEnd := by
  intro requests
  induction requests with
  | nil =>
    intro s a pos acc hacc x hx
    simp only [runFrom, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp
    · exact hacc x hx
  | cons r rest ih =>
    obtain ⟨availIn, availOut⟩ := r
    intro s a pos acc hacc x hx
    simp only [runFrom] at hx
    refine ih s a pos _ ?_ x hx
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hs
    · exact hacc y hy

/-- A call on an idle decompressor is `BZ_SEQUENCE_ERROR`, and leaves it idle. -/
theorem stepAt_idle {s : State} (hs : s.stage = .idle) {buf : ByteArray}
    {start avail availOut : Nat} {a : Alloc} {st : Step} {s₂ : State} {a₂ : Alloc}
    (h : stepAt s buf start avail availOut a = (st, s₂, a₂)) :
    st.status = .sequenceError ∧ s₂.stage = .idle := by
  obtain ⟨stage, parser, out, cc⟩ := s
  simp only at hs
  subst hs
  simp only [stepAt, loop, tsub_self, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, -⟩ := h
  exact ⟨rfl, rfl⟩

/-- After a call that ends the stream, no step reports `BZ_STREAM_END`: the decompressor is idle,
and every call on it is `BZ_SEQUENCE_ERROR`. -/
theorem runFrom_idle_ne (input : ByteArray) :
    ∀ (requests : List (Nat × Nat)) (s : State) (a : Alloc) (pos : Nat) (acc : List Step),
      s.stage = .idle → (∀ x ∈ acc, x.status ≠ .streamEnd) →
        ∀ x ∈ runFrom input s a pos none acc requests, x.status ≠ .streamEnd := by
  intro requests
  induction requests with
  | nil =>
    intro s a pos acc _ hacc x hx
    simp only [runFrom, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp
    · exact hacc x hx
  | cons r rest ih =>
    obtain ⟨availIn, availOut⟩ := r
    intro s a pos acc hs hacc x hx
    rcases hst : stepAt s input pos (min availIn (input.size - pos)) availOut a with
      ⟨st, c₂, a₂⟩
    obtain ⟨hst1, hst2⟩ := stepAt_idle hs hst
    simp only [runFrom, hst, hst1] at hx
    refine ih c₂ a₂ _ _ hst2 ?_ x hx
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · simp [hst1]
    · exact hacc y hy

/-! ### The bytes of a list of steps -/

/-- What the steps report is what the first reports and then what the rest report. -/
theorem output_cons (st : Step) (l : List Step) : output (st :: l) = st.produced ++ output l := by
  have key : ∀ (l : List Step) (init : ByteArray),
      l.foldl (fun acc s => acc ++ s.produced) init =
        init ++ l.foldl (fun acc s => acc ++ s.produced) ByteArray.empty := by
    intro l
    induction l with
    | nil => intro init; simp [ByteArray.append_empty]
    | cons x l ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih, ih (ByteArray.empty ++ x.produced), ByteArray.empty_append, ByteArray.append_assoc]
  simp only [output, List.foldl_cons, ByteArray.empty_append]
  exact key l st.produced

/-- The input the steps consume is what the first consumes and then what the rest consume. -/
theorem used_cons (st : Step) (l : List Step) : used (st :: l) = st.consumed + used l := by
  simp [used]

/-! ### Which of the steps ends the stream -/

/-- If the last of the first `k` steps of `st :: l` ends the stream, it is either the first, with
none of the others taken, or the last of the first `k - 1` steps of `l`. -/
theorem last_cons {st : Step} {l : List Step} {k : Nat}
    (h : ((st :: l).take k).getLast?.map Step.status = some .streamEnd) :
    ∃ k', k = k' + 1 ∧
      ((l.take k' = [] ∧ st.status = .streamEnd) ∨
        (l.take k' ≠ [] ∧ (l.take k').getLast?.map Step.status = some .streamEnd)) := by
  cases k with
  | zero => simp at h
  | succ k' =>
    refine ⟨k', rfl, ?_⟩
    rw [List.take_succ_cons] at h
    cases hl : l.take k' with
    | nil =>
      rw [hl] at h
      exact Or.inl ⟨rfl, by simpa using h⟩
    | cons x xs =>
      rw [hl, List.getLast?_cons_cons] at h
      exact Or.inr ⟨by simp, h⟩

/-- An element of the first `k` steps is one of the steps. -/
theorem mem_of_last {l : List Step} {k : Nat}
    (h : (l.take k).getLast?.map Step.status = some .streamEnd) :
    ∃ y ∈ l, y.status = .streamEnd := by
  obtain ⟨y, hy, hs⟩ := Option.map_eq_some_iff.1 h
  exact ⟨y, List.mem_of_mem_take (List.mem_of_getLast? hy), hs⟩

/-! ### The induction over the requests -/

/-- If the last of the first `k` steps of the calls from `c` ends the stream, then every
decompressor `w` that has all the input and that `c` is related to ends it with the bytes of
those steps, at the byte they consumed up to. -/
theorem steps_go (input : ByteArray) :
    ∀ (requests : List (Nat × Nat)) (c : State) (a : Alloc) (pos k : Nat) (w : State),
      Rel input pos c w → pos ≤ input.size → a.failIn = none →
      ((runFrom input c a pos none [] requests).reverse.take k).getLast?.map Step.status =
        some .streamEnd →
      Fut w (output ((runFrom input c a pos none [] requests).reverse.take k))
        (pos + used ((runFrom input c a pos none [] requests).reverse.take k)) := by
  intro requests
  induction requests with
  | nil =>
    intro c a pos k w _ _ _ h
    exfalso
    obtain ⟨y, hy, hys⟩ := mem_of_last h
    simp only [runFrom, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.mem_singleton] at hy
    subst hy
    simp at hys
  | cons r rest ih =>
    obtain ⟨availIn, availOut⟩ := r
    intro c a pos k w hrel hpos ha h
    rcases hst : stepAt c input pos (min availIn (input.size - pos)) availOut a with
      ⟨st, c₂, a₂⟩
    obtain ⟨hp, ha₂, hidle, hse, hok⟩ := call_sim hrel hpos (Nat.min_le_right _ _) ha hst
    rw [steps_cons hst] at h ⊢
    obtain ⟨k', rfl, hk⟩ := last_cons h
    rcases hk with ⟨hL, hst'⟩ | ⟨-, hk'⟩
    · -- the first call ends the stream
      have e1 : output [st] = st.produced := by simp [output, ByteArray.empty_append]
      have e2 : used [st] = st.consumed := by simp [used]
      rw [List.take_succ_cons, hL, e1, e2]
      exact hse hst'
    · -- a later call ends the stream, so this one does not
      obtain ⟨y, hy, hys⟩ := mem_of_last hk'
      have hne : st.status ≠ .streamEnd := by
        intro hs
        simp only [hs, Status.stopsDecompress, Bool.false_eq_true, ite_false, List.mem_reverse]
          at hy
        exact runFrom_idle_ne input rest c₂ a₂ _ [] (hidle hs) (by simp) y hy hys
      have hstop : st.status.stopsDecompress = false := by
        by_contra hcon
        have hcon' : st.status.stopsDecompress = true := by simpa using hcon
        simp only [hcon', ite_true, List.mem_reverse] at hy
        exact runFrom_stopped_ne input hne rest c₂ a₂ _ [] (by simp) y hy hys
      have hif : (if st.status.stopsDecompress then some st.status else none) = none := by
        simp [hstop]
      rw [hif] at hk' ⊢
      rw [List.take_succ_cons, output_cons, used_cons, ← Nat.add_assoc]
      exact hok hne hstop _ _ (fun w₂ hw₂ => ih c₂ a₂ _ k' w₂ hw₂ hp ha₂ hk')

/-! ### The start of a run -/

/-- A run is the step of `Init`, the steps of the calls from the decompressor `Init` makes, and
the step of `End`. -/
theorem run_eq (small : Bool) (input : ByteArray) (requests : List (Nat × Nat)) :
    Decompress.run small input requests =
      ({ status := .ok, allocs := 1 } : Step) ::
        (runFrom input ⟨.parsing, Machine.State.init small, Output.State.empty, 0⟩
          { live := 1, failIn := none } 0 none [] requests).reverse := by
  have hinit : init small { failIn := none } =
      (.ok, some ⟨.parsing, Machine.State.init small, Output.State.empty, 0⟩,
        { live := 1, failIn := none }) := rfl
  simp only [Decompress.run, hinit]
  rw [runFrom_acc]
  simp

/-- The decompressor after `Init` is related to the one that has all the input, at its first
byte. -/
theorem rel_init (small : Bool) (input : ByteArray) :
    Rel input 0 ⟨.parsing, Machine.State.init small, Output.State.empty, 0⟩
      (whole small input) :=
  Or.inl ⟨rfl, rfl, ⟨parserOk_win (parserOk_init small) input 0 input.size {}, rfl, rfl⟩, rfl⟩

end Bzip2.Proofs.StreamInvariance.Chunks.Run
