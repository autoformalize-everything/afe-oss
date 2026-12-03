import Bzip2.Proofs.StreamInvariance.RunChunks.Core
import Bzip2.Proofs.StreamInvariance.RunChunks.Copy

/-!
# Stream invariance, `BZ_RUN` then `BZ_FINISH`: `handle_compress`

`State.handleCompress` is `handle_compress` (`bzlib.c:360-403`): a loop that copies the closed
block out (`copy_output_until_stop`, `bzlib.c:334-356`), prepares a new block
(`bzlib.c:375-376`), takes input (`copy_input_until_stop`) and closes the block
(`bzlib.c:384-393`). Its body is restated here as `body` (`handleCompress_eq`, by definition), in
three parts: `body` copies out, `afterOut` decides what follows, `copyPhase` takes input and
closes.

* While the stream runs (`BZ_RUN`), the loop keeps `Core.Inv` with the bytes it consumes and
  hands out (`handle_running`); it ends because each turn that goes on consumes a byte or starts
  from a block that is not closed.
* While it finishes with no input left (`BZ_FINISH`, `avail_in_expect = 0`), the loop copies out
  the block closed before, if any, then closes the last block, `flush_RL` first (`bzlib.c:385-387`),
  and copies it out as far as the room allows (`handle_finishing`): after the call the state is
  either still before its last closing (`Core.Inv`, copying out a block) or after it (`Last`: what
  has been handed out, then the rest of the last block, is all of `Compress.Stream.compress`).
-/

namespace Bzip2.Proofs.StreamInvariance.RunChunks.Handle

open Bzip2.Oracle Bzip2.Oracle.Stream.Compress
  Bzip2.Proofs.StreamInvariance.RunChunks.Core Bzip2.Proofs.StreamInvariance.RunChunks.Copy
open Bzip2.Oracle.Compress.Blocks (addCharToBlock nblockMax)

/-- The state of the loop of `handleCompress`: the stream's state, the input consumed, the output
copied and whether progress was made. -/
abbrev Loop := State × Nat × ByteArray × Bool

/-- The part of the loop that takes input and closes the block (`bzlib.c:382-398`). -/
def copyPhase (inp : ByteArray) (u : State) (used : Nat) (out : ByteArray) (progress : Bool) :
    ForInStep Loop :=
  match u.copyInput inp used with
  | (n, u') =>
    let k := fun (progress : Bool) =>
      if (u'.mode != .running && u'.availInExpect == 0) = true then
        ForInStep.yield (u'.flushRL.compressBlock (u'.mode == .finishing), used + n, out, progress)
      else if nblockMax u'.level ≤ u'.rl.block.size then
        ForInStep.yield (u'.compressBlock false, used + n, out, progress)
      else if (used + n == inp.size) = true then ForInStep.done (u', used + n, out, progress)
      else ForInStep.yield (u', used + n, out, progress)
    if 0 < n then k true else k progress

/-- The part of the loop after copying out (`bzlib.c:371-379`): stop while bytes are left to
copy out or the stream has ended, else prepare a new block and take input. -/
def afterOut (inp : ByteArray) (t : State) (used : Nat) (out : ByteArray) (progress : Bool) :
    ForInStep Loop :=
  if t.stateOutPos < t.zbits.size then .done (t, used, out, progress)
  else if (t.mode == .finishing && t.availInExpect == 0 && t.rlEmpty) = true then
    .done (t, used, out, progress)
  else
    if (t.prepareNewBlock.mode == .flushing && t.prepareNewBlock.availInExpect == 0 &&
        t.prepareNewBlock.rlEmpty) = true then .done (t.prepareNewBlock, used, out, progress)
    else if (!t.prepareNewBlock.outputting) = true then
      copyPhase inp t.prepareNewBlock used out progress
    else .yield (t.prepareNewBlock, used, out, progress)

/-- One turn of the loop of `handle_compress` (`bzlib.c:367-400`). -/
def body (inp : ByteArray) (availOut : Nat) (st : Loop) : ForInStep Loop :=
  let t := st.1
  let used := st.2.1
  let out := st.2.2.1
  let progress := st.2.2.2
  if t.outputting = true then
    let n := min (availOut - out.size) (t.zbits.size - t.stateOutPos)
    if 0 < n then
      afterOut inp { t with stateOutPos := t.stateOutPos + n } used
        (out ++ t.zbits.extract t.stateOutPos (t.stateOutPos + n)) true
    else afterOut inp t used out progress
  else if (!t.outputting) = true then copyPhase inp t used out progress
  else .yield st

/-- `handleCompress` is the loop of `body`. -/
theorem handleCompress_eq (s : State) (inp : ByteArray) (availOut : Nat) :
    s.handleCompress inp availOut =
      (let r := (forIn (m := Id) Lean.Loop.mk ((s, 0, .empty, false) : Loop)
        (fun _ st => pure (body inp availOut st))).run
      (r.2.2.2, r.2.1, r.2.2.1, r.1)) := by
  rfl

/-! ### While the stream runs -/

/-- What the loop keeps while the stream runs, having consumed `P` and handed out `O` before the
call, with the input `inp` of the call. -/
def RunI (level : Nat) (inp : ByteArray) (P : List UInt8) (O : ByteArray) (st : Loop) : Prop :=
  st.2.1 ≤ inp.size ∧ st.1.mode = .running ∧
    Inv level st.1 (P ++ inp.data.toList.take st.2.1) (O ++ st.2.2.1)

/-- Taking input while the stream runs: the block that gets full is closed, and the turn goes on
having consumed a byte if the block was empty; or the input is used up and the loop stops. -/
theorem copyPhase_run {level : Nat} {inp : ByteArray} {P : List UInt8} {O : ByteArray}
    {u : State} {used : Nat} {out : ByteArray} {progress : Bool}
    (h : RunI level inp P O (u, used, out, progress)) (ho : u.outputting = false) :
    match copyPhase inp u used out progress with
    | .yield st' => RunI level inp P O st' ∧ st'.1.outputting = true ∧ used ≤ st'.2.1 ∧
        (u.rl.block.size = 0 → used < st'.2.1)
    | .done st' => RunI level inp P O st' := by
  obtain ⟨hu, hm, hI⟩ := h
  dsimp only at hu hm hI
  obtain ⟨n, hcopy, hle, hstop, hk⟩ := copyInput_running u hm inp used hu
  set cs := (inp.data.toList.drop used).take n with hcs
  have hlen : cs.length ≤ n := by simp [hcs]
  have hk' : ∀ k < cs.length, ((cs.take k).foldl addCharToBlock u.rl).block.size <
      nblockMax level := by
    intro k hk1
    rw [hcs, List.take_take, Nat.min_eq_left (by omega), ← hI.levelEq]
    exact hk k (by omega)
  have hP : P ++ inp.data.toList.take used ++ cs = P ++ inp.data.toList.take (used + n) := by
    rw [List.append_assoc, List.take_add]
  have hmode : ({ u with rl := cs.foldl addCharToBlock u.rl } : State).mode = .running := hm
  have hb1 : (({ u with rl := cs.foldl addCharToBlock u.rl } : State).mode != .running &&
      ({ u with rl := cs.foldl addCharToBlock u.rl } : State).availInExpect == 0) = false := by
    rw [hmode]
    rfl
  unfold copyPhase
  rw [hcopy]
  dsimp only
  by_cases hfull : nblockMax level ≤ (cs.foldl addCharToBlock u.rl).block.size
  · obtain ⟨c1, c2⟩ := core_closeMid hI ho cs hk' hfull
    have hfull' : nblockMax ({ u with rl := cs.foldl addCharToBlock u.rl } : State).level ≤
        ({ u with rl := cs.foldl addCharToBlock u.rl } : State).rl.block.size := by
      simp only
      rw [hI.levelEq]
      exact hfull
    have hn : u.rl.block.size = 0 → 0 < n := by
      intro h0
      by_contra hn0
      have : n = 0 := by omega
      simp [hcs, this, h0] at hfull
      have := Core.nblockMax_pos level hI.levelOk.1
      omega
    rw [hP] at c1
    have hres : RunI level inp P O
        (({ u with rl := cs.foldl addCharToBlock u.rl } : State).compressBlock false, used + n,
          out, true) ∧ RunI level inp P O
        (({ u with rl := cs.foldl addCharToBlock u.rl } : State).compressBlock false, used + n,
          out, progress) := ⟨⟨hle, hm, c1⟩, ⟨hle, hm, c1⟩⟩
    by_cases hn0 : 0 < n
    · simp only [hn0, ite_true, hb1, Bool.false_eq_true, ite_false, hfull']
      exact ⟨hres.1, c2, show used ≤ used + n by omega, fun _ => show used < used + n by omega⟩
    · simp only [hn0, ite_false, hb1, Bool.false_eq_true, hfull']
      exact ⟨hres.2, c2, show used ≤ used + n by omega, fun h0 => absurd (hn h0) hn0⟩
  · have hnot : (cs.foldl addCharToBlock u.rl).block.size < nblockMax level := by omega
    have hend : used + n = inp.size := by
      rcases hstop with h' | h'
      · exact h'
      · rw [hI.levelEq] at h'
        exact absurd h' (by simp only [hcs] at hnot ⊢; omega)
    have c1 := core_noClose hI ho cs hk' hnot
    rw [hP] at c1
    have hfull' : ¬ nblockMax ({ u with rl := cs.foldl addCharToBlock u.rl } : State).level ≤
        ({ u with rl := cs.foldl addCharToBlock u.rl } : State).rl.block.size := by
      simp only
      rw [hI.levelEq]
      exact hfull
    have hb2 : (used + n == inp.size) = true := by simp [hend]
    by_cases hn0 : 0 < n
    · simp only [hn0, ite_true, hb1, Bool.false_eq_true, ite_false, hfull', hb2]
      exact ⟨hle, hm, c1⟩
    · simp only [hn0, ite_false, hb1, Bool.false_eq_true, hfull', hb2, ite_true]
      exact ⟨hle, hm, c1⟩

/-- After copying out, while the stream runs: the loop stops while bytes are left to copy out,
else it prepares a new, empty block and takes input. -/
theorem afterOut_run {level : Nat} {inp : ByteArray} {P : List UInt8} {O : ByteArray}
    {t : State} {used : Nat} {out : ByteArray} {progress : Bool}
    (h : RunI level inp P O (t, used, out, progress)) (ho : t.outputting = true) :
    match afterOut inp t used out progress with
    | .yield st' => RunI level inp P O st' ∧ st'.1.outputting = true ∧ used < st'.2.1
    | .done st' => RunI level inp P O st' := by
  obtain ⟨hu, hm, hI⟩ := h
  dsimp only at hu hm hI
  unfold afterOut
  by_cases hp : t.stateOutPos < t.zbits.size
  · simp only [hp, ite_true]
    exact ⟨hu, hm, hI⟩
  · have hb1 : (t.mode == .finishing && t.availInExpect == 0 && t.rlEmpty) = false := by
      rw [hm]
      rfl
    have hb2 : (t.prepareNewBlock.mode == .flushing && t.prepareNewBlock.availInExpect == 0 &&
        t.prepareNewBlock.rlEmpty) = false := by
      simp only [State.prepareNewBlock]
      rw [hm]
      rfl
    have hb3 : (!t.prepareNewBlock.outputting) = true := rfl
    simp only [hp, ite_false, hb1, hb2, hb3, Bool.false_eq_true, ite_true]
    have hI' := core_prepare hI ho (by omega)
    have hc := copyPhase_run (u := t.prepareNewBlock) (progress := progress) (out := out)
      ⟨hu, hm, hI'⟩ rfl
    revert hc
    cases copyPhase inp t.prepareNewBlock used out progress with
    | yield st' =>
      intro hc
      exact ⟨hc.1, hc.2.1, hc.2.2.2 rfl⟩
    | done st' =>
      intro hc
      exact hc

/-- The measure of the loop while the stream runs: twice the input left, plus one before the
block is closed. -/
def runMeasure (inp : ByteArray) (st : Loop) : Nat :=
  2 * (inp.size - st.2.1) + (if st.1.outputting = true then 0 else 1)

/-- One turn of the loop while the stream runs keeps `RunI`, and goes on only with a smaller
measure. -/
theorem body_run {level : Nat} {inp : ByteArray} {P : List UInt8} {O : ByteArray}
    (availOut : Nat) (st : Loop) (h : RunI level inp P O st) :
    match body inp availOut st with
    | .yield st' => RunI level inp P O st' ∧ runMeasure inp st' < runMeasure inp st
    | .done st' => RunI level inp P O st' := by
  obtain ⟨t, used, out, progress⟩ := st
  obtain ⟨hu, hm, hI⟩ := h
  dsimp only at hu hm hI
  unfold body
  dsimp only
  by_cases ho : t.outputting = true
  · rw [ite_eq_left ho]
    by_cases hn : 0 < min (availOut - out.size) (t.zbits.size - t.stateOutPos)
    · rw [ite_eq_left hn]
      have hI' := core_copyOut hI ho (min (availOut - out.size) (t.zbits.size - t.stateOutPos))
        (Nat.min_le_right _ _)
      rw [ByteArray.append_assoc] at hI'
      have hc := afterOut_run (inp := inp) (progress := true)
        (t := { t with stateOutPos := t.stateOutPos +
                       min (availOut - out.size) (t.zbits.size - t.stateOutPos) })
        (out := out ++ t.zbits.extract t.stateOutPos
          (t.stateOutPos + min (availOut - out.size) (t.zbits.size - t.stateOutPos)))
        ⟨hu, hm, hI'⟩ ho
      revert hc
      cases afterOut inp _ used _ true with
      | yield st' =>
        intro hc
        refine ⟨hc.1, ?_⟩
        have := hc.1.1
        simp only [runMeasure, hc.2.1, ho, ite_true]
        omega
      | done st' =>
        intro hc
        exact hc
    · rw [ite_eq_right hn]
      have hc := afterOut_run (inp := inp) (progress := progress) ⟨hu, hm, hI⟩ ho
      revert hc
      cases afterOut inp t used out progress with
      | yield st' =>
        intro hc
        refine ⟨hc.1, ?_⟩
        have := hc.1.1
        simp only [runMeasure, hc.2.1, ho, ite_true]
        omega
      | done st' =>
        intro hc
        exact hc
  · have ho' : t.outputting = false := by simpa using ho
    rw [ite_eq_right ho, ite_eq_left (by simp [ho'])]
    have hc := copyPhase_run (progress := progress) (out := out) ⟨hu, hm, hI⟩ ho'
    revert hc
    cases copyPhase inp t used out progress with
    | yield st' =>
      intro hc
      refine ⟨hc.1, ?_⟩
      have := hc.1.1
      have := hc.2.2.1
      simp only [runMeasure, hc.2.1, ho', Bool.false_eq_true, ite_true, ite_false]
      omega
    | done st' =>
      intro hc
      exact hc

/-- `handle_compress` while the stream runs: it consumes a prefix of its input and keeps
`Core.Inv` with what it consumed and handed out; the stream still runs. -/
theorem handle_running {level : Nat} {s : State} {P : List UInt8} {O : ByteArray}
    (h : Inv level s P O) (hm : s.mode = .running) (inp : ByteArray) (availOut : Nat) :
    (s.handleCompress inp availOut).2.1 ≤ inp.size ∧
      (s.handleCompress inp availOut).2.2.2.mode = .running ∧
      Inv level (s.handleCompress inp availOut).2.2.2
        (P ++ inp.data.toList.take (s.handleCompress inp availOut).2.1)
        (O ++ (s.handleCompress inp availOut).2.2.1) := by
  rw [handleCompress_eq]
  have key := Bzip2.Proofs.Bwt.Loops.while_inv (fun _ st => pure (body inp availOut st))
    (RunI level inp P O) (runMeasure inp) (RunI level inp P O)
    (fun st hst => by
      simp only [Id.run_pure]
      have hb := body_run (P := P) (O := O) availOut st hst
      revert hb
      cases body inp availOut st <;> intro hb <;> exact hb) (s, 0, .empty, false)
    ⟨Nat.zero_le _, hm, by simpa using h⟩
  exact key

/-! ### While the stream finishes, with no input left -/

/-- After the last closing: the stream has handed out `O`, the rest of the last block is
pending, and together they are `Compress.Stream.compress` of the bytes `P` consumed; no run is
pending. -/
def Last (level : Nat) (P : List UInt8) (s : State) (O : ByteArray) : Prop :=
  s.outputting = true ∧ s.rlEmpty = true ∧ s.stateOutPos ≤ s.zbits.size ∧
    O ++ pending s = Compress.Stream.compress level ⟨⟨P⟩⟩

/-- A finishing stream with all input promised taken (`avail_in_expect = 0`), before its last
closing or after it. -/
def Fin (level : Nat) (s : State) (P : List UInt8) (O : ByteArray) : Prop :=
  s.mode = .finishing ∧ s.availInExpect = 0 ∧ (Inv level s P O ∨ Last level P s O)

/-- What the loop keeps while the stream finishes, having consumed `P` and handed out `O` before
the call: no input is consumed. -/
def FinI (level : Nat) (P : List UInt8) (O : ByteArray) (st : Loop) : Prop :=
  st.2.1 = 0 ∧ Fin level st.1 P (O ++ st.2.2.1)

/-- Copying out keeps `Last`. -/
theorem last_copyOut {level : Nat} {P : List UInt8} {s : State} {O : ByteArray}
    (h : Last level P s O) (n : Nat) (hn : n ≤ s.zbits.size - s.stateOutPos) :
    Last level P { s with stateOutPos := s.stateOutPos + n }
      (O ++ s.zbits.extract s.stateOutPos (s.stateOutPos + n)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, by simp only; omega, ?_⟩
  rw [← h4]
  simp only [pending, ByteArray.append_assoc, ByteArray.extract_append_extract]
  congr 2
  · omega
  · omega

/-- Taking input while finishing with nothing left: nothing is taken, and the last block is
closed, `flush_RL` first (`bzlib.c:384-387`). -/
theorem copyPhase_fin {level : Nat} {inp : ByteArray} {P : List UInt8} {O : ByteArray}
    {u : State} {out : ByteArray} {progress : Bool} (hinp : inp.size = 0)
    (hm : u.mode = .finishing) (ha : u.availInExpect = 0) (hI : Inv level u P (O ++ out))
    (ho : u.outputting = false) :
    match copyPhase inp u 0 out progress with
    | .yield st' => FinI level P O st' ∧ st'.1.outputting = true ∧ st'.1.rlEmpty = true
    | .done _ => False := by
  unfold copyPhase
  rw [copyInput_empty u inp hinp]
  have hb : (u.mode != .running && u.availInExpect == 0) = true := by
    rw [hm, ha]
    rfl
  have hf : (u.mode == .finishing) = true := by
    rw [hm]
    rfl
  simp only [hb, ite_true, Nat.lt_irrefl, ite_false, hf]
  obtain ⟨l1, l2, l3, l4⟩ := core_last hI ho
  refine ⟨⟨rfl, hm, ha, Or.inr ⟨l1, l2, by dsimp only; omega, ?_⟩⟩, l1, l2⟩
  rw [← l4, pending, l3]
  simp

/-- After copying out, while finishing: the loop stops while bytes are left to copy out or after
the last block, else it closes the last block. -/
theorem afterOut_fin {level : Nat} {inp : ByteArray} {P : List UInt8} {O : ByteArray}
    {t : State} {out : ByteArray} {progress : Bool} (hinp : inp.size = 0)
    (h : FinI level P O (t, 0, out, progress)) (ho : t.outputting = true) :
    match afterOut inp t 0 out progress with
    | .yield st' => FinI level P O st' ∧ st'.1.outputting = true ∧ st'.1.rlEmpty = true ∧
        t.rlEmpty = false
    | .done st' => FinI level P O st' ∧ st'.1.outputting = true := by
  obtain ⟨-, hm, ha, hc⟩ := h
  dsimp only at hm ha hc
  unfold afterOut
  by_cases hp : t.stateOutPos < t.zbits.size
  · simp only [hp, ite_true]
    exact ⟨⟨rfl, hm, ha, hc⟩, ho⟩
  · simp only [hp, ite_false]
    by_cases he : t.rlEmpty = true
    · have hb : (t.mode == .finishing && t.availInExpect == 0 && t.rlEmpty) = true := by
        rw [hm, ha, he]
        rfl
      simp only [hb, ite_true]
      exact ⟨⟨rfl, hm, ha, hc⟩, ho⟩
    · have hb : (t.mode == .finishing && t.availInExpect == 0 && t.rlEmpty) = false := by
        simp only [Bool.not_eq_true] at he
        rw [he]
        simp
      have hI : Inv level t P (O ++ out) := by
        rcases hc with hc | hc
        · exact hc
        · exact absurd hc.2.1 he
      have hb2 : (t.prepareNewBlock.mode == .flushing && t.prepareNewBlock.availInExpect == 0 &&
          t.prepareNewBlock.rlEmpty) = false := by
        simp only [State.prepareNewBlock]
        rw [hm]
        rfl
      have hb3 : (!t.prepareNewBlock.outputting) = true := rfl
      simp only [hb, hb2, hb3, Bool.false_eq_true, ite_false, ite_true]
      have hc' := copyPhase_fin (u := t.prepareNewBlock) (progress := progress) hinp hm ha
        (core_prepare hI ho (by omega)) rfl
      revert hc'
      cases copyPhase inp t.prepareNewBlock 0 out progress with
      | yield st' =>
        intro hc'
        exact ⟨hc'.1, hc'.2.1, hc'.2.2, by simpa using he⟩
      | done st' =>
        intro hc'
        exact hc'.elim

/-- The measure of the loop while finishing: 0 after the last closing, 1 before it while input
is taken, 2 while a block before the last is copied out. -/
def finMeasure (st : Loop) : Nat :=
  if st.1.outputting = true then (if st.1.rlEmpty = true then 0 else 2) else 1

/-- One turn of the loop while finishing keeps `FinI`, goes on only with a smaller measure, and
stops only while copying out. -/
theorem body_fin {level : Nat} {inp : ByteArray} {P : List UInt8} {O : ByteArray}
    (hinp : inp.size = 0) (availOut : Nat) (st : Loop) (h : FinI level P O st) :
    match body inp availOut st with
    | .yield st' => FinI level P O st' ∧ finMeasure st' < finMeasure st
    | .done st' => FinI level P O st' ∧ st'.1.outputting = true := by
  obtain ⟨t, used, out, progress⟩ := st
  obtain ⟨hu, hm, ha, hc⟩ := h
  dsimp only at hu hm ha hc
  subst hu
  unfold body
  dsimp only
  by_cases ho : t.outputting = true
  · rw [ite_eq_left ho]
    set n := min (availOut - out.size) (t.zbits.size - t.stateOutPos) with hn_def
    by_cases hn : 0 < n
    · rw [ite_eq_left hn]
      have hc' : Fin level { t with stateOutPos := t.stateOutPos + n } P
          (O ++ (out ++ t.zbits.extract t.stateOutPos (t.stateOutPos + n))) := by
        refine ⟨hm, ha, ?_⟩
        rw [← ByteArray.append_assoc]
        rcases hc with hc | hc
        · exact Or.inl (core_copyOut hc ho _ (Nat.min_le_right _ _))
        · exact Or.inr (last_copyOut hc _ (Nat.min_le_right _ _))
      have hr := afterOut_fin (t := { t with stateOutPos := t.stateOutPos + n })
        (out := out ++ t.zbits.extract t.stateOutPos (t.stateOutPos + n))
        (progress := true) hinp ⟨rfl, hc'⟩ ho
      revert hr
      cases afterOut inp _ 0 _ true with
      | yield st' =>
        intro hr
        refine ⟨hr.1, ?_⟩
        have hre : t.rlEmpty = false := hr.2.2.2
        simp only [finMeasure, hr.2.1, hr.2.2.1, ho, ite_true, hre]
        simp
      | done st' =>
        intro hr
        exact hr
    · rw [ite_eq_right hn]
      have hr := afterOut_fin (progress := progress) hinp ⟨rfl, hm, ha, hc⟩ ho
      revert hr
      cases afterOut inp t 0 out progress with
      | yield st' =>
        intro hr
        refine ⟨hr.1, ?_⟩
        have hre : t.rlEmpty = false := hr.2.2.2
        simp only [finMeasure, hr.2.1, hr.2.2.1, ho, ite_true, hre]
        simp
      | done st' =>
        intro hr
        exact hr
  · have ho' : t.outputting = false := by simpa using ho
    rw [ite_eq_right ho, ite_eq_left (by simp [ho'])]
    have hI : Inv level t P (O ++ out) := by
      rcases hc with hc | hc
      · exact hc
      · exact absurd hc.1 ho
    have hr := copyPhase_fin (progress := progress) hinp hm ha hI ho'
    revert hr
    cases copyPhase inp t 0 out progress with
    | yield st' =>
      intro hr
      refine ⟨hr.1, ?_⟩
      simp only [finMeasure, hr.2.1, hr.2.2, ho', Bool.false_eq_true, ite_true, ite_false]
      omega
    | done st' =>
      intro hr
      exact hr.elim

/-- `handle_compress` while finishing with no input: it consumes nothing, and the stream is
still finishing, copying out a block, before or after its last closing. -/
theorem handle_finishing {level : Nat} {s : State} {P : List UInt8} {O : ByteArray}
    (h : Fin level s P O) (inp : ByteArray) (hinp : inp.size = 0) (availOut : Nat) :
    (s.handleCompress inp availOut).2.1 = 0 ∧
      Fin level (s.handleCompress inp availOut).2.2.2 P
        (O ++ (s.handleCompress inp availOut).2.2.1) ∧
      (s.handleCompress inp availOut).2.2.2.outputting = true := by
  rw [handleCompress_eq]
  have key := Bzip2.Proofs.Bwt.Loops.while_inv (fun _ st => pure (body inp availOut st))
    (FinI level P O) finMeasure (fun st => FinI level P O st ∧ st.1.outputting = true)
    (fun st hst => by
      simp only [Id.run_pure]
      have hb := body_fin (P := P) (O := O) hinp availOut st hst
      revert hb
      cases body inp availOut st <;> intro hb <;> exact hb) (s, 0, .empty, false)
    ⟨rfl, by simpa using h⟩
  exact ⟨key.1.1, key.1.2, key.2⟩

end Bzip2.Proofs.StreamInvariance.RunChunks.Handle
