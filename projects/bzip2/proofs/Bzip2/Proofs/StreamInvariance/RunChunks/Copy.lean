import Bzip2.Oracle.Stream.Compress
import Bzip2.Proofs.Bwt.Loops

/-!
# Stream invariance, `BZ_RUN` then `BZ_FINISH`: `copy_input_until_stop`

`State.copyInput` is `copy_input_until_stop` (`bzlib.c:289-329`): while the stream runs
(`BZ_M_RUNNING`, `bzlib.c:293-307`) it takes the input bytes one at a time with
`ADD_CHAR_TO_BLOCK` (`bzlib.c:302`), and stops when the block is full (`bzlib.c:298`) or the input
is used up (`bzlib.c:300`). `copyInput_running` says that it takes the bytes from `pos` on, in
order, each into a block that is not full, and stops at the end of the input or at a full block.
`copyInput_empty` is the call with no input: nothing is taken and nothing changes.

`while_inv_bind` is the invariant rule of `Bwt.Loops.while_inv` for a loop followed by more code.
-/

namespace Bzip2.Proofs.StreamInvariance.RunChunks.Copy

open Bzip2.Oracle Bzip2.Oracle.Stream.Compress
open Bzip2.Oracle.Compress.Blocks (addCharToBlock nblockMax)

/-- A `while` loop and the code after it: if every iteration from a state with the invariant `I`
goes on to a state with `I` and a smaller measure `μ`, or leaves with a state satisfying `Q`, and
the code after the loop turns a state satisfying `Q` into a result satisfying `R`, then the loop
and the code after it give a result satisfying `R`. -/
theorem while_inv_bind {β γ : Type} (f : Unit → β → Id (ForInStep β)) (I : β → Prop)
    (μ : β → Nat) (Q : β → Prop) (post : β → Id γ) (R : γ → Prop)
    (step : ∀ s, I s → match (f () s).run with
      | .yield s' => I s' ∧ μ s' < μ s
      | .done s' => Q s')
    (hpost : ∀ b, Q b → R (post b).run) :
    ∀ s, I s → R (forIn (m := Id) Lean.Loop.mk s f >>= post).run := by
  intro s hs
  exact hpost _ (Bzip2.Proofs.Bwt.Loops.while_inv f I μ Q step s hs)

/-- The byte at `i` of a byte array, as the element of its list of bytes after `pos`. -/
theorem getElem!_eq_drop (inp : ByteArray) (pos i : Nat) (hp : pos ≤ i) (hi : i < inp.size) :
    (inp.data.toList.drop pos)[i - pos]? = some inp[i]! := by
  rw [List.getElem?_drop, show pos + (i - pos) = i by omega]
  have hi' : i < inp.data.toList.length := by simpa using hi
  rw [List.getElem?_eq_getElem hi', getElem!_pos inp i hi]
  simp [ByteArray.getElem_eq_getElem_data]

/-- While the stream runs, `copy_input_until_stop` (`bzlib.c:293-307`) takes `n` bytes of the
input from `pos` on, each into a block that is not full yet, and stops at the end of the input
or at a full block (`bzlib.c:298-300`); it changes nothing but the block and the run. -/
theorem copyInput_running (s : State) (hm : s.mode = .running) (inp : ByteArray) (pos : Nat)
    (hpos : pos ≤ inp.size) :
    ∃ n, s.copyInput inp pos =
        (n, { s with rl := ((inp.data.toList.drop pos).take n).foldl addCharToBlock s.rl }) ∧
      pos + n ≤ inp.size ∧
      (pos + n = inp.size ∨ nblockMax s.level ≤
        (((inp.data.toList.drop pos).take n).foldl addCharToBlock s.rl).block.size) ∧
      ∀ k < n, (((inp.data.toList.drop pos).take k).foldl addCharToBlock s.rl).block.size <
        nblockMax s.level := by
  unfold State.copyInput
  refine while_inv_bind _
    (fun (st : State × Nat) => pos ≤ st.2 ∧ st.2 ≤ inp.size ∧
      st.1 = { s with rl :=
        ((inp.data.toList.drop pos).take (st.2 - pos)).foldl addCharToBlock s.rl } ∧
      ∀ k < st.2 - pos, (((inp.data.toList.drop pos).take k).foldl addCharToBlock s.rl).block.size
        < nblockMax s.level)
    (fun st => inp.size - st.2)
    (fun st => (pos ≤ st.2 ∧ st.2 ≤ inp.size ∧
      st.1 = { s with rl :=
        ((inp.data.toList.drop pos).take (st.2 - pos)).foldl addCharToBlock s.rl } ∧
      ∀ k < st.2 - pos, (((inp.data.toList.drop pos).take k).foldl addCharToBlock s.rl).block.size
        < nblockMax s.level) ∧ (st.2 = inp.size ∨ nblockMax s.level ≤ st.1.rl.block.size))
    _ (fun r => ∃ n, r =
        (n, { s with rl := ((inp.data.toList.drop pos).take n).foldl addCharToBlock s.rl }) ∧
      pos + n ≤ inp.size ∧
      (pos + n = inp.size ∨ nblockMax s.level ≤
        (((inp.data.toList.drop pos).take n).foldl addCharToBlock s.rl).block.size) ∧
      ∀ k < n, (((inp.data.toList.drop pos).take k).foldl addCharToBlock s.rl).block.size <
        nblockMax s.level) ?_ ?_ (s, pos) ⟨le_refl _, hpos, by simp, fun k hk => by omega⟩
  · rintro ⟨t, i⟩ ⟨h1, h2, ht, h4⟩
    dsimp only at h1 h2 ht h4
    subst ht
    dsimp only
    by_cases hc : i < inp.size ∧ (((inp.data.toList.drop pos).take (i - pos)).foldl
        addCharToBlock s.rl).block.size < nblockMax s.level
    · have hc' : (decide (i < if (s.mode == Mode.running) = true then inp.size
            else min inp.size (pos + s.availInExpect)) &&
          decide ((((inp.data.toList.drop pos).take (i - pos)).foldl
            addCharToBlock s.rl).block.size < nblockMax s.level)) = true := by
        simp [hm, hc.1, hc.2, show (Mode.running == Mode.running) = true from rfl]
      rw [ite_eq_left hc']
      have htake : (inp.data.toList.drop pos).take (i + 1 - pos) =
          (inp.data.toList.drop pos).take (i - pos) ++ [inp[i]!] := by
        rw [show i + 1 - pos = i - pos + 1 by omega, List.take_add_one,
          getElem!_eq_drop inp pos i h1 hc.1]
        rfl
      refine ⟨⟨by omega, by omega, ?_, ?_⟩, by omega⟩
      · dsimp only
        rw [htake, List.foldl_append]
        rfl
      · intro k hk
        by_cases hk' : k < i - pos
        · exact h4 k hk'
        · rw [show k = i - pos by omega]
          exact hc.2
    · have hc' : (decide (i < if (s.mode == Mode.running) = true then inp.size
            else min inp.size (pos + s.availInExpect)) &&
          decide ((((inp.data.toList.drop pos).take (i - pos)).foldl
            addCharToBlock s.rl).block.size < nblockMax s.level)) = false := by
        simp only [hm, show (Mode.running == Mode.running) = true from rfl, ite_true,
          Bool.and_eq_false_iff, decide_eq_false_iff_not]
        omega
      rw [ite_eq_right (by rw [hc']; decide)]
      refine ⟨⟨h1, h2, rfl, h4⟩, ?_⟩
      dsimp only
      omega
  · rintro ⟨t, i⟩ ⟨⟨h1, h2, ht, h4⟩, h5⟩
    dsimp only at h1 h2 ht h4 h5
    subst ht
    refine ⟨i - pos, ?_, by omega, ?_, h4⟩
    · simp [hm, show (Mode.running != Mode.running) = false from rfl]
    · dsimp only at h5
      rcases h5 with h5 | h5
      · left
        omega
      · right
        exact h5

/-- With no input, `copy_input_until_stop` takes nothing and changes nothing. -/
theorem copyInput_empty (s : State) (inp : ByteArray) (h : inp.size = 0) :
    s.copyInput inp 0 = (0, s) := by
  unfold State.copyInput
  refine while_inv_bind _ (fun (st : State × Nat) => st = (s, 0)) (fun _ => 0)
    (fun st => st = (s, 0)) _ (fun r => r = (0, s)) ?_ ?_ _ rfl
  · rintro _ rfl
    dsimp only
    rw [ite_eq_right (by simp [h])]
    rfl
  · rintro _ rfl
    simp

end Bzip2.Proofs.StreamInvariance.RunChunks.Copy
