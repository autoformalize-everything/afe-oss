import fn.BZ2_bzBuffToBuffCompress.Oracle
import fn.handle_compress.Pass
import Bzip2.Proofs.Stdio.Potential

/-! A FINISH from the initial state cannot overflow the signed block counter.
A nonfinal block holds at least 99981 encoded bytes. Taking one input byte
adds at most five. The last block, including its pending run, cannot cause
another increment. -/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress

open Bzip2.Oracle.Stream.Compress (State)
open Bzip2.Oracle.Compress.Blocks (nblockMax)
open Bzip2.Proofs.StreamInvariance.Roundtrip.Handle
open Bzip2.Proofs.StreamInvariance.Roundtrip.Inv (sInv_init mode_beq)
open Bzip2.Proofs.StreamInvariance.Roundtrip.Ops (sInv_setMode)
open Bzip2.Proofs.StreamInvariance.Roundtrip.Step (callOf)
open handle_compress (val fill_core)

namespace Number

def Bound (s : State) (used : Nat) : Prop :=
  99981 * s.blockNo +
    (if s.outputting then
      if s.mode == .finishing && s.availInExpect == 0 && s.rlEmpty then 0 else 99981
    else s.rl.block.size) ≤ 99981 + 5 * used

def Pass (r : Id (ForInStep LS)) := Bound (val r).1 (val r).2.1

variable {s : State} {i : Nat} {input : ByteArray}

theorem copy (h : 99981 * s.blockNo + s.rl.block.size ≤ 99981 + 5 * i)
    (m : s.mode = .finishing) (l : 1 ≤ s.level) (o : s.outputting = false)
    (input out : ByteArray) (p : Bool) : Pass (afterCopy input s i out p) := by
  unfold afterCopy
  split
  · rename_i endIn
    have e : s.availInExpect = 0 := by
      simpa using (Bool.and_eq_true _ _ |>.mp endIn).2
    change Bound (s.flushRL.compressBlock _) i
    simp [Bound, State.compressBlock, State.flushRL, State.rlEmpty, m, e, mode_beq]
    omega
  split
  · rename_i full
    change Bound (s.compressBlock false) i
    unfold nblockMax at full
    simp only [Bound, State.compressBlock, State.rlEmpty, ↓reduceIte]
    refine le_trans (b := 99981 * s.blockNo + 99981) ?_ (by omega)
    apply Nat.add_le_add_left
    have le (b : Bool) : (if b then 0 else 99981) ≤ 99981 := by cases b <;> decide
    exact le _
  · split <;> change Bound s i <;> simpa [Bound, o] using h

theorem take (h : Bound s i) (m : s.mode = .finishing) (l : 1 ≤ s.level)
    (hi : i ≤ input.size) (out : ByteArray) (p : Bool) :
    Pass (inputPhase input i s out p) := by
  unfold inputPhase
  split
  · rename_i take
    have o : s.outputting = false := by simpa using take
    have size := Bzip2.Proofs.Stdio.Potential.size_copyInput s input i
    have shape := (fill_core s hi).shape
    generalize s.copyInput input i = r at shape size ⊢
    obtain ⟨n, t⟩ := r
    obtain ⟨rl, a, rfl⟩ := shape
    simp only [Bound, o, Bool.false_eq_true, ↓reduceIte] at h
    dsimp only at size ⊢
    split <;> refine copy ?_ ?_ ?_ ?_ _ _ _ <;>
      first | exact m | exact l | exact o | dsimp only; omega
  · exact h

theorem send (h : Bound s i) (m : s.mode = .finishing) (l : 1 ≤ s.level)
    (o : s.outputting = true) (hi : i ≤ input.size) (out : ByteArray) (p : Bool) :
    Pass (afterOut input i s out p) := by
  unfold afterOut
  split
  · exact h
  split
  · exact h
  rename_i next
  have inc : Bound s.prepareNewBlock i := by
    simp only [Bound, o, ↓reduceIte, next, Bool.false_eq_true] at h
    simp [Bound, State.prepareNewBlock, Bzip2.Oracle.Compress.Blocks.State.next]
    omega
  split
  · exact inc
  · exact take inc m l hi _ _

theorem pass {wf lv : Nat} {x : LS} (h : Bound x.1 x.2.1)
    (hx : LInv wf lv input [] [] .finishing x) (cap : Nat) :
    Pass (hcBody input cap () x) := by
  obtain ⟨_, _, inv⟩ := hx.sinv
  have l : 1 ≤ x.1.level := inv.level.symm ▸ inv.levelOk.1
  unfold hcBody
  split
  · rename_i o
    split
    · apply send
      · exact h
      · exact hx.mode
      · exact l
      · exact o
      · exact hx.used
    · exact send h hx.mode l o hx.used _ _
  · exact take h hx.mode l hx.used _ _

theorem loop {wf lv : Nat} (cap : Nat) :
    ∀ n (x : LS), measure input x = n → LInv wf lv input [] [] .finishing x →
      Bound x.1 x.2.1 →
      (forIn (m := Id) Lean.Loop.mk x (hcBody input cap)).1.blockNo * 99981 ≤
        99981 + 5 * input.size := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn hx h
    have b := pass h hx cap
    rw [Bzip2.Proofs.Rle.MtfEncode.loop_unfold]
    rcases hcBody_spec (by decide) cap x hx with ⟨y, hy, hl, _⟩ | ⟨y, hy, hl, hm⟩
    · rw [hy] at b ⊢
      change Bound y.1 y.2.1 at b
      change y.1.blockNo * 99981 ≤ _
      have := hl.used
      unfold Bound at b
      omega
    · rw [hy] at b ⊢
      exact ih _ (by omega) y rfl hl b

theorem bound {lv wf : Nat} (hl : 1 ≤ lv ∧ lv ≤ 9) (hi : input.size < 2^32) (cap : Nat) :
    (callOf (start lv wf) .finish input cap).2.2.2.blockNo < 2^31 := by
  let s := start lv wf
  let t := { s with mode := .finishing, availInExpect := input.size }
  have inv := sInv_setMode (sInv_init lv s.workFactor hl) .finishing input.size
    (by intro h; contradiction) (by intro h; contradiction) (by intro h; contradiction)
  have hx : LInv s.workFactor lv input [] [] .finishing (t, 0, .empty, false) :=
    ⟨⟨[], false, by
        simp only [List.take_zero, List.append_nil, ByteArray.data_empty, Array.toList_empty]
        exact inv⟩, Nat.zero_le _, rfl, fun _ => rfl,
      fun _ => by change 0 < nblockMax lv; unfold nblockMax; omega⟩
  have hn : (t.handleCompress input cap).2.2.2.blockNo * 99981 ≤ 99981 + 5 * input.size := by
    rw [handleCompress_eq]
    exact loop cap _ _ rfl hx (by change 99981 * 1 + 0 ≤ 99981 + 5 * 0; decide)
  change (t.finishing .finish input cap).2.2.2.blockNo < 2^31
  unfold State.finishing
  generalize t.handleCompress input cap = r at hn ⊢
  obtain ⟨progress, used, out, z⟩ := r
  dsimp only at hn ⊢
  split
  · change 1 < 2^31
    decide
  split <;> [skip; split] <;> change z.blockNo < 2^31 <;> omega

end Number
end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress
