import Bzip2.Proofs.StreamInvariance.Roundtrip
import fn.handle_compress.EndToEnd

/-! The single FINISH request. A successful finish must have consumed
the whole window, since the expected input counter is then zero. -/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress

open Bzip2.Oracle.Stream (Status)
open Bzip2.Oracle.Stream.Compress (State run)
open Bzip2.Proofs.StreamInvariance.Roundtrip (init_eq)
open Bzip2.Proofs.StreamInvariance.Roundtrip.Inv (sInv_init)
open Bzip2.Proofs.StreamInvariance.Roundtrip.Ops (sInv_setMode)
open Bzip2.Proofs.StreamInvariance.Roundtrip.Handle (handle_spec)
open Bzip2.Proofs.StreamInvariance.Roundtrip.Step (step_spec callOf)
open private calls from Bzip2.Oracle.Stream.Compress

def start (lv wf : Nat) : State :=
  { level := lv, workFactor := if wf == 0 then 30 else wf }

def finish (lv wf : Nat) (input : ByteArray) (cap : Nat) : Bzip2.Oracle.Stream.Step :=
  (Bzip2.Oracle.Stream.Compress.step (start lv wf) .finish input cap { live := 4 }).1

def result (st : Status) : BitVec 32 :=
  if st = .streamEnd then 0 else if st = .finishOk then BitVec.ofInt 32 (-8)
  else BitVec.ofInt 32 st.code

theorem one_call {lv wf : Nat} (hl : 1 ≤ lv ∧ lv ≤ 9) (hw : wf ≤ 250)
    (input : ByteArray) (cap : Nat) :
    run lv wf input [(.finish, input.size, cap)] =
      [{ status := .ok, allocs := 4 }, finish lv wf input cap, { status := .ok, allocs := 0 }] := by
  have good : (lv < 1 || 9 < lv || 250 < wf) = false := by simp; omega
  have whole : input.extract 0 input.size = input := by simp
  simp only [run, init_eq, good, Bool.false_eq_true, ↓reduceIte, calls, Nat.sub_zero, min_self,
    Nat.zero_add, whole]
  rfl

theorem finish_cases {lv wf : Nat} (hl : 1 ≤ lv ∧ lv ≤ 9) (input : ByteArray) (cap : Nat) :
    let st := finish lv wf input cap
    (st.status = .streamEnd ∧ st.consumed = input.size) ∨
      st.status = .finishOk ∨ st.status = .sequenceError := by
  let s := start lv wf
  have hi := sInv_init lv s.workFactor hl
  have inv := sInv_setMode hi .finishing input.size (by intro h; contradiction)
    (by intro h; contradiction) (by intro h; contradiction)
  let t := { s with mode := .finishing, availInExpect := input.size }
  have nt : 0 < Bzip2.Oracle.Compress.Blocks.nblockMax lv := by
    unfold Bzip2.Oracle.Compress.Blocks.nblockMax
    omega
  have e : (t.handleCompress input cap).2.2.2.availInExpect =
      input.size - (t.handleCompress input cap).2.1 :=
    (handle_spec inv (by intro h; contradiction) input cap (fun _ => rfl) (fun _ => nt)).1.aie
      (by intro h; contradiction)
  have u : (t.handleCompress input cap).2.1 ≤ input.size :=
    (handle_spec inv (by intro h; contradiction) input cap (fun _ => rfl) (fun _ => nt)).1.used
  change ((t.finishing .finish input cap).1 = .streamEnd ∧
      (t.finishing .finish input cap).2.1 = input.size) ∨
    (t.finishing .finish input cap).1 = .finishOk ∨
    (t.finishing .finish input cap).1 = .sequenceError
  unfold State.finishing
  generalize t.handleCompress input cap = r at e u ⊢
  obtain ⟨progress, used, out, z⟩ := r
  dsimp only at e u ⊢
  split
  · exact .inr (.inr rfl)
  split
  · exact .inr (.inr rfl)
  split
  · exact .inr (.inl rfl)
  rename_i h
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
  exact .inl ⟨rfl, by dsimp only; omega⟩

/-- The format reader checks the level, the entire source and the absence of trailing bits. -/
theorem finish_valid {lv wf : Nat} (hl : 1 ≤ lv ∧ lv ≤ 9) (input : ByteArray) (cap : Nat)
    (ok : result (finish lv wf input cap).status = 0) :
    Bzip2.Spec.Format.ValidCompression lv input.data.toList
      (finish lv wf input cap).produced.data.toList := by
  obtain ⟨last, all⟩ | err | err := finish_cases (wf := wf) hl input cap
  · have nt : 0 < Bzip2.Oracle.Compress.Blocks.nblockMax lv := by
      unfold Bzip2.Oracle.Compress.Blocks.nblockMax
      omega
    obtain ⟨_, bs, fin, inv, _, done⟩ := step_spec (sInv_init lv (start lv wf).workFactor hl)
      (fun _ => nt) .finish input cap { live := 4 }
    obtain ⟨rfl, empty⟩ := done last
    have valid := handle_compress.valid_of_fin inv empty
    change Bzip2.Spec.Format.ValidCompression lv
      ([] ++ input.data.toList.take (finish lv wf input cap).consumed)
      ([] ++ (finish lv wf input cap).produced.data.toList) at valid
    rw [all, ← Bzip2.Proofs.Rle.Split.length_data, List.take_length] at valid
    exact valid
  · rw [err] at ok
    exact absurd ok (by decide)
  · rw [err] at ok
    exact absurd ok (by decide)

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress
