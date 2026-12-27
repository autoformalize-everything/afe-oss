import fn.handle_compress.Fill

/-!
# The Oracle's loop: it ends, and what a pass keeps

`State.handleCompress` is a loop of `hcBody` (`Roundtrip/Handle.lean`), with no fuel of its own. The
measure is `turns`: twice the input left, plus 1 unless the pass before closed a block at the end
of a flush or a finish. A pass that goes on closes a block. Either the block was full, and then the
pass consumed input, or it was closed at the end of a flush or a finish, and then the next pass
stops.

`pass` proves it for any state with `Tame`. `loop_tame` is the same for the whole loop, whose block
number only grows.
-/

namespace Bzip2.Bridge.Fn.handle_compress

open Bzip2.Oracle.Stream.Compress (State Mode)
open Bzip2.Oracle.Compress.Blocks (nblockMax)
open Bzip2.Proofs.StreamInvariance.Roundtrip.Handle (LS hcBody afterOut inputPhase afterCopy)
open Bzip2.Proofs.StreamInvariance.Roundtrip.Inv (mode_beq mode_bne)

/-- What the loop's control needs of a state: the call is not idle, and a block that takes input is
not full. -/
structure Tame (input : ByteArray) (x : LS) : Prop where
  used : x.2.1 ≤ input.size
  mode : x.1.mode ≠ .idle
  level : 1 ≤ x.1.level
  room : x.1.outputting = false → x.1.rl.block.size < nblockMax x.1.level

/-- The block that is being copied out was closed at the end of a flush or a finish
(`bzlib.c:384-388`): once it is out, the call stops. -/
def Last (s : State) : Prop :=
  s.outputting = true ∧ s.mode ≠ .running ∧ s.availInExpect = 0 ∧ s.rlEmpty = true

instance (s : State) : Decidable (Last s) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The measure of the loop. -/
def turns (input : ByteArray) (x : LS) : Nat :=
  2 * (input.size - x.2.1) + if Last x.1 then 0 else 1

/-- The state a pass leaves, whether it goes on or stops. -/
def val (r : Id (ForInStep LS)) : LS :=
  match r.run with
  | .done y => y
  | .yield y => y

@[simp] theorem val_done (y : LS) : val (pure (.done y)) = y := rfl
@[simp] theorem val_yield (y : LS) : val (pure (.yield y)) = y := rfl

/-- What a pass does to the control: `n0` is the block number, and `b` bounds the measure. -/
structure Passed (input : ByteArray) (n0 b : Nat) (r : Id (ForInStep LS)) : Prop where
  tame : Tame input (val r)
  number : n0 ≤ (val r).1.blockNo
  goes : ∀ y, r = pure (.yield y) → turns input y < b

/-- Taking input and closing the block (`bzlib.c:381-397`). -/
theorem pass_input {input : ByteArray} {s : State} {used : Nat} {out : ByteArray} {pr : Bool}
    (h : Tame input (s, used, out, pr)) (hi : s.outputting = false) :
    Passed input s.blockNo (2 * (input.size - used) + 1) (inputPhase input used s out pr) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4
  have F := fill_core s h1
  unfold inputPhase
  rw [ite_eq_left (by simp [hi])]
  generalize s.copyInput input used = r at F
  obtain ⟨n, t⟩ := r
  dsimp only at F ⊢
  obtain ⟨rl, a, ht⟩ := F.shape
  have hu := F.used
  have h5 := h4 hi
  have tm : t.mode = s.mode := by rw [ht]
  have tl : t.level = s.level := by rw [ht]
  have tn : t.blockNo = s.blockNo := by rw [ht]
  have key (p : Bool) : Passed input s.blockNo (2 * (input.size - used) + 1)
      (afterCopy input t (used + n) out p) := by
    unfold afterCopy
    split
    · rename_i hc
      simp only [Bool.and_eq_true, mode_bne, beq_iff_eq] at hc
      refine ⟨⟨hu, by rw [val_yield]; exact fun e => h2 (tm ▸ e), by rw [val_yield]; exact tl ▸ h3,
        fun e => absurd e (by simp [State.compressBlock])⟩, tn.ge, ?_⟩
      intro y hy
      obtain rfl := ForInStep.yield.inj hy
      unfold turns
      rw [ite_eq_left ⟨rfl, hc.1, hc.2, rfl⟩]
      dsimp only
      omega
    · rename_i hc
      split
      · rename_i hf
        have hn : 0 < n := by
          by_contra h0
          rw [F.none (by omega)] at hf
          omega
        refine ⟨⟨hu, by rw [val_yield]; exact fun e => h2 (tm ▸ e),
          by rw [val_yield]; exact tl ▸ h3,
          fun e => absurd e (by simp [State.compressBlock])⟩, tn.ge, ?_⟩
        intro y hy
        obtain rfl := ForInStep.yield.inj hy
        unfold turns
        dsimp only
        split <;> omega
      · rename_i hf
        split
        · exact ⟨⟨hu, by rw [val_done]; exact fun e => h2 (tm ▸ e),
            by rw [val_done]; exact tl ▸ h3, fun _ => by rw [val_done]; dsimp only; omega⟩, tn.ge,
            fun y hy => nomatch hy⟩
        · rename_i he
          exfalso
          simp only [beq_iff_eq] at he
          simp only [Bool.and_eq_true, mode_bne, beq_iff_eq, not_and] at hc
          rcases F.stop with h | h | ⟨h, h'⟩
          · exact hf (tl ▸ h)
          · exact he h
          · exact hc (tm ▸ h) h'
  split
  · exact key true
  · exact key pr

/-- After copying out (`bzlib.c:371-397`). -/
theorem pass_out {input : ByteArray} {s : State} {used : Nat} {out : ByteArray} {pr : Bool}
    {b : Nat}
    (h : Tame input (s, used, out, pr)) (ho : s.outputting = true)
    (hb : ¬ Last s → 2 * (input.size - used) + 1 = b) :
    Passed input s.blockNo b (afterOut input used s out pr) := by
  obtain ⟨h1, h2, h3, -⟩ := h
  dsimp only at h1 h2 h3
  have hs : Tame input (s, used, out, pr) := ⟨h1, h2, h3, fun e => absurd (e.symm.trans ho) (by
    decide)⟩
  have hp : Tame input (s.prepareNewBlock, used, out, pr) := ⟨h1, h2, h3, fun _ => by
    show 0 < nblockMax s.level
    unfold nblockMax
    omega⟩
  unfold afterOut
  split
  · exact ⟨hs, le_rfl, fun y hy => nomatch hy⟩
  split
  · exact ⟨hs, le_rfl, fun y hy => nomatch hy⟩
  rename_i hc
  split
  · exact ⟨hp, Nat.le_succ _, fun y hy => nomatch hy⟩
  rename_i hc'
  have hl : ¬ Last s := by
    rintro ⟨-, l1, l2, l3⟩
    simp only [Bool.and_eq_true, mode_beq, beq_iff_eq, not_and] at hc hc'
    cases hm : s.mode with
    | idle => exact h2 hm
    | running => exact l1 hm
    | flushing => exact hc' ⟨hm, l2⟩ l3
    | finishing => exact hc ⟨hm, l2⟩ l3
  rw [← hb hl]
  obtain ⟨t, n, g⟩ := pass_input hp rfl
  exact ⟨t, (Nat.le_succ _).trans n, g⟩

/-- One pass (`bzlib.c:367-400`). -/
theorem pass {input : ByteArray} (A : Nat) {x : LS} (h : Tame input x) :
    Passed input x.1.blockNo (turns input x) (hcBody input A () x) := by
  obtain ⟨s, used, out, pr⟩ := x
  generalize hb : turns input (s, used, out, pr) = b
  unfold hcBody
  dsimp only
  split
  · rename_i ho
    have hb' : ¬ Last s → 2 * (input.size - used) + 1 = b := fun hl => by
      rw [← hb, turns, ite_eq_right hl]
    split
    · have h' (k : Nat) (o : ByteArray) : Tame input ({ s with stateOutPos := k }, used, o, true) :=
        ⟨h.used, h.mode, h.level, h.room⟩
      exact pass_out (h' (s.stateOutPos + min (A - out.size) (s.zbits.size - s.stateOutPos)) _)
        ho hb'
    · exact pass_out h ho hb'
  · rename_i ho
    have hi : s.outputting = false := by simpa using ho
    unfold turns at hb
    rw [ite_eq_right (fun l : Last s => ho l.1)] at hb
    subst hb
    exact pass_input h hi

/-- The whole loop. -/
theorem loop_tame {input : ByteArray} (A : Nat) : ∀ (n : Nat) (x : LS), turns input x = n →
    Tame input x →
    Tame input (forIn (m := Id) Lean.Loop.mk x (hcBody input A)) ∧
      x.1.blockNo ≤ (forIn (m := Id) Lean.Loop.mk x (hcBody input A)).1.blockNo := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn hx
    have P := pass A hx
    rw [Bzip2.Proofs.Rle.MtfEncode.loop_unfold]
    revert P
    cases hr : hcBody input A () x with
    | done y =>
      intro P
      exact ⟨P.tame, P.number⟩
    | yield y =>
      intro P
      obtain ⟨h1, h2⟩ := ih _ (hn ▸ P.goes y rfl) y rfl P.tame
      exact ⟨h1, P.number.trans h2⟩

end Bzip2.Bridge.Fn.handle_compress
