module

public import fn.unRLE_obuf_to_output_FAST.Invariants
import ProofLib.IPM

public section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Bzip2ProofLib.Fn.unRLE_obuf_to_output_FAST

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VDec.IR VDec.Lift VDec.V2
open Bzip2ProofLib.Atoms.Bzlib Bzip2ProofLib.Decomp.unRLE_obuf_to_output_FAST

/-! Finish the pending run (bzlib.c:610-630). Blocks 39 and 40 write all
but the last byte, stopping if the buffer fills. Block 42 accounts for
that prefix. Block 43 writes the last byte and decreases the outer bound. -/

theorem step36 (c : Context) (n : Nat) (h44 : ∀ m < n, At44 c m) (h37 : At37 c n) : At36 c n := by
  unfold At36
  intro i a ch len x2 x1 x15 x8 x16 x9 x14 room fuel byte run
  unfold go
  iStart as hm
  wp_steps
  simp only [VDec.IR.truncate32_zeroExtend64]
  wp_branch hbr
  · rw [conditionHolds_LT_subPState] at hbr
    have smaller : a.toNat < n := run.resolve_left (by simp [hbr])
    iApply (h44 a.toNat smaller i a _ _ _ _ _ _ _ _ room (Nat.le_refl _))
    iFrame
  · iApply (h37 i a ch _ _ _ _ _ _ _ _ room fuel byte)
    iFrame

theorem step37 (c : Context) (n : Nat) (h63 : At63 c) (h38 : At38 c n) : At37 c n := by
  unfold At37
  intro i a ch x8 x3 x9 x2 x16 x1 x15 x14 room fuel byte
  unfold go
  iStart as hm
  wp_steps
  simp only [VDec.IR.truncate32_zeroExtend64]
  wp_branch hbr
  · iApply (h63 _ _ _ _ _ _ _ _ _)
    iFrame
  · have pos := roomPositive a (by intro e; rw [e] at hbr; simp at hbr)
    iApply (h38 i a ch _ _ _ _ _ _ _ _ room fuel pos byte)
    iFrame

theorem step38 (c : Context) (n : Nat) (h39 : ∀ k, At39 c n k) : At38 c n := by
  unfold At38
  intro i a ch x3 x9 x8 x2 x1 x15 x16 x14 room fuel pos byte
  unfold go
  iStart as hm
  wp_steps
  simp only [VDec.IR.truncate32_zeroExtend64]
  wp_jump
  iApply (h39 a.toNat i a 0 ch _ _ _ _ _ _ _ _ _ room fuel pos (by omega) byte)
  iFrame

theorem step39 (c : Context) (n : Nat) (k : Nat)
    (h42 : At42 c n) (h40 : At40 c n k) : At39 c n k := by
  unfold At39
  intro i a j ch x6 x9 x8 x2 x1 x15 x3 x16 x14 room fuel inside inner byte
  unfold go
  iStart as hm
  wp_steps
  wp_branch hbr
  · iApply (h42 i a j ch _ _ _ _ _ _ _ room fuel inside byte)
    iFrame
  · iApply (h40 i a j ch _ _ _ _ _ _ _ _ _ room fuel inside inner byte)
    iFrame

theorem step40 (c : Context) (n : Nat) (k : Nat)
    (h39 : ∀ m < k, At39 c n m) (h41 : At41 c) : At40 c n k := by
  unfold At40
  intro i a j ch x9 x6 x3 x8 x2 x1 x15 x16 x14 room fuel inside inner byte
  unfold go initial mem memory
  iStart as ⟨hf, hd, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct (outputByte c.u (i + j) (by omega)) with [ho] as ⟨%bs, %hlen, hout, hput⟩
  iDestruct (entry _ _ _ _ (crcBound c.u ch (x9.truncate 32) byte))
    with [hct] as ⟨%cs, %hclen, he, hback⟩
  wp_steps
  simp only [VDec.IR.truncate32_zeroExtend64]
  wp_steps
  iApplyWand hback he as hct
  iSpecialize hput with (ch.truncate 8)
  iApplyWand hput hout as ho
  rw [show BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) by rw [BitVec.ofNat_add]]
  simp only [truncate32_ofNat64]
  wp_branch hbr
  · simp only [conditionHolds_NE_subPState, bne_iff_ne] at hbr
    have step : j + 1 < a.toNat := by
      apply Classical.byContradiction; intro h
      have eq : j + 1 = a.toNat := by omega
      apply hbr
      rw [eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    iApply (h39 (a.toNat - (j + 1)) (by omega) i a (j + 1) ch _ _ _ _ _ _ _ _ _
      room fuel step (Nat.le_refl _) byte)
    unfold initial mem memory
    iFrame
  · iApply (h41 _ _ _ _ _ _ _ _ _)
    unfold initial mem memory
    iFrame

theorem step42 (c : Context) (n : Nat) (h68 : At68 c) (h43 : At43 c n) : At42 c n := by
  unfold At42
  intro i a j ch x9 x8 x2 x1 x15 x16 x14 room fuel inside byte
  unfold go
  iStart as hm
  wp_steps
  have rem := skipRoom a j inside
  simp only [VDec.IR.truncate32_zeroExtend64, truncate32_ofNat64]
  wp_branch hbr
  · iApply (h68 _ _ _ _ _ _ _ _)
    iFrame
  · iApply (h43 (i + j) (a - BitVec.ofNat 32 j) ch _ _ _ _ _ _ _ (by omega) (by omega) (by omega) byte)
    iFrame

theorem step43 (c : Context) (n : Nat) (h44 : ∀ m < n, At44 c m) : At43 c n := by
  unfold At43
  intro i a ch x9 x2 x1 x15 x16 x8 x14 room fuel pos byte
  unfold go initial mem memory
  iStart as ⟨hf, hd, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct (outputByte c.u i (by omega)) with [ho] as ⟨%bs, %hlen, hout, hput⟩
  iDestruct (entry _ _ _ _ (crcBound c.u ch (x9.truncate 32) byte))
    with [hct] as ⟨%cs, %hclen, he, hback⟩
  wp_steps
  simp only [VDec.IR.truncate32_zeroExtend64]
  wp_steps
  iApplyWand hback he as hct
  iSpecialize hput with (ch.truncate 8)
  iApplyWand hput hout as ho
  have rem := predRoom a pos
  wp_jump
  iApply (h44 (a - 1#32).toNat (by omega) (i + 1) (a - 1#32) _ _ _ _ _ _ _ _ (by omega) (Nat.le_refl _))
  unfold initial mem memory
  iFrame

end Bzip2ProofLib.Fn.unRLE_obuf_to_output_FAST
