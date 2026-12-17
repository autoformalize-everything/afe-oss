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

/-! Decode a run in registers (bzlib.c:633-660). Each new link is
checked before the next load. A differing first byte leads directly to
the last-byte write or the no-room exit. The other back edges supply
positive lengths to block 36, including the count byte plus four. -/

theorem step44 (c : Context) (n : Nat) (h67 : At67 c) (h45 : At45 c n) : At44 c n := by
  unfold At44
  intro i a x2 x1 x15 x16 x8 x9 x10 x14 room fuel
  unfold go
  iStart as hm
  wp_steps
  wp_branch hbr
  · iApply (h67 c.u.out c.u.avail)
    iFrame
  · iApply (h45 i a _ _ _ _ _ _ _ _ _ room fuel)
    iFrame

theorem step45 (c : Context) (n : Nat) (h69 : At69 c) (h46 : At46 c n) : At45 c n := by
  unfold At45
  intro i a x15 x5 x16 x8 x4 x9 x10 x14 fl room fuel
  unfold go
  iStart as hm
  wp_steps
  wp_branch hbr
  · iApply (h69 _ _ _ _ _ _ _ _)
    iFrame
  · iApply (h46 i a _ _ _ _ _ _ _ room fuel)
    iFrame

theorem step46 (c : Context) (n : Nat) (h67 : At67 c) (h47 : At47 c n) : At46 c n := by
  unfold At46
  intro i a x16 x4 x5 x14 x9 x15 x8 room fuel
  unfold go
  iStart as hm
  wp_steps
  simp only [VDec.IR.truncate32_zeroExtend64]
  wp_branch hbr
  · iApply (h67 c.u.out c.u.avail)
    iFrame
  · iApply (h47 i a _ _ _ _ _ _ _ room fuel (ttBound c.u _ hbr))
    iFrame

theorem step47 (c : Context) (n : Nat) (h50 : At50 c n) (h48 : At48 c n) : At47 c n := by
  unfold At47
  intro i a x16 x4 x5 x14 x9 x15 x8 room fuel bound
  unfold go initial mem memory
  iStart as ⟨hf, hd, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct (entry _ _ _ (x16.truncate 32) bound) with [ht] as ⟨%bs, %hlen, he, hback⟩
  wp_steps
  iApplyWand hback he as ht
  simp only [linkShift]
  wp_branch hbr
  · iApply (h50 i a _ _ _ _ _ _ _ _ room fuel (maskBound _))
    unfold initial mem memory
    iFrame
  · iApply (h48 i a _ _ _ _ _ _ _ _ _ room fuel (maskBound _))
    unfold initial mem memory
    iFrame

theorem step48 (c : Context) (n : Nat) (h52 : At52 c n) (h49 : At49 c n) : At48 c n := by
  unfold At48
  intro i a ch t x4 x14 x5 x15 x9 x2 x8 room fuel byte
  unfold go
  iStart as hm
  wp_steps
  wp_branch hbr
  · iApply (h52 i a ch t _ _ _ _ _ _ room fuel byte)
    iFrame
  · iApply (h49 i a ch _ _ _ _ _ _ _ room fuel byte)
    iFrame

theorem step49 (c : Context) (n : Nat) (h50 : At50 c n) : At49 c n := by
  unfold At49
  intro i a ch x5 x9 x2 x15 x8 x16 x14 room fuel byte
  unfold go
  iStart as hm
  wp_steps
  wp_jump
  iApply (h50 i a ch _ _ _ _ _ _ _ room fuel byte)
  iFrame

theorem step50 (c : Context) (n : Nat) (h43 : At43 c n) (h51 : At51 c) : At50 c n := by
  unfold At50
  intro i a ch x9 x2 x1 x15 x8 x16 x14 room fuel byte
  unfold go
  iStart as hm
  wp_steps
  simp only [VDec.IR.truncate32_zeroExtend64]
  wp_branch hbr
  · have pos := roomPositive a (by intro e; rw [e] at hbr; simp at hbr)
    iApply (h43 i a ch _ _ _ _ _ _ _ room fuel pos byte)
    iFrame
  · iApply (h51 _ _ _ _ _ _ _ _)
    iFrame

theorem step52 (c : Context) (n : Nat) (h67 : At67 c) (h53 : At53 c n) : At52 c n := by
  unfold At52
  intro i a ch t x4 x15 x14 x5 x8 x9 room fuel byte
  unfold go
  iStart as hm
  wp_steps
  simp only [VDec.IR.truncate32_zeroExtend64]
  wp_branch hbr
  · iApply (h67 c.u.out c.u.avail)
    iFrame
  · iApply (h53 i a ch t _ _ _ _ _ _ room fuel byte (ttBound c.u _ hbr))
    iFrame

theorem step53 (c : Context) (n : Nat) (h36 : At36 c n) (h54 : At54 c n) : At53 c n := by
  unfold At53
  intro i a ch t x4 x15 x14 x5 x8 x9 room fuel byte bound
  unfold go initial mem memory
  iStart as ⟨hf, hd, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct (entry _ _ _ t bound) with [ht] as ⟨%bs, %hlen, he, hback⟩
  wp_steps
  iApplyWand hback he as ht
  simp only [linkShift]
  wp_branch hbr
  · iApply (h36 i a ch 2#32 _ _ _ _ _ _ _ room fuel byte (.inl (by decide)))
    unfold initial mem memory
    iFrame
  · iApply (h54 i a ch 2#32 _ _ _ _ _ _ _ _ room fuel byte (.inl (by decide)))
    unfold initial mem memory
    iFrame

theorem step54 (c : Context) (n : Nat) (h36 : At36 c n) (h55 : At55 c n) : At54 c n := by
  unfold At54
  intro i a ch len t x6 x4 x5 x15 x14 x8 x9 room fuel byte run
  unfold go
  iStart as hm
  wp_steps
  wp_branch hbr
  · iApply (h36 i a ch len _ _ _ _ _ _ _ room fuel byte run)
    iFrame
  · iApply (h55 i a ch t _ _ _ _ _ _ room fuel byte)
    iFrame

theorem step55 (c : Context) (n : Nat) (h67 : At67 c) (h56 : At56 c n) : At55 c n := by
  unfold At55
  intro i a ch t x4 x15 x14 x5 x8 x9 room fuel byte
  unfold go
  iStart as hm
  wp_steps
  simp only [VDec.IR.truncate32_zeroExtend64]
  wp_branch hbr
  · iApply (h67 c.u.out c.u.avail)
    iFrame
  · iApply (h56 i a ch t _ _ _ _ _ _ room fuel byte (ttBound c.u _ hbr))
    iFrame

theorem step56 (c : Context) (n : Nat) (h36 : At36 c n) (h57 : At57 c n) : At56 c n := by
  unfold At56
  intro i a ch t x4 x15 x14 x5 x8 x9 room fuel byte bound
  unfold go initial mem memory
  iStart as ⟨hf, hd, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct (entry _ _ _ t bound) with [ht] as ⟨%bs, %hlen, he, hback⟩
  wp_steps
  iApplyWand hback he as ht
  simp only [VDec.IR.truncate32_zeroExtend64, linkShift]
  wp_branch hbr
  · iApply (h36 i a ch 3#32 _ _ _ _ _ _ _ room fuel byte (.inl (by decide)))
    unfold initial mem memory
    iFrame
  · iApply (h57 i a ch 3#32 _ _ _ _ _ _ _ _ room fuel byte (.inl (by decide)))
    unfold initial mem memory
    iFrame

theorem step57 (c : Context) (n : Nat) (h36 : At36 c n) (h58 : At58 c n) : At57 c n := by
  unfold At57
  intro i a ch len t x7 x4 x5 x15 x8 x9 x14 room fuel byte run
  unfold go
  iStart as hm
  wp_steps
  simp only [VDec.IR.truncate32_zeroExtend64]
  wp_branch hbr
  · iApply (h36 i a ch len _ _ _ _ _ _ _ room fuel byte run)
    iFrame
  · iApply (h58 i a ch t _ _ _ _ _ room fuel byte)
    iFrame

theorem step58 (c : Context) (n : Nat) (h67 : At67 c) (h59 : At59 c n) : At58 c n := by
  unfold At58
  intro i a ch t x4 x15 x8 x9 x14 room fuel byte
  unfold go
  iStart as hm
  wp_steps
  simp only [VDec.IR.truncate32_zeroExtend64]
  wp_branch hbr
  · iApply (h67 c.u.out c.u.avail)
    iFrame
  · iApply (h59 i a ch t _ _ _ _ _ room fuel byte (ttBound c.u _ hbr))
    iFrame

theorem step59 (c : Context) (n : Nat) (h67 : At67 c) (h60 : At60 c n) : At59 c n := by
  unfold At59
  intro i a ch t x4 x15 x8 x9 x14 room fuel byte bound
  unfold go initial mem memory
  iStart as ⟨hf, hd, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct (entry _ _ _ t bound) with [ht] as ⟨%bs, %hlen, he, hback⟩
  wp_steps
  iApplyWand hback he as ht
  simp only [VDec.IR.truncate32_zeroExtend64, linkShift]
  wp_branch hbr
  · iApply (h67 c.u.out c.u.avail)
    unfold mem memory
    iFrame
  · iApply (h60 i a ch _ _ _ _ _ _ _ room fuel byte (ttBound c.u _ hbr))
    unfold initial mem memory
    iFrame

theorem step60 (c : Context) (n : Nat) (h36 : At36 c n) : At60 c n := by
  unfold At60
  intro i a ch t x16 x4 x15 x8 x9 x14 room fuel byte bound
  unfold go initial mem memory
  iStart as ⟨hf, hd, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct (entry _ _ _ t bound) with [ht] as ⟨%bs, %hlen, he, hback⟩
  wp_steps
  iApplyWand hback he as ht
  wp_jump
  iApply (h36 i a ch _ _ _ _ _ _ _ _ room fuel byte (.inl (longRun _)))
  unfold initial mem memory
  iFrame

end Bzip2ProofLib.Fn.unRLE_obuf_to_output_FAST
