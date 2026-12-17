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

theorem step3 (c : Context) (n : Nat) (h61 : At61 c) (h4 : ∀ m < n, At4 c m) : At3 c n := by
  unfold At3
  intro i a x8 x13 x14 room fuel random
  unfold go
  iStart as hm
  wp_steps
  simp only [VDec.IR.truncate32_zeroExtend64]
  wp_branch hbr
  · iApply (h61 (cursor c.u i) a)
    iFrame
  · have pos : 0 < a.toNat := by
      apply Classical.byContradiction; intro h
      have e : a = 0#32 := BitVec.eq_of_toNat_eq (by change _ = 0; omega)
      rw [e] at hbr; simp at hbr
    iApply (h4 a.toNat fuel i a _ _ _ room (Nat.le_refl _) random pos)
    iFrame

theorem step4 (c : Context) (n : Nat) (h31 : At31 c n) (h5 : At5 c n) : At4 c n := by
  unfold At4
  intro i a x8 x13 x14 room fuel random pos
  unfold go
  iStart as hm
  wp_steps
  wp_branch hbr
  · iApply (h31 i a _ _ room fuel random pos)
    iFrame
  · iApply (h5 i a _ _ room fuel random)
    iFrame

theorem step30 (c : Context) (n : Nat) (h66 : At66 c) (h31 : At31 c n) : At30 c n := by
  unfold At30
  intro i a x13 x14 room fuel random
  unfold go mem memory
  iStart as ⟨hf, hd, hnext, ha, ho, ht, hrn, hct⟩
  wp_steps
  wp_branch hbr
  · iApply (h66 (cursor c.u i) a _)
    unfold mem memory
    iFrame
  · have pos : 0 < a.toNat := by
      apply Classical.byContradiction; intro h
      have e : a = 0#32 := BitVec.eq_of_toNat_eq (by change _ = 0; omega)
      rw [e] at hbr; simp at hbr
    iApply (h31 i a _ _ room fuel random pos)
    unfold mem memory
    iFrame

theorem step31 (c : Context) (n : Nat) (h3 : At3 c n) (h32 : At32 c n) : At31 c n := by
  unfold At31
  intro i a x13 x14 room fuel random pos
  unfold go mem memory fixed fields wordCell byteCell
  iStart as ⟨⟨hs, hf, hz, hptr, hsave⟩, ⟨hb, hl, hn, hr, hp, hk, hu, hc, hlo, hhi⟩, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct hb as ⟨%b, hb⟩
  iDestruct hc as ⟨%crc, hc⟩
  iDestruct hlo as ⟨%lo, hlo⟩
  iDestruct hl as ⟨%l, hl⟩
  iDestruct (outputByte c.u i (by omega)) with [ho] as ⟨%bs, %hlen, hout, hput⟩
  iDestruct (entry _ _ _ _ (crcBound c.u (b.zeroExtend 32) crc (byteBound b)))
    with [hct] as ⟨%cs, %hclen, he, hback⟩
  wp_steps
  wp_steps
  iApplyWand hback he as hct
  iSpecialize hput with b
  iApplyWand hput hout as ho
  iDestruct (joinCount c.u.strm a lo) with [ha hlo] as hpair
  wp_steps
  iDestruct (storedCount _ _ _) with [hpair] as [ha hlo]
  iDestruct (hideB _ _) with [hb] as hb
  iDestruct (hideW _ _) with [hc] as hc
  iDestruct (hideW _ _) with [hl] as hl
  have rem := predRoom a pos
  wp_branch hbr
  · iApply (h3 (i + 1) (a - 1#32) _ _ _ (by omega) (by omega) random)
    unfold mem memory fixed fields wordCell byteCell
    iFrame
  · iApply (h32 (i + 1) (a - 1#32) _ _ _ (by omega) (by omega) random)
    unfold mem memory fixed fields wordCell byteCell
    iFrame

theorem step32 (c : Context) (n : Nat) (h3 : At3 c n) : At32 c n := by
  unfold At32
  intro i a x8 x13 x14 room fuel random
  unfold go mem memory fields wordCell
  iStart as ⟨hf, ⟨hb, hl, hn, hr, hp, hk, hu, hc, hlo, hhi⟩, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct hhi as ⟨%hi, hhi⟩
  wp_steps
  iDestruct (hideW _ _) with [hhi] as hhi
  wp_jump
  iApply (h3 i a _ _ _ room fuel random)
  unfold mem memory fields wordCell
  iFrame

end Bzip2ProofLib.Fn.unRLE_obuf_to_output_FAST
