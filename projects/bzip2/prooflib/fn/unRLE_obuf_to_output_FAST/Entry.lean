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

/-! Dispatch on blockRandomised (bzlib.c:540). With no initial run, the
plain path can reach the new-run test without writing. Starting its
induction at avail_out + 1 allows exactly that initial transition. -/

theorem step0 (c : Context) (h35 : At35 c) (h1 : At1 c) : At0 c := by
  unfold At0
  unfold go initial mem memory fixed
  iStart as ⟨⟨hs, hf, hz, hptr, hsave⟩, hd, hnext, ha, ho, ht, hrn, hct⟩
  wp_steps
  wp_branch hbr
  · iApply (h35)
    unfold initial mem memory fixed
    iFrame
  · have random : c.u.rnd ≠ 0 := by
      intro e; rw [e] at hbr; simp at hbr
    iApply (h1 random)
    unfold initial mem memory fixed
    iFrame

theorem step1 (c : Context) (h66 : At66 c) (h2 : At2 c) : At1 c := by
  unfold At1
  intro random
  unfold go initial mem memory fixed
  iStart as ⟨⟨hs, hf, hz, hptr, hsave⟩, hd, hnext, ha, ho, ht, hrn, hct⟩
  wp_steps
  wp_branch hbr
  · iApply (h66 c.u.out c.u.avail _)
    unfold mem memory fixed
    iFrame
  · have pos := roomPositive c.u.avail (by intro e; rw [e] at hbr; simp at hbr)
    iApply (h2 random pos)
    unfold initial mem memory fixed
    iFrame

theorem step2 (c : Context) (h4 : ∀ n, At4 c n) : At2 c := by
  unfold At2
  intro random pos
  unfold go initial mem memory fields wordCell
  iStart as ⟨hf, ⟨hb, hl, hn, hr, hp, hk, hu, hc, hlo, hhi⟩, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct hl as ⟨%l, hl⟩
  wp_steps
  iDestruct (hideW _ _) with [hl] as hl
  wp_jump
  iApply (h4 c.u.avail.toNat 0 c.u.avail _ _ _ (by omega) (by omega) random pos)
  unfold mem memory fields wordCell
  iFrame

theorem step35 (c : Context) (h36 : ∀ n, At36 c n) : At35 c := by
  unfold At35
  unfold go initial mem memory fixed fields wordCell byteCell
  iStart as ⟨⟨hs, hf, hz, hptr, hsave⟩, ⟨hb, hl, hn, hr, hp, hk, hu, hc, hlo, hhi⟩, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct hb as ⟨%b, hb⟩
  iDestruct hl as ⟨%l, hl⟩
  iDestruct hc as ⟨%crc, hc⟩
  iDestruct hu as ⟨%u, hu⟩
  iDestruct hp as ⟨%p, hp⟩
  iDestruct hk as ⟨%k, hk⟩
  iDestruct (joinPos c.s p k) with [hp hk] as hpk
  wp_steps
  rw [show BitVec.zeroExtend 64 64080#32 = 64080#64 by rfl]
  wp_steps
  iDestruct (hideB _ _) with [hb] as hb
  iDestruct (hideW _ _) with [hl] as hl
  iDestruct (hideW _ _) with [hc] as hc
  iDestruct (hideW _ _) with [hu] as hu
  iDestruct (splitPos c.s p k) with [hpk] as [hp hk]
  wp_jump
  rw [show c.u.out = cursor c.u 0 by simp [cursor],
    show (34464#32 &&& 65535#32 ||| 65536#32) = 100000#32 by rfl]
  iApply (h36 (c.u.avail.toNat + 1) 0 c.u.avail (b.zeroExtend 32) l _ _ _ _ _ _ _
    (by omega) (by omega) (byteBound b) (.inr (by omega)))
  unfold initial mem memory fixed fields wordCell byteCell
  iFrame

end Bzip2ProofLib.Fn.unRLE_obuf_to_output_FAST
