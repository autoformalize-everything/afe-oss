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

/-! Start a run and read the first two lookahead bytes (bzlib.c:557-574).
The tt bound comes from the preceding compare. Each optional reload of
the randomisation mask uses the bound carried by randomIndex. -/

theorem step5 (c : Context) (n : Nat) (h61 : At61 c) (h6 : At6 c n) : At5 c n := by
  unfold At5
  intro i a x13 x14 room fuel random
  unfold go mem memory fixed fields wordCell
  iStart as ⟨⟨hs, hf, hz, hptr, hsave⟩, ⟨hb, hl, hn, hr, hp, hk, hu, hc, hlo, hhi⟩, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct hu as ⟨%u, hu⟩
  wp_steps
  iDestruct (hideW _ _) with [hu] as hu
  wp_branch hbr
  · iApply (h61 (cursor c.u i) a)
    unfold mem memory fixed fields wordCell
    iFrame
  · iApply (h6 i a _ _ _ _ _ room fuel random)
    unfold mem memory fixed fields wordCell
    iFrame

theorem step6 (c : Context) (n : Nat) (h66 : At66 c) (h7 : At7 c n) : At6 c n := by
  unfold At6
  intro i a x16 x18 x13 x14 fl room fuel random
  unfold go
  iStart as hm
  wp_steps
  wp_branch hbr
  · iApply (h66 (cursor c.u i) a _)
    iFrame
  · iApply (h7 i a _ _ _ _ _ room fuel random)
    iFrame

theorem step7 (c : Context) (n : Nat) (h66 : At66 c) (h8 : At8 c n) : At7 c n := by
  unfold At7
  intro i a x8 x16 x18 x13 x14 room fuel random
  unfold go mem memory fixed fields wordCell byteCell
  iStart as ⟨⟨hs, hf, hz, hptr, hsave⟩, ⟨hb, hl, hn, hr, hp, hk, hu, hc, hlo, hhi⟩, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct hl as ⟨%l, hl⟩
  iDestruct hp as ⟨%p, hp⟩
  iDestruct hk as ⟨%k, hk⟩
  iDestruct hb as ⟨%b, hb⟩
  iDestruct (joinPos c.s p k) with [hp hk] as hpk
  wp_steps
  iDestruct (hideW _ _) with [hl] as hl
  iDestruct (splitPos c.s p k) with [hpk] as [hp hk]
  iDestruct (hideB _ _) with [hb] as hb
  simp only [truncate32_ofNat64]
  wp_branch hbr
  · iApply (h66 (cursor c.u i) a _)
    unfold mem memory fixed fields wordCell byteCell
    iFrame
  · iApply (h8 i a _ _ _ _ _ _ room fuel random (ttBound c.u _ hbr))
    unfold mem memory fixed fields wordCell byteCell
    iFrame

theorem step8 (c : Context) (n : Nat) (h10 : At10 c n) (h9 : At9 c n) : At8 c n := by
  unfold At8
  intro i a t x16 x18 x1 x13 x14 room fuel random bound
  unfold go mem memory fixed fields wordCell
  iStart as ⟨⟨hs, hf, hz, hptr, hsave⟩, ⟨hb, hl, hn, hr, hp, hk, hu, hc, hlo, hhi⟩, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct hn as ⟨%toGo, hn⟩
  iDestruct hp as ⟨%p, hp⟩
  iDestruct (entry _ _ _ t bound) with [ht] as ⟨%bs, %hlen, he, hback⟩
  wp_steps
  iApplyWand hback he as ht
  iDestruct (hideW _ _) with [hn] as hn
  iDestruct (hideW _ _) with [hp] as hp
  simp only [VDec.IR.truncate32_zeroExtend64, linkShift]
  wp_branch hbr
  · iApply (h10 i a _ _ _ _ _ _ _ _ room fuel random)
    unfold mem memory fixed fields wordCell
    iFrame
  · iApply (h9 i a _ _ _ _ _ _ _ room fuel random)
    unfold mem memory fixed fields wordCell
    iFrame

theorem step9 (c : Context) (n : Nat) (h10 : At10 c n) : At9 c n := by
  unfold At9
  intro i a t x16 x18 x4 x1 x13 x14 room fuel random
  unfold go mem memory fields randomIndex
  iStart as ⟨hf, ⟨hb, hl, hn, hr, hp, hk, hu, hc, hlo, hhi⟩, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct hr as ⟨%r, %hrange, hr⟩
  have lt := hrange random
  have hbnd : 4 * r.toNat + 4 ≤ c.u.nums.length := by
    have := c.u.hr
    omega
  iDestruct (entry _ _ _ r hbnd) with [hrn] as ⟨%bs, %hlen, he, hback⟩
  wp_steps
  rw [randExtend r lt]
  wp_steps
  iApplyWand hback he as hrn
  simp only [VDec.IR.truncate32_zeroExtend64]
  iDestruct (randNext r lt _ c.u.rnd) with [hr] as hr
  wp_jump
  iApply (h10 i a t _ _ _ _ _ _ _ room fuel random)
  unfold mem memory fields randomIndex
  iFrame

theorem step10 (c : Context) (n : Nat) (h30 : At30 c n) (h11 : At11 c n) : At10 c n := by
  unfold At10
  intro i a t x2 x16 x18 x4 x1 x13 x14 room fuel random
  unfold go mem memory fields wordCell
  iStart as ⟨hf, ⟨hb, hl, hn, hr, hp, hk, hu, hc, hlo, hhi⟩, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct hn as ⟨%toGo, hn⟩
  iDestruct hu as ⟨%u, hu⟩
  wp_steps
  iDestruct (hideW _ _) with [hn] as hn
  iDestruct (hideW _ _) with [hu] as hu
  wp_branch hbr
  · iApply (h30 i a _ _ room fuel random)
    unfold mem memory fields wordCell
    iFrame
  · iApply (h11 i a t _ _ _ _ _ _ _ _ room fuel random)
    unfold mem memory fields wordCell
    iFrame

theorem step11 (c : Context) (n : Nat) (h29 : At29 c n) (h12 : At12 c n) : At11 c n := by
  unfold At11
  intro i a t x5 x4 x1 x13 x16 x2 x18 x14 room fuel random
  unfold go
  iStart as hm
  wp_steps
  wp_branch hbr
  · iApply (h29 i a _ _ _ room fuel random)
    iFrame
  · iApply (h12 i a t _ _ _ _ _ _ _ room fuel random)
    iFrame

theorem step12 (c : Context) (n : Nat) (h67 : At67 c) (h13 : At13 c n) : At12 c n := by
  unfold At12
  intro i a t x13 x5 x16 x2 x18 x1 x14 room fuel random
  unfold go mem memory fields wordCell
  iStart as ⟨hf, ⟨hb, hl, hn, hr, hp, hk, hu, hc, hlo, hhi⟩, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct hl as ⟨%l, hl⟩
  wp_steps
  iDestruct (hideW _ _) with [hl] as hl
  simp only [VDec.IR.truncate32_zeroExtend64]
  wp_branch hbr
  · iApply (h67 (cursor c.u i) a)
    unfold mem memory fields wordCell
    iFrame
  · iApply (h13 i a t _ _ _ _ _ _ _ room fuel random (ttBound c.u _ hbr))
    unfold mem memory fields wordCell
    iFrame

theorem step13 (c : Context) (n : Nat) (h15 : At15 c n) (h14 : At14 c n) : At13 c n := by
  unfold At13
  intro i a t x5 x16 x2 x18 x1 x14 x13 room fuel random bound
  unfold go mem memory fields wordCell
  iStart as ⟨hf, ⟨hb, hl, hn, hr, hp, hk, hu, hc, hlo, hhi⟩, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct hp as ⟨%p, hp⟩
  iDestruct (entry _ _ _ t bound) with [ht] as ⟨%bs, %hlen, he, hback⟩
  wp_steps
  iApplyWand hback he as ht
  iDestruct (hideW _ _) with [hp] as hp
  simp only [VDec.IR.truncate32_zeroExtend64, linkShift]
  wp_branch hbr
  · iApply (h15 i a _ _ _ _ _ _ _ _ _ room fuel random)
    unfold mem memory fields wordCell
    iFrame
  · iApply (h14 i a _ _ _ _ _ _ _ _ room fuel random)
    unfold mem memory fields wordCell
    iFrame

theorem step14 (c : Context) (n : Nat) (h15 : At15 c n) : At14 c n := by
  unfold At14
  intro i a t x16 x2 x18 x6 x1 x14 x13 room fuel random
  unfold go mem memory fields randomIndex
  iStart as ⟨hf, ⟨hb, hl, hn, hr, hp, hk, hu, hc, hlo, hhi⟩, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct hr as ⟨%r, %hrange, hr⟩
  have lt := hrange random
  have hbnd : 4 * r.toNat + 4 ≤ c.u.nums.length := by
    have := c.u.hr
    omega
  iDestruct (entry _ _ _ r hbnd) with [hrn] as ⟨%bs, %hlen, he, hback⟩
  wp_steps
  rw [randExtend r lt]
  wp_steps
  iApplyWand hback he as hrn
  simp only [VDec.IR.truncate32_zeroExtend64]
  iDestruct (randNext r lt _ c.u.rnd) with [hr] as hr
  wp_jump
  iApply (h15 i a t _ _ _ _ _ _ _ _ room fuel random)
  unfold mem memory fields randomIndex
  iFrame

theorem step15 (c : Context) (n : Nat) (h30 : At30 c n) (h16 : At16 c n) : At15 c n := by
  unfold At15
  intro i a t x5 x16 x2 x18 x6 x1 x14 x13 room fuel random
  unfold go mem memory fields wordCell
  iStart as ⟨hf, ⟨hb, hl, hn, hr, hp, hk, hu, hc, hlo, hhi⟩, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct hn as ⟨%toGo, hn⟩
  iDestruct hu as ⟨%u, hu⟩
  wp_steps
  iDestruct (hideW _ _) with [hn] as hn
  iDestruct (hideW _ _) with [hu] as hu
  wp_branch hbr
  · iApply (h30 i a _ _ room fuel random)
    unfold mem memory fields wordCell
    iFrame
  · iApply (h16 i a t _ _ _ _ _ _ _ _ room fuel random)
    unfold mem memory fields wordCell
    iFrame

theorem step16 (c : Context) (n : Nat) (h33 : At33 c n) (h17 : At17 c n) : At16 c n := by
  unfold At16
  intro i a t x5 x6 x1 x14 x16 x3 x18 x13 room fuel random
  unfold go
  iStart as hm
  wp_steps
  wp_branch hbr
  · iApply (h33 i a _ _ _ room fuel random)
    iFrame
  · iApply (h17 i a t _ _ _ _ _ _ _ room fuel random)
    iFrame

end Bzip2ProofLib.Fn.unRLE_obuf_to_output_FAST
