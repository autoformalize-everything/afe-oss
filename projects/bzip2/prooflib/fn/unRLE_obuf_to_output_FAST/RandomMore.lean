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

/-! Third lookahead byte, count and next k0 (bzlib.c:576-586). Blocks
29, 33 and 34 save a differing byte after the first, second or third
comparison (bzlib.c:568, bzlib.c:574, bzlib.c:580). -/

theorem step17 (c : Context) (n : Nat) (h67 : At67 c) (h18 : At18 c n) : At17 c n := by
  unfold At17
  intro i a t x14 x5 x16 x3 x18 x1 x13 room fuel random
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
  · iApply (h18 i a t _ _ _ _ _ _ _ room fuel random (ttBound c.u _ hbr))
    unfold mem memory fields wordCell
    iFrame

theorem step18 (c : Context) (n : Nat) (h20 : At20 c n) (h19 : At19 c n) : At18 c n := by
  unfold At18
  intro i a t x5 x16 x3 x18 x1 x13 x14 room fuel random bound
  unfold go mem memory fields wordCell
  iStart as ⟨hf, ⟨hb, hl, hn, hr, hp, hk, hu, hc, hlo, hhi⟩, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct hp as ⟨%p, hp⟩
  iDestruct (entry _ _ _ t bound) with [ht] as ⟨%bs, %hlen, he, hback⟩
  wp_steps
  iApplyWand hback he as ht
  iDestruct (hideW _ _) with [hp] as hp
  simp only [VDec.IR.truncate32_zeroExtend64, linkShift]
  wp_branch hbr
  · iApply (h20 i a _ _ _ _ _ _ _ _ _ room fuel random)
    unfold mem memory fields wordCell
    iFrame
  · iApply (h19 i a _ _ _ _ _ _ _ _ room fuel random)
    unfold mem memory fields wordCell
    iFrame

theorem step19 (c : Context) (n : Nat) (h20 : At20 c n) : At19 c n := by
  unfold At19
  intro i a t x16 x3 x18 x6 x1 x13 x14 room fuel random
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
  iApply (h20 i a t _ _ _ _ _ _ _ _ room fuel random)
  unfold mem memory fields randomIndex
  iFrame

theorem step20 (c : Context) (n : Nat) (h30 : At30 c n) (h21 : At21 c n) : At20 c n := by
  unfold At20
  intro i a t x5 x16 x3 x18 x6 x1 x13 x14 room fuel random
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
  · iApply (h21 i a t _ _ _ _ _ _ room fuel random)
    unfold mem memory fields wordCell
    iFrame

theorem step21 (c : Context) (n : Nat) (h34 : At34 c n) (h22 : At22 c n) : At21 c n := by
  unfold At21
  intro i a t x4 x6 x1 x16 x13 x14 room fuel random
  unfold go
  iStart as hm
  wp_steps
  wp_branch hbr
  · iApply (h34 i a _ _ _ room fuel random)
    iFrame
  · iApply (h22 i a t _ _ _ _ room fuel random)
    iFrame

theorem step22 (c : Context) (n : Nat) (h67 : At67 c) (h23 : At23 c n) : At22 c n := by
  unfold At22
  intro i a t x4 x16 x13 x14 room fuel random
  unfold go
  iStart as hm
  wp_steps
  simp only [VDec.IR.truncate32_zeroExtend64]
  wp_branch hbr
  · iApply (h67 (cursor c.u i) a)
    iFrame
  · iApply (h23 i a t _ _ _ _ room fuel random (ttBound c.u _ hbr))
    iFrame

theorem step23 (c : Context) (n : Nat) (h25 : At25 c n) (h24 : At24 c n) : At23 c n := by
  unfold At23
  intro i a t x4 x16 x13 x14 room fuel random bound
  unfold go mem memory fields wordCell
  iStart as ⟨hf, ⟨hb, hl, hn, hr, hp, hk, hu, hc, hlo, hhi⟩, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct hp as ⟨%p, hp⟩
  iDestruct (entry _ _ _ t bound) with [ht] as ⟨%bs, %hlen, he, hback⟩
  wp_steps
  iApplyWand hback he as ht
  iDestruct (hideW _ _) with [hp] as hp
  simp only [VDec.IR.truncate32_zeroExtend64, linkShift]
  wp_branch hbr
  · iApply (h25 i a _ _ _ _ _ _ room fuel random)
    unfold mem memory fields wordCell
    iFrame
  · iApply (h24 i a _ _ _ _ _ room fuel random)
    unfold mem memory fields wordCell
    iFrame

theorem step24 (c : Context) (n : Nat) (h25 : At25 c n) : At24 c n := by
  unfold At24
  intro i a t x2 x16 x13 x14 room fuel random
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
  iApply (h25 i a t _ _ _ _ _ room fuel random)
  unfold mem memory fields randomIndex
  iFrame

theorem step25 (c : Context) (n : Nat) (h67 : At67 c) (h26 : At26 c n) : At25 c n := by
  unfold At25
  intro i a t x4 x2 x16 x13 x14 room fuel random
  unfold go mem memory fields wordCell
  iStart as ⟨hf, ⟨hb, hl, hn, hr, hp, hk, hu, hc, hlo, hhi⟩, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct hn as ⟨%toGo, hn⟩
  iDestruct hu as ⟨%u, hu⟩
  iDestruct hl as ⟨%l, hl⟩
  wp_steps
  iDestruct (hideW _ _) with [hn] as hn
  iDestruct (hideW _ _) with [hu] as hu
  iDestruct (hideW _ _) with [hl] as hl
  simp only [VDec.IR.truncate32_zeroExtend64]
  wp_branch hbr
  · iApply (h67 (cursor c.u i) a)
    unfold mem memory fields wordCell
    iFrame
  · iApply (h26 i a t _ _ _ _ room fuel random (ttBound c.u _ hbr))
    unfold mem memory fields wordCell
    iFrame

theorem step26 (c : Context) (n : Nat) (h28 : At28 c n) (h27 : At27 c n) : At26 c n := by
  unfold At26
  intro i a t x1 x16 x13 x14 room fuel random bound
  unfold go mem memory fields wordCell
  iStart as ⟨hf, ⟨hb, hl, hn, hr, hp, hk, hu, hc, hlo, hhi⟩, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct hp as ⟨%p, hp⟩
  iDestruct hk as ⟨%k, hk⟩
  iDestruct (joinPos c.s p k) with [hp hk] as hpk
  iDestruct (entry _ _ _ t bound) with [ht] as ⟨%bs, %hlen, he, hback⟩
  wp_steps
  iApplyWand hback he as ht
  iDestruct (storedPos c.s _) with [hpk] as [hp hk]
  wp_branch hbr
  · iApply (h28 i a _ _ _ _ _ room fuel random)
    unfold mem memory fields wordCell
    iFrame
  · iApply (h27 i a _ _ _ _ room fuel random)
    unfold mem memory fields wordCell
    iFrame

theorem step27 (c : Context) (n : Nat) (h28 : At28 c n) : At27 c n := by
  unfold At27
  intro i a x16 x8 x13 x14 room fuel random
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
  iApply (h28 i a _ _ _ _ _ room fuel random)
  unfold mem memory fields randomIndex
  iFrame

theorem step28 (c : Context) (n : Nat) (h30 : At30 c n) : At28 c n := by
  unfold At28
  intro i a x1 x16 x8 x13 x14 room fuel random
  unfold go mem memory fields wordCell
  iStart as ⟨hf, ⟨hb, hl, hn, hr, hp, hk, hu, hc, hlo, hhi⟩, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct hn as ⟨%toGo, hn⟩
  iDestruct hu as ⟨%u, hu⟩
  iDestruct hk as ⟨%k, hk⟩
  wp_steps
  iDestruct (hideW _ _) with [hn] as hn
  iDestruct (hideW _ _) with [hu] as hu
  iDestruct (hideW _ _) with [hk] as hk
  wp_jump
  iApply (h30 i a _ _ room fuel random)
  unfold mem memory fields wordCell
  iFrame

theorem step29 (c : Context) (n : Nat) (h30 : At30 c n) : At29 c n := by
  unfold At29
  intro i a x4 x13 x14 room fuel random
  unfold go mem memory fields wordCell
  iStart as ⟨hf, ⟨hb, hl, hn, hr, hp, hk, hu, hc, hlo, hhi⟩, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct hk as ⟨%k, hk⟩
  wp_steps
  iDestruct (hideW _ _) with [hk] as hk
  wp_jump
  iApply (h30 i a _ _ room fuel random)
  unfold mem memory fields wordCell
  iFrame

theorem step33 (c : Context) (n : Nat) (h30 : At30 c n) : At33 c n := by
  unfold At33
  intro i a x2 x13 x14 room fuel random
  unfold go mem memory fields wordCell
  iStart as ⟨hf, ⟨hb, hl, hn, hr, hp, hk, hu, hc, hlo, hhi⟩, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct hk as ⟨%k, hk⟩
  wp_steps
  iDestruct (hideW _ _) with [hk] as hk
  wp_jump
  iApply (h30 i a _ _ room fuel random)
  unfold mem memory fields wordCell
  iFrame

theorem step34 (c : Context) (n : Nat) (h30 : At30 c n) : At34 c n := by
  unfold At34
  intro i a x18 x13 x14 room fuel random
  unfold go mem memory fields wordCell
  iStart as ⟨hf, ⟨hb, hl, hn, hr, hp, hk, hu, hc, hlo, hhi⟩, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct hk as ⟨%k, hk⟩
  wp_steps
  iDestruct (hideW _ _) with [hk] as hk
  wp_jump
  iApply (h30 i a _ _ room fuel random)
  unfold mem memory fields wordCell
  iFrame

end Bzip2ProofLib.Fn.unRLE_obuf_to_output_FAST
