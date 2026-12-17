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

/-! The three return sites accept arbitrary cursor values. The plain
success path first updates the totals and saves the local state
(bzlib.c:663-679). Corruption at bzlib.c:633-634 bypasses those stores. -/

theorem step61 (c : Context) : At61 c := by
  unfold At61
  intro p a
  unfold go
  iStart as hm
  wp_steps
  wp_ret_raw
  unfold done
  iExists p, a
  iFrame

theorem step66 (c : Context) : At66 c := by
  unfold At66
  intro p a x8
  unfold go
  iStart as hm
  wp_steps
  wp_ret_raw
  unfold done
  iExists p, a
  iFrame

theorem step67 (c : Context) : At67 c := by
  unfold At67
  intro p a
  unfold go
  iStart as hm
  wp_steps
  wp_ret_raw
  unfold done
  iExists p, a
  iFrame

theorem step65 (c : Context) (h66 : At66 c) : At65 c := by
  unfold At65
  intro x9 x10 x3 x2 x16 x1 x12 x13
  unfold go initial mem memory fixed fields wordCell byteCell
  iStart as ⟨⟨hs, hf, hz, hptr, hsave⟩, ⟨hb, hl, hn, hr, hp, hk, hu, hc, hlo, hhi⟩, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct hc as ⟨%crc, hc⟩
  iDestruct hb as ⟨%b, hb⟩
  iDestruct hl as ⟨%l, hl⟩
  iDestruct hu as ⟨%u, hu⟩
  iDestruct hp as ⟨%p, hp⟩
  iDestruct hk as ⟨%k, hk⟩
  iDestruct (joinPos c.s p k) with [hp hk] as hpk
  wp_steps
  iDestruct (hideW _ _) with [hc] as hc
  iDestruct (hideB _ _) with [hb] as hb
  iDestruct (hideW _ _) with [hl] as hl
  iDestruct (hideW _ _) with [hu] as hu
  iDestruct (storedPos c.s _) with [hpk] as [hp hk]
  wp_jump
  iApply (h66 x12 (x13.truncate 32) _)
  unfold mem memory fixed fields wordCell byteCell
  iFrame

theorem step64 (c : Context) (h65 : At65 c) : At64 c := by
  unfold At64
  intro x9 x10 x3 x2 x16 x1 x12 x13
  unfold go initial mem memory fields wordCell
  iStart as ⟨hf, ⟨hb, hl, hn, hr, hp, hk, hu, hc, hlo, hhi⟩, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct hhi as ⟨%hi, hhi⟩
  wp_steps
  iDestruct (hideW _ _) with [hhi] as hhi
  wp_jump
  iApply (h65 _ _ _ _ _ _ _ _)
  unfold initial mem memory fields wordCell
  iFrame

theorem step63 (c : Context) (h65 : At65 c) (h64 : At64 c) : At63 c := by
  unfold At63
  intro x8 x13 x9 x10 x3 x2 x16 x1 x12
  unfold go initial mem memory fixed fields wordCell
  iStart as ⟨⟨hs, hf, hz, hptr, hsave⟩, ⟨hb, hl, hn, hr, hp, hk, hu, hc, hlo, hhi⟩, hnext, ha, ho, ht, hrn, hct⟩
  iDestruct hlo as ⟨%lo, hlo⟩
  wp_steps
  iDestruct (hideW _ _) with [hlo] as hlo
  wp_branch hbr
  · iApply (h65 _ _ _ _ _ _ _ _)
    unfold initial mem memory fixed fields wordCell
    iFrame
  · iApply (h64 _ _ _ _ _ _ _ _)
    unfold initial mem memory fixed fields wordCell
    iFrame

theorem step62 (c : Context) (h63 : At63 c) : At62 c := by
  unfold At62
  intro x12 x4 x3 x8 x9 x10 x2 x16 x1
  unfold go
  iStart as hm
  wp_steps
  wp_jump
  iApply (h63 _ _ _ _ _ _ _ _ _)
  iFrame

theorem step41 (c : Context) (h62 : At62 c) : At41 c := by
  unfold At41
  intro x12 x4 x3 x8 x9 x10 x2 x16 x1
  unfold go
  iStart as hm
  wp_steps
  wp_jump
  iApply (h62 _ _ _ _ _ _ _ _ _)
  iFrame

theorem step68 (c : Context) (h63 : At63 c) : At68 c := by
  unfold At68
  intro x8 x13 x9 x10 x2 x16 x1 x12
  unfold go
  iStart as hm
  wp_steps
  wp_jump
  iApply (h63 _ _ _ _ _ _ _ _ _)
  iFrame

theorem step69 (c : Context) (h63 : At63 c) : At69 c := by
  unfold At69
  intro x15 x5 x8 x13 x9 x10 x16 x12
  unfold go
  iStart as hm
  wp_steps
  wp_jump
  iApply (h63 _ _ _ _ _ _ _ _ _)
  iFrame

theorem step51 (c : Context) (h68 : At68 c) : At51 c := by
  unfold At51
  intro x8 x13 x9 x10 x2 x16 x1 x12
  unfold go
  iStart as hm
  wp_steps
  wp_jump
  iApply (h68 _ _ _ _ _ _ _ _)
  iFrame

end Bzip2ProofLib.Fn.unRLE_obuf_to_output_FAST
