import Bzip2.Bridge.Linked.BZ2_bzWrite
import fn.BZ2_bzwrite.Proof

/-! # The specification of linked `BZ2_bzwrite` -/

namespace Bzip2.Bridge.Linked.BZ2_bzwrite

open Fn.BZ2_bzwrite
open Library (link)

open BZ2_compressBlock (MtfFits)

private theorem transport {E F : Env} (s : Forward E F) (fits : MtfFits E)
    {call} (spec : Spec E call) : Spec F call := by
  intro L lib m a hs pre
  have input : Pre E L m a := by
    refine { pre with write := ?_, loop := ?_ }
    · simpa only [BZ2_bzWriteOpen.rep s] using pre.write
    · intro h w c loops
      have p := pre.loop h w c loops
      exact { p with able := (BZ2_bzWrite.able s _ _ _).mpr p.able,
                     fits := fun _ _ t _ => fits t }
  obtain ⟨out, run, p⟩ := spec L ⟨BZ2_bzWrite.callees s lib.toCallees, lib.own_lt⟩
    m a (s.room hs) input
  refine ⟨out, run, { p with effect := ?_, write := ?_ }⟩
  · obtain ⟨t, post, endSlot⟩ := p.effect
    refine ⟨t, ?_, endSlot⟩
    simpa only [inside, slot, s.place] using BZ2_bzWrite.post s post
  · simpa only [BZ2_bzWriteOpen.rep s, BZ2_bzWrite.able s] using p.write

def bound : Nat := max 1 BZ2_bzWrite.bound + 1

theorem linked_spec (base : Env) (fits : MtfFits base) (n : Nat) (hn : bound ≤ n) :
    Spec (link base n) ((link base n).call "BZ2_bzwrite") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hf
  obtain ⟨he, hw⟩ := max_le_iff.mp hf
  apply transport (Forward.linked base he) (BZ2_bzWrite.fits_link fits _)
  exact entry_spec _ (BZ2_bzWrite.linked_spec base fits fuel hw) fuel he

end Bzip2.Bridge.Linked.BZ2_bzwrite
