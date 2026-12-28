import Bzip2.Bridge.Linked.BZ2_bzWriteClose64
import fn.BZ2_bzWriteClose.Proof

/-! # The specification of linked `BZ2_bzWriteClose` -/

namespace Bzip2.Bridge.Linked.BZ2_bzWriteClose

open Fn.BZ2_bzWriteClose
open Library (link)

open BZ2_compressBlock (MtfFits)

private theorem transport {E F : Env} (s : Forward E F) (fits : MtfFits E)
    {call} (spec : Spec E call) : Spec F call := by
  intro L lib m a hs pre
  obtain ⟨out, run, p⟩ := spec L (BZ2_bzWriteClose64.callees s lib) m a
    (s.room hs) (BZ2_bzWriteClose64.pre s fits pre)
  exact ⟨out, run, BZ2_bzWriteClose64.post s p.1, p.2⟩

def bound : Nat := max 1 BZ2_bzWriteClose64.bound + 1

theorem linked_spec (base : Env) (fits : MtfFits base) (free : Fn.BZ2_bzWriteClose64.Free base)
    (n : Nat) (hn : bound ≤ n) :
    Spec (link base n) ((link base n).call "BZ2_bzWriteClose") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hf
  obtain ⟨he, hc⟩ := max_le_iff.mp hf
  apply transport (Forward.linked base he) (BZ2_bzWrite.fits_link fits _)
  exact entry_spec _ (BZ2_bzWriteClose64.linked_spec base fits free fuel hc) fuel he

end Bzip2.Bridge.Linked.BZ2_bzWriteClose
