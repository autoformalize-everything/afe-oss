import Bzip2.Bridge.Linked.bzopen_or_bzdopen
import fn.BZ2_bzdopen.Spec

/-! # The specification of linked `BZ2_bzdopen` -/

namespace Bzip2.Bridge.Linked.BZ2_bzdopen

open Fn.BZ2_bzdopen
open Library (link)

private theorem transport {E F : Env} (s : Forward E F) {n call} (spec : Spec n E call) :
    Spec n F call := by
  intro L ok place lib heap m a len hs input
  have pre : Pre E L ok place m a :=
    pre_iff.mpr (bzopen_or_bzdopen.pre s (pre_iff.mp input))
  obtain ⟨p, out, run, q⟩ := spec L ok place (bzopen_or_bzdopen.callees s lib)
    (BZ2_bzWriteOpen.heap s heap) m a len (s.room hs) pre
  exact ⟨p, out, run, bzopen_or_bzdopen.post s q⟩

def bound (n : Nat) : Nat := max 1 (bzopen_or_bzdopen.bound n) + 1

theorem linked_spec (base : Env) (n depth : Nat) (hd : bound n ≤ depth) :
    Spec n (link base depth) ((link base depth).call "BZ2_bzdopen") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) (Spec n) ?_ depth hd
  intro fuel hf
  obtain ⟨he, hc⟩ := max_le_iff.mp hf
  apply transport (Forward.linked base he)
  exact entry_spec _ n (bzopen_or_bzdopen.linked_spec base n fuel hc) fuel he

end Bzip2.Bridge.Linked.BZ2_bzdopen
