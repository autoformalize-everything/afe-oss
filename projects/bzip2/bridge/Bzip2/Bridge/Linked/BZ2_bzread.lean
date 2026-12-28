import Bzip2.Bridge.Linked.BZ2_bzRead
import fn.BZ2_bzread.Spec

/-! # The specification of linked `BZ2_bzread` -/

namespace Bzip2.Bridge.Linked.BZ2_bzread

open Fn.BZ2_bzread
open Library (link)

private theorem transport {E F : Env} (s : Forward E F) {call} (spec : Spec E call) :
    Spec F call := by
  intro L lib m a hs pre
  have eq : slot E m = slot F m := by rw [slot, s.place]; rfl
  have input : Pre E L m a := by
    refine ⟨pre.last, fun ne => BZ2_bzRead.given s (pre.given ne), ?_⟩
    intro ne reads t db reached hdr
    rw [eq] at reached
    exact BZ2_bzRead.mallocs s (pre.heap ne reads t db (BZ2_bzRead.reached s reached) hdr)
  obtain ⟨r, out, run, post⟩ := spec L (BZ2_bzRead.callees s lib) m a (s.room hs) input
  refine ⟨r, out, run, { post with ended := ?_, called := ?_ }⟩
  · simpa only [eq] using post.ended
  · simpa only [eq] using post.called

def bound : Nat := max 3 BZ2_bzRead.bound + 1

theorem linked_spec (base : Env) (print : Fn.BZ2_decompress.Fprintf base)
    (n : Nat) (hn : bound ≤ n) :
    Spec (link base n) ((link base n).call "BZ2_bzread") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hf
  obtain ⟨he, hr⟩ := max_le_iff.mp hf
  apply transport (Forward.linked base (n := fuel) (by omega))
  exact entry_spec _ (BZ2_bzRead.linked_spec base print fuel hr) fuel he

end Bzip2.Bridge.Linked.BZ2_bzread
