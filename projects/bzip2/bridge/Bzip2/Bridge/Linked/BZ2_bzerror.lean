import Bzip2.Bridge.Linked.Basic
import fn.BZ2_bzerror.Proof
import fn.BZ2_bzerror.Spec

/-! # The specification of linked `BZ2_bzerror` -/

namespace Bzip2.Bridge.Linked.BZ2_bzerror

open Fn.BZ2_bzerror

private theorem writeRep_congr {E₁ E₂ : Env} (hg : E₁.glob = E₂.glob)
    {Lb L f h w m} (r : Fn.BZ2_bzWriteOpen.WriteRep E₁ Lb L f h w m) :
    Fn.BZ2_bzWriteOpen.WriteRep E₂ Lb L f h w m := by
  exact { r with rep := by simpa only [← hg] using r.rep }

private theorem openRep_congr {E₁ E₂ : Env} (hg : E₁.glob = E₂.glob)
    {Lb h m} {o : Open} (r : o.Rep E₁ Lb h m) : o.Rep E₂ Lb h m := by
  cases o with
  | read hb f v Y g s => exact r
  | failed hb f Y s => exact r
  | write L f w => exact writeRep_congr hg r

private theorem pre_congr {E₁ E₂ : Env} (hg : E₁.glob = E₂.glob)
    {Lb b err h m} (r : Pre E₁ Lb b err h m) : Pre E₂ Lb b err h m := by
  obtain ⟨o, hb, hr⟩ := r.handle
  exact ⟨⟨o, hb, openRep_congr hg hr⟩, r.int,
    by simpa only [← hg] using r.names,
    by simpa only [← hg] using r.apart⟩

private theorem post_congr {E₁ E₂ : Env} (hg : E₁.glob = E₂.glob)
    {Lb b err h alloc m reply p m'}
    (r : Post E₁ Lb b err h alloc m reply p m') :
    Post E₂ Lb b err h alloc m reply p m' := by
  obtain ⟨h', hhandle, hfile, hrep⟩ := r.handle
  refine ⟨r.code, r.name, ?_, ?_, r.alloc⟩
  · simpa only [← hg] using r.names
  · refine ⟨h', hhandle, hfile, ?_⟩
    intro o hb hr ha
    exact openRep_congr hg (hrep o hb (openRep_congr hg.symm hr) ha)

/-- The linked call meets its entry specification after one dispatch step. -/
theorem linked_spec (base : Env) (n : Nat) (hn : 1 + 1 ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "BZ2_bzerror") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel Lb framed m b err h alloc hs pre
  have hg : (Library.link base (fuel + 1)).glob = (Library.link base fuel).glob :=
    (link_glob base (fuel + 1)).trans (link_glob base fuel).symm
  have hp := pre_congr hg pre
  obtain ⟨p, m', run, post⟩ := entry_spec (Library.link base fuel) fuel hfuel
    Lb framed m b err h alloc (by simpa only [StackRoom, link_stack] using hs) hp
  exact ⟨p, m', run, post_congr hg.symm post⟩

end Bzip2.Bridge.Linked.BZ2_bzerror
