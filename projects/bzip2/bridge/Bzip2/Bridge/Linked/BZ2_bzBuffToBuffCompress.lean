import Bzip2.Bridge.Linked.BZ2_bzCompressInit
import Bzip2.Bridge.Linked.BZ2_bzCompress
import Bzip2.Bridge.Linked.BZ2_bzCompressEnd
import Bzip2.Bridge.Linked.default_bzfree
import Bzip2.Bridge.Linked.BZ2_bzBuffToBuffDecompress
import fn.BZ2_bzBuffToBuffCompress.Spec

/-! # The linked buffer compressor -/

namespace Bzip2.Bridge.Linked.BZ2_bzBuffToBuffCompress

open Fn.BZ2_bzBuffToBuffCompress
open Library (link)

private theorem large_congr {E F : Env} (hm : E.call "malloc" = F.call "malloc")
    (hp : E.stackPlace = F.stackPlace) {m t : Mem} (h : Large E m t) : Large F m t := by
  obtain ⟨u, addr, lu, size, alloc, lt⟩ := h
  exact ⟨u, addr, BZ2_bzBuffToBuffDecompress.later_congr hm hp lu, size,
    by simpa only [Malloc, hm] using alloc,
    BZ2_bzBuffToBuffDecompress.later_congr hm hp lt⟩

private theorem reached_congr {E F : Env} (hm : E.call "malloc" = F.call "malloc")
    (hp : E.stackPlace = F.stackPlace) {m t : Mem} (h : Reached E m t) : Reached F m t := by
  rcases h with h | h
  · exact .inl (BZ2_bzBuffToBuffDecompress.later_congr hm hp h)
  · exact .inr (large_congr hm hp h)

private theorem heap_congr {E F : Env} (hm : E.call "malloc" = F.call "malloc")
    (hf : E.call "free" = F.call "free") (hp : E.stackPlace = F.stackPlace)
    {m : Mem} (h : Heap E m) : Heap F m := by
  refine ⟨BZ2_bzBuffToBuffDecompress.heap_congr hm hf hp h.toHeap, ?_, ?_⟩
  · intro u later size
    obtain ⟨a, run⟩ := h.overshoot u
      (BZ2_bzBuffToBuffDecompress.later_congr hm.symm hp.symm later) size
    exact ⟨a, by simpa only [Malloc, ← hm] using run⟩
  · intro u large size
    obtain ⟨a, run⟩ := h.last u (large_congr hm.symm hp.symm large) size
    exact ⟨a, by simpa only [Malloc, ← hm] using run⟩

private theorem api_congr {E F : Env} (hg : E.glob = F.glob)
    {m a} (h : Api F m a) : Api E m a := by
  exact { h with
    crc := by simpa only [hg] using h.crc
    incs := by simpa only [hg] using h.incs
    tables := by simpa only [hg] using h.tables }

private theorem pre_congr {E F : Env} (hg : E.glob = F.glob)
    (hm : E.call "malloc" = F.call "malloc") (hf : E.call "free" = F.call "free")
    (hp : E.stackPlace = F.stackPlace) {m a} (h : Pre F m a) : Pre E m a := by
  refine ⟨api_congr hg h.toApi, heap_congr hm.symm hf.symm hp.symm h.heap, ?_⟩
  intro t reached size u grown
  have r := reached_congr hm hp reached
  simpa only [hp] using h.fits t r size u grown

private theorem transport {E F : Env} (hs : E.stack = F.stack) (hg : E.glob = F.glob)
    (hp : E.stackPlace = F.stackPlace) (hm : E.call "malloc" = F.call "malloc")
    (hf : E.call "free" = F.call "free") {call} (spec : Spec E call) : Spec F call := by
  refine ⟨?_, ?_⟩
  · intro m d len src n level v wf room ud ul us bad
    have run := spec.1 m d len src n level v wf (by simpa only [StackRoom, hs] using room)
      ud ul us bad
    simpa only [Fn.BZ2_bzBuffToBuffDecompress.stream, hp] using run
  · intro m a room pre
    exact spec.2 m a (by simpa only [StackRoom, hs] using room)
      (pre_congr hg hm hf hp pre)

def bound : Nat := max 5 (max 4 (max 517 BZ2_bzCompress.bound)) + 1

theorem linked_spec (base : Env) (fits : BZ2_compressBlock.MtfFits base)
    (n : Nat) (hn : bound ≤ n) :
    Spec (link base n) ((link base n).call "BZ2_bzBuffToBuffCompress") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hf
  have he : 5 ≤ fuel := by omega
  have hfree : 4 ≤ fuel := by omega
  have hinit :
      max 20 (max (max (1 + 1) (max 1 1 + 1))
        (max 4 (max (Fn.init_RL.fuelBound + 1)
          (Fn.prepare_new_block.fuelBound + 1)))) + 1 ≤ fuel := by
    -- The preparation loop's bound is 515, plus its dispatch and entry blocks.
    unfold Fn.init_RL.fuelBound Fn.prepare_new_block.fuelBound at *
    omega
  have hclose : max 11 4 + 1 ≤ fuel := by omega
  have hcompress : BZ2_bzCompress.bound ≤ fuel := by omega
  have pos : 0 < fuel := by omega
  apply transport ((link_stack base fuel).trans (link_stack base (fuel + 1)).symm)
    ((link_glob base fuel).trans (link_glob base (fuel + 1)).symm)
    ((link_stackPlace base fuel).trans (link_stackPlace base (fuel + 1)).symm)
    (call_link_eq base pos (Nat.succ_pos fuel) "malloc" (fun _ _ _ => rfl))
    (call_link_eq base pos (Nat.succ_pos fuel) "free" (fun _ _ _ => rfl))
  exact entry_spec _
    ⟨BZ2_bzCompressInit.linked_spec base fuel hinit,
      BZ2_bzCompress.linked_spec base fits fuel hcompress,
      BZ2_bzCompressEnd.linked_spec base fuel hclose,
      default_bzfree.linked_spec base fuel hfree⟩ fuel he

end Bzip2.Bridge.Linked.BZ2_bzBuffToBuffCompress
