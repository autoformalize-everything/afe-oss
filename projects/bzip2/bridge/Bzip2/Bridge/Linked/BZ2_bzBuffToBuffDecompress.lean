import Bzip2.Bridge.Linked.BZ2_bzDecompressInit
import Bzip2.Bridge.Linked.BZ2_bzDecompress
import Bzip2.Bridge.Linked.BZ2_bzDecompressEnd
import Bzip2.Bridge.Linked.default_bzfree
import fn.BZ2_bzBuffToBuffDecompress.Spec

/-! # The linked buffer decompressor -/

namespace Bzip2.Bridge.Linked.BZ2_bzBuffToBuffDecompress

open Fn.BZ2_bzBuffToBuffDecompress
open Library (link)

/-- The allocator contract is independent of link depth once malloc and free
and stack placement agree. -/
theorem later_congr {E F : Env} (hm : E.call "malloc" = F.call "malloc")
    (hp : E.stackPlace = F.stackPlace) {m t : Mem} (h : Later E m t) : Later F m t := by
  induction h with
  | refl => exact .refl
  | frame h frame ih => exact ih.frame frame
  | stack h few small ih => simpa only [hp] using ih.stack few small
  | heap h few small run ih => exact ih.heap few small (hm ▸ run)

theorem heap_congr {E F : Env} (hm : E.call "malloc" = F.call "malloc")
    (hf : E.call "free" = F.call "free") (hp : E.stackPlace = F.stackPlace)
    {m : Mem} (h : Heap E m) : Heap F m := by
  refine ⟨fun t n later small => ?_, fun t b obj hat kind live => ?_⟩
  · obtain ⟨a, run⟩ := h.malloc t n (later_congr hm.symm hp.symm later) small
    exact ⟨a, by simpa only [← hm] using run⟩
  · simpa only [← hf] using h.free t b obj hat kind live

private theorem pre_congr {E F : Env} (hg : E.glob = F.glob)
    (hm : E.call "malloc" = F.call "malloc") (hf : E.call "free" = F.call "free")
    (hp : E.stackPlace = F.stackPlace) {m a} (h : Pre F m a) : Pre E m a := by
  refine ⟨{ h.toApiPre with crc := ?_, rnums := ?_ },
    heap_congr hm.symm hf.symm hp.symm h.heap⟩
  · simpa only [hg] using h.crc
  · simpa only [hg] using h.rnums

private theorem transport {E F : Env} (hs : E.stack = F.stack) (hg : E.glob = F.glob)
    (hp : E.stackPlace = F.stackPlace) (hm : E.call "malloc" = F.call "malloc")
    (hf : E.call "free" = F.call "free") {call} (spec : Spec E call) : Spec F call := by
  refine ⟨?_, ?_⟩
  · intro m dest len src n small v room ud ul us bad
    have run := spec.1 m dest len src n small v (by simpa only [StackRoom, hs] using room)
      ud ul us bad
    simpa only [stream, hp] using run
  · intro m a room pre
    exact spec.2 m a (by simpa only [StackRoom, hs] using room)
      (pre_congr hg hm hf hp pre)

def bound : Nat := max 8 (max 4 (max 12 BZ2_bzDecompress.bound)) + 1

theorem linked_spec (base : Env) (print : Fn.BZ2_decompress.Fprintf base)
    (n : Nat) (hn : bound ≤ n) :
    Spec (link base n) ((link base n).call "BZ2_bzBuffToBuffDecompress") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hf
  have he : 8 ≤ fuel := by omega
  have hfree : 4 ≤ fuel := by omega
  have hinit : max 11 (max (1 + 1) (max 1 1 + 1)) + 1 ≤ fuel := by
    omega
  have hclose : max 11 4 + 1 ≤ fuel := by omega
  have hdec : BZ2_bzDecompress.bound ≤ fuel := by omega
  have pos : 0 < fuel := by omega
  apply transport ((link_stack base fuel).trans (link_stack base (fuel + 1)).symm)
    ((link_glob base fuel).trans (link_glob base (fuel + 1)).symm)
    ((link_stackPlace base fuel).trans (link_stackPlace base (fuel + 1)).symm)
    (call_link_eq base pos (Nat.succ_pos fuel) "malloc" (fun _ _ _ => rfl))
    (call_link_eq base pos (Nat.succ_pos fuel) "free" (fun _ _ _ => rfl))
  exact entry_spec _
    ⟨BZ2_bzDecompressInit.linked_spec base fuel hinit,
      BZ2_bzDecompress.linked_spec base print fuel hdec,
      BZ2_bzDecompressEnd.linked_spec base fuel hclose,
      default_bzfree.linked_spec base fuel hfree⟩ fuel he

end Bzip2.Bridge.Linked.BZ2_bzBuffToBuffDecompress
