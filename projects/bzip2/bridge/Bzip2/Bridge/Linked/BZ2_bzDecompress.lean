import Bzip2.Bridge.Linked.BZ2_decompress
import Bzip2.Bridge.Linked.unRLE_obuf_to_output_FAST
import Bzip2.Bridge.Linked.unRLE_obuf_to_output_SMALL
import fn.BZ2_bzDecompress.Spec

/-! # The specification of linked `BZ2_bzDecompress` -/

namespace Bzip2.Bridge.Linked.BZ2_bzDecompress

open Fn.BZ2_bzDecompress
open Library (link)

section Transport

variable (base : Env) (i j : Nat)

/-- Tables, stack room and placement agree. The header can offer the same
allocation outcomes to the parser at either positive depth. -/
private theorem reads_link {args m L g s c} (h : Reads (link base (i + 1)) args m L g s c) :
    Reads (link base (j + 1)) args m L g s c := by
  have b := h.2.caller
  refine ⟨h.1, h.2.handle, h.2.live,
    ⟨b.source, b.sink, ?_, b.apart, ?_, ?_, b.verbosity⟩, h.2.blocks⟩
  · simpa only [link_glob] using b.tables
  · intro parsing early
    have hdr := b.header parsing early
    exact ⟨fun p' m' frame kept =>
      BZ2_decompress.allocationCalls_link base i j (hdr.alloc p' m' frame kept), hdr.apart⟩
  · simpa only [StackRoom, link_stack] using b.room

/-- Preserve both accounts of the new objects, including a call that leaves
the stream without any block arrays. -/
private theorem made_link {L L' p p' m m'} (h : Made (link base (i + 1)) L L' p p' m m') :
    Made (link base (j + 1)) L L' p p' m m' where
  made := by
    obtain ⟨bs, m₁, hs, rest⟩ := h.made
    exact ⟨bs, m₁, BZ2_decompress.supplied_link base i j hs, rest⟩
  late := h.late
  header no := by
    obtain ⟨m₁, hs, rest⟩ := h.header no
    exact ⟨m₁, BZ2_decompress.supplied_link base i j hs, rest⟩

private theorem callPost_link {L g s c m r rb L' g' m'}
    (h : CallPost (link base (i + 1)) L g s c m r rb L' g' m') :
    CallPost (link base (j + 1)) L g s c m r rb L' g' m' :=
  { h with made := made_link base i j h.made }

private theorem spec_link {call} (h : Spec (link base (i + 1)) call) :
    Spec (link base (j + 1)) call := by
  have reads (args m L g s c) : Reads (link base (i + 1)) args m L g s c ↔
      Reads (link base (j + 1)) args m L g s c :=
    ⟨reads_link base i j, reads_link base j i⟩
  have post (L g s c m r rb L' g' m') : CallPost (link base (i + 1)) L g s c m r rb L' g' m' ↔
      CallPost (link base (j + 1)) L g s c m r rb L' g' m' :=
    ⟨callPost_link base i j, callPost_link base j i⟩
  simpa only [Spec, StackRoom, link_stack, Pre, SpecPost, reads, post] using h

end Transport

def calleesBound : Nat :=
  max BZ2_decompress.bound
    (max (Fn.unRLE_obuf_to_output_FAST.fuelBound + 1) unRLE_obuf_to_output_SMALL.bound)

def bound : Nat := max fuelBound calleesBound + 1

/-- Link the streaming decompressor with the parser and both output modes. -/
theorem linked_spec (base : Env) (print : Fn.BZ2_decompress.Fprintf base)
    (n : Nat) (hn : bound ≤ n) :
    Spec (link base n) ((link base n).call "BZ2_bzDecompress") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  have he : fuelBound ≤ fuel := (Nat.le_max_left _ _).trans hfuel
  have hc : calleesBound ≤ fuel := (Nat.le_max_right _ _).trans hfuel
  simp only [calleesBound, max_le_iff] at hc
  obtain ⟨hp, hf, hs⟩ := hc
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ((Nat.succ_pos _).trans_le hf))
  have specs : Specs (link base (k + 1)) :=
    ⟨BZ2_decompress.linked_spec base print _ hp, unRLE_obuf_to_output_FAST.linked_spec base _ hf,
      unRLE_obuf_to_output_SMALL.linked_spec base _ hs⟩
  exact spec_link base k (k + 1) (entry_spec _ specs _ he)

end Bzip2.Bridge.Linked.BZ2_bzDecompress
