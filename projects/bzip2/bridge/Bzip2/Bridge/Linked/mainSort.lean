import Bzip2.Bridge.Linked.Basic
import Bzip2.Bridge.Linked.mainQSort3
import fn.mainSort.Proof

namespace Bzip2.Bridge.Linked.mainSort

open Fn.mainSort

/-- Fuel required by the linked specification, including dispatch. -/
def bound : Nat := max fuelBound mainQSort3.bound + 1

/-- The linked main sort meets its entry specification. -/
theorem linked_spec (base : Env) (n : Nat)
    (hn : bound ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "mainSort") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  have he : fuelBound ≤ fuel := (Nat.le_max_left _ _).trans hfuel
  have hq : mainQSort3.bound ≤ fuel := (Nat.le_max_right _ _).trans hfuel
  have hmem (m : Mem) (A : Args) (X : Bytes) :
      mem (Library.link base fuel) m A X = mem (Library.link base (fuel + 1)) m A X := by
    simp only [mem, allocs, local_, link_stackPlace]
  have hreturned (m : Mem) (A : Args) (O : Objs) (w : ByteArray) (wf : Nat)
      (r : Option (Array Nat)) (m' : Mem) :
      Returned (Library.link base fuel) m A O w wf r m' ↔
        Returned (Library.link base (fuel + 1)) m A O w wf r m' := by
    constructor
    · intro h
      refine { h with memory := ?_ }
      obtain ⟨X, dead, hd, heq, hl⟩ := h.memory
      exact ⟨X, dead, hd, by simpa only [hmem] using heq, hl⟩
    · intro h
      refine { h with memory := ?_ }
      obtain ⟨X, dead, hd, heq, hl⟩ := h.memory
      exact ⟨X, dead, hd, by simpa only [hmem] using heq, hl⟩
  simpa only [Spec, StackRoom, link_stack, Pre, Post, link_glob, hreturned] using
    entry_spec (Library.link base fuel) (mainQSort3.linked_spec base fuel hq) fuel he

end Bzip2.Bridge.Linked.mainSort
