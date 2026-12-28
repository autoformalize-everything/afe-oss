import Bzip2.Bridge.Linked.Basic
import Bzip2.Bridge.Linked.mainSimpleSort
import Bzip2.Bridge.Linked.mmed3
import fn.mainQSort3.Proof

namespace Bzip2.Bridge.Linked.mainQSort3

open Fn.mainQSort3

/-- Fuel required by the linked specification, including dispatch. -/
def bound : Nat := max fuelBound (max mainSimpleSort.bound (1 + 1)) + 1

/-- The linked three-way quicksort meets its entry specification. -/
theorem linked_spec (base : Env) (n : Nat)
    (hn : bound ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "mainQSort3") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  have he : fuelBound ≤ fuel := (Nat.le_max_left _ _).trans hfuel
  have hc : max mainSimpleSort.bound (1 + 1) ≤ fuel :=
    (Nat.le_max_right _ _).trans hfuel
  have hs : mainSimpleSort.bound ≤ fuel := (Nat.le_max_left _ _).trans hc
  have hm : 1 + 1 ≤ fuel := (Nat.le_max_right _ _).trans hc
  have hfr (m : Mem) (k : Nat) :
      fresh (Library.link base fuel) m k = fresh (Library.link base (fuel + 1)) m k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [fresh, ih, link_stackPlace]
  have hdead (m : Mem) (S : Nat → Nat → Option (BitVec 32)) :
      dead (Library.link base fuel) m S = dead (Library.link base (fuel + 1)) m S := by
    simp only [dead, addr, hfr, link_stackPlace]
  simpa only [Spec, StackRoom, link_stack, Pre, Post, link_glob, hdead] using
    entry_spec (Library.link base fuel) (mainSimpleSort.linked_spec base fuel hs)
      (mmed3.linked_spec base fuel hm) fuel he

end Bzip2.Bridge.Linked.mainQSort3
