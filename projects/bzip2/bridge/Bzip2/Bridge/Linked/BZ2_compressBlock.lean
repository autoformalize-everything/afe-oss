import Bzip2.Bridge.Linked.Basic
import Bzip2.Bridge.Linked.BZ2_blockSort
import Bzip2.Bridge.Linked.BZ2_bsInitWrite
import Bzip2.Bridge.Linked.bsPutUChar
import Bzip2.Bridge.Linked.bsPutUInt32
import Bzip2.Bridge.Linked.bsW
import Bzip2.Bridge.Linked.generateMTFValues
import Bzip2.Bridge.Linked.sendMTFValues
import Bzip2.Bridge.Linked.bsFinishWrite
import fn.BZ2_compressBlock.Spec

namespace Bzip2.Bridge.Linked.BZ2_compressBlock

open Fn.BZ2_compressBlock

/-- A placement that keeps the 256-byte MTF array inside the address space. -/
def MtfFits (base : Env) : Prop :=
  ∀ m : Mem, base.stackPlace m 256 + 256 < 2 ^ 64

def calleesBound : Nat :=
  max BZ2_blockSort.bound (max (1 + 1) (max bsPutUChar.bound (max bsPutUInt32.bound
    (max (Fn.bsW.fuelBound + 1) (max generateMTFValues.bound
      (max sendMTFValues.bound (Fn.bsFinishWrite.fuelBound + 1)))))))

def bound : Nat := max fuelBound calleesBound + 1

/-- The linked block compressor meets its specification with an address-fitting placement. -/
theorem linked_spec (base : Env) (fits : MtfFits base) (n : Nat) (hn : bound ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "BZ2_compressBlock") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  have he : fuelBound ≤ fuel := (Nat.le_max_left _ _).trans hfuel
  have hc : calleesBound ≤ fuel := (Nat.le_max_right _ _).trans hfuel
  simp only [calleesBound, max_le_iff] at hc
  rcases hc with ⟨hsort, hinit, hputc, hputu, hbits, hmtf, hsend, hfinish⟩
  have callees : Callees (Library.link base fuel) := ⟨
    BZ2_blockSort.linked_spec base fuel hsort,
    BZ2_bsInitWrite.linked_spec base fuel hinit,
    bsPutUChar.linked_spec base fuel hputc,
    bsPutUInt32.linked_spec base fuel hputu,
    bsW.linked_spec base fuel hbits,
    generateMTFValues.linked_spec base fuel hmtf,
    sendMTFValues.linked_spec base fuel hsend,
    bsFinishWrite.linked_spec base fuel hfinish⟩
  have hcaller (L : Layout) (m : Mem) :
      Caller (Library.link base fuel) L m ↔
        Caller (Library.link base (fuel + 1)) L m := by
    constructor
    · intro h
      refine { h with incs := ?_, place := ?_ }
      · simpa only [link_glob] using h.incs
      · intro _ _ m3 _ _ _
        simpa only [link_stackPlace] using fits m3
    · intro h
      refine { h with incs := ?_, place := ?_ }
      · simpa only [link_glob] using h.incs
      · intro _ _ m3 _ _ _
        simpa only [link_stackPlace] using fits m3
  have hhyps (L : Layout) (s : Bzip2.Oracle.Stream.Compress.State) (m : Mem) :
      Hyps (Library.link base fuel) L s m ↔
        Hyps (Library.link base (fuel + 1)) L s m := by
    constructor
    · intro h
      refine { h with rep := ?_, caller := (hcaller L m).mp h.caller }
      simpa only [link_glob] using h.rep
    · intro h
      refine { h with rep := ?_, caller := (hcaller L m).mpr h.caller }
      simpa only [link_glob] using h.rep
  simpa only [Spec, StackRoom, link_stack, Pre, Post, hhyps, link_glob] using
    entry_spec (Library.link base fuel) callees fuel he

end Bzip2.Bridge.Linked.BZ2_compressBlock
