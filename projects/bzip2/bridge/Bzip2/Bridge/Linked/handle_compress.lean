import Bzip2.Bridge.Linked.Basic
import Bzip2.Bridge.Linked.copy_output_until_stop
import Bzip2.Bridge.Linked.isempty_RL
import Bzip2.Bridge.Linked.prepare_new_block
import Bzip2.Bridge.Linked.copy_input_until_stop
import Bzip2.Bridge.Linked.flush_RL
import Bzip2.Bridge.Linked.BZ2_compressBlock
import fn.handle_compress.Spec

namespace Bzip2.Bridge.Linked.handle_compress

open Fn.handle_compress
open Bzip2.Oracle.Stream.Compress (State)

def calleesBound : Nat :=
  max (Fn.copy_output_until_stop.fuelBound + 1) (max (4 + 1)
    (max (Fn.prepare_new_block.fuelBound + 1) (max copy_input_until_stop.bound
      (max flush_RL.bound BZ2_compressBlock.bound))))

def bound : Nat := max fuelBound calleesBound + 1

/-- The linked compressor loop meets its own specification. -/
theorem linked_spec (base : Env) (fits : BZ2_compressBlock.MtfFits base)
    (n : Nat) (hn : bound ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "handle_compress") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  have he : fuelBound ≤ fuel := (Nat.le_max_left _ _).trans hfuel
  have hc : calleesBound ≤ fuel := (Nat.le_max_right _ _).trans hfuel
  simp only [calleesBound, max_le_iff] at hc
  rcases hc with ⟨hout, hempty, hprep, hin, hflush, hclose⟩
  have hsetting (L : Fn.BZ2_compressBlock.Layout) (m : Mem) :
      Setting (Library.link base fuel) L m ↔
        Setting (Library.link base (fuel + 1)) L m := by
    constructor
    · intro h
      refine { h with incs := ?_, fits := ?_ }
      · simpa only [link_glob] using h.incs
      · simpa only [link_stackPlace] using h.fits
    · intro h
      refine { h with incs := ?_, fits := ?_ }
      · simpa only [link_glob] using h.incs
      · simpa only [link_stackPlace] using h.fits
  have hhyps (L : Fn.BZ2_compressBlock.Layout) (B : Buffers) (s : State)
      (input : ByteArray) (availOut : Nat) (m : Mem) :
      Hyps (Library.link base fuel) L B s input availOut m ↔
        Hyps (Library.link base (fuel + 1)) L B s input availOut m := by
    constructor
    · intro h
      refine { h with rep := ?_, windows := ?_, setting := (hsetting L m).mp h.setting }
      · simpa only [link_glob] using h.rep
      · simpa only [link_glob] using h.windows
    · intro h
      refine { h with rep := ?_, windows := ?_, setting := (hsetting L m).mpr h.setting }
      · simpa only [link_glob] using h.rep
      · simpa only [link_glob] using h.windows
  have hleft (L : Fn.BZ2_compressBlock.Layout) (B : Buffers) (s : State)
      (input : ByteArray) (availOut : Nat) (r : Bool × Nat × ByteArray × State)
      (m m' : Mem) :
      Left (Library.link base fuel) L B s input availOut r m m' ↔
        Left (Library.link base (fuel + 1)) L B s input availOut r m m' := by
    constructor
    · intro h
      refine { h with rep := ?_, setting := (hsetting L m').mp h.setting, trace := ?_ }
      · simpa only [link_glob] using h.rep
      · simpa only [link_glob] using h.trace
    · intro h
      refine { h with rep := ?_, setting := (hsetting L m').mpr h.setting, trace := ?_ }
      · simpa only [link_glob] using h.rep
      · simpa only [link_glob] using h.trace
  simpa only [Spec, StackRoom, link_stack, Pre, Post, hhyps, hleft] using
    entry_spec (Library.link base fuel)
      (copy_output_until_stop.linked_spec base fuel hout)
      (isempty_RL.linked_spec base fuel hempty)
      (prepare_new_block.linked_spec base fuel hprep)
      (copy_input_until_stop.linked_spec base fuel hin)
      (flush_RL.linked_spec base fuel hflush)
      (BZ2_compressBlock.linked_spec base fits fuel hclose) fuel he

end Bzip2.Bridge.Linked.handle_compress
