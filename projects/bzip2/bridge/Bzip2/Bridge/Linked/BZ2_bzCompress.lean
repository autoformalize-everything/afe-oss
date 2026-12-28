import Bzip2.Bridge.Linked.Basic
import Bzip2.Bridge.Linked.handle_compress
import Bzip2.Bridge.Linked.isempty_RL
import fn.BZ2_bzCompress.Spec

namespace Bzip2.Bridge.Linked.BZ2_bzCompress

open Fn.BZ2_bzCompress

def bound : Nat := max fuelBound (max handle_compress.bound (4 + 1)) + 1

/-- The linked stream compressor meets its own specification. -/
theorem linked_spec (base : Env) (fits : BZ2_compressBlock.MtfFits base)
    (n : Nat) (hn : bound ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "BZ2_bzCompress") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  have he : fuelBound ≤ fuel := (Nat.le_max_left _ _).trans hfuel
  have hc : max handle_compress.bound (4 + 1) ≤ fuel :=
    (Nat.le_max_right _ _).trans hfuel
  have hh : handle_compress.bound ≤ fuel := (Nat.le_max_left _ _).trans hc
  have hi : 4 + 1 ≤ fuel := (Nat.le_max_right _ _).trans hc
  let E0 := Library.link base fuel
  let E1 := Library.link base (fuel + 1)
  have hsetting (L : Fn.BZ2_compressBlock.Layout) (m : Mem) :
      Fn.handle_compress.Setting E0 L m ↔ Fn.handle_compress.Setting E1 L m := by
    constructor
    · intro h
      refine { h with incs := ?_, fits := ?_ }
      · simpa only [E0, E1, link_glob] using h.incs
      · simpa only [E0, E1, link_stackPlace] using h.fits
    · intro h
      refine { h with incs := ?_, fits := ?_ }
      · simpa only [E0, E1, link_glob] using h.incs
      · simpa only [E0, E1, link_stackPlace] using h.fits
  have hready (L : Fn.BZ2_compressBlock.Layout)
      (s : Bzip2.Oracle.Stream.Compress.State) (m : Mem) :
      Ready E0 L s m ↔ Ready E1 L s m := by
    constructor
    · intro h
      refine { h with rep := ?_, setting := (hsetting L m).mp h.setting }
      simpa only [E0, E1, link_glob] using h.rep
    · intro h
      refine { h with rep := ?_, setting := (hsetting L m).mpr h.setting }
      simpa only [E0, E1, link_glob] using h.rep
  have hhyps (L : Fn.BZ2_compressBlock.Layout) (B : Fn.handle_compress.Buffers)
      (s : Bzip2.Oracle.Stream.Compress.State) (v : BitVec 32)
      (input : ByteArray) (A : Nat) (m : Mem) :
      Hyps E0 L B s v input A m ↔ Hyps E1 L B s v input A m := by
    constructor
    · intro h
      refine { h with ready := (hready L s m).mp h.ready, windows := ?_ }
      simpa only [E0, E1, link_glob] using h.windows
    · intro h
      refine { h with ready := (hready L s m).mpr h.ready, windows := ?_ }
      simpa only [E0, E1, link_glob] using h.windows
  have hleft (L : Fn.BZ2_compressBlock.Layout) (B : Fn.handle_compress.Buffers)
      (s : Bzip2.Oracle.Stream.Compress.State) (input : ByteArray) (A : Nat)
      (r : Bool × Nat × ByteArray × Bzip2.Oracle.Stream.Compress.State) (m m' : Mem) :
      Fn.handle_compress.Left E0 L B s input A r m m' ↔
        Fn.handle_compress.Left E1 L B s input A r m m' := by
    constructor
    · intro h
      refine { h with rep := ?_, setting := (hsetting L m').mp h.setting, trace := ?_ }
      · simpa only [E0, E1, link_glob] using h.rep
      · simpa only [E0, E1, link_glob] using h.trace
    · intro h
      refine { h with rep := ?_, setting := (hsetting L m').mpr h.setting, trace := ?_ }
      · simpa only [E0, E1, link_glob] using h.rep
      · simpa only [E0, E1, link_glob] using h.trace
  have heffect (L : Fn.BZ2_compressBlock.Layout) (B : Fn.handle_compress.Buffers)
      (input : ByteArray) (A : Nat) (a : Bzip2.Oracle.Stream.Action)
      (s : Bzip2.Oracle.Stream.Compress.State) (m : Mem) (r : Result) (m' : Mem) :
      Effect E0 L B input A a s m r m' ↔ Effect E1 L B input A a s m r m' := by
    constructor
    · intro h
      induction h with
      | refused no => exact .refused no
      | work ok run oracle left last =>
        exact .work ok run oracle ((hleft _ _ _ _ _ _ _ _).mp left) last
      | start running request store rest ih => exact .start running request store ih
    · intro h
      induction h with
      | refused no => exact .refused no
      | work ok run oracle left last =>
        exact .work ok run oracle ((hleft _ _ _ _ _ _ _ _).mpr left) last
      | start running request store rest ih => exact .start running request store ih
  have hpost (L : Fn.BZ2_compressBlock.Layout) (B : Fn.handle_compress.Buffers)
      (input : ByteArray) (A : Nat) (a : Bzip2.Oracle.Stream.Action)
      (s : Bzip2.Oracle.Stream.Compress.State) (m : Mem) (r : Result) (m' : Mem) :
      Post E0 L B input A a s m r m' ↔ Post E1 L B input A a s m r m' := by
    constructor
    · intro h
      refine { h with ready := (hready _ _ _).mp h.ready, effect := ?_ }
      exact (heffect _ _ _ _ _ _ _ _ _).mp h.effect
    · intro h
      refine { h with ready := (hready _ _ _).mpr h.ready, effect := ?_ }
      exact (heffect _ _ _ _ _ _ _ _ _).mpr h.effect
  have hleaves (L : Fn.BZ2_compressBlock.Layout) (B : Fn.handle_compress.Buffers)
      (s : Bzip2.Oracle.Stream.Compress.State) (v : BitVec 32)
      (input : ByteArray) (A : Nat) (alloc : Bzip2.Oracle.Stream.Alloc)
      (m : Mem) (r : Answer) (m' : Mem) :
      Leaves E0 L B s v input A alloc m r m' ↔
        Leaves E1 L B s v input A alloc m r m' := by
    constructor
    · intro h
      refine { h with post := ?_ }
      exact (hpost _ _ _ _ _ _ _ _ _).mp h.post
    · intro h
      refine { h with post := ?_ }
      exact (hpost _ _ _ _ _ _ _ _ _).mpr h.post
  simpa only [Spec, StackRoom, link_stack, hhyps, hleaves, E0, E1] using
    entry_spec (Library.link base fuel)
      (handle_compress.linked_spec base fits fuel hh)
      (isempty_RL.linked_spec base fuel hi) fuel he

end Bzip2.Bridge.Linked.BZ2_bzCompress
