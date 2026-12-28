import Bzip2.Bridge.Linked.BZ2_bzWriteOpen
import Bzip2.Bridge.Linked.BZ2_bzCompress
import fn.BZ2_bzWrite.Spec

/-! # The specification of linked `BZ2_bzWrite` -/

namespace Bzip2.Bridge.Linked.BZ2_bzWrite

open Fn.BZ2_bzWrite
open Library (link)

open BZ2_compressBlock (MtfFits)

theorem fits_link {base : Env} (fits : MtfFits base) (n : Nat) :
    MtfFits (link base n) := by
  simpa only [MtfFits, link_stackPlace] using fits

section Transport

variable {E F : Env} (s : Forward E F)
include s

theorem callees {L} (h : Callees F L) : Callees E L := by
  refine { h with ferror := ?_, fwrite := ?_, own_globals := ?_ }
  · simpa only [s.ferror] using h.ferror
  · simpa only [s.fwrite] using h.fwrite
  · rw [s.glob]
    exact h.own_globals

theorem able (Y w m) : Able E Y w m ↔ Able F Y w m := by
  constructor <;> intro h <;> refine { h with incs := ?_ } <;> simpa only [s.glob] using h.incs

theorem post {L a m r out} (p : Post E L a m r out) : Post F L a m r out := by
  refine { p with write := ?_ }
  simpa only [BZ2_bzWriteOpen.rep s, able s, s.glob] using p.write

private theorem transport (fits : MtfFits E) {call} (spec : Spec E call) : Spec F call := by
  intro L lib m a hs pre
  have input : Pre E L m a := by
    refine { pre with write := ?_, loop := ?_ }
    · simpa only [BZ2_bzWriteOpen.rep s] using pre.write
    · intro h w c loops
      have p := pre.loop h w c loops
      refine { p with able := (able s _ _ _).mpr p.able, err := ?_,
                      fits := fun _ _ t _ => fits t }
      rw [s.glob]
      exact p.err
  obtain ⟨out, run, p⟩ := spec L (callees s lib) m a (s.room hs) input
  exact ⟨out, run, post s p⟩

end Transport

def bound : Nat := max fuelBound BZ2_bzCompress.bound + 1

theorem linked_spec (base : Env) (fits : MtfFits base) (n : Nat) (hn : bound ≤ n) :
    Spec (link base n) ((link base n).call "BZ2_bzWrite") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hf
  obtain ⟨he, hc⟩ := max_le_iff.mp hf
  have pos : 0 < fuel := (Nat.succ_pos _).trans_le hc
  apply transport (Forward.linked base pos) (fits_link fits fuel)
  exact entry_spec _ (BZ2_bzCompress.linked_spec base fits fuel hc) fuel he

end Bzip2.Bridge.Linked.BZ2_bzWrite
