import Bzip2.Bridge.Linked.BZ2_bzWrite
import Bzip2.Bridge.Linked.BZ2_bzCompressEnd
import fn.BZ2_bzWriteClose64.Spec

/-! # The specification of linked `BZ2_bzWriteClose64` -/

namespace Bzip2.Bridge.Linked.BZ2_bzWriteClose64

open Fn.BZ2_bzWriteClose64
open Library (link)

open BZ2_compressBlock (MtfFits)

section Transport

variable {E F : Env} (s : Forward E F)
include s

theorem callees {L} (h : Callees F L) : Callees E L :=
  ⟨BZ2_bzWrite.callees s h.toCallees, by simpa only [s.fflush] using h.fflush⟩

theorem pre (fits : MtfFits E) {L m a} (h : Pre F L m a) : Pre E L m a := by
  refine { h with write := ?_, loop := ?_ }
  · simpa only [BZ2_bzWriteOpen.rep s] using h.write
  · intro f w handle strm normal ok last
    have p := h.loop f w handle strm normal ok last
    refine { p with able := (BZ2_bzWrite.able s _ _ _).mpr p.able,
                    table := ?_, fits := fun _ _ t _ => fits t }
    rw [s.glob]
    exact p.table

theorem post {L m a r out} (p : Post E L m a r out) : Post F L m a r out := by
  refine { p with write := ?_ }
  intro h w handle strm
  have q := p.write h w handle strm
  exact ⟨q.others, by simpa only [BZ2_bzWriteOpen.rep s] using q.result⟩

private theorem transport (fits : MtfFits E) {call} (spec : Spec E call) : Spec F call := by
  intro L lib m a hs h
  obtain ⟨out, run, p⟩ := spec L (callees s lib) m a (s.room hs) (pre s fits h)
  exact ⟨out, run, post s p⟩

end Transport

def bound : Nat :=
  max fuelBound (max (max 3 1 + 1) (max (max 11 4 + 1) BZ2_bzCompress.bound)) + 1

theorem linked_spec (base : Env) (fits : MtfFits base) (free : Free base)
    (n : Nat) (hn : bound ≤ n) :
    Spec (link base n) ((link base n).call "BZ2_bzWriteClose64") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hf
  obtain ⟨he, hc⟩ := max_le_iff.mp hf
  obtain ⟨hd, rest⟩ := max_le_iff.mp hc
  obtain ⟨hend, hz⟩ := max_le_iff.mp rest
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
  have frees : Free (link base (k + 1)) := by
    unfold Free
    rw [call_link_succ base k "free" (fun _ _ _ => rfl)]
    exact free
  apply transport (Forward.linked base (Nat.succ_pos k)) (BZ2_bzWrite.fits_link fits _)
  exact entry_spec _ frees (default_bzfree.linked_spec base _ hd)
    (BZ2_bzCompressEnd.linked_spec base _ hend)
    (BZ2_bzCompress.linked_spec base fits _ hz) _ he

end Bzip2.Bridge.Linked.BZ2_bzWriteClose64
