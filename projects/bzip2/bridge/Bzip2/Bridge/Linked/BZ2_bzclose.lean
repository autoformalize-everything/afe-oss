import Bzip2.Bridge.Linked.BZ2_bzReadClose
import Bzip2.Bridge.Linked.BZ2_bzWriteClose
import fn.BZ2_bzclose.Spec

/-! # The specification of linked `BZ2_bzclose` -/

namespace Bzip2.Bridge.Linked.BZ2_bzclose

open Fn.BZ2_bzclose
open Library (link)

open BZ2_compressBlock (MtfFits)
open Fn.BZ2_bzwrite (inside slot)

section Transport

variable {E F : Env} (s : Forward E F)
include s

/-- Preserve the first close and, on error, the abandoning close in its output memory. -/
private theorem writer {m a t} (h : WriterClosed E m a t) : WriterClosed F m a t := by
  obtain ⟨u, c, run, code, rest⟩ := h
  refine ⟨u, c, ?_, code, ?_⟩
  · simpa only [inside, slot, s.place] using s.calls "BZ2_bzWriteClose" _ run
  · split at rest
    · rename_i ok
      rwa [ite_eq_left ok]
    · rename_i err
      rw [ite_eq_right err]
      exact ⟨rest.1, s.calls "BZ2_bzWriteClose" _ rest.2⟩

private theorem transport (fits : MtfFits E) {call} (spec : Spec E call) : Spec F call := by
  intro L lib m a hs pre
  have hc : Callees E L := by
    refine { lib with toClose := BZ2_bzWriteClose64.callees s lib.toClose,
                      fclose := ?_, std_load := ?_ }
    · simpa only [s.fclose] using lib.fclose
    · rw [s.glob]
      exact lib.std_load
  have input : Pre E L m a := by
    refine { pre with write := ?_, finish := ?_ }
    · simpa only [BZ2_bzWriteOpen.rep s] using pre.write
    · intro h w handle strm ok last
      have p := pre.finish h w handle strm ok last
      exact { p with able := (BZ2_bzWrite.able s _ _ _).mpr p.able,
                     fits := fun _ _ t _ => fits t }
  obtain ⟨out, run, p⟩ := spec L hc m a (s.room hs) input
  refine ⟨out, run, { p with null := ?_, closed := ?_ }⟩
  · simpa only [slot, s.place] using p.null
  · intro h handle
    obtain ⟨blocks, file, t, closed⟩ := p.closed h handle
    refine ⟨blocks, file, t, { closed with
      fclose := ?_
      writer := fun w strm => writer s (closed.writer w strm) }⟩
    simpa only [FileClosed, s.fclose] using closed.fclose

end Transport

def bound : Nat := max fuelBound (max BZ2_bzWriteClose.bound BZ2_bzReadClose.bound) + 1

theorem linked_spec (base : Env) (fits : MtfFits base) (free : Fn.BZ2_bzReadClose.Frees base)
    (n : Nat) (hn : bound ≤ n) :
    Spec (link base n) ((link base n).call "BZ2_bzclose") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hf
  obtain ⟨he, hc⟩ := max_le_iff.mp hf
  obtain ⟨hw, hr⟩ := max_le_iff.mp hc
  have pos : 0 < fuel := (Nat.succ_pos _).trans_le hw
  apply transport (Forward.linked base pos) (BZ2_bzWrite.fits_link fits _)
  exact entry_spec _ (BZ2_bzWriteClose.linked_spec base fits free fuel hw)
    (BZ2_bzReadClose.linked_spec base free fuel hr) fuel he

end Bzip2.Bridge.Linked.BZ2_bzclose
