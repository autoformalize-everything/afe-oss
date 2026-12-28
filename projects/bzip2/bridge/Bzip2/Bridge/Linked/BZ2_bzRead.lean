import Bzip2.Bridge.Linked.BZ2_bzReadOpen
import Bzip2.Bridge.Linked.BZ2_bzDecompress
import Bzip2.Bridge.Linked.myfeof
import fn.BZ2_bzRead.Spec

/-! # The specification of linked `BZ2_bzRead` -/

namespace Bzip2.Bridge.Linked.BZ2_bzRead

open Fn.BZ2_bzRead
open Library (link)

section Transport

variable {E F : Env} (s : Forward E F)
include s

theorem callees {L} (h : Callees F L) : Callees E L := by
  refine { h with ferror := ?_, fread := ?_, feof := ?_, own_globals := ?_ }
  · simpa only [s.ferror] using h.ferror
  · simpa only [s.fread] using h.fread
  · simpa only [Fn.myfeof.Callees, s.fgetc, s.ungetc] using h.feof
  · rw [s.glob]
    exact h.own_globals

theorem given {L m a} (h : Given F L m a) : Given E L m a := by
  refine { h with loop := fun f t r => ?_ }
  have p := h.loop f t r
  exact { p with crc := by rw [s.glob]; exact p.crc
                 rnums := by rw [s.glob]; exact p.rnums }

private theorem refill {f b m t} (h : Refill E f b m t) : Refill F f b m t := by
  cases h with
  | input e a ne => rw [s.ferror] at e; exact .input e a ne
  | atEnd e a eof ne =>
    rw [s.ferror] at e
    exact .atEnd e a (s.calls "myfeof" _ eof) ne
  | read e a eof read le e' =>
    rw [s.ferror] at e e'
    rw [s.fread] at read
    exact .read e a (s.calls "myfeof" _ eof) read le e'

/-- Each pass witnesses the same calls in the successor environment. -/
theorem reached {a m t} (h : Reached E a m t) : Reached F a m t := by
  induction h with
  | first r => exact .first (refill s r)
  | next _ again r ih =>
    obtain ⟨dec, eof, ok, atOut, ne⟩ := again
    exact .next ih (.mk (s.calls "BZ2_bzDecompress" _ dec)
      (s.calls "myfeof" _ eof) ok atOut ne) (refill s r)

theorem mallocs {db m a} (h : Mallocs F db m a) : Mallocs E db m a := by
  intro t level later lo hi size
  obtain ⟨tt, ll16, ll4⟩ := h t level (BZ2_bzReadOpen.later s later) lo hi size
  exact ⟨BZ2_bzReadOpen.attempt s tt, BZ2_bzReadOpen.attempt s ll16,
    BZ2_bzReadOpen.attempt s ll4⟩

private theorem transport {call} (spec : Spec E call) : Spec F call := by
  intro L lib m a hs pre
  exact spec L (callees s lib) m a (s.room hs) ⟨given s pre.toGiven,
    fun reads t db r hdr => mallocs s (pre.heap reads t db (reached s r) hdr)⟩

end Transport

def bound : Nat := max fuelBound (max (3 + 1) BZ2_bzDecompress.bound) + 1

theorem linked_spec (base : Env) (print : Fn.BZ2_decompress.Fprintf base)
    (n : Nat) (hn : bound ≤ n) :
    Spec (link base n) ((link base n).call "BZ2_bzRead") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hf
  obtain ⟨he, hc⟩ := max_le_iff.mp hf
  obtain ⟨hm, hd⟩ := max_le_iff.mp hc
  apply transport (Forward.linked base (n := fuel) (by omega))
  exact entry_spec _ (myfeof.linked_spec base fuel hm)
    (BZ2_bzDecompress.linked_spec base print fuel hd) fuel he

end Bzip2.Bridge.Linked.BZ2_bzRead
