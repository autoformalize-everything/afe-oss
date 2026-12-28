import Bzip2.Bridge.Linked.BZ2_bzDecompressInit
import Bzip2.Bridge.Stdio.Transport
import fn.BZ2_bzReadOpen.Spec

/-! # The specification of linked `BZ2_bzReadOpen` -/

namespace Bzip2.Bridge.Linked.BZ2_bzReadOpen

open Fn.BZ2_bzReadOpen
open Library (link)

open Fn.BZ2_bzBuffToBuffDecompress (Later)

section Transport

variable {E F : Env} (s : Forward E F)
include s

theorem later {m m'} (h : Later E m m') : Later F m m' := by
  induction h with
  | refl => exact .refl
  | frame _ frame ih => exact .frame ih frame
  | stack _ few small ih => rw [s.place]; exact .stack ih few small
  | heap _ few small run ih => rw [s.malloc] at run; exact .heap ih few small run

theorem attempt {m n a} (h : Attempt F m n a) : Attempt E m n a := by
  simpa only [Attempt, s.malloc] using h

private theorem mallocs {m a} (h : Mallocs F m a) : Mallocs E m a := by
  refine ⟨attempt s h.file, fun t a' state ha => ?_, ?_⟩
  · apply attempt s
    apply h.state t a' _ ha
    refine ⟨later s state.1, ?_⟩
    simpa only [s.malloc] using state.2
  · rw [s.free]
    exact h.free

private theorem transport {call} (spec : Spec E call) : Spec F call := by
  intro L hc m a hs pre
  have lib : Callees E L := { hc with ferror := by simpa only [s.ferror] using hc.ferror }
  have input : Pre E L m a := by
    refine { pre with heap := fun ok r m1 e => mallocs s (pre.heap ok r m1 ?_) }
    rwa [s.ferror] at e
  obtain ⟨p, out, run, post⟩ := spec L lib m a (s.room hs) input
  refine ⟨p, out, run, { post with handleIn := ?_, allocs := ?_ }⟩
  · simpa only [Begins, s.ferror] using post.handleIn
  · simpa only [Begins, s.ferror] using post.allocs

end Transport

def bound : Nat := max fuelBound (max 11 (max (1 + 1) (max 1 1 + 1)) + 1) + 1

theorem linked_spec (base : Env) (n : Nat) (hn : bound ≤ n) :
    Spec (link base n) ((link base n).call "BZ2_bzReadOpen") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hf
  obtain ⟨he, hi⟩ := max_le_iff.mp hf
  apply transport (Forward.linked base (n := fuel) (by omega))
  exact entry_spec _ (BZ2_bzDecompressInit.linked_spec base fuel hi) fuel he

end Bzip2.Bridge.Linked.BZ2_bzReadOpen
