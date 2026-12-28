import Bzip2.Bridge.Linked.BZ2_bzCompressInit
import Bzip2.Bridge.Stdio.Transport
import fn.BZ2_bzWriteOpen.Refines

/-! # The specification of linked `BZ2_bzWriteOpen` -/

namespace Bzip2.Bridge.Linked.BZ2_bzWriteOpen

open Fn.BZ2_bzWriteOpen
open Library (link)

section Transport

variable {E F : Env} (s : Forward E F)
include s

theorem rep (L Y f h w m) : WriteRep E L Y f h w m ↔ WriteRep F L Y f h w m := by
  constructor <;> intro r <;> refine { r with rep := ?_ } <;> simpa only [s.glob] using r.rep

theorem heap {ok place} (h : Heap F ok place) : Heap E ok place := by
  constructor
  · rw [s.malloc]
    exact h.malloc
  · rw [s.free]
    exact h.free

private theorem result {L f v m out p own r} (h : Result E L f v m out p own r) :
    Result F L f v m out p own r := by
  cases r with
  | none => exact h
  | some _ => simpa only [Result, rep s] using h

private theorem transport {call} (spec : Spec E call) : Spec F call := by
  intro L ok place lib alloc m err f file t level v wf a hs pre pending
  have hc : Callees E L := by
    refine { lib with ferror := ?_, own_globals := ?_ }
    · simpa only [s.ferror] using lib.ferror
    · rw [s.glob]
      exact lib.own_globals
  have input : Pre E L m err f file t := by
    refine { pre with table := ?_ }
    rw [s.glob]
    exact pre.table
  obtain ⟨p, out, run, post⟩ := spec L ok place hc (heap s alloc)
    m err f file t level v wf a (s.room hs) input (by
      simpa only [mallocFailure, s.ferror] using pending)
  obtain ⟨own, res, live, before⟩ := post.post.result
  refine ⟨p, out, run, { post.post with result := ⟨own, result s res, live, ?_⟩ }, ?_⟩
  · simpa only [BeforeMalloc, s.ferror] using before
  · simpa only [ExactMemory, s.ferror] using post.memory

end Transport

def initBound : Nat := max 20 (max (max (1 + 1) (max 1 1 + 1))
  (max 4 (max (Fn.init_RL.fuelBound + 1) (Fn.prepare_new_block.fuelBound + 1)))) + 1

def bound : Nat := max 17 (max initBound (max 3 1 + 1)) + 1

theorem linked_spec (base : Env) (n : Nat) (hn : bound ≤ n) :
    Spec (link base n) ((link base n).call "BZ2_bzWriteOpen") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hf
  obtain ⟨he, hc⟩ := max_le_iff.mp hf
  obtain ⟨hi, hd⟩ := max_le_iff.mp hc
  apply transport (Forward.linked base (n := fuel) (by omega))
  exact entry_spec _ fuel he (BZ2_bzCompressInit.linked_spec base fuel hi)
    (default_bzfree.linked_spec base fuel hd)

end Bzip2.Bridge.Linked.BZ2_bzWriteOpen
