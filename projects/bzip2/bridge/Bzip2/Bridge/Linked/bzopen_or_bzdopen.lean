import Bzip2.Bridge.Linked.BZ2_bzReadOpen
import Bzip2.Bridge.Linked.BZ2_bzWriteOpen
import fn.bzopen_or_bzdopen.Spec

/-! # The specification of linked `bzopen_or_bzdopen` -/

namespace Bzip2.Bridge.Linked.bzopen_or_bzdopen

open Fn.bzopen_or_bzdopen
open Library (link)

section Transport

variable {E F : Env} (s : Forward E F)
include s

theorem callees {L} (h : Callees F L) : Callees E L := by
  refine { h with std_load := ?_, own_globals := ?_, ferror := ?_, fclose := ?_,
                  fopen := ?_, fdopen := ?_, strcat := ?_, strcmp := ?_, ctypeB := ?_ }
  · rw [s.glob]
    exact h.std_load
  · rw [s.glob]
    exact h.own_globals
  · simpa only [s.ferror] using h.ferror
  · simpa only [s.fclose] using h.fclose
  · simpa only [s.fopen] using h.fopen
  · simpa only [s.fdopen] using h.fdopen
  · simpa only [s.strcat] using h.strcat
  · simpa only [s.strcmp] using h.strcmp
  · simpa only [s.ctype] using h.ctypeB

private theorem scan_eq (cs) : scan E cs = scan F cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [scan, ih, s.ctype]

/-- The mode scan, scratch objects and choice of stream precede library dispatch. -/
private theorem opening_eq (a) : opening E a = opening F a := by
  have choose : choosing E a = choosing F a := by
    funext p
    simp only [choosing, s.glob, s.strcmp, s.fopen, s.fdopen]
  simp only [opening, building, choose, alloca, s.stack, s.place, scan_eq s,
    letter, s.glob, s.strcat]

theorem pre {L ok place m a} (p : Pre F L ok place m a) : Pre E L ok place m a := by
  refine { p with w := ?_, r := ?_, b := ?_, empty := ?_, table := ?_, alloc := ?_ }
  · simpa only [Literal, s.glob] using p.w
  · simpa only [Literal, s.glob] using p.r
  · simpa only [Literal, s.glob] using p.b
  · simpa only [Literal, s.glob] using p.empty
  · rw [s.glob]
    exact p.table
  · simpa only [mallocFailure, opening_eq s, readFailure, Fn.BZ2_bzWriteOpen.mallocFailure,
      s.ferror] using p.alloc

private theorem handle {L f p own out h} (r : HandleAt E L f p own out h) :
    HandleAt F L f p own out h := by
  cases h with
  | none => exact r
  | some _ => simpa only [HandleAt, BZ2_bzWriteOpen.rep s] using r

/-- Replay the inner open only when the explanation of a foreign object uses it. -/
private theorem foreign {L a m b} (h : Foreign E L a m b) : Foreign F L a m b := by
  obtain ⟨f, t, opened, rest⟩ := h
  rw [opening_eq s] at opened
  refine ⟨f, t, opened, ?_⟩
  rcases rest with old | before | ⟨r, out, run, other⟩
  · exact .inl old
  · rw [s.ferror] at before
    exact .inr (.inl before)
  · refine .inr (.inr ⟨r, out, ?_, other⟩)
    unfold innerOpen at run ⊢
    split at run <;> rename_i mode
    · rw [ite_eq_left mode]
      exact s.calls "BZ2_bzWriteOpen" _ run
    · rw [ite_eq_right mode]
      exact s.calls "BZ2_bzReadOpen" _ run

theorem post {L m a r p out} (q : Post E L m a r p out) : Post F L m a r p out := by
  obtain ⟨f, own, stream, rep, live, blocks, others⟩ := q.result
  exact ⟨⟨f, own, stream, handle s rep, live, blocks,
    fun b new alive => (others b new alive).imp_right (foreign s)⟩, q.step⟩

private theorem transport {n call} (spec : Spec n E call) : Spec n F call := by
  intro L ok place lib heap m a len hs input
  obtain ⟨p, out, run, q⟩ := spec L ok place (callees s lib) (BZ2_bzWriteOpen.heap s heap)
    m a len (s.room hs) (pre s input)
  exact ⟨p, out, run, post s q⟩

end Transport

def bound (n : Nat) : Nat := max (5 * n + 13) (max BZ2_bzReadOpen.bound BZ2_bzWriteOpen.bound) + 1

theorem linked_spec (base : Env) (n depth : Nat) (hd : bound n ≤ depth) :
    Spec n (link base depth) ((link base depth).call "bzopen_or_bzdopen") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) (Spec n) ?_ depth hd
  intro fuel hf
  obtain ⟨he, hc⟩ := max_le_iff.mp hf
  obtain ⟨hr, hw⟩ := max_le_iff.mp hc
  apply transport (Forward.linked base (n := fuel) (by omega))
  exact entry_spec _ (BZ2_bzReadOpen.linked_spec base fuel hr)
    (BZ2_bzWriteOpen.linked_spec base fuel hw) n fuel he

end Bzip2.Bridge.Linked.bzopen_or_bzdopen
