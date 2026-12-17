import BZ2_hbMakeCodeLengths.Merge

/-!
# `BZ2_hbMakeCodeLengths`: the whole merge loop (`huffman.c:100-110`)

`merge_loop` repeats `merge_step` while `nHeap > 1` (node 16), by the number of roots, as the
loop of the Oracle's `mergeLoop` (`Merge.mergeLoop_eq`), and passes node 36 (`AssertH`, 2002)
to node 40 with the state standing for the loop's result.
-/

namespace Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths

open LeanMLIR Bzip2LeanMLIR.CFG
open Bzip2.Oracle.Compress.Huffman Bzip2.Proofs.Huffman Bzip2.Proofs.Huffman.Loops
  Bzip2.Proofs.Huffman.Pass Bzip2.Proofs.Huffman.Merge Bzip2.Proofs.Huffman.Weights
  Bzip2.Proofs.Huffman.Heap.Defs Bzip2.Proofs.Huffman.Heap.Up

variable {X : Env}

/-- The Oracle's merge loop, one trip at a time. -/
theorem mloop_yield (b : MState) (hn : 1 < b.2.2.1) :
    forIn (m := Id) Lean.Loop.mk b mergeBody =
      forIn (m := Id) Lean.Loop.mk (mergeStep b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2) mergeBody := by
  conv => lhs; rw [forIn_loop_unfold]
  unfold mergeBody
  rw [ite_eq_left hn]
  rfl

theorem mloop_done (b : MState) (hn : ¬ 1 < b.2.2.1) :
    forIn (m := Id) Lean.Loop.mk b mergeBody = b := by
  rw [forIn_loop_unfold]
  unfold mergeBody
  rw [ite_eq_right hn]
  rfl

/-- The merge loop (nodes 16 to 35, `huffman.c:100-110`): from node 16 the C passes the
`AssertH` of `huffman.c:112` (node 36) and reaches node 40 standing for the result of the
Oracle's loop. -/
theorem merge_loop (al a : Nat) (ln fr : Pointer) (mx T : Nat) (w0 : Array Nat) :
    ∀ (d : Nat) (b : MState), b.2.2.1 = d → MI al T w0 b →
    ∀ (st : St) (s : GlobalState) (H P : Nat → Int), Fix st a ln fr al mx →
    st 9 = v32 b.2.2.1 → st 10 = v32 b.2.1 → Mem3 s a H (wf b.1) P →
    Agree H b.2.2.2.1 b.2.2.1 → (∀ j, 1 ≤ j → j ≤ b.2.1 → P j = enc b.2.2.2.2[j]!) →
    ∃ st' s' H' P', Steps X 16 st s 40 st' s' ∧ Fix st' a ln fr al mx ∧
      st' 10 = v32 (forIn (m := Id) Lean.Loop.mk b mergeBody).2.1 ∧
      Mem3 s' a H' (wf (forIn (m := Id) Lean.Loop.mk b mergeBody).1) P' ∧
      (∀ j, 1 ≤ j → j ≤ (forIn (m := Id) Lean.Loop.mk b mergeBody).2.1 →
        P' j = enc (forIn (m := Id) Lean.Loop.mk b mergeBody).2.2.2.2[j]!) ∧
      Same s s' a := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
  intro b hbd hI st s H P hX h9 h10 m hag hP
  have hcount := hI.inv.count
  have h258 := hI.α258
  by_cases hn : 1 < b.2.2.1
  · rw [mloop_yield b hn]
    obtain ⟨w, N, n, hh, p⟩ := b
    obtain ⟨st', s', H', P', hS, hX', h9', h10', m', hag', hP', hs⟩ :=
      merge_step (X := X) al a ln fr mx T w0 w N n hh p hI hn st s hX h9 h10 m hag hP
    have hI' := mi_step hI hn
    obtain ⟨st'', s'', H'', P'', hS', hX'', h10'', m'', hP'', hs'⟩ :=
      ih (mergeStep w N n hh p).2.2.1 (by rw [mergeStep_nHeap]; simp at hbd hn; omega) _ rfl
        hI' st' s' H' P' hX' h9' h10' m' hag' hP'
    exact ⟨st'', s'', H'', P'', hS.trans hS', hX'', h10'', m'', hP'', hs.trans hs'⟩
  · rw [mloop_done b hn]
    have hpos := hI.inv.hpos
    have e16 := step16 (env X) st s b.2.2.1 (by omega) h9
    rw [ite_of_false hn] at e16
    have e36 := step36 (env X) st s b.2.1 (by omega) h10
    exact ⟨st, s, H, P, (Steps.of_step e16).trans (Steps.of_step e36), hX, h10, m, hP,
      Same.refl s a⟩

end Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths
