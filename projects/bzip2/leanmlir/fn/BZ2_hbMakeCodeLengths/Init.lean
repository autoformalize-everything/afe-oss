import BZ2_hbMakeCodeLengths.Rel

/-!
# `BZ2_hbMakeCodeLengths`: the leaf weights (`huffman.c:79-80`, nodes 1 to 4)

`for (i = 0; i < alphaSize; i++) weight[i+1] = (freq[i] == 0 ? 1 : freq[i]) << 8;` leaves in
`weight` the Oracle's `initWeight freq` (`Bzip2.Proofs.Huffman.Pass.initWeight`, as the fold
`Outer.initWeight_eq`).
-/

namespace Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths

open LeanMLIR Bzip2LeanMLIR.CFG
open Bzip2.Proofs.Huffman.Loops Bzip2.Proofs.Huffman.Pass Bzip2.Proofs.Huffman.Outer

variable {X : Env}

theorem initStep_size (F w : Array Nat) (i : Nat) : (initStep F w i).size = w.size := by
  simp [initStep]

/-- The C's weight word for leaf `i + 1`: what `initStep` writes. -/
theorem wf_initStep (F w : Array Nat) (i : Nat) (hi : i + 1 < w.size) :
    wf (initStep F w i) = Function.update (wf w) (i + 1)
      ((if F[i]! = 0 then 1 else (F[i]! : Int)) * 256) := by
  unfold initStep
  rw [wf_set hi]
  congr 1
  by_cases h : F[i]! = 0
  · simp [h]
  · simp [h, Nat.shiftLeft_eq]

theorem init_loop (F : Array Nat) (a : Nat) (ln fr : Pointer) (mx : Nat)
    (hF258 : F.size ≤ 258) (hFb : ∀ i < F.size, F[i]! < 2 ^ 23)
    (hfr64 : fr.offset.toNat + 4 * F.size ≤ 2 ^ 64)
    (st0 : St) (s0 : GlobalState) (hX : Fix st0 a ln fr F.size mx) (h4 : st0 4 = v32 0)
    (hfr : FreqAt s0 fr F) (hfra : fr.id.id < a) {H P : Nat → Int}
    (m0 : Mem3 s0 a H (wf (Array.replicate (F.size * 2 + 2) 0)) P) :
    ∀ k ≤ F.size, ∃ st s, Steps X 1 st0 s0 1 st s ∧ Fix st a ln fr F.size mx ∧ st 4 = v32 k ∧
      Mem3 s a H (wf ((List.range' 0 k).foldl (initStep F)
        (Array.replicate (F.size * 2 + 2) 0))) P ∧ Same s0 s a := by
  intro k
  induction k with
  | zero => intro _; exact ⟨st0, s0, Steps.refl _ _ _, hX, h4, m0, Same.refl _ _⟩
  | succ k ih =>
    intro hk
    obtain ⟨st, s, hR, hX', h4', m, hs⟩ := ih (by omega)
    have hsz := (initWeight_fold F k (by omega)).1
    set w := (List.range' 0 k).foldl (initStep F) (Array.replicate (F.size * 2 + 2) 0) with hw
    have e1 := step1_lt (env X) st s F.size k (by omega) hX'.s2 h4' (by omega)
    have hb := hs.bits (hfr k (by omega)) hfra
    have hfk := hFb k (by omega)
    -- the value stored: `freq[k]`, or 1 for a zero count
    obtain ⟨st4, hR2, he, h54⟩ : ∃ st4, Steps X 2 st s 4 st4 s ∧
        st4 = Function.update st 5 (v32 (if F[k]! = 0 then 1 else (F[k]! : Int))) ∧
        st4 5 = v32 (if F[k]! = 0 then 1 else (F[k]! : Int)) := by
      by_cases hz : F[k]! = 0
      · rw [hz] at hb
        have e2 := step2_zero (env X) st s k fr (by omega) h4' hX'.s1 (by omega)
          (by simpa using hb)
        exact ⟨_, Steps.of_step e2, by simp [hz], by simp [hz]⟩
      · rw [← ofInt_nat] at hb
        have e2 := step2_pos (env X) st s k F[k]! fr (by omega) (by omega) hz h4' hX'.s1
          (by omega) hb
        have e3 := step3 (env X) (Function.update st 5 (st 5)) s k (F[k]! : Int) fr (by omega)
          (by simp [h4']) (by simp [hX'.s1]) (by omega) hb
        refine ⟨_, (Steps.of_step e2).trans (Steps.of_step e3), ?_, by simp [hz]⟩
        simp [hz]
    obtain ⟨s', e4, m', hs'⟩ := step4 (env X) st4 s a k
      (if F[k]! = 0 then 1 else (F[k]! : Int)) m (by omega) h54
      (by rw [he, Function.update_of_ne (by omega)]; exact h4')
      (by rw [he, Function.update_of_ne (by omega)]; exact hX'.s22)
    refine ⟨Function.update st4 4 (v32 (k + 1 : Nat)), s',
      hR.trans ((Steps.of_step e1).trans (hR2.trans (Steps.of_step e4))), ?_, by simp, ?_,
      hs.trans hs'⟩
    · rw [he]; exact (hX'.upd (by omega) _).upd (by omega) _
    · rw [foldl_range'_succ, Nat.zero_add, wf_initStep F w k (by omega)]
      exact m'

end Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths
