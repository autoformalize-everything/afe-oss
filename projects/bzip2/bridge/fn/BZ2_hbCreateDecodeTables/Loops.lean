import fn.BZ2_hbCreateDecodeTables.Lifted
import fn.BZ2_hbCreateDecodeTables.Layout
import fn.BZ2_hbCreateDecodeTables.Folds

/-!
# `BZ2_hbCreateDecodeTables`: the seven loops of the lifted code

One lemma per loop of `huffman.c:180-199`, from the loop's head block to the next loop's head
(or the return block), by induction on the passes left, in round 0's form: there is an `n` such
that for every `fuel`, running from the head with `fuel + n` is running from the exit with `fuel`.
Each `n` is bounded, so that `Spec.lean` can give a fuel that serves every call.

The memory is `mk ls bs ps` (`Layout.lean`), and the arrays' contents are the Oracle's folds
after as many passes (`Folds.lean`): the C computes exactly the Oracle's steps, and every `nsw`
operation's overflow check is discharged with the bounds proved there.

| Loop | C | Head, exit | Lemma |
|---|---|---|---|
| `perm` | `huffman.c:181-183` | `bb12` (inner `bb14`), `bb33` | `loop_perm`, `loop_perm_inner` |
| `base[i] = 0` | `huffman.c:185` | `bb33`, `bb41` | `loop_zero_base` |
| count | `huffman.c:186` | `bb41`, `bb56` | `loop_count` |
| prefix sums | `huffman.c:188` | `bb56`, `bb70` | `loop_sum` |
| `limit[i] = 0` | `huffman.c:190` | `bb70`, `bb78` | `loop_zero_lim` |
| `limit` | `huffman.c:193-197` | `bb78`, `bb96` | `loop_limit` |
| fix-up of `base` | `huffman.c:198-199` | `bb98`, `bb115` | `loop_fix` |
-/

namespace Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables

open Bzip2.Bridge
open Bzip2.Oracle.Decompress.Huffman Bzip2.Proofs.Huffman.DecodeTables
open Bzip2.Proofs.Huffman.Loops (ite_of_true ite_of_false getElem!_set!)

section loops
variable {m : Mem} {L : Array UInt8} {nP bL oL bB oB bP oP bN oN : Nat} {oLm oBm oPm oNm : Obj}
  (hl : Lay m L nP bL oL bB oB bP oP bN oN oLm oBm oPm oNm) (E : Env)
include hl

local notation "MK" => mk m bL oL bB oB bP oP

/-- `huffman.c:185`: from the head `bb33` with `i = k`, `base[0..k)` zero, to `bb41`, the next
loop's head, with all 23 entries zero. -/
theorem loop_zero_base (ps : List (BitVec 32)) (a9 a10 a11 : BitVec 32) :
    ∀ r k, k + r = 23 → ∃ n, n ≤ 2 * r + 1 ∧ ∀ fuel,
      (Step.run (step E) (fuel + n) (.bb33 (BitVec.ofNat 32 k) (.mem bL oL) (.mem bB oB)
          (.mem bN oN) a9 a10 a11)).run (MK [] (List.replicate k 0) ps) =
      (Step.run (step E) fuel (.bb41 (0 : BitVec 32) (.mem bL oL) (.mem bB oB) (.mem bN oN) a9 a10 a11)).run
          (MK [] (List.replicate 23 0) ps) := by
  intro r
  induction r with
  | zero =>
    intro k hk
    refine ⟨1, by omega, fun fuel => ?_⟩
    rw [run_step_succ]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb33, slt_ofNat32_23 k (by omega), show ¬ k < 23 by omega, decide_false,
      Bool.false_eq_true, ↓reduceIte, run_pure]
    rw [show k = 23 by omega]
  | succ r ih =>
    intro k hk
    obtain ⟨n, hn, h⟩ := ih (k + 1) (by omega)
    refine ⟨n + 2, by omega, fun fuel => ?_⟩
    rw [show fuel + (n + 2) = fuel + n + 1 + 1 by omega]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb33, slt_ofNat32_23 k (by omega), show k < 23 by omega,
      decide_true, ↓reduceIte, run_pure, bb35, run_bind,
      gep_base hl [] (List.replicate k 0) ps k (by omega),
      store_base_app hl (List.replicate k 0) ps k (by simp) (by omega),
      run_add_nsw (by rw [saddOverflow_one k (by omega)]; simp), ofNat_add_one32]
    rw [← List.replicate_succ', h fuel]

/-- `huffman.c:190`: from the head `bb70` with `i = k`, `limit[0..k)` zero, to `bb78`, the next
loop's head, with all 23 entries zero. -/
theorem loop_zero_lim (bs ps : List (BitVec 32)) (a9 a10 : BitVec 32) :
    ∀ r k, k + r = 23 → ∃ n, n ≤ 2 * r + 1 ∧ ∀ fuel,
      (Step.run (step E) (fuel + n)
          (.bb70 (BitVec.ofNat 32 k) (.mem bL oL) (.mem bB oB) a9 a10)).run
          (MK (List.replicate k 0) bs ps) =
      (Step.run (step E) fuel (.bb78 a9 (0 : BitVec 32) (.mem bL oL) (.mem bB oB) a9 a10)).run
          (MK (List.replicate 23 0) bs ps) := by
  intro r
  induction r with
  | zero =>
    intro k hk
    refine ⟨1, by omega, fun fuel => ?_⟩
    rw [run_step_succ]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb70, slt_ofNat32_23 k (by omega), show ¬ k < 23 by omega, decide_false,
      Bool.false_eq_true, ↓reduceIte, run_pure]
    rw [show k = 23 by omega]
  | succ r ih =>
    intro k hk
    obtain ⟨n, hn, h⟩ := ih (k + 1) (by omega)
    refine ⟨n + 2, by omega, fun fuel => ?_⟩
    rw [show fuel + (n + 2) = fuel + n + 1 + 1 by omega]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb70, slt_ofNat32_23 k (by omega), show k < 23 by omega,
      decide_true, ↓reduceIte, run_pure, bb72, run_bind,
      gep_lim hl (List.replicate k 0) bs ps k (by omega),
      store_lim_app hl (List.replicate k 0) bs ps k (by simp) (by omega),
      run_add_nsw (by rw [saddOverflow_one k (by omega)]; simp), ofNat_add_one32]
    rw [← List.replicate_succ', h fuel]

/-- `huffman.c:186`: from the head `bb41` with `i = j`, `base` holding the counts of the first `j`
symbols, to `bb56`, the next loop's head, with the counts of all of them (`countLoop`). -/
theorem loop_count (hlens : ∀ j < L.size, L[j]!.toNat ≤ 21) (ps : List (BitVec 32))
    (hps : ps.length ≤ nP) (a9 a10 : BitVec 32) :
    ∀ r j, j + r = L.size → ∃ n, n ≤ 2 * r + 1 ∧ ∀ fuel,
      (Step.run (step E) (fuel + n) (.bb41 (BitVec.ofNat 32 j) (.mem bL oL) (.mem bB oB)
          (.mem bN oN) a9 a10 (BitVec.ofNat 32 L.size))).run
          (MK [] ((countPre L j).toList.map (BitVec.ofInt 32)) ps) =
      (Step.run (step E) fuel (.bb56 (1 : BitVec 32) (.mem bL oL) (.mem bB oB) a9 a10)).run
          (MK [] ((countLoop L).toList.map (BitVec.ofInt 32)) ps) := by
  have hA := hl.hA
  intro r
  induction r with
  | zero =>
    intro j hj
    refine ⟨1, by omega, fun fuel => ?_⟩
    rw [run_step_succ]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb41, slt_ofNat32 j L.size (by omega) (by omega), show ¬ j < L.size by omega,
      decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]
    rw [show j = L.size by omega]; rfl
  | succ r ih =>
    intro j hj
    obtain ⟨n, hn, h⟩ := ih (j + 1) (by omega)
    refine ⟨n + 2, by omega, fun fuel => ?_⟩
    have hjl : j < L.size := by omega
    have hLj := hlens j hjl
    have hsz := countPre_size L j
    have hb := countPre_bound L j (L[j]!.toNat + 1)
    have hx : ((countPre L j).toList.map (BitVec.ofInt 32))[L[j]!.toNat + 1]! =
        BitVec.ofInt 32 (countPre L j)[L[j]!.toNat + 1]! := map_get! _ _ _ (by omega)
    have hnew : ((countPre L j).toList.map (BitVec.ofInt 32)).set (L[j]!.toNat + 1)
        (BitVec.ofInt 32 ((countPre L j)[L[j]!.toNat + 1]! + 1)) =
        (countPre L (j + 1)).toList.map (BitVec.ofInt 32) := by
      rw [countPre_succ, countStep, map_modify _ _ _ _ (by omega)]
    set bs := (countPre L j).toList.map (BitVec.ofInt 32) with hbs
    have hbsl : bs.length = 23 := by simp [hbs, hsz]
    rw [show fuel + (n + 2) = fuel + n + 1 + 1 by omega]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb41, slt_ofNat32 j L.size (by omega) (by omega), hjl,
      decide_true, ↓reduceIte, run_pure, bb43, run_bind,
      gep_len hl [] bs ps j hjl, load_len hl [] bs ps (by simp) (by omega) hps j hjl,
      setWidth_byte, run_add_nsw (by rw [saddOverflow_one (L[j]!.toNat) (by omega)]; simp),
      ofNat_add_one32, gep_base hl [] bs ps (L[j]!.toNat + 1) (by omega),
      load_base hl [] bs ps (by simp) (by omega) (L[j]!.toNat + 1) (by omega), hx,
      run_add_nsw (by
        rw [saddOverflow_ofInt_one ((countPre L j)[L[j]!.toNat + 1]!) (by omega) (by omega)]; simp),
      ofInt_add_one32,
      store_base hl [] bs ps (by simp) (by omega) (L[j]!.toNat + 1) (by omega),
      hnew, run_add_nsw (by rw [saddOverflow_one j (by omega)]; simp)]
    rw [h fuel]

/-- `huffman.c:188`: from the head `bb56` with `i = k + 1`, `base` after `k` passes of the prefix
sums, to `bb70`, the next loop's head, with all of them (`sumLoop`). -/
theorem loop_sum (hlens : ∀ j < L.size, L[j]!.toNat ≤ 21) (ps : List (BitVec 32))
    (a9 a10 : BitVec 32) :
    ∀ r k, k + r = 22 → ∃ n, n ≤ 2 * r + 1 ∧ ∀ fuel,
      (Step.run (step E) (fuel + n) (.bb56 (BitVec.ofNat 32 (k + 1)) (.mem bL oL) (.mem bB oB)
          a9 a10)).run (MK [] ((sumPre L k).toList.map (BitVec.ofInt 32)) ps) =
      (Step.run (step E) fuel (.bb70 (0 : BitVec 32) (.mem bL oL) (.mem bB oB) a9 a10)).run
          (MK [] ((sumLoop (countLoop L)).toList.map (BitVec.ofInt 32)) ps) := by
  have hA := hl.hA
  intro r
  induction r with
  | zero =>
    intro k hk
    refine ⟨1, by omega, fun fuel => ?_⟩
    rw [run_step_succ]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb56, slt_ofNat32_23 (k + 1) (by omega), show ¬ k + 1 < 23 by omega,
      decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]
    rw [show k = 22 by omega]; rfl
  | succ r ih =>
    intro k hk
    obtain ⟨n, hn, h⟩ := ih (k + 1) (by omega)
    refine ⟨n + 2, by omega, fun fuel => ?_⟩
    obtain ⟨hsz, hget⟩ := sumPre_get L hlens k (by omega)
    have hk0 := hget k
    have hk1 := hget (k + 1)
    rw [ite_of_true (Nat.le_refl k)] at hk0
    rw [ite_of_false (by omega)] at hk1
    have hc := countLoop_bound L hlens (k + 1)
    have hbk := below_le L k
    have hsum : (countLoop L)[k + 1]! + (below L k : Int) = (below L (k + 1) : Int) := by
      have := (sumPre_get L hlens (k + 1) (by omega)).2 (k + 1)
      rw [sumPre_succ, sumStep, ite_of_true (Nat.le_refl _)] at this
      rw [getElem!_set!, ite_of_true ⟨rfl, by omega⟩, hk1, Nat.add_sub_cancel, hk0] at this
      exact this
    have hb1 := below_le L (k + 1)
    have hx0 : ((sumPre L k).toList.map (BitVec.ofInt 32))[k]! = BitVec.ofInt 32 (below L k) := by
      rw [map_get! _ _ _ (by omega), hk0]
    have hx1 : ((sumPre L k).toList.map (BitVec.ofInt 32))[k + 1]! =
        BitVec.ofInt 32 (countLoop L)[k + 1]! := by
      rw [map_get! _ _ _ (by omega), hk1]
    have hnew : ((sumPre L k).toList.map (BitVec.ofInt 32)).set (k + 1)
        (BitVec.ofInt 32 ((countLoop L)[k + 1]! + (below L k : Int))) =
        (sumPre L (k + 1)).toList.map (BitVec.ofInt 32) := by
      rw [sumPre_succ, sumStep, map_set!, Nat.add_sub_cancel, hk0, hk1]
    set bs := (sumPre L k).toList.map (BitVec.ofInt 32) with hbs
    have hbsl : bs.length = 23 := by simp [hbs, hsz]
    rw [show fuel + (n + 2) = fuel + n + 1 + 1 by omega]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb56, slt_ofNat32_23 (k + 1) (by omega),
      show k + 1 < 23 by omega, decide_true, ↓reduceIte, run_pure, bb58, run_bind,
      run_sub_nsw (by rw [ssubOverflow_one (k + 1) (by omega) (by omega)]; simp),
      ofNat_sub_one32 (k + 1) (by omega), Nat.add_sub_cancel,
      gep_base hl [] bs ps k (by omega), gep_base hl [] bs ps (k + 1) (by omega),
      load_base hl [] bs ps (by simp) (by omega) k (by omega), hx0,
      load_base hl [] bs ps (by simp) (by omega) (k + 1) (by omega), hx1,
      run_add_nsw (by
        rw [saddOverflow_ofInt ((countLoop L)[k + 1]!) (below L k : Int) ⟨by omega, by omega⟩
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]; simp), ofInt_add32,
      store_base hl [] bs ps (by simp) (by omega) (k + 1) (by omega), hnew,
      run_add_nsw (by rw [saddOverflow_one (k + 1) (by omega)]; simp), ofNat_add_one32]
    rw [h fuel]

/-- `huffman.c:193-197`: from the head `bb78` with `i = mn + k` and `vec`, `limit` after `k`
passes, to `bb96` with the `limit` of all of them (`limitLoop`). -/
theorem loop_limit (hlens : ∀ j < L.size, L[j]!.toNat ≤ 21) (mn mx : Nat) (hmx : mx ≤ 21)
    (hmn : mn < 2 ^ 31 - 1) (ps : List (BitVec 32)) (a9 : BitVec 32) :
    ∀ r k, k + r = mx + 1 - mn → ∃ n, n ≤ 2 * r + 1 ∧ ∀ fuel,
      (Step.run (step E) (fuel + n) (.bb78 (BitVec.ofNat 32 (mn + k))
          (BitVec.ofInt 32 (limPre L mn k).2) (.mem bL oL) (.mem bB oB) a9
          (BitVec.ofNat 32 mx))).run
          (MK ((limPre L mn k).1.toList.map (BitVec.ofInt 32))
            ((sumLoop (countLoop L)).toList.map (BitVec.ofInt 32)) ps) =
      (Step.run (step E) fuel (.bb96 (.mem bL oL) (.mem bB oB) a9 (BitVec.ofNat 32 mx))).run
          (MK ((limPre L mn (mx + 1 - mn)).1.toList.map (BitVec.ofInt 32))
            ((sumLoop (countLoop L)).toList.map (BitVec.ofInt 32)) ps) := by
  have hA := hl.hA
  have hb1s : (sumLoop (countLoop L)).size = 23 := (sumPre_get L hlens 22 (Nat.le_refl 22)).1
  set bs := (sumLoop (countLoop L)).toList.map (BitVec.ofInt 32) with hbs
  have hbsl : bs.length = 23 := by simp [hbs, hb1s]
  intro r
  induction r with
  | zero =>
    intro k hk
    refine ⟨1, by omega, fun fuel => ?_⟩
    rw [run_step_succ]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb78, sle_ofNat32 (mn + k) mx (by omega) (by omega),
      show ¬ mn + k ≤ mx by omega, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]
    rw [show k = mx + 1 - mn by omega]
  | succ r ih =>
    intro k hk
    obtain ⟨n, hn, h⟩ := ih (k + 1) (by omega)
    refine ⟨n + 2, by omega, fun fuel => ?_⟩
    have hi : mn + k ≤ mx := by omega
    obtain ⟨hsz, hv, _⟩ := limPre_get L hlens mn k (by omega)
    obtain ⟨hv0, hd0, hvb⟩ := vec_fits L hA mn mx k hi (by omega)
    have hb0 := base1_get L hlens (mn + k) (by omega)
    have hb1 := base1_get L hlens (mn + k + 1) (by omega)
    have hm := below_mono L (Nat.le_add_right (mn + k) 1)
    have hle := below_le L (mn + k + 1)
    rw [← hv] at hv0 hvb
    unfold dcnt at hd0 hvb
    set v := (limPre L mn k).2 with hvdef
    set ls := (limPre L mn k).1.toList.map (BitVec.ofInt 32) with hls
    have hlsl : ls.length = 23 := by simp [hls, hsz]
    have hx0 : bs[mn + k]! = BitVec.ofInt 32 (below L (mn + k) : Int) := by
      rw [hbs, map_get! _ _ _ (by omega), hb0]
    have hx1 : bs[mn + k + 1]! = BitVec.ofInt 32 (below L (mn + k + 1) : Int) := by
      rw [hbs, map_get! _ _ _ (by omega), hb1]
    have hnew : ls.set (mn + k)
        (BitVec.ofInt 32 (v + ((below L (mn + k + 1) : Int) - below L (mn + k)) - 1)) =
        (limPre L mn (k + 1)).1.toList.map (BitVec.ofInt 32) := by
      rw [limPre_succ, limStep, map_set!, hb0, hb1]
    have hnewv : BitVec.ofInt 32 ((v + ((below L (mn + k + 1) : Int) - below L (mn + k))) * 2) =
        BitVec.ofInt 32 (limPre L mn (k + 1)).2 := by
      rw [limPre_succ, limStep, hb0, hb1]
    rw [show fuel + (n + 2) = fuel + n + 1 + 1 by omega]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb78, sle_ofNat32 (mn + k) mx (by omega) (by omega), hi,
      decide_true, ↓reduceIte, run_pure, bb80, run_bind,
      run_add_nsw (by rw [saddOverflow_one (mn + k) (by omega)]; simp), ofNat_add_one32,
      gep_base hl ls bs ps (mn + k + 1) (by omega), gep_base hl ls bs ps (mn + k) (by omega),
      load_base hl ls bs ps (by omega) (by omega) (mn + k + 1) (by omega), hx1,
      load_base hl ls bs ps (by omega) (by omega) (mn + k) (by omega), hx0,
      run_sub_nsw (by
        rw [ssubOverflow_ofInt (below L (mn + k + 1) : Int) (below L (mn + k) : Int)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]; simp), ofInt_sub32,
      run_add_nsw (by
        rw [saddOverflow_ofInt v ((below L (mn + k + 1) : Int) - below L (mn + k))
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]; simp), ofInt_add32,
      run_sub_nsw (by
        rw [ssubOverflow_ofInt_one (v + ((below L (mn + k + 1) : Int) - below L (mn + k)))
          (by omega) (by omega)]; simp), ofInt_sub_one32,
      gep_lim hl ls bs ps (mn + k) (by omega),
      store_lim hl ls bs ps (by omega) (mn + k) (by omega), hnew,
      run_shl (show (1 : BitVec 32).toNat < 32 by decide), ofInt_shl_one32, hnewv]
    rw [show mn + k + 1 = mn + (k + 1) by omega, h fuel]

/-- `huffman.c:198-199`: from the head `bb98` with `i = mn + 1 + k`, `base` after `k` passes of
the fix-up, to the return block with all of them (`fixLoop`). -/
theorem loop_fix (hlens : ∀ j < L.size, L[j]!.toNat ≤ 21) (mn mx : Nat) (hmx : mx ≤ 21)
    (hmn : mn < 2 ^ 31 - 1) (ps : List (BitVec 32)) :
    ∀ r k, k + r = mx + 1 - (mn + 1) → ∃ n, n ≤ 2 * r + 1 ∧ ∀ fuel,
      (Step.run (step E) (fuel + n) (.bb98 (BitVec.ofNat 32 (mn + 1 + k)) (.mem bL oL)
          (.mem bB oB) (BitVec.ofNat 32 mx))).run
          (MK ((limPre L mn (mx + 1 - mn)).1.toList.map (BitVec.ofInt 32))
            ((fixPre L mn mx k).toList.map (BitVec.ofInt 32)) ps) =
      (Step.run (step E) fuel .bb115).run
          (MK ((limPre L mn (mx + 1 - mn)).1.toList.map (BitVec.ofInt 32))
            ((fixPre L mn mx (mx + 1 - (mn + 1))).toList.map (BitVec.ofInt 32)) ps) := by
  have hA := hl.hA
  set ls := (limPre L mn (mx + 1 - mn)).1.toList.map (BitVec.ofInt 32) with hls
  intro r
  induction r with
  | zero =>
    intro k hk
    refine ⟨1, by omega, fun fuel => ?_⟩
    rw [run_step_succ]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb98, sle_ofNat32 (mn + 1 + k) mx (by omega) (by omega),
      show ¬ mn + 1 + k ≤ mx by omega, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]
    rw [show k = mx + 1 - (mn + 1) by omega]
  | succ r ih =>
    intro k hk
    obtain ⟨n, hn, h⟩ := ih (k + 1) (by omega)
    refine ⟨n + 2, by omega, fun fuel => ?_⟩
    have hi : mn + 1 + k ≤ mx := by omega
    obtain ⟨hlsz, _, hlget⟩ := limPre_get L hlens mn (mx + 1 - mn) (by omega)
    have hlsl : ls.length = 23 := by simp [hls, hlsz]
    obtain ⟨hsz, hget⟩ := fixPre_get L mn mx k (by omega)
    obtain ⟨hv0, hd0, hvb⟩ := vec_fits L hA mn mx k (by omega) (by omega)
    have hlk := hlget (mn + k)
    rw [ite_of_true ⟨by omega, by omega⟩, show mn + k - mn = k by omega] at hlk
    have hbi := hget (mn + 1 + k)
    rw [ite_of_false (by omega), base1_get L hlens (mn + 1 + k) (by omega)] at hbi
    have hle := below_le L (mn + 1 + k)
    set bs := (fixPre L mn mx k).toList.map (BitVec.ofInt 32) with hbs
    have hbsl : bs.length = 23 := by simp [hbs, hsz]
    set w := (limPre L mn (mx + 1 - mn)).1[mn + k]! with hw
    have hwv : w + 1 = vecSeq L mn k + dcnt L (mn + k) := by rw [hlk]; ring
    have hx0 : ls[mn + k]! = BitVec.ofInt 32 w := by rw [hls, map_get! _ _ _ (by omega)]
    have hx1 : bs[mn + 1 + k]! = BitVec.ofInt 32 (below L (mn + 1 + k) : Int) := by
      rw [hbs, map_get! _ _ _ (by omega), hbi]
    have hnew : bs.set (mn + 1 + k) (BitVec.ofInt 32 ((w + 1) * 2 - below L (mn + 1 + k))) =
        (fixPre L mn mx (k + 1)).toList.map (BitVec.ofInt 32) := by
      rw [fixPre_succ, fixStep, map_set!, hbi, show mn + 1 + k - 1 = mn + k by omega]
    rw [show fuel + (n + 2) = fuel + n + 1 + 1 by omega]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb98, sle_ofNat32 (mn + 1 + k) mx (by omega) (by omega), hi,
      decide_true, ↓reduceIte, run_pure, bb100, run_bind,
      run_sub_nsw (by rw [ssubOverflow_one (mn + 1 + k) (by omega) (by omega)]; simp),
      ofNat_sub_one32 (mn + 1 + k) (by omega), show mn + 1 + k - 1 = mn + k by omega,
      gep_lim hl ls bs ps (mn + k) (by omega),
      load_lim hl ls bs ps (mn + k) (by omega) (by omega), hx0,
      run_add_nsw (by rw [saddOverflow_ofInt_one w (by omega) (by omega)]; simp),
      ofInt_add_one32, run_shl (show (1 : BitVec 32).toNat < 32 by decide), ofInt_shl_one32,
      gep_base hl ls bs ps (mn + 1 + k) (by omega),
      load_base hl ls bs ps (by omega) (by omega) (mn + 1 + k) (by omega), hx1,
      run_sub_nsw (by
        rw [ssubOverflow_ofInt ((w + 1) * 2) (below L (mn + 1 + k) : Int)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]; simp), ofInt_sub32,
      store_base hl ls bs ps (by omega) (by omega) (mn + 1 + k) (by omega), hnew,
      run_add_nsw (by rw [saddOverflow_one (mn + 1 + k) (by omega)]; simp), ofNat_add_one32]
    rw [show mn + 1 + k + 1 = mn + 1 + (k + 1) by omega, h fuel]

/-- `huffman.c:182-183`: the symbols `j ..< j + r` for length `i`, from the inner loop's head
`bb14` (with `pp`, and `perm` holding its first `pp` entries) to its exit `bb30`. -/
theorem loop_perm_inner (i : Nat) (hi : i < 2 ^ 31) (a9 a10 : BitVec 32) :
    ∀ r j (P : Array Nat) (pp : Nat), j + r = L.size → P.size = 258 →
      ((List.range' j r).foldl (permStep L i) (P, pp)).2 ≤ nP →
    ∃ n, n ≤ 4 * r + 1 ∧ ∀ fuel,
      (Step.run (step E) (fuel + n) (.bb14 (BitVec.ofNat 32 pp) (BitVec.ofNat 32 j) (.mem bL oL)
          (.mem bB oB) (.mem bP oP) (.mem bN oN) a9 a10 (BitVec.ofNat 32 L.size)
          (BitVec.ofNat 32 i))).run (MK [] [] (permC P pp)) =
      (Step.run (step E) fuel (.bb30 (.mem bL oL) (.mem bB oB) (.mem bP oP) (.mem bN oN) a9 a10
          (BitVec.ofNat 32 L.size) (BitVec.ofNat 32 i)
          (BitVec.ofNat 32 ((List.range' j r).foldl (permStep L i) (P, pp)).2))).run
        (MK [] [] (permC ((List.range' j r).foldl (permStep L i) (P, pp)).1
          ((List.range' j r).foldl (permStep L i) (P, pp)).2)) := by
  have hA := hl.hA
  have hnP := hl.hnP
  intro r
  induction r with
  | zero =>
    intro j P pp hj _ _
    refine ⟨1, by omega, fun fuel => ?_⟩
    rw [run_step_succ]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb14, slt_ofNat32 j L.size (by omega) (by omega), show ¬ j < L.size by omega,
      decide_false, Bool.false_eq_true, ↓reduceIte, run_pure, List.range'_zero, List.foldl_nil]
  | succ r ih =>
    intro j P pp hj hP hfin
    have hjl : j < L.size := by omega
    have hpp := permFold_snd L i (List.range' j (r + 1)) (P, pp)
    simp only at hpp
    have hppn : pp ≤ nP := by omega
    have hpl : (permC P pp).length = pp := permC_length P pp (by omega)
    simp only [List.range'_succ, List.foldl_cons] at hfin ⊢
    have hLj := byte_eq L[j]! i hi
    by_cases hm : L[j]!.toNat = i
    · have hstep : permStep L i (P, pp) j = (P.set! pp j, pp + 1) := by
        simp [permStep, hm]
      rw [hstep] at hfin ⊢
      have hpp' := permFold_snd L i (List.range' (j + 1) r) (P.set! pp j, pp + 1)
      simp only at hpp'
      have hlt : pp < nP := by omega
      obtain ⟨n, hn, h⟩ := ih (j + 1) (P.set! pp j) (pp + 1) (by omega) (by simp [hP]) hfin
      refine ⟨n + 4, by omega, fun fuel => ?_⟩
      have hb : (L[j]!.toNat == i) = true := by simpa using hm
      rw [show fuel + (n + 4) = fuel + n + 1 + 1 + 1 + 1 by omega]
      simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb14, slt_ofNat32 j L.size (by omega) (by omega), hjl,
        decide_true, ↓reduceIte, run_pure, bb16, run_bind,
        gep_len hl [] [] (permC P pp) j hjl,
        load_len hl [] [] (permC P pp) (by simp) (by simp) (by omega) j hjl,
        hLj, hb, bb22, gep_perm hl [] [] (permC P pp) pp (by omega),
        store_perm hl (permC P pp) pp hpl hlt, ← permC_push P pp j (by omega),
        run_add_nsw (by rw [saddOverflow_one pp (by omega)]; simp), ofNat_add_one32, bb27,
        run_add_nsw (by rw [saddOverflow_one j (by omega)]; simp)]
      rw [h fuel]
    · have hstep : permStep L i (P, pp) j = (P, pp) := by
        simp [permStep, hm]
      rw [hstep] at hfin ⊢
      obtain ⟨n, hn, h⟩ := ih (j + 1) P pp (by omega) hP hfin
      refine ⟨n + 3, by omega, fun fuel => ?_⟩
      have hb : (L[j]!.toNat == i) = false := by simpa using hm
      rw [show fuel + (n + 3) = fuel + n + 1 + 1 + 1 by omega]
      simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb14, slt_ofNat32 j L.size (by omega) (by omega), hjl,
        decide_true, ↓reduceIte, run_pure, bb16, run_bind,
        gep_len hl [] [] (permC P pp) j hjl,
        load_len hl [] [] (permC P pp) (by simp) (by simp) (by omega) j hjl,
        hLj, hb, Bool.false_eq_true, bb27,
        run_add_nsw (by rw [saddOverflow_one j (by omega)]; simp), ofNat_add_one32]
      rw [h fuel]

/-- `huffman.c:181-183`: the lengths `mn + k ..< mx + 1`, from the outer loop's head `bb12` (with
`pp`, and `perm` holding its first `pp` entries) to the next loop's head `bb33`. -/
theorem loop_perm (mn mx : Nat) (hmx : mx ≤ 21) (hmn : mn < 2 ^ 31 - 1) (a9 : BitVec 32) :
    ∀ s k (P : Array Nat) (pp : Nat), k + s = mx + 1 - mn → P.size = 258 →
      ((List.range' (mn + k) s).foldl (permRow L) (P, pp)).2 ≤ nP →
    ∃ n, n ≤ s * (4 * L.size + 3) + 1 ∧ ∀ fuel,
      (Step.run (step E) (fuel + n) (.bb12 (BitVec.ofNat 32 pp) (BitVec.ofNat 32 (mn + k))
          (.mem bL oL) (.mem bB oB) (.mem bP oP) (.mem bN oN) a9 (BitVec.ofNat 32 mx)
          (BitVec.ofNat 32 L.size))).run (MK [] [] (permC P pp)) =
      (Step.run (step E) fuel (.bb33 (0 : BitVec 32) (.mem bL oL) (.mem bB oB) (.mem bN oN) a9
          (BitVec.ofNat 32 mx) (BitVec.ofNat 32 L.size))).run
        (MK [] [] (permC ((List.range' (mn + k) s).foldl (permRow L) (P, pp)).1
          ((List.range' (mn + k) s).foldl (permRow L) (P, pp)).2)) := by
  have hA := hl.hA
  intro s
  induction s with
  | zero =>
    intro k P pp hk _ _
    refine ⟨1, by omega, fun fuel => ?_⟩
    rw [run_step_succ]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb12, sle_ofNat32 (mn + k) mx (by omega) (by omega),
      show ¬ mn + k ≤ mx by omega, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure,
      List.range'_zero, List.foldl_nil]
  | succ s ih =>
    intro k P pp hk hP hfin
    have hi : mn + k ≤ mx := by omega
    simp only [List.range'_succ, List.foldl_cons] at hfin ⊢
    rw [permRow] at hfin ⊢
    obtain ⟨P1, pp1, hrowEq⟩ : ∃ P1 pp1,
        (List.range' 0 L.size).foldl (permStep L (mn + k)) (P, pp) = (P1, pp1) := ⟨_, _, rfl⟩
    have hsz := permFold_size L (mn + k) (List.range' 0 L.size) (P, pp)
    have hrow := permFold_snd L (mn + k) (List.range' 0 L.size) (P, pp)
    rw [hrowEq] at hsz hrow hfin ⊢
    have hrest := permRows_snd L s (mn + k + 1) (P1, pp1)
    dsimp only at hsz hrow hrest
    obtain ⟨n1, hn1, h1⟩ := loop_perm_inner hl E (mn + k) (by omega) a9 (BitVec.ofNat 32 mx)
      L.size 0 P pp (by omega) hP (by rw [hrowEq]; dsimp only; omega)
    rw [hrowEq] at h1
    dsimp only at h1
    obtain ⟨n2, hn2, h2⟩ := ih (k + 1) P1 pp1 (by omega) (by rw [hsz, hP])
      (by rw [show mn + (k + 1) = mn + k + 1 by omega]; exact hfin)
    rw [show mn + (k + 1) = mn + k + 1 by omega] at h2
    refine ⟨n2 + 1 + n1 + 1, ?_, fun fuel => ?_⟩
    · have : (s + 1) * (4 * L.size + 3) = s * (4 * L.size + 3) + (4 * L.size + 3) := by ring
      omega
    rw [show fuel + (n2 + 1 + n1 + 1) = fuel + n2 + 1 + n1 + 1 by omega, run_step_succ]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb12, sle_ofNat32 (mn + k) mx (by omega) (by omega), hi, decide_true,
      ↓reduceIte, run_pure, zero32]
    rw [h1 (fuel + n2 + 1), run_step_succ]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb30, run_bind,
      run_add_nsw (by rw [saddOverflow_one (mn + k) (by omega)]; simp), ofNat_add_one32,
      run_pure]
    rw [h2 fuel]
    rfl

end loops

end Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables
