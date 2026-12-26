import Bzip2.Proofs.Compress.Fallback.Quick
import fn.fallbackSimpleSort.Pass
import fn.fallbackQSort3.State

/-!
# `fallbackQSort3`: the Oracle's loops, one step at a time, and the words of `fmap`

The Oracle's `quickSort` (`oracle/Bzip2/Oracle/Compress/FallbackSort.lean`) is one `do` block.
`Bzip2.Proofs.Compress.Fallback.Partition` and `Quick` split it into `scanLo`, `scanHi`,
`partition`, `swapBlock` and the loop of `Quick.body` (`Quick.quick_eq`). Here each of those loops
gets the equation that runs it one iteration (`scanLo_step`, `scanHi_step`, `partLoop_step`,
`swapBlock_succ`, `qrun_step`), which the run of the lifted code follows.

The array `p` of the Oracle stands for the words of `fmap` as `fallbackSimpleSort.Holds` says.
`holds_swp` is a swap of two words (`blocksort.c:63-64`), and `holds_join` puts a sorted small
range back into the bucket around it (`blocksort.c:115`).
-/

namespace Bzip2.Bridge.Fn.fallbackQSort3

open Bzip2.Bridge
open Bzip2.Proofs.Compress.Fallback.Partition (scanLo scanHi partition swapBlock)
open Bzip2.Proofs.Compress.Fallback.Quick (State body pivotKey afterPartition leftRange rightRange)
open fallbackSimpleSort (Holds Out)
open private simpleSort quickSort swap from Bzip2.Oracle.Compress.FallbackSort

/-! ## One iteration of each of the Oracle's loops -/

/-- A `repeat` loop in `Id`, one iteration unrolled. -/
theorem loop_step {β : Type} (f : Unit → β → Id (ForInStep β)) (s : β) :
    forIn (m := Id) Lean.Loop.mk s f = match (f () s).run with
      | .done s' => s'
      | .yield s' => forIn (m := Id) Lean.Loop.mk s' f := by
  have he : ∀ s, (forIn (m := Id) Lean.Loop.mk s f) = Lean.Loop.forIn Lean.Loop.mk s f :=
    fun _ => rfl
  rw [he, Lean.Loop.forIn_eq_of_monadTail]
  show _ = match f () s with
    | .done s' => s'
    | .yield s' => forIn (m := Id) Lean.Loop.mk s' f
  cases f () s <;> rfl

theorem scanLo_step (p eclass : Array Nat) (med : Nat) (unHi : Int) (unLo ltLo : Nat) :
    scanLo p eclass med unHi unLo ltLo =
      if (unLo : Int) > unHi then (p, unLo, ltLo)
      else if eclass[p[unLo]!]! = med then
        scanLo (swap p unLo ltLo) eclass med unHi (unLo + 1) (ltLo + 1)
      else if med < eclass[p[unLo]!]! then (p, unLo, ltLo)
      else scanLo p eclass med unHi (unLo + 1) ltLo := by
  conv => lhs; unfold scanLo
  simp only [Id.run]
  rw [loop_step]
  by_cases h1 : (unLo : Int) > unHi
  · simp only [h1, ↓reduceIte]; rfl
  by_cases h2 : eclass[p[unLo]!]! = med
  · simp only [h1, h2, beq_self_eq_true, ↓reduceIte]; rfl
  have h2' : (eclass[p[unLo]!]! == med) = false := by simpa using h2
  by_cases h3 : med < eclass[p[unLo]!]!
  · simp only [h1, h2, h2', h3, gt_iff_lt, Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [h1, h2, h2', h3, gt_iff_lt, Bool.false_eq_true, ↓reduceIte]; rfl

theorem scanHi_step (p eclass : Array Nat) (med unLo : Nat) (unHi gtHi : Int) :
    scanHi p eclass med unLo unHi gtHi =
      if (unLo : Int) > unHi then (p, unHi, gtHi)
      else if eclass[p[unHi.toNat]!]! = med then
        scanHi (swap p unHi.toNat gtHi.toNat) eclass med unLo (unHi - 1) (gtHi - 1)
      else if eclass[p[unHi.toNat]!]! < med then (p, unHi, gtHi)
      else scanHi p eclass med unLo (unHi - 1) gtHi := by
  conv => lhs; unfold scanHi
  simp only [Id.run]
  rw [loop_step]
  by_cases h1 : (unLo : Int) > unHi
  · simp only [h1, ↓reduceIte]; rfl
  by_cases h2 : eclass[p[unHi.toNat]!]! = med
  · simp only [h1, h2, beq_self_eq_true, ↓reduceIte]; rfl
  have h2' : (eclass[p[unHi.toNat]!]! == med) = false := by simpa using h2
  by_cases h3 : eclass[p[unHi.toNat]!]! < med
  · simp only [h1, h2, h2', h3, Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [h1, h2, h2', h3, Bool.false_eq_true, ↓reduceIte]; rfl

/-- The loop of `Partition.partition` (`blocksort.c:135-160`), from any state. -/
def partLoop (p eclass : Array Nat) (med unLo ltLo : Nat) (unHi gtHi : Int) :
    Array Nat × Nat × Nat × Int × Int := Id.run do
  let mut p := p
  let mut unLo := unLo
  let mut ltLo := ltLo
  let mut unHi : Int := unHi
  let mut gtHi : Int := gtHi
  repeat
    let r := scanLo p eclass med unHi unLo ltLo
    p := r.1
    unLo := r.2.1
    ltLo := r.2.2
    let r := scanHi p eclass med unLo unHi gtHi
    p := r.1
    unHi := r.2.1
    gtHi := r.2.2
    if (unLo : Int) > unHi then break
    p := swap p unLo unHi.toNat
    unLo := unLo + 1
    unHi := unHi - 1
  return (p, unLo, ltLo, unHi, gtHi)

theorem partition_eq (p eclass : Array Nat) (lo hi med : Nat) :
    partition p eclass lo hi med = partLoop p eclass med lo lo hi hi := rfl

theorem partLoop_step (p eclass : Array Nat) (med unLo ltLo : Nat) (unHi gtHi : Int)
    {p1 p2 : Array Nat} {unLo1 ltLo1 : Nat} {unHi2 gtHi2 : Int}
    (h1 : scanLo p eclass med unHi unLo ltLo = (p1, unLo1, ltLo1))
    (h2 : scanHi p1 eclass med unLo1 unHi gtHi = (p2, unHi2, gtHi2)) :
    partLoop p eclass med unLo ltLo unHi gtHi =
      if (unLo1 : Int) > unHi2 then (p2, unLo1, ltLo1, unHi2, gtHi2)
      else partLoop (swap p2 unLo1 unHi2.toNat) eclass med (unLo1 + 1) ltLo1 (unHi2 - 1) gtHi2 := by
  conv => lhs; unfold partLoop
  simp only [Id.run]
  rw [loop_step]
  dsimp only
  rw [h1]
  dsimp only
  rw [h2]
  dsimp only
  by_cases h : (unLo1 : Int) > unHi2
  · simp only [h, ↓reduceIte]; rfl
  · simp only [h, ↓reduceIte]; rfl

theorem swapBlock_eq_foldl (p : Array Nat) (a b n : Nat) :
    swapBlock p a b n = (List.range n).foldl (fun q j => swap q (a + j) (b + j)) p := by
  unfold swapBlock
  simp [List.range_eq_range']

theorem swapBlock_zero (p : Array Nat) (a b : Nat) : swapBlock p a b 0 = p := by
  rw [swapBlock_eq_foldl]; rfl

theorem swapBlock_succ (p : Array Nat) (a b n : Nat) :
    swapBlock p a b (n + 1) = swapBlock (swap p a b) (a + 1) (b + 1) n := by
  simp only [swapBlock_eq_foldl, List.range_succ_eq_map, List.foldl_cons, List.foldl_map,
    Nat.add_zero, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1]

/-- The loop of `Quick.quick`, from any state. -/
def qrun (eclass : Array Nat) (s : State) : State :=
  Id.run (forIn (m := Id) Lean.Loop.mk s (body eclass))

theorem qrun_step (eclass : Array Nat) (s : State) :
    qrun eclass s = match (body eclass () s).run with
      | .done s' => s'
      | .yield s' => qrun eclass s' := by
  show forIn (m := Id) Lean.Loop.mk s (body eclass) = _
  rw [loop_step]
  cases body eclass () s <;> rfl

theorem qrun_nil (eclass p : Array Nat) (r : Nat) : qrun eclass (p, #[], r) = (p, #[], r) := by
  rw [qrun_step]; rfl

/-- An iteration that takes a small range off the stack (`blocksort.c:114-117`). -/
theorem qrun_small (eclass p : Array Nat) (T : List (Nat × Nat)) (lo hi r : Nat)
    (h : hi - lo < 10) :
    qrun eclass (p, (T ++ [(lo, hi)]).toArray, r) =
      qrun eclass (simpleSort p eclass lo hi,
        T.toArray, r) := by
  rw [qrun_step]
  simp [body, h]

/-- An iteration that partitions the range it takes off the stack (`blocksort.c:126-178`). -/
theorem qrun_large (eclass p : Array Nat) (T : List (Nat × Nat)) (lo hi r : Nat)
    (h : ¬ hi - lo < 10) {q : Array Nat} {unLo ltLo : Nat} {unHi gtHi : Int}
    (hp : partition p eclass lo hi (pivotKey p eclass ((r * 7621 + 1) % 32768) lo hi) =
      (q, unLo, ltLo, unHi, gtHi)) :
    qrun eclass (p, (T ++ [(lo, hi)]).toArray, r) =
      match (afterPartition q lo hi T.toArray ((r * 7621 + 1) % 32768) unLo ltLo unHi gtHi).run with
      | .done s' => s'
      | .yield s' => qrun eclass s' := by
  rw [qrun_step]
  have e : body eclass () (p, (T ++ [(lo, hi)]).toArray, r) =
      afterPartition q lo hi T.toArray ((r * 7621 + 1) % 32768) unLo ltLo unHi gtHi := by
    simp [body, h, hp]
  rw [e]

/-- The two `fvswap`s and the two pushes (`blocksort.c:166-178`), after a partition that found
keys below or above the pivot. -/
theorem afterPartition_push (q : Array Nat) (lo hi : Nat) (stack : Array (Nat × Nat))
    (r unLo ltLo : Nat) (unHi gtHi : Int) (h : ¬ gtHi < (ltLo : Int)) :
    afterPartition q lo hi stack r unLo ltLo unHi gtHi =
      pure (ForInStep.yield
        (swapBlock (swapBlock q lo (unLo - min (ltLo - lo) (unLo - ltLo))
            (min (ltLo - lo) (unLo - ltLo))) unLo
          (hi - min ((hi : Int) - gtHi).toNat (gtHi - unHi).toNat + 1)
          (min ((hi : Int) - gtHi).toNat (gtHi - unHi).toNat),
        (stack.toList ++
          if (lo : Int) + unLo - ltLo - 1 - lo >
              (hi : Int) - (hi - (gtHi - unHi).toNat + 1 : Nat) then
            (leftRange lo unLo ltLo).toList ++ (rightRange hi unHi gtHi).toList
          else (rightRange hi unHi gtHi).toList ++ (leftRange lo unLo ltLo).toList).toArray,
        r)) := by
  unfold afterPartition
  rw [ite_eq_right h]
  dsimp only
  split <;> rw [Bzip2.Proofs.Compress.Fallback.Quick.finish_eq] <;>
    refine congrArg (fun S : Array (Nat × Nat) =>
      (pure (ForInStep.yield (_, S, r)) : Id (ForInStep State))) (Array.ext' ?_) <;>
    simp [Bzip2.Proofs.Compress.Fallback.Quick.toList_pushOpt]

/-! ## The sort as a whole -/

theorem quickSort_eq_qrun (p eclass : Array Nat) (lo hi : Nat) :
    quickSort p eclass lo hi = (qrun eclass (p, #[(lo, hi)], 0)).1 := by
  rw [Bzip2.Proofs.Compress.Fallback.Quick.quick_eq]
  rfl

/-- A range of at most one place is left as it is. -/
theorem quickSort_trivial (p eclass : Array Nat) (lo hi : Nat) (h : hi - lo = 0) :
    quickSort p eclass lo hi = p := by
  have e := qrun_small eclass p [] lo hi 0 (by omega)
  rw [List.nil_append] at e
  rw [quickSort_eq_qrun, e]
  show (qrun eclass (simpleSort p eclass lo hi, #[], 0)).1 = p
  rw [qrun_nil, fallbackSimpleSort.simpleSort_passes, h, show 0 - 3 = 0 by omega]
  rfl

/-- On the ranges `fallbackQSort3` is called with, empty ones included, `quickSort` rearranges the
array and leaves every place outside the range. -/
theorem quickSort_perm (p eclass : Array Nat) (lo hi : Int) (h0 : 0 ≤ lo) (hlo : lo ≤ hi + 1)
    (hhi : hi < p.size) :
    (quickSort p eclass lo.toNat hi.toNat).Perm p ∧
      ∀ x : Nat, ((x : Int) < lo ∨ hi < x) →
        (quickSort p eclass lo.toNat hi.toNat)[x]! = p[x]! := by
  by_cases h : lo ≤ hi
  · obtain ⟨-, hperm, -, hframe, -⟩ := Bzip2.Proofs.Compress.Fallback.Quick.quickSort_spec p
      eclass lo.toNat hi.toNat (by omega) (by omega)
    exact ⟨hperm, fun x hx => hframe x (by omega)⟩
  · rw [quickSort_trivial _ _ _ _ (by omega)]
    exact ⟨Array.Perm.refl p, fun _ _ => rfl⟩

/-! ## The words of `fmap` as the Oracle's array -/

section
variable {bs bs' : Array Byte} {loSt hiSt lo hi i j : Int} {p q : Array Nat}

theorem Holds_sub (h : Holds bs loSt hiSt p) (hl : loSt ≤ lo) (hh : hi ≤ hiSt) :
    Holds bs lo hi p :=
  ⟨by have := h.1; omega, fun k h0 h1 => h.2 k (by omega) (by omega)⟩

/-- A swap of two words of the window is the Oracle's `swap`. -/
theorem holds_swp {vi vj : BitVec 32} (h : Holds bs lo hi p) (hs : 4 * (hi + 1) ≤ (bs.size : Int))
    (h0 : 0 ≤ lo) (hi0 : lo ≤ i) (hi1 : i ≤ hi) (hj0 : lo ≤ j) (hj1 : j ≤ hi)
    (hvi : FW bs i vi) (hvj : FW bs j vj) :
    Holds (swp bs i j vi vj) lo hi (swap p i.toNat j.toNat) := by
  have a : p[i.toNat]! = vi.toNat := h.get hi0 hi1 (by omega) hvi
  have b : p[j.toNat]! = vj.toNat := h.get hj0 hj1 (by omega) hvj
  have h2 := (h.store hs i vj).store (by rw [fallbackSimpleSort.writeBytes_size]; exact hs) j vi
  unfold swp swap
  dsimp only
  rw [a, b]
  exact h2

/-- Words `lo .. hi` sorted, the rest of the window as before. -/
theorem holds_join (h : Holds bs loSt hiSt p) (ho : Out bs bs' lo hi) (h' : Holds bs' lo hi q)
    (hsz : 4 * (hiSt + 1) ≤ (bs.size : Int)) (hs : q.size = p.size)
    (hf : ∀ x : Nat, ((x : Int) < lo ∨ hi < x) → q[x]! = p[x]!) : Holds bs' loSt hiSt q := by
  refine ⟨by rw [hs]; exact h.1, fun k hk0 hk1 => ?_⟩
  by_cases hk : lo ≤ (k : Int) ∧ (k : Int) ≤ hi
  · exact h'.2 k hk.1 hk.2
  · obtain ⟨w, hw, he⟩ := h.2 k hk0 hk1
    have := ho.1
    refine ⟨w, ?_, by rw [hf k (by omega)]; exact he⟩
    rw [readBytes_four _ _ (by omega), ho.2 _ (by omega), ho.2 _ (by omega),
      ho.2 _ (by omega), ho.2 _ (by omega), ← readBytes_four _ _ (by omega)]
    exact hw

end

end Bzip2.Bridge.Fn.fallbackQSort3
