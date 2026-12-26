import fn.mainSimpleSort.Oracle
import Bzip2.Proofs.Compress.MainSort.Quick

/-!
# `mainQSort3`: the Oracle's `quickSort`, one iteration at a time

`QuickModel.quick_eq` (`proofs/`) says that the Oracle's `quickSort` is its loops put together.
This module unfolds each loop once, as the blocks of the lifted code go, and proves what the
bridge proof needs of an iteration, from facts about the rotation map alone (no order of the
rotations, so none of the hypotheses of `quickSort_spec`):

* `scanLo_eq`, `scanHi_eq`, `partFrom_eq`: the loops of the partition (`blocksort.c:664-687`);
* `swapBlock_eq`: `mvswap` (`blocksort.c:570-579`), from its iteration `j` on;
* `sort3`, `finish_eq`: the three ranges in the order they are pushed (`blocksort.c:706-715`);
* `simpleSort_le`, `simpleSort_win`: the Shell sort only lowers the budget, and keeps the
  entries of any window around its range below `nblock`;
* `RInv`: what holds of the rotation map and of the stack of ranges at the loop head. A range of `s`
  places at the place `j` of the stack has `s ^ 2 * 3 ^ j ≤ 2391484 ^ 2` (`RInv.depth`), so at most
  24 ranges are pending (`RInv.len`), and `AssertH ( sp < MAIN_QSORT_STACK_SIZE - 2, 1001 )`
  (`blocksort.c:646`) holds;
* `next_inv`: an iteration that partitions keeps `RInv` and lowers `total`, the weight of the stack
  (`Quick.lean`), and `loopOut_le`: the loop only lowers the budget.
-/

namespace Bzip2.Bridge.Fn.mainQSort3

open Bzip2.Bridge
open Bzip2.Proofs.Compress.MainSort.QuickModel
open Bzip2.Proofs.Compress.MainSort.Quick (weight total total_append total_single weight3 med_mem)
open Bzip2.Bridge.Fn.mainSimpleSort (InWin loop_eq gaps_pos gapFrom gapFrom_eq passFrom passFrom_le
  shiftLoop_eq insFrom insFrom_eq insFrom_end inserted shifted simpleSort_eq_passFrom
  simpleSort_small)
open Bzip2.Proofs.Compress.MainSort.ShellModel (shiftLoop)
open private simpleSort quickSort med3 swap gaps gt quickSort.swapNext quickSort.sizeOf
  from Bzip2.Oracle.Compress.MainSort

/-! ## The loops, unfolded once -/

theorem scanLo_eq (key : Nat → Nat) (med : Nat) (unHi : Int) (q : Array Nat) (unLo ltLo : Int) :
    scanLo q key med unHi unLo ltLo =
      if unLo > unHi then (q, unLo, ltLo)
      else if key q[unLo.toNat]! = med then
        scanLo (swap q unLo.toNat ltLo.toNat) key med unHi (unLo + 1) (ltLo + 1)
      else if key q[unLo.toNat]! > med then (q, unLo, ltLo)
      else scanLo q key med unHi (unLo + 1) ltLo := by
  unfold scanLo
  rw [loop_eq]
  dsimp only
  by_cases h1 : unLo > unHi
  · simp only [h1, ↓reduceIte]; rfl
  · by_cases h2 : key q[unLo.toNat]! = med
    · simp only [h1, h2, beq_self_eq_true, ↓reduceIte]; rfl
    · by_cases h3 : key q[unLo.toNat]! > med
      · simp only [h1, h2, h3, beq_iff_eq, ↓reduceIte]; rfl
      · simp only [h1, h2, h3, beq_iff_eq, ↓reduceIte]; rfl

theorem scanHi_eq (key : Nat → Nat) (med : Nat) (unLo : Int) (q : Array Nat) (unHi gtHi : Int) :
    scanHi q key med unLo unHi gtHi =
      if unLo > unHi then (q, unHi, gtHi)
      else if key q[unHi.toNat]! = med then
        scanHi (swap q unHi.toNat gtHi.toNat) key med unLo (unHi - 1) (gtHi - 1)
      else if key q[unHi.toNat]! < med then (q, unHi, gtHi)
      else scanHi q key med unLo (unHi - 1) gtHi := by
  unfold scanHi
  rw [loop_eq]
  dsimp only
  by_cases h1 : unLo > unHi
  · simp only [h1, ↓reduceIte]; rfl
  · by_cases h2 : key q[unHi.toNat]! = med
    · simp only [h1, h2, beq_self_eq_true, ↓reduceIte]; rfl
    · by_cases h3 : key q[unHi.toNat]! < med
      · simp only [h1, h2, h3, beq_iff_eq, ↓reduceIte]; rfl
      · simp only [h1, h2, h3, beq_iff_eq, ↓reduceIte]; rfl

/-- The state of the partition's loop: the map, `unLo`, `ltLo`, `unHi` and `gtHi`. -/
abbrev PState := Array Nat × Int × Int × Int × Int

/-- The partition's loop (`blocksort.c:664-687`) from any state. -/
def partFrom (key : Nat → Nat) (med : Nat) (s : PState) : PState :=
  forIn (m := Id) Lean.Loop.mk s fun _ s =>
    let r1 := scanLo s.1 key med s.2.2.2.1 s.2.1 s.2.2.1
    let r2 := scanHi r1.1 key med r1.2.1 s.2.2.2.1 s.2.2.2.2
    if r1.2.1 > r2.2.1 then pure (ForInStep.done (r2.1, r1.2.1, r1.2.2, r2.2.1, r2.2.2))
    else
      pure (ForInStep.yield
        (swap r2.1 r1.2.1.toNat r2.2.1.toNat, r1.2.1 + 1, r1.2.2, r2.2.1 - 1, r2.2.2))

theorem partition_eq (p : Array Nat) (key : Nat → Nat) (lo hi : Int) (med : Nat) :
    partition p key lo hi med = partFrom key med (p, lo, lo, hi, hi) := rfl

theorem partFrom_eq (key : Nat → Nat) (med : Nat) (q : Array Nat) (unLo ltLo unHi gtHi : Int) :
    partFrom key med (q, unLo, ltLo, unHi, gtHi) =
      let r1 := scanLo q key med unHi unLo ltLo
      let r2 := scanHi r1.1 key med r1.2.1 unHi gtHi
      if r1.2.1 > r2.2.1 then (r2.1, r1.2.1, r1.2.2, r2.2.1, r2.2.2)
      else partFrom key med
        (swap r2.1 r1.2.1.toNat r2.2.1.toNat, r1.2.1 + 1, r1.2.2, r2.2.1 - 1, r2.2.2) := by
  unfold partFrom
  rw [loop_eq]
  dsimp only
  split_ifs <;> rfl

/-- `mvswap`'s loop (`blocksort.c:574-578`) with `c` exchanges left, from the `j`-th on. -/
def swapFrom (a b : Int) : Nat → Nat → Array Nat → Array Nat
  | 0, _, q => q
  | c + 1, j, q => swapFrom a b c (j + 1) (swap q (a + (j : Int)).toNat (b + (j : Int)).toNat)

theorem swapFrom_forIn (a b : Int) : ∀ (c j : Nat) (q : Array Nat),
    forIn (m := Id) (List.range' j c) q (fun (j : Nat) s =>
      pure (ForInStep.yield (swap s (a + (j : Int)).toNat (b + (j : Int)).toNat))) =
      swapFrom a b c j q := by
  intro c
  induction c with
  | zero => intro j q; rfl
  | succ c ih =>
    intro j q
    rw [List.range'_succ, List.forIn_cons]
    exact ih (j + 1) _

theorem swapBlock_eq (q : Array Nat) (a b : Int) (n : Nat) :
    swapBlock q a b n = swapFrom a b n 0 q := by
  unfold swapBlock
  rw [Std.Legacy.Range.forIn_eq_forIn_range', ← swapFrom_forIn]
  simp [Std.Legacy.Range.size]

/-! ## The three ranges, in the order they are pushed -/

/-- A pending range: its first and last place, and the depth to sort it from. -/
abbrev Range := Int × Int × Nat

/-- `mnextsize` (`blocksort.c:607`): one less than the number of places. -/
def dist (R : Range) : Int := R.2.1 - R.1

/-- `if (mnextsize(0) < mnextsize(1)) mnextswap(0,1);` (`blocksort.c:706`, `708`). -/
def cmp01 (t : Range × Range × Range) : Range × Range × Range :=
  if dist t.1 < dist t.2.1 then (t.2.1, t.1, t.2.2) else t

/-- `if (mnextsize(1) < mnextsize(2)) mnextswap(1,2);` (`blocksort.c:707`). -/
def cmp12 (t : Range × Range × Range) : Range × Range × Range :=
  if dist t.2.1 < dist t.2.2 then (t.1, t.2.2, t.2.1) else t

/-- The three, the largest first (`blocksort.c:706-708`). -/
def sort3 (t : Range × Range × Range) : Range × Range × Range := cmp01 (cmp12 (cmp01 t))

/-- The three pushes (`blocksort.c:713-715`). -/
def push3 (st : Array Range) (t : Range × Range × Range) : Array Range :=
  ((st.push t.1).push t.2.1).push t.2.2

theorem finish_eq (p : Array Nat) (B : Int) (st : Array Range) (a b c : Range) :
    finish p B st #[a, b, c] =
      pure (ForInStep.yield ((none, p, B, push3 st (sort3 (a, b, c))) : State)) := by
  have hs : ∀ R : Range, quickSort.sizeOf R = dist R := fun _ => rfl
  have e0 : ∀ x y z : Range, (#[x, y, z])[0]! = x := fun _ _ _ => rfl
  have e1 : ∀ x y z : Range, (#[x, y, z])[1]! = y := fun _ _ _ => rfl
  have e2 : ∀ x y z : Range, (#[x, y, z])[2]! = z := fun _ _ _ => rfl
  unfold finish sort3 cmp12 cmp01 push3
  dsimp only
  simp only [Bzip2.Proofs.Compress.MainSort.Quick.swapNext01,
    Bzip2.Proofs.Compress.MainSort.Quick.swapNext12,
    Bzip2.Proofs.Compress.MainSort.Quick.push3, hs, e0, e1, e2]
  split_ifs <;> rfl

theorem sort3_perm (a b c : Range) :
    [(sort3 (a, b, c)).1, (sort3 (a, b, c)).2.1, (sort3 (a, b, c)).2.2].Perm [a, b, c] := by
  unfold sort3 cmp12 cmp01
  dsimp only
  split_ifs <;> dsimp only <;>
    first
      | exact List.Perm.refl _
      | exact List.Perm.swap _ _ _
      | exact (List.Perm.swap _ _ _).cons _
      | exact List.reverse_perm [a, b, c]
      | exact List.perm_append_comm (l₁ := [b, c]) (l₂ := [a])
      | exact List.perm_append_comm (l₁ := [c]) (l₂ := [a, b])

theorem sort3_sorted (t : Range × Range × Range) :
    dist (sort3 t).2.1 ≤ dist (sort3 t).1 ∧ dist (sort3 t).2.2 ≤ dist (sort3 t).2.1 := by
  obtain ⟨a, b, c⟩ := t
  unfold sort3 cmp12 cmp01
  dsimp only
  split_ifs <;> dsimp only at * <;> constructor <;> omega

/-! ## The Shell sort -/

section
variable (block : ByteArray) (quadrant : Array Nat) (n : Nat)

/-- The search for the first gap ends inside `incs` (`blocksort.c:500-501`). -/
theorem gapFrom_le (size : Nat) (hs : size ≤ 2391484) : ∀ (c hp : Nat), 13 - hp = c → hp ≤ 13 →
    gapFrom size hp ≤ 13 := by
  intro c
  induction c with
  | zero =>
    intro hp hc h
    obtain rfl : hp = 13 := by omega
    rw [gapFrom_eq, ite_neg (by rw [show gaps[13]! = 2391484 from rfl]; omega)]
  | succ c ih =>
    intro hp hc h
    rw [gapFrom_eq]
    split_ifs
    · exact ih (hp + 1) (by omega) (by omega)
    · exact h

/-- The Shell sort only lowers the budget. -/
theorem simpleSort_le (p : Array Nat) (B lo hi : Int) (d : Nat) (h0 : 0 ≤ lo)
    (hs : hi - lo + 1 ≤ 2391484) : (simpleSort p block quadrant n lo hi d B).2 ≤ B := by
  by_cases hsmall : hi - lo + 1 < 2
  · rw [simpleSort_small _ _ _ _ _ _ _ _ hsmall]
  · obtain ⟨lo, rfl⟩ : ∃ a : Nat, lo = a := ⟨lo.toNat, by omega⟩
    obtain ⟨hi, rfl⟩ : ∃ a : Nat, hi = a := ⟨hi.toNat, by omega⟩
    rw [simpleSort_eq_passFrom _ _ _ _ _ _ _ _ (by omega)]
    exact passFrom_le _ _ _ _ _ _ _ (Nat.le_trans (gapFrom_le _ (by omega) _ 0 rfl (by omega))
      (by omega)) _ _

variable {p : Array Nat} {lo hi a b : Nat}

/-- One insertion keeps the entries of a window `a .. b` around `lo .. hi` below `nblock`. -/
theorem shiftLoop_window {h : Nat} (d : Nat) (hh : 1 ≤ h) (ha : a ≤ lo) (v : Nat) :
    ∀ (c : Nat) (q : Array Nat) (B : Int) (j : Nat), j = c → lo + h ≤ j → j ≤ b → InWin p n a b q →
      InWin p n a b (shiftLoop block quadrant n lo h d v (q, B, j)).1 := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro q B j hj hlo hhi hw
    have hw' := hw.set j _ (hw.lt (j - h) (by omega) (by omega))
    rw [shiftLoop_eq]
    split_ifs with h1 h2
    · exact hw'
    · exact ih (j - h) (by omega) _ _ (j - h) rfl (by omega) (by omega) hw'
    · exact hw

theorem insFrom_window {h : Nat} (d : Nat) (hh : 1 ≤ h) (ha : a ≤ lo) (hb : hi ≤ b) :
    ∀ (c i : Nat) (q : Array Nat) (B : Int), hi + 1 - i = c → lo + h ≤ i → InWin p n a b q →
      InWin p n a b (insFrom block quadrant n lo hi h d i q B).2.1 := by
  intro c
  induction c with
  | zero =>
    intro i q B hc hlo hw
    rw [insFrom_end _ _ _ _ _ _ _ _ (by omega)]
    exact hw
  | succ c ih =>
    intro i q B hc hlo hw
    have hw' : InWin p n a b (inserted block quadrant n lo h d i q B) :=
      (shiftLoop_window block quadrant n d hh ha q[i]! i q B i rfl hlo (by omega) hw).set _ _
        (hw.lt i (by omega) (by omega))
    rw [insFrom_eq _ _ _ _ _ _ _ _ (by omega)]
    split_ifs
    · exact hw'
    · exact ih (i + 1) _ _ (by omega) (by omega) hw'

theorem passFrom_window (d : Nat) (ha : a ≤ lo) (hb : hi ≤ b) : ∀ (hp : Nat) (_ : hp ≤ 14)
    (q : Array Nat) (B : Int), InWin p n a b q →
      InWin p n a b (passFrom block quadrant n lo hi d hp q B).1 := by
  intro hp
  induction hp with
  | zero => exact fun _ q B hw => hw
  | succ hp ih =>
    intro hhp q B hw
    have h1 := insFrom_window block quadrant n d (gaps_pos hp (by omega)) ha hb _
      (lo + gaps[hp]!) q B rfl (Nat.le_refl _) hw
    have h2 := (Bzip2.Bridge.Fn.mainSimpleSort.insFrom_le block quadrant n lo hi d
      (gaps_pos hp (by omega)) _ (lo + gaps[hp]!) q B rfl (Nat.le_refl _)).2
    unfold passFrom
    dsimp only
    split
    · rename_i v hv
      rw [h2 v hv]
      exact h1
    · exact ih (by omega) _ _ h1

/-- The Shell sort of `lo .. hi` keeps the entries of a window around it below `nblock`. -/
theorem simpleSort_win (q : Array Nat) (B l u : Int) (d : Nat) (ha : (a : Int) ≤ l) (hb : u ≤ b)
    (hs : u - l + 1 ≤ 2391484) (hw : InWin p n a b q) :
    InWin p n a b (simpleSort q block quadrant n l u d B).1 := by
  by_cases hsmall : u - l + 1 < 2
  · rw [simpleSort_small _ _ _ _ _ _ _ _ hsmall]
    exact hw
  · obtain ⟨l, rfl⟩ : ∃ a : Nat, l = a := ⟨l.toNat, by omega⟩
    obtain ⟨u, rfl⟩ : ∃ a : Nat, u = a := ⟨u.toNat, by omega⟩
    rw [simpleSort_eq_passFrom _ _ _ _ _ _ _ _ (by omega)]
    exact passFrom_window block quadrant n d (by omega) (by omega) _
      (Nat.le_trans (gapFrom_le _ (by omega) _ 0 rfl (by omega)) (by omega)) _ _ hw

end

/-! ## The invariant of the loop -/

/-- The number of places of a range. -/
def sz (R : Range) : Nat := (R.2.1 + 1 - R.1).toNat

/-- A pending range of the call on `loSt .. hiSt`: inside it, empty or not, to be sorted from a
depth of at most 15. -/
structure ROk (loSt hiSt : Nat) (R : Range) : Prop where
  lo_ge : (loSt : Int) ≤ R.1
  le : R.1 ≤ R.2.1 + 1
  hi_le : R.2.1 ≤ hiSt
  d_le : R.2.2 ≤ 15

/-- What holds at the loop head (`blocksort.c:644`): the entries `loSt .. hiSt` of the map `q` are
places of the block, the ranges on the stack `st` are `ROk`, and smaller the higher they are, and at
most 24. -/
structure RInv (p : Array Nat) (n loSt hiSt : Nat) (q : Array Nat) (st : Array Range) : Prop where
  win : InWin p n loSt hiSt q
  ok : ∀ j < st.size, ROk loSt hiSt st[j]!
  depth : ∀ j < st.size, sz st[j]! ^ 2 * 3 ^ j ≤ 2391484 ^ 2
  len : st.size ≤ 24

variable {p q : Array Nat} {n loSt hiSt : Nat} {st : Array Range} {R : Range}

theorem get!_push (st : Array Range) (R : Range) (j : Nat) :
    (st.push R)[j]! = if j = st.size then R else st[j]! := by
  by_cases h : j = st.size
  · subst h; simp
  · by_cases h' : j < st.size
    · rw [ite_neg h, getElem!_pos _ j (by simp; omega), getElem!_pos _ j h',
        Array.getElem_push_lt h']
    · rw [ite_neg h, getElem!_neg (st.push R) j (by simp; omega), getElem!_neg st j h']

theorem RInv.top (h : RInv p n loSt hiSt q (st.push R)) :
    ROk loSt hiSt R ∧ sz R ^ 2 * 3 ^ st.size ≤ 2391484 ^ 2 := by
  have h1 := h.ok st.size (by simp)
  have h2 := h.depth st.size (by simp)
  rw [get!_push, ite_pos rfl] at h1 h2
  exact ⟨h1, h2⟩

theorem RInv.pop (h : RInv p n loSt hiSt q (st.push R)) : RInv p n loSt hiSt q st := by
  refine ⟨h.win, fun j hj => ?_, fun j hj => ?_, by have := h.len; simp at this; omega⟩
  · have := h.ok j (by simp; omega)
    rwa [get!_push, ite_neg (by omega)] at this
  · have := h.depth j (by simp; omega)
    rwa [get!_push, ite_neg (by omega)] at this

theorem RInv.push (h : RInv p n loSt hiSt q st) (hR : ROk loSt hiSt R)
    (hd : sz R ^ 2 * 3 ^ st.size ≤ 2391484 ^ 2) (hl : st.size ≤ 23) :
    RInv p n loSt hiSt q (st.push R) := by
  refine ⟨h.win, fun j hj => ?_, fun j hj => ?_, by simp; omega⟩ <;> rw [get!_push] <;>
    rw [Array.size_push] at hj <;> split_ifs with e
  · exact hR
  · exact h.ok j (by omega)
  · rw [e]; exact hd
  · exact h.depth j (by omega)

theorem RInv.set (h : RInv p n loSt hiSt q st) {q' : Array Nat} (hw : InWin p n loSt hiSt q') :
    RInv p n loSt hiSt q' st := ⟨hw, h.ok, h.depth, h.len⟩

/-- A range has at most 2391484 places. -/
theorem RInv.sz_le (h : RInv p n loSt hiSt q (st.push R)) : sz R ≤ 2391484 := by
  have h1 := h.top.2
  have h2 : 1 ≤ 3 ^ st.size := Nat.one_le_pow _ _ (by omega)
  have h3 : sz R ^ 2 ≤ 2391484 ^ 2 := Nat.le_trans (Nat.le_mul_of_pos_right _ h2) h1
  exact (Nat.pow_le_pow_iff_left (by omega)).1 h3

/-- Below a range that is partitioned, of 21 places or more, at most 21 ranges are pending: so the
three pushes leave at most 24 (`RInv.len`). -/
theorem RInv.size_le (h : RInv p n loSt hiSt q (st.push R)) (hR : 21 ≤ sz R) : st.size ≤ 21 := by
  by_contra hc
  have h1 := h.top.2
  have h2 : 3 ^ 22 ≤ 3 ^ st.size := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 21 ^ 2 ≤ sz R ^ 2 := Nat.pow_le_pow_left hR 2
  have h4 := Nat.mul_le_mul h3 h2
  have : (21 ^ 2 * 3 ^ 22 : Nat) > 2391484 ^ 2 := by norm_num
  omega

/-! ## An iteration that partitions -/

/-- The key of a place of the block at the depth `d`: its byte there. -/
abbrev keyAt (block : ByteArray) (d : Nat) (v : Nat) : Nat := (block.get! (v + d)).toNat

/-- The pivot (`blocksort.c:656-659`). -/
def pivot (block : ByteArray) (q : Array Nat) (lo hi : Int) (d : Nat) : Nat :=
  med3 (keyAt block d q[lo.toNat]!) (keyAt block d q[hi.toNat]!)
    (keyAt block d q[((lo + hi) / 2).toNat]!)

/-- The three ranges of a split (`blocksort.c:699-704`). -/
def parts (lo hi : Int) (d : Nat) (r : PState) : Range × Range × Range :=
  ((lo, lo + r.2.1 - r.2.2.1 - 1, d), (hi - (r.2.2.2.2 - r.2.2.2.1) + 1, hi, d),
    (lo + r.2.1 - r.2.2.1 - 1 + 1, hi - (r.2.2.2.2 - r.2.2.2.1) + 1 - 1, d + 1))

/-- The rotation map and the stack after the range `lo .. hi` at the depth `d` is partitioned
(`blocksort.c:656-715`), from what the partition leaves. -/
def after3 (st : Array Range) (lo hi : Int) (d : Nat) (r : PState) : Array Nat × Array Range :=
  if r.2.2.2.2 < r.2.2.1 then (r.1, st.push (lo, hi, d + 1))
  else (swaps r.1 lo hi r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2, push3 st (sort3 (parts lo hi d r)))

/-- What the partition leaves (`blocksort.c:661-687`). -/
def partOf (block : ByteArray) (q : Array Nat) (lo hi : Int) (d : Nat) : PState :=
  partFrom (keyAt block d) (pivot block q lo hi d) (q, lo, lo, hi, hi)

theorem rangeStep_leaf (block : ByteArray) (quadrant : Array Nat) (n : Nat) (q : Array Nat)
    (B : Int) (st : Array Range) (lo hi : Int) (d : Nat) (h : hi - lo < 20 ∨ 14 < d) :
    rangeStep block quadrant n q B st lo hi d =
      if (simpleSort q block quadrant n lo hi d B).2 < 0 then
        pure (ForInStep.done (some (simpleSort q block quadrant n lo hi d B),
          (simpleSort q block quadrant n lo hi d B).1, (simpleSort q block quadrant n lo hi d B).2,
          st))
      else pure (ForInStep.yield (none, (simpleSort q block quadrant n lo hi d B).1,
          (simpleSort q block quadrant n lo hi d B).2, st)) := by
  unfold rangeStep
  rw [ite_pos (by simpa using h)]

theorem rangeStep_split (block : ByteArray) (quadrant : Array Nat) (n : Nat) (q : Array Nat)
    (B : Int) (st : Array Range) (lo hi : Int) (d : Nat) (h : ¬ (hi - lo < 20 ∨ 14 < d)) :
    rangeStep block quadrant n q B st lo hi d =
      pure (ForInStep.yield (none, (after3 st lo hi d (partOf block q lo hi d)).1, B,
        (after3 st lo hi d (partOf block q lo hi d)).2)) := by
  unfold rangeStep
  rw [ite_neg (by simpa using h)]
  dsimp only
  rw [partition_eq]
  show _ = pure (ForInStep.yield (none, (after3 st lo hi d (partFrom (keyAt block d)
    (pivot block q lo hi d) (q, lo, lo, hi, hi))).1, B, (after3 st lo hi d (partFrom (keyAt block d)
    (pivot block q lo hi d) (q, lo, lo, hi, hi))).2))
  unfold pivot
  generalize partFrom _ _ _ = r
  unfold after3
  split_ifs
  · rfl
  · rw [finish_eq]; rfl

/-- What the iteration needs of the partition: the map keeps its size and the entries of a window
around `lo .. hi`, the indices are in order, the scans have met, and an end is not empty. -/
theorem partOf_spec (block : ByteArray) {lo hi : Int} {d : Nat} (h0 : (loSt : Int) ≤ lo)
    (hlh : lo ≤ hi) (h1 : hi ≤ hiSt) (hsz : hiSt < p.size) (hw : InWin p n loSt hiSt q) :
    let r := partOf block q lo hi d
    InWin p n loSt hiSt r.1 ∧ lo ≤ r.2.2.1 ∧ r.2.2.1 ≤ r.2.1 ∧ r.2.1 = r.2.2.2.1 + 1 ∧
      r.2.2.2.1 ≤ r.2.2.2.2 ∧ r.2.2.2.2 ≤ hi ∧ (lo < r.2.2.1 ∨ r.2.2.2.2 < hi) := by
  obtain ⟨l, rfl⟩ : ∃ l : Nat, lo = l := ⟨lo.toNat, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u : Nat, hi = u := ⟨hi.toNat, by omega⟩
  have hmed := med_mem q (keyAt block d) l u (by omega)
  have hq := hw.size
  have hps : ∀ r, r = partOf block q l u d →
      Bzip2.Proofs.Compress.MainSort.Partition.Inv q (keyAt block d) l u (pivot block q l u d)
        r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 ∧ r.2.1 = r.2.2.2.1 + 1 ∧
          ((l : Int) < r.2.2.1 ∨ r.2.2.2.2 < u) := by
    rintro r rfl
    exact Bzip2.Proofs.Compress.MainSort.Partition.partition_spec q (keyAt block d) l u _
      (by omega) (by omega) hmed
  replace hps := hps _ rfl
  dsimp only
  generalize partOf block q l u d = r at hps ⊢
  obtain ⟨⟨q1, q2, q3, q4, i1, i2, i3, i4, i5, -⟩, hu, hends⟩ := hps
  refine ⟨⟨q1.trans hq, fun i h2 h3 => ?_⟩, i1, i2, hu, i4, i5, hends⟩
  by_cases hi : l ≤ i ∧ i ≤ u
  · obtain ⟨y, hy1, hy2, hy⟩ := q3.1 i hi.1 hi.2
    rw [hy]
    exact hw.lt y (by omega) (by omega)
  · rw [q4 i (by omega)]
    exact hw.lt i h2 h3

theorem swap_win {a b : Nat} (hw : InWin p n loSt hiSt q) (ha : loSt ≤ a) (ha' : a ≤ hiSt)
    (hb : loSt ≤ b) (hb' : b ≤ hiSt) : InWin p n loSt hiSt (swap q a b) :=
  (hw.set a _ (hw.lt b hb hb')).set b _ (hw.lt a ha ha')

theorem swapFrom_win (a b : Int) : ∀ (c j : Nat) (q : Array Nat), InWin p n loSt hiSt q →
    (loSt : Int) ≤ a + j → a + j + c ≤ hiSt + 1 → (loSt : Int) ≤ b + j → b + j + c ≤ hiSt + 1 →
    InWin p n loSt hiSt (swapFrom a b c j q) := by
  intro c
  induction c with
  | zero => exact fun j q hw _ _ _ _ => hw
  | succ c ih =>
    intro j q hw h1 h2 h3 h4
    exact ih (j + 1) _ (swap_win hw (by omega) (by omega) (by omega) (by omega)) (by omega)
      (by omega) (by omega) (by omega)

theorem swaps_win {lo hi unLo ltLo unHi gtHi : Int} (hw : InWin p n loSt hiSt q)
    (h0 : (loSt : Int) ≤ lo) (h1 : hi ≤ hiSt) (i1 : lo ≤ ltLo) (i2 : ltLo ≤ unLo)
    (i3 : unLo = unHi + 1) (i4 : unHi ≤ gtHi) (i5 : gtHi ≤ hi) :
    InWin p n loSt hiSt (swaps q lo hi unLo ltLo unHi gtHi) := by
  unfold swaps
  dsimp only
  rw [swapBlock_eq, swapBlock_eq]
  refine swapFrom_win _ _ _ _ _ (swapFrom_win _ _ _ _ _ hw ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_ <;> omega

/-- The arithmetic of the stack's depth: of `x ≥ y ≥ z` places out of `s`, the second is at most
half and the third at most a third of them. -/
theorem depth3 {x y z s j N : Nat} (h1 : y ≤ x) (h2 : z ≤ y) (hs : x + y + z = s)
    (h : s ^ 2 * 3 ^ j ≤ N) :
    x ^ 2 * 3 ^ j ≤ N ∧ y ^ 2 * 3 ^ (j + 1) ≤ N ∧ z ^ 2 * 3 ^ (j + 1 + 1) ≤ N := by
  have e1 : x ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have e2 : (2 * y) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have e3 : (3 * z) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
  refine ⟨Nat.le_trans (Nat.mul_le_mul_right _ e1) h, Nat.le_trans ?_ h, Nat.le_trans ?_ h⟩
  · rw [show y ^ 2 * 3 ^ (j + 1) = (3 * y ^ 2) * 3 ^ j by ring]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (by nlinarith) e2)
  · rw [show z ^ 2 * 3 ^ (j + 1 + 1) = (3 * z) ^ 2 * 3 ^ j by ring]
    exact Nat.mul_le_mul_right _ e3

/-- **An iteration that partitions keeps the invariant and lowers the weight of the stack.** -/
theorem next_inv (block : ByteArray) {lo hi : Int} {d : Nat}
    (h : RInv p n loSt hiSt q (st.push (lo, hi, d))) (hsz : hiSt < p.size)
    (hl : ¬ (hi - lo < 20 ∨ 14 < d)) :
    let r := after3 st lo hi d (partOf block q lo hi d)
    RInv p n loSt hiSt r.1 r.2 ∧ total r.2.toList < total (st.push (lo, hi, d)).toList := by
  obtain ⟨⟨a1, a2, a3, a4⟩, hdep⟩ := h.top
  have hpop := h.pop
  dsimp only at a1 a2 a3 a4 ⊢
  have hlen := h.size_le (by unfold sz; dsimp only; omega)
  have hps := partOf_spec block (d := d) a1 (by omega) a3 hsz h.win
  dsimp only at hps
  generalize partOf block q lo hi d = r at hps ⊢
  obtain ⟨q', unLo, ltLo, unHi, gtHi⟩ := r
  dsimp only at hps
  obtain ⟨hw, i1, i2, i3, i4, i5, hends⟩ := hps
  unfold after3
  dsimp only
  rw [Array.toList_push, total_append, total_single]
  split_ifs with hall
  · refine ⟨(hpop.set hw).push ⟨a1, a2, a3, by dsimp only; omega⟩ hdep (by omega), ?_⟩
    dsimp only
    rw [Array.toList_push, total_append, total_single]
    unfold weight
    dsimp only
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.succ_pos _)) _
  · dsimp only
    unfold parts
    dsimp only
    obtain ⟨x, hx⟩ : ∃ x : Range, x = (lo, lo + unLo - ltLo - 1, d) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : Range, y = (hi - (gtHi - unHi) + 1, hi, d) := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z : Range,
        z = (lo + unLo - ltLo - 1 + 1, hi - (gtHi - unHi) + 1 - 1, d + 1) := ⟨_, rfl⟩
    rw [← hx, ← hy, ← hz]
    have okx : ROk loSt hiSt x := by subst hx; constructor <;> dsimp only <;> omega
    have oky : ROk loSt hiSt y := by subst hy; constructor <;> dsimp only <;> omega
    have okz : ROk loSt hiSt z := by subst hz; constructor <;> dsimp only <;> omega
    have hsum : sz x + sz y + sz z = sz (lo, hi, d) := by
      subst hx hy hz; unfold sz; dsimp only; omega
    have hwt : weight x + weight y + weight z < weight (lo, hi, d) := by
      have key := weight3 (sz x) (sz y) (sz z) d (by omega)
        (by subst hz; unfold sz; dsimp only; omega)
        (by subst hx hy; unfold sz; dsimp only; omega)
        (by rw [hsum]; unfold sz; dsimp only; omega)
      rw [hsum] at key
      subst hx hy hz
      exact key
    have hperm := sort3_perm x y z
    have hsort := sort3_sorted (x, y, z)
    generalize sort3 (x, y, z) = t at hperm hsort ⊢
    obtain ⟨x', y', z'⟩ := t
    dsimp only at hperm hsort
    have hmem : ∀ R ∈ [x', y', z'], ROk loSt hiSt R := by
      intro R hR
      have := hperm.mem_iff.1 hR
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl
      · exact okx
      · exact oky
      · exact okz
    have hs' : sz x' + sz y' + sz z' = sz (lo, hi, d) := by
      have := (hperm.map sz).sum_nat
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
      omega
    have hw' : weight x' + weight y' + weight z' = weight x + weight y + weight z := by
      have := (hperm.map weight).sum_nat
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
      omega
    have ox := hmem x' (by simp)
    have oy := hmem y' (by simp)
    have oz := hmem z' (by simp)
    unfold dist at hsort
    have s1 : sz y' ≤ sz x' := by unfold sz; omega
    have s2 : sz z' ≤ sz y' := by unfold sz; omega
    obtain ⟨d1, d2, d3⟩ := depth3 s1 s2 hs' hdep
    have hsw := swaps_win hw a1 a3 i1 i2 i3 i4 i5
    refine ⟨(((hpop.set hsw).push ox d1 (by omega)).push oy (by simpa using d2)
      (by simp; omega)).push oz (by simpa using d3) (by simp; omega), ?_⟩
    unfold push3
    dsimp only
    simp only [Array.toList_push, total_append, total_single]
    omega

/-! ## The loop -/

/-- What the loop of `quickSort` returns, from the state it ends in. -/
def out (s : State) : Array Nat × Int := s.1.getD (s.2.1, s.2.2.1)

/-- What `quickSort` returns, from the loop head with the map `q`, the budget `B` and the pending
ranges `st`. -/
def loopOut (block : ByteArray) (quadrant : Array Nat) (n : Nat) (q : Array Nat) (B : Int)
    (st : Array Range) : Array Nat × Int :=
  out (forIn (m := Id) Lean.Loop.mk ((none, q, B, st) : State) (body block quadrant n))

theorem quickSort_eq (p : Array Nat) (block : ByteArray) (quadrant : Array Nat)
    (n loSt hiSt d : Nat) (B : Int) :
    quickSort p block quadrant n loSt hiSt d B =
      loopOut block quadrant n p B #[((loSt : Int), (hiSt : Int), d)] := by
  rw [quick_eq, quick_eq_getD]
  rfl

theorem loopOut_empty (block : ByteArray) (quadrant : Array Nat) (n : Nat) (q : Array Nat)
    (B : Int) : loopOut block quadrant n q B #[] = (q, B) := by
  unfold loopOut
  rw [loop_eq]
  rfl

theorem loopOut_push (block : ByteArray) (quadrant : Array Nat) (n : Nat) (q : Array Nat) (B : Int)
    (st : Array Range) (lo hi : Int) (d : Nat) :
    loopOut block quadrant n q B (st.push (lo, hi, d)) =
      match rangeStep block quadrant n q B st lo hi d with
      | .done s => out s
      | .yield s => out (forIn (m := Id) Lean.Loop.mk s (body block quadrant n)) := by
  unfold loopOut
  rw [loop_eq]
  have e : body block quadrant n () (none, q, B, st.push (lo, hi, d)) =
      rangeStep block quadrant n q B st lo hi d := by
    unfold body
    dsimp only
    rw [ite_pos (by simp [Array.isEmpty])]
    simp [Array.back!_eq_back?]
  rw [e]
  cases rangeStep block quadrant n q B st lo hi d <;> rfl

theorem loopOut_leaf (block : ByteArray) (quadrant : Array Nat) (n : Nat) (q : Array Nat) (B : Int)
    (st : Array Range) (lo hi : Int) (d : Nat) (h : hi - lo < 20 ∨ 14 < d) :
    loopOut block quadrant n q B (st.push (lo, hi, d)) =
      if (simpleSort q block quadrant n lo hi d B).2 < 0 then
        simpleSort q block quadrant n lo hi d B
      else loopOut block quadrant n (simpleSort q block quadrant n lo hi d B).1
        (simpleSort q block quadrant n lo hi d B).2 st := by
  rw [loopOut_push, rangeStep_leaf _ _ _ _ _ _ _ _ _ h]
  split_ifs <;> rfl

theorem loopOut_split (block : ByteArray) (quadrant : Array Nat) (n : Nat) (q : Array Nat) (B : Int)
    (st : Array Range) (lo hi : Int) (d : Nat) (h : ¬ (hi - lo < 20 ∨ 14 < d)) :
    loopOut block quadrant n q B (st.push (lo, hi, d)) =
      loopOut block quadrant n (after3 st lo hi d (partOf block q lo hi d)).1 B
        (after3 st lo hi d (partOf block q lo hi d)).2 := by
  rw [loopOut_push, rangeStep_split _ _ _ _ _ _ _ _ _ h]
  rfl

/-- A stack is empty, or a stack with one range more on it. -/
theorem stack_cases (st : Array Range) :
    st = #[] ∨ ∃ (st' : Array Range) (lo hi : Int) (d : Nat), st = st'.push (lo, hi, d) := by
  by_cases h : st = #[]
  · exact Or.inl h
  · refine Or.inr ⟨st.pop, st.back!.1, st.back!.2.1, st.back!.2.2, Array.ext' ?_⟩
    rw [Array.toList_push]
    exact Bzip2.Proofs.Compress.MainSort.Quick.toList_pop_back st (by simpa using h)

theorem weight_pos {R : Range} (h : ROk loSt hiSt R) : 1 ≤ weight R :=
  Nat.mul_pos (Nat.succ_pos _) (by have := h.d_le; omega)

/-- **The loop only lowers the budget**: so a bound from below on the budget `quickSort` leaves is
one on the budget after every call of `mainSimpleSort`. -/
theorem loopOut_le (block : ByteArray) (quadrant : Array Nat) (hsz : hiSt < p.size) :
    ∀ (t : Nat) (q : Array Nat) (B : Int) (st : Array Range), total st.toList = t →
      RInv p n loSt hiSt q st → (loopOut block quadrant n q B st).2 ≤ B := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro q B st ht h
    rcases stack_cases st with rfl | ⟨st, lo, hi, d, rfl⟩
    · rw [loopOut_empty]
    · obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := h.top
      have hs := h.sz_le
      unfold sz at hs
      dsimp only at a1 a2 a3 a4 hs
      by_cases hl : hi - lo < 20 ∨ 14 < d
      · have h1 := simpleSort_le block quadrant n q B lo hi d (by omega) (by omega)
        rw [loopOut_leaf _ _ _ _ _ _ _ _ _ hl]
        split_ifs
        · exact h1
        · refine Int.le_trans (ih _ ?_ _ _ st rfl (h.pop.set
            (simpleSort_win block quadrant n q B lo hi d a1 a3 (by omega) h.win))) h1
          have := weight_pos h.top.1
          rw [← ht, Array.toList_push, total_append, total_single]
          omega
      · rw [loopOut_split _ _ _ _ _ _ _ _ _ hl]
        obtain ⟨n1, n2⟩ := next_inv block h hsz hl
        exact ih _ (by omega) _ _ _ rfl n1

end Bzip2.Bridge.Fn.mainQSort3
