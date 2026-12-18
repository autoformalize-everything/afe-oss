import fn.BZ2_hbMakeCodeLengths.Build

/-!
# `BZ2_hbMakeCodeLengths`: the lengths loop

`for (i = 1; i <= alphaSize; i++) { j = 0; k = i; while (parent[k] >= 0) { k = parent[k];
j++; } len[i-1] = j; if (j > maxLen) tooLong = True; }` (`huffman.c:115-121`): the walk
(`bb272`/`bb277`) against the Oracle's `Walk.walkLoop`, and the loop (`bb269`, the walk, `bb282`)
against its fold of `Walk.lengthStep`.

The `len` array is `alphaSize` bytes at offset `lo` of object `lb`; `putLens bs lo L n` is the
bytes `bs` with the first `n` of them holding the lengths `L`. The C's `tooLong` is the byte
`flag8 b`.
-/

namespace Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths

open Bzip2.Bridge
open Bzip2.Proofs.Huffman.Loops (getElem!_set! ite_of_true ite_of_false forIn_loop_unfold)
open Bzip2.Proofs.Huffman.Walk (walkLoop walkBody walkLoop_eq lengthStep)

/-- The byte `tooLong`. -/
def flag8 (b : Bool) : BitVec 8 := BitVec.ofNat 8 (if b then 1 else 0)

/-- The bytes `bs` with the `n` bytes from `o` on holding the lengths `L`. -/
def putLens (bs : Array Byte) (o : Nat) (L : Array Nat) (n : Nat) : Array Byte :=
  bs.mapIdx fun p b => if o ≤ p ∧ p < o + n then .val (BitVec.ofNat 8 L[p - o]!) else b

@[simp] theorem putLens_size (bs : Array Byte) (o : Nat) (L : Array Nat) (n : Nat) :
    (putLens bs o L n).size = bs.size := by
  simp [putLens]

theorem putLens_get (bs : Array Byte) (o : Nat) (L : Array Nat) (n p : Nat) (hp : p < bs.size) :
    (putLens bs o L n)[p]! =
      if o ≤ p ∧ p < o + n then .val (BitVec.ofNat 8 L[p - o]!) else bs[p]! := by
  rw [getElem!_pos _ p (by simpa using hp), getElem!_pos bs p hp]
  simp [putLens]

theorem putLens_zero (bs : Array Byte) (o : Nat) (L : Array Nat) : putLens bs o L 0 = bs := by
  apply ext!
  · simp
  · intro p hp
    simp only [putLens_size] at hp
    rw [putLens_get _ _ _ _ _ hp, ite_neg (by omega)]

theorem putLens_putLens (bs : Array Byte) (o : Nat) (L1 L2 : Array Nat) (n : Nat) :
    putLens (putLens bs o L1 n) o L2 n = putLens bs o L2 n := by
  apply ext!
  · simp
  · intro p hp
    simp only [putLens_size] at hp
    rw [putLens_get _ _ _ _ _ (by simpa using hp), putLens_get _ _ _ _ _ hp,
      putLens_get _ _ _ _ _ hp]
    split <;> rfl

/-- Storing the next length. -/
theorem putLens_step (bs : Array Byte) (o : Nat) (L : Array Nat) (c d : Nat) (hc : c < L.size) :
    (putLens bs o L c).set! (o + c) (.val (BitVec.ofNat 8 d)) =
      putLens bs o (L.set! c d) (c + 1) := by
  apply ext!
  · simp
  · intro p hp
    simp only [Array.size_set!, putLens_size] at hp
    rw [get!_set! _ _ _ _ (by simpa using hp), putLens_get _ _ _ _ _ hp,
      putLens_get _ _ _ _ _ hp]
    by_cases e : o + c = p
    · subst e
      rw [ite_pos rfl, ite_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left, getElem!_set!,
        ite_of_true ⟨rfl, hc⟩]
    · rw [ite_neg e]
      by_cases h1 : o ≤ p ∧ p < o + c
      · rw [ite_pos h1, ite_pos ⟨h1.1, by omega⟩, getElem!_set!, ite_of_false (by omega)]
      · rw [ite_neg h1, ite_neg (by omega)]

theorem encP_zero : encP 0 = 4294967295 := rfl

theorem encP_pos {x : Nat} (h : x ≠ 0) : encP x = x := by
  unfold encP
  rw [ite_neg h]

theorem walk_done (p : Array Nat) (j k : Nat) (h : p[k]! = 0) : walkLoop p j k = (j, k) := by
  rw [walkLoop_eq, forIn_loop_unfold]
  unfold walkBody
  simp [h]
  rfl

theorem walk_yield (p : Array Nat) (j k : Nat) (h : p[k]! ≠ 0) :
    walkLoop p j k = walkLoop p (j + 1) p[k]! := by
  rw [walkLoop_eq, forIn_loop_unfold, walkLoop_eq]
  unfold walkBody
  simp [h]
  rfl

/-- The walk from `k` takes at most `N - k` steps. -/
theorem walk_le (p : Array Nat) (N : Nat) (hv : ∀ x : Nat, p[x]! ≠ 0 → x < p[x]! ∧ p[x]! ≤ N) :
    ∀ d k j, N - k = d → (walkLoop p j k).1 ≤ j + d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro k j hd
  by_cases hz : p[k]! = 0
  · rw [walk_done p j k hz]
    simp
  · rw [walk_yield p j k hz]
    have := hv k hz
    have := ih (N - p[k]!) (by omega) p[k]! (j + 1) rfl
    omega

section
variable {E : Env} {m : Mem} {lb : Nat} {ol : Obj} {LB : Array Byte}

theorem gepL_St {H W P : Nat → Option Nat} (hlb : lb < m.size) (hol : ol.live = true) (lo k : Nat)
    (hk : lo + k ≤ LB.size) :
    (gep (.mem lb (lo : Int)) [((k : Nat) : Int)]).run (St m lb ol LB H W P) =
      .ok (.mem lb ((lo + k : Nat) : Int), St m lb ol LB H W P) := by
  rw [run_gep (St_lb (LB := LB) (H := H) (W := W) (P := P) hlb) hol
    (by simp [inbounds]; omega)]
  simp

theorem storeL_St {H W P : Nat → Option Nat} (hlb : lb < m.size) (hol : ol.live = true)
    (how : ol.writable = true) (o : Nat) (ho : o < LB.size) (v : BitVec 8) :
    (store (Bits.ofBitVec v) (.mem lb (o : Int)) 1).run (St m lb ol LB H W P) =
      .ok ((), St m lb ol (LB.set! o (.val v)) H W P) := by
  rw [run_store (St_lb (LB := LB) (H := H) (W := W) (P := P) hlb) hol how (by omega)
    (by simp; omega) (by simp), St_setL hlb]
  simp [encode, writeBytes]

/-- The walk up the parents (`bb272`, `bb277`; `huffman.c:118`), from node `k` with `j` steps so
far, to `bb282`. -/
theorem walk_loop (a : Ptr) (a15 a16 : BitVec 32) (fl : BitVec 8) (i : BitVec 32)
    (H W P : Nat → Option Nat) (p : Array Nat) (N : Nat) (hN : N < 516)
    (hP : ∀ j, 1 ≤ j → j ≤ N → P j = some (encP p[j]!))
    (hv : ∀ x : Nat, p[x]! ≠ 0 → x < p[x]! ∧ p[x]! ≤ N) :
    ∀ d k j, N - k = d → 1 ≤ k → k ≤ N → j + d < 2 ^ 30 →
      ∃ c ≤ 2 * d + 1, ∀ fuel,
        (Step.run (step E) (fuel + c) (.bb272 (BitVec.ofNat 32 k) (BitVec.ofNat 32 j) a a15 a16
          (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) fl i)).run
          (St m lb ol LB H W P) =
        (Step.run (step E) fuel (.bb282 a a15 a16 (.mem m.size 0) (.mem (m.size + 1) 0)
          (.mem (m.size + 2) 0) fl i (BitVec.ofNat 32 (walkLoop p j k).1))).run
          (St m lb ol LB H W P) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro k j hd hk1 hkN hj
  have hPk := hP k hk1 hkN
  by_cases hz : p[k]! = 0
  · rw [walk_done p j k hz]
    refine ⟨1, by omega, fun fuel => ?_⟩
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb272, run_bind, run_pure,
      toInt_signExtend_ofNat32 k (by omega), gepP_St k (by omega), loadP_St k (by omega) _ hPk,
      hz, encP_zero, sle_zero_minus_one, Bool.false_eq_true, ↓reduceIte]
  · have hvk := hv k hz
    rw [walk_yield p j k hz]
    obtain ⟨c, hc, hrun⟩ := ih (N - p[k]!) (by omega) p[k]! (j + 1) rfl (by omega) hvk.2
      (by omega)
    refine ⟨c + 2, by omega, fun fuel => ?_⟩
    rw [show fuel + (c + 2) = fuel + c + 1 + 1 by omega]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb272, bb277, run_bind, run_pure,
      toInt_signExtend_ofNat32 k (by omega), gepP_St k (by omega), loadP_St k (by omega) _ hPk,
      encP_pos hz, sle_zero_ofNat32 p[k]! (by omega), ↓reduceIte, run_add_one32 j _ (by omega)]
    exact hrun fuel

/-- `bb269` (`huffman.c:115-117`): the next leaf `c + 1`, if any. -/
theorem blk269 (a : Ptr) (a16 : BitVec 32) (H W P : Nat → Option Nat) (c α : Nat) (fl : Bool)
    (hc : c + 1 ≤ α) (hα : α < 2 ^ 31) (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (.bb269 (flag8 fl) (BitVec.ofNat 32 (c + 1)) a
        (BitVec.ofNat 32 α) a16 (.mem m.size 0) (.mem (m.size + 1) 0)
        (.mem (m.size + 2) 0))).run (St m lb ol LB H W P) =
      (Step.run (step E) fuel (.bb272 (BitVec.ofNat 32 (c + 1)) (BitVec.ofNat 32 0) a
        (BitVec.ofNat 32 α) a16 (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0)
        (flag8 fl) (BitVec.ofNat 32 (c + 1)))).run (St m lb ol LB H W P) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb269, sle_ofNat32 (c + 1) α (by omega) hα, hc, decide_true,
    ↓reduceIte, run_pure]
  rfl

/-- `bb282` (`huffman.c:119-120`): `len[i-1] = j; if (j > maxLen) tooLong = True`, and the
next leaf. -/
theorem blk282 (lo : Nat) (a15 : BitVec 32) (H W P : Nat → Option Nat) (mx c d : Nat) (fl : Bool)
    (hlb : lb < m.size) (hol : ol.live = true) (how : ol.writable = true)
    (hmx : mx < 2 ^ 31) (hc : c + 1 + 1 < 2 ^ 31) (hd : d < 2 ^ 31) (hlo : lo + c < LB.size)
    (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (.bb282 (.mem lb (lo : Int)) a15 (BitVec.ofNat 32 mx)
        (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (flag8 fl)
        (BitVec.ofNat 32 (c + 1)) (BitVec.ofNat 32 d))).run (St m lb ol LB H W P) =
      (Step.run (step E) fuel (.bb269 (flag8 (if mx < d then true else fl))
        (BitVec.ofNat 32 (c + 1 + 1)) (.mem lb (lo : Int)) a15 (BitVec.ofNat 32 mx)
        (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0))).run
        (St m lb ol (LB.set! (lo + c) (.val (BitVec.ofNat 8 d))) H W P) := by
  by_cases hm : mx < d
  · simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb282, run_bind, run_pure, setWidth_ofNat32,
      run_sub_one32 (c + 1) _ (by omega) (by omega), Nat.add_sub_cancel,
      toInt_signExtend_ofNat32 c (by omega), gepL_St (LB := LB) hlb hol lo c (by omega),
      storeL_St hlb hol how (lo + c) hlo, slt_ofNat32 mx d hmx hd, hm, decide_true, ↓reduceIte,
      run_add_one32 (c + 1) _ hc]
    rfl
  · simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb282, run_bind, run_pure, setWidth_ofNat32,
      run_sub_one32 (c + 1) _ (by omega) (by omega), Nat.add_sub_cancel,
      toInt_signExtend_ofNat32 c (by omega), gepL_St (LB := LB) hlb hol lo c (by omega),
      storeL_St hlb hol how (lo + c) hlo, slt_ofNat32 mx d hmx hd, hm, decide_false,
      Bool.false_eq_true, ↓reduceIte, run_add_one32 (c + 1) _ hc]

theorem lengthStep_eq (p : Array Nat) (mx : Nat) (L : Array Nat) (fl : Bool) (c : Nat) :
    lengthStep p mx (L, fl) (c + 1) =
      (L.set! c (walkLoop p 0 (c + 1)).1,
        if mx < (walkLoop p 0 (c + 1)).1 then true else fl) := by
  unfold lengthStep
  rw [Nat.add_sub_cancel]
  by_cases h : mx < (walkLoop p 0 (c + 1)).1
  · rw [ite_pos h, ite_pos h]
  · rw [ite_neg h, ite_neg h]

/-- **The lengths loop** (`huffman.c:115-121`), from leaf `c + 1` to its exit `bb292`: the
Oracle's fold of `lengthStep` over the leaves left. -/
theorem lengths_loop (lo : Nat) (H W P : Nat → Option Nat) (mx α N : Nat) (p : Array Nat)
    (LB0 : Array Byte) (hα : α ≤ 258) (hN : N < 516) (hαN : α ≤ N) (hmx : mx < 2 ^ 31)
    (hlb : lb < m.size) (hol : ol.live = true) (how : ol.writable = true)
    (hlo : lo + α ≤ LB0.size) (hP : ∀ j, 1 ≤ j → j ≤ N → P j = some (encP p[j]!))
    (hv : ∀ x : Nat, p[x]! ≠ 0 → x < p[x]! ∧ p[x]! ≤ N) :
    ∀ r c (L : Array Nat) (fl : Bool), c + r = α → L.size = α →
      ∃ k ≤ 1040 * r + 1, ∀ fuel,
        (Step.run (step E) (fuel + k) (.bb269 (flag8 fl) (BitVec.ofNat 32 (c + 1))
          (.mem lb (lo : Int)) (BitVec.ofNat 32 α) (BitVec.ofNat 32 mx) (.mem m.size 0)
          (.mem (m.size + 1) 0) (.mem (m.size + 2) 0))).run
          (St m lb ol (putLens LB0 lo L c) H W P) =
        (Step.run (step E) fuel (.bb292 (.mem lb (lo : Int)) (BitVec.ofNat 32 α)
          (BitVec.ofNat 32 mx) (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0)
          (flag8 ((List.range' (c + 1) r).foldl (lengthStep p mx) (L, fl)).2))).run
          (St m lb ol (putLens LB0 lo ((List.range' (c + 1) r).foldl (lengthStep p mx)
            (L, fl)).1 α) H W P) := by
  intro r
  induction r with
  | zero =>
    intro c L fl hc hL
    refine ⟨1, by omega, fun fuel => ?_⟩
    have hc' : ¬ c + 1 ≤ α := by omega
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb269, sle_ofNat32 (c + 1) α (by omega) (by omega), hc',
      decide_false, Bool.false_eq_true, ↓reduceIte, run_pure, List.range'_zero, List.foldl_nil]
    rw [show c = α by omega]
  | succ r ih =>
    intro c L fl hc hL
    have hwl := walk_le p N hv (N - (c + 1)) (c + 1) 0 rfl
    obtain ⟨cw, hcw, hrunw⟩ := walk_loop (E := E) (m := m) (lb := lb) (ol := ol)
      (LB := putLens LB0 lo L c) (.mem lb (lo : Int)) (BitVec.ofNat 32 α) (BitVec.ofNat 32 mx)
      (flag8 fl) (BitVec.ofNat 32 (c + 1)) H W P p N hN hP hv (N - (c + 1)) (c + 1) 0 rfl
      (by omega) (by omega) (by omega)
    generalize hd : (walkLoop p 0 (c + 1)).1 = d at hrunw hwl
    obtain ⟨k, hk, hrun⟩ := ih (c + 1) (L.set! c d) (if mx < d then true else fl) (by omega)
      (by rw [Array.size_set!]; exact hL)
    refine ⟨1 + cw + 1 + k, by omega, fun fuel => ?_⟩
    rw [List.range'_succ, List.foldl_cons, lengthStep_eq, hd,
      show fuel + (1 + cw + 1 + k) = fuel + k + 1 + cw + 1 by omega,
      blk269 _ _ H W P c α fl (by omega) (by omega), hrunw,
      blk282 lo _ H W P mx c d fl hlb hol how hmx (by omega) (by omega)
        (by rw [putLens_size]; omega),
      putLens_step LB0 lo L c d (by omega)]
    exact hrun fuel

end

end Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths
