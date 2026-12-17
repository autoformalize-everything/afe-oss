module

public import ProofLib
public import ProofLib.ABI.V2
public import ProofLib.VDec.V2
public import Bzip2ProofLib.Atoms.Huffman
public import fn.BZ2_hbMakeCodeLengths.Decomp
public import fn.BZ2_hbMakeCodeLengths.Mem
public import fn.BZ2_hbMakeCodeLengths.Model
public import fn.BZ2_hbMakeCodeLengths.Arith
public import fn.BZ2_hbMakeCodeLengths.Build
import ProofLib.IPM

/-!
# `BZ2_hbMakeCodeLengths`: the code lengths (`huffman.c:114-121`)

The parent walk (block 47, `while (parent[k] >= 0) { k = parent[k]; j++; }`, `huffman.c:118`) and
the loop over the leaves (blocks 46-48: `len[i-1] = j`, `if (j > maxLen) tooLong = True`), against
the model's `lengthsLoop` as a fold of `lenStep` (`lengthsLoop_eq`). The machine marks "no parent"
with `-1` (memset to `0xff`, `huffman.c:92`, and `parent[nNodes] = -1`, `huffman.c:106`), the model
with `0` (`ParRel`); the machine's `j` starts at `-1` and counts the loads, so it is the model's `j`
minus one at the head of block 47.
-/

public section
set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VDec.IR VDec.Lift VDec.V2
open Bzip2ProofLib.Atoms.Huffman Bzip2ProofLib.Decomp.BZ2_hbMakeCodeLengths

/-- The body of the parent walk (`huffman.c:118`), on `(j, k)`. -/
@[expose] def walkBody (parent : Array Nat) (_ : Unit) (s : Nat × Nat) : Id (ForInStep (Nat × Nat)) :=
  if (parent[s.2]! != 0) = true then pure (.yield (s.1 + 1, parent[s.2]!))
  else pure (.done (s.1, s.2))

/-- The walk's loop from `(j, k)`. -/
abbrev walkLoop (P : Array Nat) (j k : Nat) : Nat × Nat :=
  forIn (m := Id) Lean.Loop.mk ((j, k) : Nat × Nat) (walkBody P)

/-- The machine's parent words against the model's parents at `1 .. nN`: `-1` for none. -/
@[expose] def ParRel (m : List (BitVec 32)) (a : Array Nat) (nN : Nat) : Prop :=
  ∀ k, 1 ≤ k → k ≤ nN → m[k]! = if a[k]! = 0 then 0xffffffff#32 else BitVec.ofNat 32 a[k]!

theorem trunc_zext_dec (j : Nat) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 j - 1#32)) + 1#32 = BitVec.ofNat 32 j := by
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by omega),
    BitVec.setWidth_eq, BitVec.sub_add_cancel]

theorem ofNat32_succ_sub_one (j : Nat) : BitVec.ofNat 32 (j + 1) - 1#32 = BitVec.ofNat 32 j := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- Block 47, the parent walk from `(j, k)` with `j < k`, to block 48 with the model's length. -/
theorem walk_loop {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (x21 x9 x19 x8 x26 x28 s1 x23 x20 s0 x22 : BitVec 64)
    (P : Array Nat) (Pm : List (BitVec 32)) (nN : Nat) (hnN : nN < 516) (hPm : Pm.length = 516)
    (hrel : ParRel Pm P nN) (hP : ∀ k, 1 ≤ k → k ≤ nN → P[k]! = 0 ∨ (k < P[k]! ∧ P[k]! ≤ nN))
    (R : SepProp) :
    ∀ d j k, nN - k = d → 1 ≤ k → k ≤ nN → j < k →
      ((ptsTo (allocaBase 0) .full (wordsBytes Pm) ∗ R) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 48
          [.i64 x21, .i64 x9, .i64 (BitVec.ofNat 64 (walkLoop P j k).1), .i64 x19, .i64 x8, .i64 x26,
           .i64 x28, .i64 s1, .i64 x23, .i64 x20, .i64 s0, .i64 x22] tailPost) →
      (ptsTo (allocaBase 0) .full (wordsBytes Pm) ∗ R) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 47
          [.i64 (BitVec.ofNat 64 k), .i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 j - 1#32)), .i64 x21,
           .i64 x9, .i64 x19, .i64 x8, .i64 x26, .i64 x28, .i64 s1, .i64 x23, .i64 x20, .i64 s0,
           .i64 x22] tailPost := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro j k hd hk1 hkn hjk hk
    iStart as ⟨hPr, hR⟩
    wp_steps
    simp only [ofNat_shl2]
    iFocusRo hPr at 4 * k, 4 as [hp hpback]
    · rw [wordsBytes_length]; omega
    rw [wordsBytes_get! Pm k (by omega), hrel k hk1 hkn]
    wp_step
    iApplyWand hpback hp as hPr
    wp_steps
    simp only [trunc_zext_dec]
    by_cases hP0 : P[k]! = 0
    · simp only [hP0, ↓reduceIte]
      have hdone : walkLoop P j k = (j, k) :=
        forIn_loop_done _ _ _ (by simp only [walkBody, hP0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; rfl)
      wp_branch hbr
      · exact absurd hbr (by decide)
      · rw [zext_ofNat32 j (by omega)]
        rw [hdone] at hk
        iApply (hk)
        iFrame
    · have hPk : k < P[k]! ∧ P[k]! ≤ nN := by
        rcases hP k hk1 hkn with h0 | h
        · exact absurd h0 hP0
        · exact h
      simp only [hP0, ↓reduceIte, zext_ofNat32 _ (show P[k]! < 2 ^ 32 by omega)]
      have hbit : (BitVec.ofNat 64 P[k]!).getLsbD 31 = false := by
        simp only [BitVec.getLsbD_ofNat]
        simp [Nat.testBit_lt_two_pow (show P[k]! < 2 ^ 31 by omega)]
      have hstep : walkLoop P j k = walkLoop P (j + 1) P[k]! :=
        forIn_loop_yield _ _ _ (by simp only [walkBody, hP0, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]; rfl)
      wp_branch hbr
      · rw [← ofNat32_succ_sub_one j]
        rw [hstep] at hk
        iApply (ih (nN - P[k]!) (by omega) (j + 1) P[k]! rfl (by omega) hPk.2 (by omega) hk)
        iFrame
      · rw [hbit] at hbr
        exact absurd hbr (by decide)

/-- `tooLong` as the machine holds it. -/
@[expose] def tlw (b : Bool) : Nat := if b then 1 else 0

/-- The walk from leaf `i` (`huffman.c:116-118`): its length. -/
@[expose] def walk (parent : Array Nat) (i : Nat) : Nat := (walkLoop parent 0 i).1

/-- One leaf of the lengths loop (`huffman.c:116-120`). -/
@[expose] def lenStep (parent : Array Nat) (maxLen : Nat) (b : Array Nat × Bool) (i : Nat) :
    Array Nat × Bool :=
  (b.1.set! (i - 1) (walk parent i), if walk parent i > maxLen then true else b.2)

theorem ite_pure_yield {β : Type} (c : Prop) [Decidable c] (a b : β) :
    (if c then (pure (ForInStep.yield a) : Id (ForInStep β)) else pure (ForInStep.yield b)) =
      pure (ForInStep.yield (if c then a else b)) := by
  split <;> rfl

theorem id_bind_eq {α β : Type} (x : Id α) (f : α → Id β) : (x >>= f) = f x.run := rfl

/-- The model's lengths loop as a fold of `lenStep` over the leaves. -/
theorem lengthsLoop_eq (parent : Array Nat) (α maxLen : Nat) (len : Array Nat) :
    lengthsLoop parent α maxLen len =
      (List.range' 1 α).foldl (lenStep parent maxLen) (len, false) := by
  unfold lengthsLoop
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.add_sub_cancel, Nat.div_one, id_bind_eq, ite_pure_yield, List.forIn_pure_yield_eq_foldl]
  have hf : ∀ (b : Array Nat × Bool) (a : Nat),
      (if walk parent a > maxLen then (b.1.set! (a - 1) (walk parent a), true)
        else (b.1.set! (a - 1) (walk parent a), b.2)) = lenStep parent maxLen b a := by
    intro b a; unfold lenStep; split <;> rfl
  have hfun : (fun (b : Array Nat × Bool) (a : Nat) =>
      (if walk parent a > maxLen then (b.1.set! (a - 1) (walk parent a), true)
        else (b.1.set! (a - 1) (walk parent a), b.2))) = lenStep parent maxLen := by
    funext b a; exact hf b a
  rw [← hfun]
  rfl

theorem addr_dec (a : BitVec 64) (i : Nat) (hi : 1 ≤ i) (hi' : i < 2 ^ 64) :
    a + BitVec.ofNat 64 i + 0xffffffffffffffff#64 = a + BitVec.ofNat 64 (i - 1) := by
  have h : BitVec.ofNat 64 i + 0xffffffffffffffff#64 = BitVec.ofNat 64 (i - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [BitVec.add_assoc, h]

theorem ofNat_add_m1 (i : Nat) (hi : 1 ≤ i) :
    BitVec.ofNat 64 (i + 18446744073709551615) = BitVec.ofNat 64 (i - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- What the walk keeps: `j < k <= nN`. -/
theorem walkLoop_bound (P : Array Nat) (nN : Nat)
    (hP : ∀ k, 1 ≤ k → k ≤ nN → P[k]! = 0 ∨ (k < P[k]! ∧ P[k]! ≤ nN)) :
    ∀ d j k, nN - k = d → 1 ≤ k → k ≤ nN → j < k →
      (walkLoop P j k).1 < (walkLoop P j k).2 ∧ (walkLoop P j k).2 ≤ nN := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro j k hd hk1 hkn hjk
    by_cases hP0 : P[k]! = 0
    · have hdone : walkLoop P j k = (j, k) :=
        forIn_loop_done _ _ _ (by simp only [walkBody, hP0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; rfl)
      rw [hdone]; exact ⟨hjk, hkn⟩
    · have hPk : k < P[k]! ∧ P[k]! ≤ nN := by
        rcases hP k hk1 hkn with h0 | h
        · exact absurd h0 hP0
        · exact h
      have hstep : walkLoop P j k = walkLoop P (j + 1) P[k]! :=
        forIn_loop_yield _ _ _ (by simp only [walkBody, hP0, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]; rfl)
      rw [hstep]
      exact ih (nN - P[k]!) (by omega) (j + 1) P[k]! rfl (by omega) hPk.2 (by omega)

theorem trunc8_ofNat64 (n : Nat) : BitVec.truncate 8 (BitVec.ofNat 64 n) = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem tlw_lt (b : Bool) : tlw b < 2 ^ 32 := by
  unfold tlw; split <;> omega

/-- `cmp w10, w19; csinc w8, w8, wzr, le` (`if (j > maxLen) tooLong = True;`, `huffman.c:120`). -/
theorem csinc_tl (w maxLen : Nat) (tl : Bool) :
    (if decide (w ≤ maxLen) = true then BitVec.ofNat 32 (tlw tl) else 0#32 + 1#32) =
      BitVec.ofNat 32 (tlw (if w > maxLen then true else tl)) := by
  by_cases h : w ≤ maxLen
  · simp [h, show ¬ (w > maxLen) by omega]
  · simp [h, show w > maxLen by omega, tlw]

theorem list_getElem!_set_gen {β : Type} [Inhabited β] (m : List β) (z k : Nat) (v : β) :
    (m.set z v)[k]! = if z = k ∧ z < m.length then v else m[k]! := by
  by_cases hk : k < m.length
  · rw [getElem!_pos (m.set z v) k (by simpa using hk), getElem!_pos m k hk]
    by_cases hzk : z = k
    · subst hzk; simp [hk]
    · rw [List.getElem_set_ne hzk]; simp [hzk]
  · rw [getElem!_neg (m.set z v) k (by simpa using hk), getElem!_neg m k hk]
    have : ¬ (z = k ∧ z < m.length) := fun h => hk (h.1 ▸ h.2)
    simp [this]

theorem take_set_drop {β : Type} (l : List β) (k : Nat) (b : β) (hk : k < l.length) :
    l.take k ++ [b] ++ l.drop (k + 1) = l.set k b := by
  rw [List.set_eq_take_append_cons_drop]
  simp [hk]

/-- Blocks 46-48 from leaf `i` with `r` leaves left, to block 49: the bytes `len[0 .. alphaSize)`
end as the model's lengths mod 256, and `x8` holds the model's `tooLong`. -/
theorem len_loop {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (lenp x28 s1 x23 x20 s0 x22 : BitVec 64)
    (P : Array Nat) (Pm : List (BitVec 32)) (nN α maxLen : Nat) (hαn : α ≤ nN) (hnN : nN < 516)
    (hmax : maxLen < 2 ^ 31) (hPm : Pm.length = 516)
    (hrel : ParRel Pm P nN) (hP : ∀ k, 1 ≤ k → k ≤ nN → P[k]! = 0 ∨ (k < P[k]! ∧ P[k]! ≤ nN))
    (R : SepProp) :
    ∀ r i (L : Array Nat) (tl : Bool) (Lb : List (BitVec 8)), i + r = α + 1 → 1 ≤ i → 0 < r →
      L.size = α → Lb.length = α → (∀ k, k + 1 < i → Lb[k]! = BitVec.ofNat 8 L[k]!) →
      (∀ Lb' : List (BitVec 8), Lb'.length = α →
        (∀ k, k < α → Lb'[k]! = BitVec.ofNat 8 ((List.range' i r).foldl (lenStep P maxLen) (L, tl)).1[k]!) →
        (ptsTo (allocaBase 0) .full (wordsBytes Pm) ∗ ptsTo lenp .full Lb' ∗ R) ⊢
          VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 49
            [.i64 (BitVec.ofNat 64 (tlw ((List.range' i r).foldl (lenStep P maxLen) (L, tl)).2)),
             .i64 x28, .i64 s1, .i64 x23, .i64 x20, .i64 s0, .i64 lenp, .i64 (BitVec.ofNat 64 maxLen),
             .i64 (BitVec.ofNat 64 (α + 1)), .i64 x22] tailPost) →
      (ptsTo (allocaBase 0) .full (wordsBytes Pm) ∗ ptsTo lenp .full Lb ∗ R) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 46
          [.i64 (BitVec.ofNat 64 i), .i64 lenp, .i64 (BitVec.ofNat 64 maxLen),
           .i64 (BitVec.ofNat 64 (tlw tl)), .i64 (BitVec.ofNat 64 (α + 1)), .i64 x28, .i64 s1, .i64 x23,
           .i64 x20, .i64 s0, .i64 x22] tailPost := by
  intro r
  induction r with
  | zero => intro i L tl Lb _ _ h0; omega
  | succ r ih =>
    intro i L tl Lb hir hi1 _ hLs hLb hLrel hk
    have hiα : i ≤ α := by omega
    have hwb := walkLoop_bound P nN hP (nN - i) 0 i rfl hi1 (by omega) (by omega)
    have h48 : (ptsTo (allocaBase 0) .full (wordsBytes Pm) ∗ (ptsTo lenp .full Lb ∗ R)) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 48
          [.i64 lenp, .i64 (BitVec.ofNat 64 i), .i64 (BitVec.ofNat 64 (walkLoop P 0 i).1),
           .i64 (BitVec.ofNat 64 maxLen), .i64 (BitVec.ofNat 64 (tlw tl)),
           .i64 (BitVec.ofNat 64 (α + 1)), .i64 x28, .i64 s1, .i64 x23, .i64 x20, .i64 s0,
           .i64 x22] tailPost := by
      iStart as ⟨hPr, hLr, hR⟩
      wp_steps
      rw [ofNat_add_m1 i hi1]
      iFocus hLr at i - 1, 1 as [hl hlback]
      wp_steps
      rw [trunc8_ofNat64]
      iSpecialize hlback with [BitVec.ofNat 8 (walkLoop P 0 i).1] %rfl hl
      rw [show i - 1 + 1 = (i - 1) + 1 from rfl, take_set_drop Lb (i - 1) _ (by omega)]
      simp only [trunc_ofNat64]
      rw [conditionHolds_LE_subPState, sle_ofNat32 _ _ (by omega) hmax, csinc_tl,
        zext_ofNat32 _ (tlw_lt _), ofNat_add_one]
      have hLrel' : ∀ k, k + 1 < i + 1 →
          (Lb.set (i - 1) (BitVec.ofNat 8 (walkLoop P 0 i).1))[k]! =
            BitVec.ofNat 8 (L.set! (i - 1) (walkLoop P 0 i).1)[k]! := by
        intro k hk'
        rw [list_getElem!_set_gen, getElem!_set!]
        by_cases hki : i - 1 = k
        · simp only [hki, true_and, show k < Lb.length by omega, show k < L.size by omega, ↓reduceIte]
        · simp only [hki, false_and, ↓reduceIte]
          exact hLrel k (by omega)
      have hfold : (List.range' i (r + 1)).foldl (lenStep P maxLen) (L, tl) =
          (List.range' (i + 1) r).foldl (lenStep P maxLen)
            (L.set! (i - 1) (walkLoop P 0 i).1,
              if (walkLoop P 0 i).1 > maxLen then true else tl) := by
        rw [List.range'_succ, List.foldl_cons]; rfl
      wp_branch hbr
      · rw [conditionHolds_NE_subPState] at hbr
        have hne : i + 1 ≠ α + 1 := by
          intro he; rw [he] at hbr; simp at hbr
        rw [hfold] at hk
        iApply (ih (i + 1) (L.set! (i - 1) (walkLoop P 0 i).1)
          (if (walkLoop P 0 i).1 > maxLen then true else tl)
          (Lb.set (i - 1) (BitVec.ofNat 8 (walkLoop P 0 i).1)) (by omega) (by omega) (by omega)
          (by simp [hLs]) (by simp [hLb]) hLrel' hk)
        iFrame
      · rw [conditionHolds_NE_subPState] at hbr
        have he : i = α := by
          have := congrArg BitVec.toNat (by simpa using hbr : BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 (α + 1))
          simp only [BitVec.toNat_ofNat] at this
          omega
        have hr0 : r = 0 := by omega
        subst hr0
        rw [hfold] at hk
        have hk' := hk (Lb.set (i - 1) (BitVec.ofNat 8 (walkLoop P 0 i).1)) (by simp [hLb])
          (fun k hk2 => hLrel' k (by omega))
        simp only [List.range'_zero, List.foldl_nil] at hk'
        iApply (hk')
        iFrame
    iStart as ⟨hPr, hLr, hR⟩
    wp_steps
    wp_jump
    rw [show (4294967295#32 : BitVec 32) = BitVec.ofNat 32 0 - 1#32 by decide]
    iApply (walk_loop lenp (BitVec.ofNat 64 i) (BitVec.ofNat 64 maxLen) (BitVec.ofNat 64 (tlw tl))
      (BitVec.ofNat 64 (α + 1)) x28 s1 x23 x20 s0 x22 P Pm nN hnN hPm hrel hP
      (ptsTo lenp .full Lb ∗ R) (nN - i) 0 i rfl hi1 (by omega) (by omega) h48)
    iFrame

end Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths
