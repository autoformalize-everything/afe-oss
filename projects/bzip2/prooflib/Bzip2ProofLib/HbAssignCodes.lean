module

public import Bzip2ProofLib.Spec
public import Bzip2ProofLib.Generated.HuffmanAtoms
import Bzip2ProofLib.Bytes
import ProofLib.IPM
import ProofLib.VDec.V2
import Bzip2ProofLib.Generated.HbAssignCodesDecomp

/-!
# `BZ2_hbAssignCodes` (`huffman.c:152-166`) over its AArch64 machine code

`hbAssignCodes_refines` is the result: an `AbiCallOk` contract (ProofLib's AAPCS64 call rule,
over the trusted `Arm64.Step` semantics) for the 100 bytes clang emits for the function, with
`Spec.hbAssignCodesSpec` as pre- and postcondition.

How it is proved (ProofLib V2): `arm64-decompile` lifts the bytes to `LowIR` blocks, with a
certificate the kernel checks (`Generated.HbAssignCodesDecomp.hbAssignCodes_decompiled`);
`liftFn_abiCallOk_decompiled_noRelocs` turns a weakest-precondition proof over those blocks
(`FnV2Ok`) into `AbiCallOk`. The blocks are clang's (`-O2`):

* 0: `cmp w2, w3; b.le` (`n <= maxLen` for `n = minLen`), else 1: `ret`;
* 2: `vec = 0` (`w8`), `w9 = alphaSize`; 4: the outer loop's head, `cmp w4, #1; b.lt`
  (no symbols: straight to 3);
* 5: `x10 = alphaSize` (symbols left), `x11 = length`, `x12 = code`;
* 7: `ldrb w13, [x11], #1; cmp w2, w13; b.ne` (to 6), else 8: `str w8, [x12]; vec++`;
* 6: the inner latch, `x10--; x12 += 4`, back to 7 unless `x10` hit 0;
* 3: the outer latch, `vec <<= 1; cmp w2, w3; n++`, to 1 if `n` was `maxLen`, else to 4.

`inner_body` does 7 to 6 (one `assignStep`), `inner_loop` 7 to 3 by induction on the symbols
left, `outer_head` 4 to 3, `outer_loop` 4 to the return by induction on the lengths left. Each
loop lemma takes what happens at its exit as a hypothesis, so they compose without wands.
Arithmetic is on the low 32 bits of `w8`, and a code is stored mod `2 ^ 32` in the spec too, so
no bound on `vec` is needed; the bounds on `alphaSize`, `minLen` and `maxLen` serve the signed
comparisons (`b.le`, `b.lt`) and the byte comparison.
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.HbAssignCodes

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VDec.IR VDec.Lift VDec.V2
open Bzip2ProofLib.Spec Bzip2ProofLib.Bytes Bzip2ProofLib.Generated.HuffmanAtoms
open Bzip2ProofLib.Generated.HbAssignCodesDecomp

theorem toInt_ofNat32 (j : Nat) (h : j < 2 ^ 31) : (BitVec.ofNat 32 j).toInt = j := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  split <;> omega

theorem slt_ofNat32 (j a : Nat) (hj : j < 2 ^ 31) (ha : a < 2 ^ 31) :
    BitVec.slt (BitVec.ofNat 32 j) (BitVec.ofNat 32 a) = decide (j < a) := by
  rw [BitVec.slt, toInt_ofNat32 j hj, toInt_ofNat32 a ha]
  simp

theorem sle_ofNat32 (j a : Nat) (hj : j < 2 ^ 31) (ha : a < 2 ^ 31) :
    BitVec.sle (BitVec.ofNat 32 j) (BitVec.ofNat 32 a) = decide (j ≤ a) := by
  rw [BitVec.sle, toInt_ofNat32 j hj, toInt_ofNat32 a ha]
  simp

theorem zext_byte (v : Nat) (h : v < 256) :
    BitVec.zeroExtend 32 (BitVec.ofNat 8 v) = BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- One pass of the inner loop body (`huffman.c:163`): from the loop head (block 7) to the latch
(block 6), i.e. `assignStep` for symbol `j`. -/
private theorem inner_body {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (L : Array Nat) (n : Nat) (dq : Dfrac) (a0 a1 v2 a3 a4 a9 x10 : BitVec 64)
    (hn : v2.setWidth 32 = BitVec.ofNat 32 n) (hn20 : n ≤ 20)
    (j : Nat) (cur : Array Nat) (vec : Nat) (v8 : BitVec 64)
    (hjL : j < L.size) (hLj : L[j]! < 256) (hjc : j < cur.size)
    (hv8 : v8.setWidth 32 = BitVec.ofNat 32 vec)
    (hnext : ∀ (cur' : Array Nat) (vec' : Nat) (v8' : BitVec 64),
      (cur', vec') = assignStep L n (cur, vec) j → cur'.size = cur.size →
      v8'.setWidth 32 = BitVec.ofNat 32 vec' →
      (ptsTo a0 .full (codeBytes cur') ∗ ptsTo a1 dq (lengthBytes L)) ⊢
        wpBlock onExit cfg hbAssignCodesIR allocaBase post 6
          [.i64 x10, .i64 (a0 + BitVec.ofNat 64 (4 * j)), .i64 v8', .i64 v2, .i64 a3,
            .i64 (a1 + BitVec.ofNat 64 (j + 1)), .i64 a4, .i64 a9, .i64 a1, .i64 a0] tailPost) :
    (ptsTo a0 .full (codeBytes cur) ∗ ptsTo a1 dq (lengthBytes L)) ⊢
      wpBlock onExit cfg hbAssignCodesIR allocaBase post 7
        [.i64 (a1 + BitVec.ofNat 64 j), .i64 v2, .i64 x10,
          .i64 (a0 + BitVec.ofNat 64 (4 * j)), .i64 v8, .i64 a3, .i64 a4, .i64 a9, .i64 a1,
          .i64 a0] tailPost := by
  iStart as ⟨hcode, hlen⟩
  iFocusRo hlen at j, 1 as [hb hlenBack]
  · rw [lengthBytes_length]; omega
  rw [lengthBytes_get L j hjL]
  wp_steps
  iApplyWand hlenBack hb as hlen
  simp only [BitVec.truncate_eq_setWidth, hn, zext_byte L[j]! hLj]
  wp_branch hbr
  · -- `length[j] != n`: no store
    have hne : L[j]! ≠ n := by
      intro h
      simp [h] at hbr
    iApply (hnext cur vec v8 (by simp [assignStep, hne]) rfl hv8)
    iFrame
  · -- `length[j] == n`: `code[j] = vec; vec++`
    have heq : L[j]! = n := by
      simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at hbr
      have := congrArg BitVec.toNat hbr
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hcl : (codeBytes cur).length = 4 * cur.size := codeBytes_length cur
    iFocus hcode at 4 * j, 4 as [hw hcodeBack]
    wp_steps
    simp only [BitVec.truncate_eq_setWidth, hv8]
    iSpecialize hcodeBack with (leBytes32 (BitVec.ofNat 32 vec)) %(leBytes32_length _) hw
    rw [codeBytes_write cur j vec hjc]
    wp_jump
    iApply (hnext (cur.set! j vec) (vec + 1) (BitVec.zeroExtend 64 (BitVec.ofNat 32 vec + 1#32))
      (by simp [assignStep, heq]) (by simp) (by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega))
    iFrame

theorem innerFold_succ (L : Array Nat) (n j r : Nat) (b : Array Nat × Nat) :
    innerFold L n j (r + 1) b = innerFold L n (j + 1) r (assignStep L n b j) := by
  simp only [innerFold, List.range'_succ, List.foldl_cons]

theorem assignStep_size (L : Array Nat) (n : Nat) (b : Array Nat × Nat) (j : Nat) :
    (assignStep L n b j).1.size = b.1.size := by
  unfold assignStep; split <;> simp

/-- The inner loop (`huffman.c:162-163`), from its head (block 7) to the outer latch (block 3),
over the symbols `j ..< j + rem + 1`: `x11` walks `length`, `x12` walks `code`, `x10` counts the
symbols left, `w8` is `vec`. `hk` is what happens at the latch. -/
private theorem inner_loop {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (L : Array Nat) (n a : Nat) (dq : Dfrac) (a0 a1 v2 a3 a4 a9 : BitVec 64)
    (hn : v2.setWidth 32 = BitVec.ofNat 32 n) (hn20 : n ≤ 20)
    (hL : ∀ i < a, L[i]! < 256) (haL : a ≤ L.size) (ha : a ≤ 258) :
    ∀ rem j (cur : Array Nat) (vec : Nat) (v8 : BitVec 64),
      j + rem + 1 = a → a ≤ cur.size → v8.setWidth 32 = BitVec.ofNat 32 vec →
      (∀ v8' : BitVec 64,
        v8'.setWidth 32 = BitVec.ofNat 32 (innerFold L n j (rem + 1) (cur, vec)).2 →
        (ptsTo a0 .full (codeBytes (innerFold L n j (rem + 1) (cur, vec)).1) ∗
            ptsTo a1 dq (lengthBytes L)) ⊢
          wpBlock onExit cfg hbAssignCodesIR allocaBase post 3
            [.i64 v8', .i64 v2, .i64 a3, .i64 a4, .i64 a9, .i64 a1, .i64 a0] tailPost) →
      (ptsTo a0 .full (codeBytes cur) ∗ ptsTo a1 dq (lengthBytes L)) ⊢
        wpBlock onExit cfg hbAssignCodesIR allocaBase post 7
          [.i64 (a1 + BitVec.ofNat 64 j), .i64 v2, .i64 (BitVec.ofNat 64 (rem + 1)),
            .i64 (a0 + BitVec.ofNat 64 (4 * j)), .i64 v8, .i64 a3, .i64 a4, .i64 a9, .i64 a1,
            .i64 a0] tailPost := by
  intro rem
  induction rem with
  | zero =>
    intro j cur vec v8 hj hcur hv8 hk
    refine inner_body L n dq a0 a1 v2 a3 a4 a9 _ hn hn20 j cur vec v8 (by omega) (hL j (by omega))
      (by omega) hv8 ?_
    intro cur' vec' v8' hstep hsize hv8'
    have hif : innerFold L n j (0 + 1) (cur, vec) = (cur', vec') := by
      rw [innerFold_succ, ← hstep]; rfl
    rw [hif] at hk
    iStart as ⟨hcode, hlen⟩
    wp_steps
    wp_branch hbr6
    · iApply (hk v8' hv8')
      iFrame
    · simp at hbr6
  | succ rem ih =>
    intro j cur vec v8 hj hcur hv8 hk
    refine inner_body L n dq a0 a1 v2 a3 a4 a9 _ hn hn20 j cur vec v8 (by omega) (hL j (by omega))
      (by omega) hv8 ?_
    intro cur' vec' v8' hstep hsize hv8'
    have hif : innerFold L n j (rem + 1 + 1) (cur, vec) =
        innerFold L n (j + 1) (rem + 1) (cur', vec') := by
      rw [innerFold_succ, ← hstep]
    rw [hif] at hk
    iStart as ⟨hcode, hlen⟩
    wp_steps
    rw [show 4 * j + 4 = 4 * (j + 1) by omega,
      show BitVec.ofNat 64 (rem + 1 + 1) - 1#64 = BitVec.ofNat 64 (rem + 1) by
        rw [BitVec.ofNat_add, BitVec.add_sub_cancel]]
    wp_branch hbr6
    · exfalso
      simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at hbr6
      have := congrArg BitVec.toNat hbr6
      simp only [BitVec.toNat_ofNat] at this
      omega
    · iApply (ih (j + 1) cur' vec' v8' (by omega) (by omega) hv8' hk)
      iFrame

theorem outerFold_succ (L : Array Nat) (a n s : Nat) (b : Array Nat × Nat) :
    outerFold L a n (s + 1) b =
      outerFold L a (n + 1) s ((innerFold L n 0 a b).1, (innerFold L n 0 a b).2 <<< 1) := by
  simp only [outerFold, List.range'_succ, List.foldl_cons]

theorem ofNat32_inj (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32)
    (h : BitVec.ofNat 32 x = BitVec.ofNat 32 y) : x = y := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

theorem innerFold_size (L : Array Nat) (n : Nat) :
    ∀ r j (b : Array Nat × Nat), (innerFold L n j r b).1.size = b.1.size := by
  intro r
  induction r with
  | zero => intro j b; rfl
  | succ r ih => intro j b; rw [innerFold_succ, ih, assignStep_size]

/-- One pass of the outer loop body, from its head (block 4) to its latch (block 3): the inner
loop over all `a` symbols for length `n`, or nothing if `a = 0` (`cmp w4, #1; b.lt`). -/
private theorem outer_head {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (L : Array Nat) (a n : Nat) (dq : Dfrac) (a0 a1 a3 a4 : BitVec 64)
    (h4 : a4.setWidth 32 = BitVec.ofNat 32 a)
    (hL : ∀ i < a, L[i]! < 256) (haL : a ≤ L.size) (ha : a ≤ 258)
    (cur : Array Nat) (vec : Nat) (v8 v2 : BitVec 64) (hn20 : n ≤ 20)
    (hcur : a ≤ cur.size) (hv8 : v8.setWidth 32 = BitVec.ofNat 32 vec)
    (hv2 : v2.setWidth 32 = BitVec.ofNat 32 n)
    (hlatch : ∀ v8' : BitVec 64,
        v8'.setWidth 32 = BitVec.ofNat 32 (innerFold L n 0 a (cur, vec)).2 →
        (ptsTo a0 .full (codeBytes (innerFold L n 0 a (cur, vec)).1) ∗
            ptsTo a1 dq (lengthBytes L)) ⊢
          wpBlock onExit cfg hbAssignCodesIR allocaBase post 3
            [.i64 v8', .i64 v2, .i64 a3, .i64 a4, .i64 (BitVec.ofNat 64 a), .i64 a1, .i64 a0]
            tailPost) :
    (ptsTo a0 .full (codeBytes cur) ∗ ptsTo a1 dq (lengthBytes L)) ⊢
      wpBlock onExit cfg hbAssignCodesIR allocaBase post 4
        [.i64 a4, .i64 v8, .i64 v2, .i64 a3, .i64 (BitVec.ofNat 64 a), .i64 a1, .i64 a0]
        tailPost := by
  iStart as ⟨hcode, hlen⟩
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, h4]
  wp_branch hbr4
  · -- `alphaSize < 1`: straight to the latch
    have ha0 : a = 0 := by
      simp only [AtomSep.conditionHolds_LT_subPState] at hbr4
      rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
        slt_ofNat32 a 1 (by omega) (by omega)] at hbr4
      simp only [decide_eq_true_eq] at hbr4
      omega
    subst ha0
    have h0 : innerFold L n 0 0 (cur, vec) = (cur, vec) := rfl
    rw [h0] at hlatch
    iApply (hlatch v8 hv8)
    iFrame
  · have ha1 : 1 ≤ a := by
      simp only [AtomSep.conditionHolds_LT_subPState] at hbr4
      rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
        slt_ofNat32 a 1 (by omega) (by omega)] at hbr4
      simp only [decide_eq_false_iff_not] at hbr4
      omega
    wp_steps
    wp_jump
    have hin := inner_loop (onExit := onExit) (cfg := cfg) (allocaBase := allocaBase) (post := post)
      (tailPost := tailPost) L n a dq a0 a1 v2 a3 a4 (BitVec.ofNat 64 a) hv2 hn20 hL haL ha
      (a - 1) 0 cur vec v8 (by omega) hcur hv8
      (by rw [show a - 1 + 1 = a by omega]; exact hlatch)
    rw [show a - 1 + 1 = a by omega] at hin
    simp only [Nat.mul_zero, BitVec.add_zero] at hin
    iApply (hin)
    iFrame

/-- The outer loop (`huffman.c:161-165`) from its head (block 4, `cmp w4, #1`) to the return, for
the lengths `n .. n + s`: `w2` is `n`, `w8` is `vec`. -/
private theorem outer_loop {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    (L : Array Nat) (a mx : Nat) (dq : Dfrac) (a0 a1 a3 a4 : BitVec 64) (F : Array Nat)
    (h3 : a3.setWidth 32 = BitVec.ofNat 32 mx) (h4 : a4.setWidth 32 = BitVec.ofNat 32 a)
    (hmx : mx ≤ 20) (hL : ∀ i < a, L[i]! < 256) (haL : a ≤ L.size) (ha : a ≤ 258) :
    ∀ s n (cur : Array Nat) (vec : Nat) (v8 v2 : BitVec 64),
      n + s = mx → a ≤ cur.size → v8.setWidth 32 = BitVec.ofNat 32 vec →
      v2.setWidth 32 = BitVec.ofNat 32 n → (outerFold L a n (s + 1) (cur, vec)).1 = F →
      (ptsTo a0 .full (codeBytes cur) ∗ ptsTo a1 dq (lengthBytes L)) ⊢
        wpBlock onExit cfg hbAssignCodesIR allocaBase
          (fun _ => (ptsTo a0 .full (codeBytes F) ∗ ptsTo a1 dq (lengthBytes L)) ∗ emp) 4
          [.i64 a4, .i64 v8, .i64 v2, .i64 a3, .i64 (BitVec.ofNat 64 a), .i64 a1, .i64 a0]
          tailPost := by
  intro s
  induction s with
  | zero =>
    intro n cur vec v8 v2 hs hcur hv8 hv2 hF
    have hF' : (innerFold L n 0 a (cur, vec)).1 = F := by rw [← hF, outerFold_succ]; rfl
    refine outer_head L a n dq a0 a1 a3 a4 h4 hL haL ha cur vec v8 v2 (by omega) hcur hv8 hv2 ?_
    intro v8' hv8'
    iStart as ⟨hcode, hlen⟩
    wp_steps
    simp only [BitVec.truncate_eq_setWidth, hv2, h3]
    wp_branch hbr3
    · -- `n == maxLen`: return
      rw [hF']
      wp_steps
      wp_ret
    · exfalso
      simp [show n = mx by omega] at hbr3
  | succ s ih =>
    intro n cur vec v8 v2 hs hcur hv8 hv2 hF
    refine outer_head L a n dq a0 a1 a3 a4 h4 hL haL ha cur vec v8 v2 (by omega) hcur hv8 hv2 ?_
    intro v8' hv8'
    iStart as ⟨hcode, hlen⟩
    wp_steps
    simp only [BitVec.truncate_eq_setWidth, hv2, h3]
    wp_branch hbr3
    · exfalso
      simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at hbr3
      have := ofNat32_inj n mx (by omega) (by omega) hbr3
      omega
    · rw [outerFold_succ] at hF
      iApply (ih (n + 1) (innerFold L n 0 a (cur, vec)).1 ((innerFold L n 0 a (cur, vec)).2 <<< 1)
        (BitVec.setWidth 64 (BitVec.setWidth 32 v8' <<< 1))
        (BitVec.setWidth 64 (BitVec.ofNat 32 n + 1#32)) (by omega)
        (by rw [innerFold_size]; exact hcur)
        (by
          rw [hv8']
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
            Nat.shiftLeft_eq, Nat.pow_one]
          omega)
        (by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
          omega)
        hF)
      iFrame

private theorem hbAssignCodes_fnV2Ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (c L : Array Nat) (mn mx a : Nat) (dq : Dfrac)
    (ha : a ≤ 258) (hmn : mn ≤ mx) (hmx : mx ≤ 20)
    (hL : ∀ i < a, L[i]! < 256) (haL : a ≤ L.size) (hac : a ≤ c.size) :
    FnV2Ok onExit (CallCfg.ofFn pl hbAssignCodesMachCFG hbAssignCodesHints 0 .sysv)
      (CodeAtomLoaded bZ2_hbAssignCodesAtom pl) hbAssignCodesIR
      (hbAssignCodesSpec c L mn mx a dq) := by
  unfold hbAssignCodesSpec
  v2_start as [#hctx [%hargs [hcode hlen]]]
  obtain ⟨h2, h3, h4⟩ := hargs
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, h2, h3]
  wp_branch hbr
  · -- `minLen <= maxLen`: `vec = 0`, then the outer loop
    wp_steps
    wp_jump
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 a4) = BitVec.ofNat 64 a by
      rw [BitVec.truncate_eq_setWidth, h4]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega]
    iApply (outer_loop L a mx dq a0 a1 a3 a4 _ h3 h4 hmx hL haL ha (mx - mn) mn c 0
      (BitVec.zeroExtend 64 0#32) a2 (by omega) hac (by decide) h2
      (by rw [show mx - mn + 1 = mx + 1 - mn by omega]))
    iFrame
  · -- `minLen > maxLen` contradicts `hmn`
    exfalso
    simp only [AtomSep.conditionHolds_LE_subPState] at hbr
    rw [sle_ofNat32 mn mx (by omega) (by omega)] at hbr
    simp only [decide_eq_false_iff_not] at hbr
    omega

/-- **`BZ2_hbAssignCodes`, as compiled by clang -O2 for AArch64, computes the Oracle's codes.**
For every placement `pl` of the function's code atom (the 100 bytes of `.text.BZ2_hbAssignCodes`
in `huffman.o`) and every input the compressor can give it (`alphaSize ≤ 258`,
`minLen ≤ maxLen ≤ 20`, lengths below 256, both arrays at least `alphaSize` long, `code` and
`length` disjoint because they are separate `ptsTo` resources), a call that follows AAPCS64
returns to `x30` with the callee-saved registers and `sp` preserved, all other memory unchanged,
`length` unchanged, and `code` holding `(outerFold L a mn (mx + 1 - mn) (c, 0)).1`: the Oracle's
loops (`assignLoop`'s shape) run from the array's initial contents `c`. `AbiCallOk` is total:
the call does return. -/
theorem hbAssignCodes_refines (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {c L : Array Nat} (dq : Dfrac) (a mn mx : Nat)
    (ha : a ≤ 258) (hmn : mn ≤ mx) (hmx : mx ≤ 20)
    (hL : ∀ i < a, L[i]! < 256) (haL : a ≤ L.size) (hac : a ≤ c.size) :
    AbiCallOk onExit (pl.atomAddr bZ2_hbAssignCodesAtom.id)
      (CodeAtomLoaded bZ2_hbAssignCodesAtom pl) (hbAssignCodesSpec c L mn mx a dq).toAbiSpec :=
  liftFn_abiCallOk_decompiled_noRelocs bZ2_hbAssignCodesAtom hbAssignCodesMachCFG
    hbAssignCodesHints hbAssignCodesIR (hbAssignCodesSpec c L mn mx a dq) Entails.rfl
    hbAssignCodes_decompiled
    (hbAssignCodes_fnV2Ok onExit pl c L mn mx a dq ha hmn hmx hL haL hac)
    (hchkSpec := by dsimp only [hbAssignCodesSpec, CallSpec.fn5_void]; decide)

end Bzip2ProofLib.HbAssignCodes
