module

public import fn.BZ2_hbCreateDecodeTables.Model
public import Bzip2ProofLib.Atoms.Huffman
public import ProofLib.VDec.V2
import fn.BZ2_hbCreateDecodeTables.Arith
import ProofLib.IPM
public import fn.BZ2_hbCreateDecodeTables.Decomp

/-!
# `BZ2_hbCreateDecodeTables` blocks 14 to 18: `huffman.c:191-199`

* 14 (`0x1b8`): `x10 = limit + 4 minLen`, `x9 = base + 4 minLen + 4`, `w11 = maxLen - minLen + 1`,
  `w8 = vec = 0` (`huffman.c:191`);
* 15 (`0x1d4`, the loop of `huffman.c:193-197`): `ldp w13, w12, [x9, #-4]` (`base[i]`,
  `base[i+1]`), `vec += base[i+1] - base[i]`, `str vec - 1` to `limit[i]` (post-increment),
  `vec <<= 1`, until `w11` reaches 0; `limit_loop`;
* 16 (`0x1f8`): `cmp w4, w5; b.ge` (no `i` in `minLen + 1 .. maxLen`) to 19, else
  17 (`0x200`): `x8 = limit + 4 minLen`, `x10 = base + 4 minLen + 4`, `x9 = maxLen - minLen`;
  `from16`;
* 18 (`0x21c`, the loop of `huffman.c:198-199`): `base[i] = (limit[i-1] << 1) - base[i] + 2`;
  `final_loop`;
* then 19 (`0x23c`): restore `x19`..`x23`, `ret` (`huffman.c:200`), proved in `Machine.lean`
  (`ret19`).

Each lemma takes what happens at its exit as a hypothesis (round 0's loops without wands): block 16
for `limit_loop` and `from14`, block 19 for `final_loop` and `from16`.
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_hbCreateDecodeTables

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VDec.IR VDec.Lift VDec.V2
open Bzip2ProofLib.Atoms.Huffman Bzip2ProofLib.Decomp.BZ2_hbCreateDecodeTables

/-- The loop of `huffman.c:198-199` (block 18) for `i ..< i + r + 1`: `x8` walks `limit` from
`limit[i-1]`, `x10` walks `base` from `base[i]`, `x9` counts the iterations left. -/
theorem final_loop {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 : BitVec 64) (Lim : Array Int) (hLim : Lim.size = 23) (R : SepProp) :
    ∀ r i (b : Array Int), 1 ≤ i → i + r + 1 ≤ 23 → b.size = 23 →
      ((ptsTo a0 .full (intBytes Lim) ∗ ptsTo a1 .full (intBytes (baseFold Lim i (r + 1) b)) ∗
          R) ⊢
        wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 19 [] tailPost) →
      (ptsTo a0 .full (intBytes Lim) ∗ ptsTo a1 .full (intBytes b) ∗ R) ⊢
        wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 18
          [.i64 (a0 + BitVec.ofNat 64 (4 * (i - 1))), .i64 (a1 + BitVec.ofNat 64 (4 * i)),
           .i64 (BitVec.ofNat 64 (r + 1))] tailPost := by
  intro r
  induction r with
  | zero =>
    intro i b hi1 hir hb hk
    iStart as ⟨hlim, hbase, hR⟩
    iFocusRo hlim at 4 * (i - 1), 4 as [hl hlimBack]
    · rw [intBytes_length]; omega
    iFocus hbase at 4 * i, 4 as [hb hbaseBack]
    · rw [intBytes_length]; omega
    rw [intBytes_get Lim (i - 1) (by omega), intBytes_get b i (by omega)]
    wp_steps
    iApplyWand hlimBack hl as hlim
    rw [ofInt_baseStep]
    iSpecialize hbaseBack with (leBytes32 (BitVec.ofInt 32 ((Lim[i - 1]! + 1) * 2 - b[i]!)))
      %(leBytes32_length _) hb
    rw [intBytes_set b i _ (by omega)]
    wp_branch hbr
    · exfalso
      simp at hbr
    · have hf : baseFold Lim i (0 + 1) b = b.setIfInBounds i ((Lim[i - 1]! + 1) * 2 - b[i]!) :=
        rfl
      rw [hf] at hk
      iApply (hk)
      iFrame
  | succ r ih =>
    intro i b hi1 hir hb hk
    iStart as ⟨hlim, hbase, hR⟩
    iFocusRo hlim at 4 * (i - 1), 4 as [hl hlimBack]
    · rw [intBytes_length]; omega
    iFocus hbase at 4 * i, 4 as [hb hbaseBack]
    · rw [intBytes_length]; omega
    rw [intBytes_get Lim (i - 1) (by omega), intBytes_get b i (by omega)]
    wp_steps
    iApplyWand hlimBack hl as hlim
    rw [ofInt_baseStep]
    iSpecialize hbaseBack with (leBytes32 (BitVec.ofInt 32 ((Lim[i - 1]! + 1) * 2 - b[i]!)))
      %(leBytes32_length _) hb
    rw [intBytes_set b i _ (by omega)]
    wp_branch hbr
    · have hf : baseFold Lim i (r + 1 + 1) b =
          baseFold Lim (i + 1) (r + 1) (b.setIfInBounds i ((Lim[i - 1]! + 1) * 2 - b[i]!)) := by
        rw [baseFold_succ]; rfl
      rw [hf] at hk
      have h1 : 4 * (i - 1) + 4 = 4 * (i + 1 - 1) := by omega
      have h2 : 4 * i + 4 = 4 * (i + 1) := by omega
      rw [h1, h2, ofNat64_succ_sub_one]
      have hnext := ih (i + 1) (b.setIfInBounds i ((Lim[i - 1]! + 1) * 2 - b[i]!)) (by omega)
        (by omega) (by simp [hb]) hk
      iApply (hnext)
      iFrame
    · exfalso
      simp at hbr
      have := congrArg BitVec.toNat hbr
      simp only [BitVec.toNat_ofNat, Nat.reducePow] at this
      omega

/-- The loop of `huffman.c:193-197` (block 15) for `i ..< i + r + 1`: `x9` walks `base` from
`base[i+1]`, `x10` walks `limit` from `limit[i]`, `w8` is `vec`, `w11` counts the iterations
left. -/
theorem limit_loop {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a4 a5 : BitVec 64) (B : Array Int) (hB : B.size = 23) (R : SepProp) :
    ∀ r i (s : Array Int × Int) (x8 x11 : BitVec 64), i + r + 2 ≤ 23 → s.1.size = 23 →
      x8.setWidth 32 = BitVec.ofInt 32 s.2 → x11.setWidth 32 = BitVec.ofNat 32 (r + 1) →
      ((ptsTo a0 .full (intBytes (limitFold B i (r + 1) s).1) ∗ ptsTo a1 .full (intBytes B) ∗
          R) ⊢
        wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 16
          [.i64 a4, .i64 a5, .i64 a1, .i64 a0] tailPost) →
      (ptsTo a0 .full (intBytes s.1) ∗ ptsTo a1 .full (intBytes B) ∗ R) ⊢
        wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 15
          [.i64 (a1 + BitVec.ofNat 64 (4 * (i + 1))), .i64 x11, .i64 x8,
           .i64 (a0 + BitVec.ofNat 64 (4 * i)), .i64 a4, .i64 a5, .i64 a1, .i64 a0] tailPost := by
  intro r
  induction r with
  | zero =>
    intro i s x8 x11 hi hs h8 h11 hk
    iStart as ⟨hlim, hbase, hR⟩
    iFocusRo hbase at 4 * i, 8 as [hb hbaseBack]
    · rw [intBytes_length]; omega
    iFocus hlim at 4 * i, 4 as [hl hlimBack]
    · rw [intBytes_length]; omega
    rw [intBytes_get2 B i (by omega), intBytes_get s.1 i (by omega)]
    -- enter the block, `x9 - 4`; the address is normalised before the `ldp`
    wp_step
    wp_step
    wp_step
    rw [addr_back4]
    wp_steps
    simp only [word64_pair, trunc_append, trunc_append_shift, BitVec.truncate_eq_setWidth, h8,
      h11, ofInt_limitStore, ofInt_limitVec]
    iApplyWand hbaseBack hb as hbase
    iSpecialize hlimBack with (leBytes32 (BitVec.ofInt 32 (s.2 + (B[i + 1]! - B[i]!) - 1)))
      %(leBytes32_length _) hl
    rw [intBytes_set s.1 i _ (by omega)]
    wp_branch hbr
    · exfalso
      simp at hbr
    · have hf : limitFold B i (0 + 1) s = limitStep B s i := rfl
      rw [hf] at hk
      iApply (hk)
      iFrame
  | succ r ih =>
    intro i s x8 x11 hi hs h8 h11 hk
    iStart as ⟨hlim, hbase, hR⟩
    iFocusRo hbase at 4 * i, 8 as [hb hbaseBack]
    · rw [intBytes_length]; omega
    iFocus hlim at 4 * i, 4 as [hl hlimBack]
    · rw [intBytes_length]; omega
    rw [intBytes_get2 B i (by omega), intBytes_get s.1 i (by omega)]
    wp_step
    wp_step
    wp_step
    rw [addr_back4]
    wp_steps
    simp only [word64_pair, trunc_append, trunc_append_shift, BitVec.truncate_eq_setWidth, h8,
      h11, ofInt_limitStore, ofInt_limitVec]
    iApplyWand hbaseBack hb as hbase
    iSpecialize hlimBack with (leBytes32 (BitVec.ofInt 32 (s.2 + (B[i + 1]! - B[i]!) - 1)))
      %(leBytes32_length _) hl
    rw [intBytes_set s.1 i _ (by omega)]
    wp_branch hbr
    · have hf : limitFold B i (r + 1 + 1) s = limitFold B (i + 1) (r + 1) (limitStep B s i) := by
        rw [limitFold_succ]
      rw [hf] at hk
      rw [show 4 * (i + 1) + 4 = 4 * (i + 1 + 1) by omega, show 4 * i + 4 = 4 * (i + 1) by omega]
      have hnext := ih (i + 1)
        (s.1.setIfInBounds i (s.2 + (B[i + 1]! - B[i]!) - 1), (s.2 + (B[i + 1]! - B[i]!)) * 2)
        (BitVec.setWidth 64 (BitVec.ofInt 32 ((s.2 + (B[i + 1]! - B[i]!)) * 2)))
        (BitVec.setWidth 64 (BitVec.ofNat 32 (r + 1 + 1) - 1#32))
        (by omega) (by simp [hs]) (setWidth_zeroExtend _)
        ((setWidth_zeroExtend _).trans (ofNat32_succ_sub_one (r + 1))) hk
      iApply (hnext)
      iFrame
    · exfalso
      simp at hbr
      have := congrArg BitVec.toNat hbr
      simp only [BitVec.toNat_ofNat, Nat.reducePow] at this
      omega

/-- Block 14 (`huffman.c:191`, `vec = 0`), then the loop of `huffman.c:193-197` for
`minLen <= maxLen`: `limit` ends as `(limitFold B minLen (maxLen - minLen + 1) (Lim, 0)).1`. -/
theorem from14 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a4 a5 : BitVec 64) (mn mx : Nat)
    (h4 : a4.setWidth 32 = BitVec.ofNat 32 mn) (h5 : a5.setWidth 32 = BitVec.ofNat 32 mx)
    (hle : mn ≤ mx) (hmx : mx ≤ 21)
    (Lim B : Array Int) (hLim : Lim.size = 23) (hB : B.size = 23) (R : SepProp)
    (hk : (ptsTo a0 .full (intBytes (limitFold B mn (mx - mn + 1) (Lim, 0)).1) ∗
        ptsTo a1 .full (intBytes B) ∗ R) ⊢
      wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 16
        [.i64 a4, .i64 a5, .i64 a1, .i64 a0] tailPost) :
    (ptsTo a0 .full (intBytes Lim) ∗ ptsTo a1 .full (intBytes B) ∗ R) ⊢
      wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 14
        [.i64 a4, .i64 a5, .i64 a1, .i64 a0] tailPost := by
  iStart as ⟨hlim, hbase, hR⟩
  wp_steps
  rw [sbfiz2_ofNat a4 mn h4 (by omega)]
  simp only [BitVec.truncate_eq_setWidth, h4, h5]
  have e1 : BitVec.ofNat 64 (4 * mn) + a1 + 4#64 = a1 + BitVec.ofNat 64 (4 * (mn + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have e2 : BitVec.ofNat 32 mx - BitVec.ofNat 32 mn + 1#32 = BitVec.ofNat 32 (mx - mn + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  wp_jump
  rw [e1, e2]
  have hloop := limit_loop (onExit := onExit) (cfg := cfg) (allocaBase := allocaBase)
    (post := post) (tailPost := tailPost) a0 a1 a4 a5 B hB R (mx - mn) mn (Lim, 0)
    (BitVec.setWidth 64 0#32) (BitVec.setWidth 64 (BitVec.ofNat 32 (mx - mn + 1)))
    (by omega) hLim (by simp) (setWidth_zeroExtend _) hk
  iApply (hloop)
  iFrame

/-- Blocks 16 and 17, then the loop of `huffman.c:198-199`: `base` ends as
`baseFold Lim (minLen + 1) (maxLen - minLen) B`. -/
theorem from16 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a4 a5 : BitVec 64) (mn mx : Nat)
    (h4 : a4.setWidth 32 = BitVec.ofNat 32 mn) (h5 : a5.setWidth 32 = BitVec.ofNat 32 mx)
    (hmn : mn < 2 ^ 31) (hmx : mx ≤ 21)
    (Lim B : Array Int) (hLim : Lim.size = 23) (hB : B.size = 23) (R : SepProp)
    (hk : (ptsTo a0 .full (intBytes Lim) ∗
        ptsTo a1 .full (intBytes (baseFold Lim (mn + 1) (mx - mn) B)) ∗ R) ⊢
      wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 19 [] tailPost) :
    (ptsTo a0 .full (intBytes Lim) ∗ ptsTo a1 .full (intBytes B) ∗ R) ⊢
      wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 16
        [.i64 a4, .i64 a5, .i64 a1, .i64 a0] tailPost := by
  iStart as ⟨hlim, hbase, hR⟩
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, h4, h5]
  wp_branch hbr
  · -- `minLen >= maxLen`: no iteration
    have hge : mx ≤ mn := by
      simp only [AtomSep.conditionHolds_GE_subPState] at hbr
      rw [sle_ofNat32 mx mn (by omega) hmn] at hbr
      simpa using hbr
    have h0 : baseFold Lim (mn + 1) (mx - mn) B = B := by
      rw [show mx - mn = 0 by omega]; rfl
    rw [h0] at hk
    iApply (hk)
    iFrame
  · have hlt : mn < mx := by
      simp only [AtomSep.conditionHolds_GE_subPState] at hbr
      rw [sle_ofNat32 mx mn (by omega) hmn] at hbr
      simpa using hbr
    wp_steps
    rw [sbfiz2_ofNat a4 mn h4 hmn, sxtw_ofNat a4 mn h4 hmn, sxtw_ofNat a5 mx h5 (by omega)]
    wp_jump
    have e1 : BitVec.ofNat 64 (4 * mn) + a1 + 4#64 = a1 + BitVec.ofNat 64 (4 * (mn + 1)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have e2 : BitVec.ofNat 64 mx - BitVec.ofNat 64 mn = BitVec.ofNat 64 (mx - mn - 1 + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have e3 : a0 + BitVec.ofNat 64 (4 * mn) = a0 + BitVec.ofNat 64 (4 * (mn + 1 - 1)) := by
      rw [show 4 * (mn + 1 - 1) = 4 * mn by omega]
    rw [e1, e2, e3]
    have hk' : (ptsTo a0 .full (intBytes Lim) ∗
        ptsTo a1 .full (intBytes (baseFold Lim (mn + 1) (mx - mn - 1 + 1) B)) ∗ R) ⊢
        wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 19 [] tailPost := by
      rw [show mx - mn - 1 + 1 = mx - mn by omega]; exact hk
    have hloop := final_loop (onExit := onExit) (cfg := cfg) (allocaBase := allocaBase)
      (post := post) (tailPost := tailPost) a0 a1 Lim hLim R (mx - mn - 1) (mn + 1) B
      (by omega) (by omega) hB hk'
    iApply (hloop)
    iFrame

end Bzip2ProofLib.Fn.BZ2_hbCreateDecodeTables
