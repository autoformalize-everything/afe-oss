module

public import fn.mainGtU.First
public import fn.mainGtU.Arith
public import fn.mainGtU.Decomp
public import Bzip2ProofLib.Atoms.Blocksort
public import ProofLib.VDec.V2
public import ProofLib.ABI.V2
import ProofLib.IPM

/-!
# `mainGtU` blocks 13 to 29: the rounds of `blocksort.c:410-466`

At the top of a round (`0x124`) `x9` and `x10` hold `i1` and `i2` zero-extended, `w8` holds
`k + 8`, `x2`, `x3`, `x5` and `x4` are `block`, `quadrant`, `budget` and `nblock`. A round is eight
places `m = 0 .. 7` (`blocksort.c:411 + 6 m` to `416 + 6 m`), two blocks each:

* block `13 + 2 m`: `add w11, w9, #m; add w12, w10, #m` (`m > 0`), `ldrb` of `block[i1 + m]` and
  `block[i2 + m]`, `cmp; b.ne` to block 31;
* block `14 + 2 m`: `ldrh` of `quadrant[i1 + m]` and `quadrant[i2 + m]` (`[x3, w11, uxtw #1]`),
  `cmp; b.ne` to block 31.

Block 29 (`0x264`) ends the round: `i1 += 8`, `i2 += 8` brought back below `nblock`
(`blocksort.c:460-461`), `(*budget)--` loaded and stored (`blocksort.c:464`), `k -= 8`
(`blocksort.c:463`) and, while `k >= 0` (`blocksort.c:466`), back to block 13; else block 30
returns `False`.

* `place0` .. `place7`: one place each (`hne`: the bytes differ, `hneq`: the quadrant values do,
  `heq`: on to the next place);
* `round8`: a round, against `Model.cmpRound`;
* `end29`: block 29;
* `rounds_loop`: the loop, against `Model.roundsRun`, by induction on the rounds left.
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.mainGtU

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VDec.IR VDec.Lift VDec.V2
open Bzip2ProofLib.Atoms.Blocksort Bzip2ProofLib.Decomp.mainGtU

/-- Place 0 of a round, blocks 13 (`0x124`) and 14: `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)
return (c1 > c2); s1 = quadrant[i1]; s2 = quadrant[i2]; if (s1 != s2) return (s1 > s2);`
(`blocksort.c:412-415`) with `i1 = i + 0`, `i2 = j + 0`. -/
theorem place0 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a2 a3 a4 a5 w8 : BitVec 64) (B : List (BitVec 8)) (Q : List (BitVec 16)) (dqB dqQ : Dfrac)
    (i j : Nat) (hiB : i < B.length) (hjB : j < B.length) (hiQ : i < Q.length)
    (hjQ : j < Q.length) (hi32 : i < 2 ^ 32) (hj32 : j < 2 ^ 32) (R : SepProp)
    (hne : bAt B i ≠ bAt B j → (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      post [.i64 (boolRet (decide (bAt B j < bAt B i)))])
    (hneq : bAt B i = bAt B j → qAt Q i ≠ qAt Q j → (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      post [.i64 (boolRet (decide (qAt Q j < qAt Q i)))])
    (heq : bAt B i = bAt B j → qAt Q i = qAt Q j → (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 15
        [.i64 (BitVec.ofNat 64 i), .i64 (BitVec.ofNat 64 j), .i64 a2, .i64 a3, .i64 a5, .i64 a4, .i64 w8] tailPost) :
    (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 13
        [.i64 (BitVec.ofNat 64 i), .i64 (BitVec.ofNat 64 j), .i64 a2, .i64 a3, .i64 a5, .i64 a4, .i64 w8] tailPost := by
  have hxi := bAt_lt B (i)
  have hxj := bAt_lt B (j)
  have hyi := qAt_lt Q (i)
  have hyj := qAt_lt Q (j)
  iStart as ⟨hB, hQ, hR⟩
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_ofNat32 i hi32]
  iFocusRo hB at i, 1 as [hb1 hBack]
  wp_step
  iApplyWand hBack hb1 as hB
  rw [byte_at B (i) hiB]
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_ofNat32 j hj32]
  iFocusRo hB at j, 1 as [hb2 hBack]
  wp_step
  iApplyWand hBack hb2 as hB
  rw [byte_at B (j) hjB]
  wp_steps
  wp_branch hbr
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have hne' : bAt B i ≠ bAt B j := by simpa using hbr
    iApply (ret31n (bAt B i) (bAt B j) (by omega) (by omega) _ (hne hne'))
    iFrame
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have heq' : bAt B i = bAt B j := by simpa using hbr
    wp_steps
    simp only [zext_ofNat32 i hi32, zext_ofNat32 j hj32]
    rw [shl1_ofNat64 i]
    iFocusRo hQ at 2 * (i), 2 as [hq1 hBack]
    · rw [qBytes_length]; omega
    rw [qBytes_get Q (i) hiQ]
    wp_step
    iApplyWand hBack hq1 as hQ
    rw [quad_at Q (i) hiQ]
    wp_steps
    rw [shl1_ofNat64 j]
    iFocusRo hQ at 2 * (j), 2 as [hq2 hBack]
    · rw [qBytes_length]; omega
    rw [qBytes_get Q (j) hjQ]
    wp_step
    iApplyWand hBack hq2 as hQ
    rw [quad_at Q (j) hjQ]
    wp_steps
    wp_branch hbr2
    · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr2
      have hne2 : qAt Q i ≠ qAt Q j := by simpa using hbr2
      iApply (ret31n (qAt Q i) (qAt Q j) (by omega) (by omega) _ (hneq heq' hne2))
      iFrame
    · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr2
      have heq2 : qAt Q i = qAt Q j := by simpa using hbr2
      iApply (heq heq' heq2)
      iFrame

/-- Place 1 of a round, blocks 15 (`0x14c`) and 16: `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)
return (c1 > c2); s1 = quadrant[i1]; s2 = quadrant[i2]; if (s1 != s2) return (s1 > s2);`
(`blocksort.c:418-421`) with `i1 = i + 1`, `i2 = j + 1`. -/
theorem place1 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a2 a3 a4 a5 w8 : BitVec 64) (B : List (BitVec 8)) (Q : List (BitVec 16)) (dqB dqQ : Dfrac)
    (i j : Nat) (hiB : i + 1 < B.length) (hjB : j + 1 < B.length) (hiQ : i + 1 < Q.length)
    (hjQ : j + 1 < Q.length) (hi32 : i + 1 < 2 ^ 32) (hj32 : j + 1 < 2 ^ 32) (R : SepProp)
    (hne : bAt B (i + 1) ≠ bAt B (j + 1) → (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      post [.i64 (boolRet (decide (bAt B (j + 1) < bAt B (i + 1))))])
    (hneq : bAt B (i + 1) = bAt B (j + 1) → qAt Q (i + 1) ≠ qAt Q (j + 1) → (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      post [.i64 (boolRet (decide (qAt Q (j + 1) < qAt Q (i + 1))))])
    (heq : bAt B (i + 1) = bAt B (j + 1) → qAt Q (i + 1) = qAt Q (j + 1) → (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 17
        [.i64 (BitVec.ofNat 64 i), .i64 (BitVec.ofNat 64 j), .i64 a2, .i64 a3, .i64 a5, .i64 a4, .i64 w8] tailPost) :
    (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 15
        [.i64 (BitVec.ofNat 64 i), .i64 (BitVec.ofNat 64 j), .i64 a2, .i64 a3, .i64 a5, .i64 a4, .i64 w8] tailPost := by
  have hxi := bAt_lt B (i + 1)
  have hxj := bAt_lt B (j + 1)
  have hyi := qAt_lt Q (i + 1)
  have hyj := qAt_lt Q (j + 1)
  iStart as ⟨hB, hQ, hR⟩
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_add32 i 1 hi32, zext_add32 j 1 hj32]
  iFocusRo hB at i + 1, 1 as [hb1 hBack]
  wp_step
  iApplyWand hBack hb1 as hB
  rw [byte_at B (i + 1) hiB]
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_add32 i 1 hi32, zext_add32 j 1 hj32]
  iFocusRo hB at j + 1, 1 as [hb2 hBack]
  wp_step
  iApplyWand hBack hb2 as hB
  rw [byte_at B (j + 1) hjB]
  wp_steps
  wp_branch hbr
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have hne' : bAt B (i + 1) ≠ bAt B (j + 1) := by simpa using hbr
    iApply (ret31n (bAt B (i + 1)) (bAt B (j + 1)) (by omega) (by omega) _ (hne hne'))
    iFrame
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have heq' : bAt B (i + 1) = bAt B (j + 1) := by simpa using hbr
    wp_steps
    simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_add32 i 1 hi32, zext_add32 j 1 hj32, zext_ofNat32 (i + 1) hi32, zext_ofNat32 (j + 1) hj32, shl1_ofNat64]
    iFocusRo hQ at 2 * (i + 1), 2 as [hq1 hBack]
    · rw [qBytes_length]; omega
    rw [qBytes_get Q (i + 1) hiQ]
    wp_step
    iApplyWand hBack hq1 as hQ
    rw [quad_at Q (i + 1) hiQ]
    wp_steps
    simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_add32 i 1 hi32, zext_add32 j 1 hj32, zext_ofNat32 (i + 1) hi32, zext_ofNat32 (j + 1) hj32, shl1_ofNat64]
    iFocusRo hQ at 2 * (j + 1), 2 as [hq2 hBack]
    · rw [qBytes_length]; omega
    rw [qBytes_get Q (j + 1) hjQ]
    wp_step
    iApplyWand hBack hq2 as hQ
    rw [quad_at Q (j + 1) hjQ]
    wp_steps
    wp_branch hbr2
    · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr2
      have hne2 : qAt Q (i + 1) ≠ qAt Q (j + 1) := by simpa using hbr2
      iApply (ret31n (qAt Q (i + 1)) (qAt Q (j + 1)) (by omega) (by omega) _ (hneq heq' hne2))
      iFrame
    · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr2
      have heq2 : qAt Q (i + 1) = qAt Q (j + 1) := by simpa using hbr2
      iApply (heq heq' heq2)
      iFrame

/-- Place 2 of a round, blocks 17 (`0x174`) and 18: `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)
return (c1 > c2); s1 = quadrant[i1]; s2 = quadrant[i2]; if (s1 != s2) return (s1 > s2);`
(`blocksort.c:424-427`) with `i1 = i + 2`, `i2 = j + 2`. -/
theorem place2 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a2 a3 a4 a5 w8 : BitVec 64) (B : List (BitVec 8)) (Q : List (BitVec 16)) (dqB dqQ : Dfrac)
    (i j : Nat) (hiB : i + 2 < B.length) (hjB : j + 2 < B.length) (hiQ : i + 2 < Q.length)
    (hjQ : j + 2 < Q.length) (hi32 : i + 2 < 2 ^ 32) (hj32 : j + 2 < 2 ^ 32) (R : SepProp)
    (hne : bAt B (i + 2) ≠ bAt B (j + 2) → (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      post [.i64 (boolRet (decide (bAt B (j + 2) < bAt B (i + 2))))])
    (hneq : bAt B (i + 2) = bAt B (j + 2) → qAt Q (i + 2) ≠ qAt Q (j + 2) → (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      post [.i64 (boolRet (decide (qAt Q (j + 2) < qAt Q (i + 2))))])
    (heq : bAt B (i + 2) = bAt B (j + 2) → qAt Q (i + 2) = qAt Q (j + 2) → (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 19
        [.i64 (BitVec.ofNat 64 i), .i64 (BitVec.ofNat 64 j), .i64 a2, .i64 a3, .i64 a5, .i64 a4, .i64 w8] tailPost) :
    (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 17
        [.i64 (BitVec.ofNat 64 i), .i64 (BitVec.ofNat 64 j), .i64 a2, .i64 a3, .i64 a5, .i64 a4, .i64 w8] tailPost := by
  have hxi := bAt_lt B (i + 2)
  have hxj := bAt_lt B (j + 2)
  have hyi := qAt_lt Q (i + 2)
  have hyj := qAt_lt Q (j + 2)
  iStart as ⟨hB, hQ, hR⟩
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_add32 i 2 hi32, zext_add32 j 2 hj32]
  iFocusRo hB at i + 2, 1 as [hb1 hBack]
  wp_step
  iApplyWand hBack hb1 as hB
  rw [byte_at B (i + 2) hiB]
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_add32 i 2 hi32, zext_add32 j 2 hj32]
  iFocusRo hB at j + 2, 1 as [hb2 hBack]
  wp_step
  iApplyWand hBack hb2 as hB
  rw [byte_at B (j + 2) hjB]
  wp_steps
  wp_branch hbr
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have hne' : bAt B (i + 2) ≠ bAt B (j + 2) := by simpa using hbr
    iApply (ret31n (bAt B (i + 2)) (bAt B (j + 2)) (by omega) (by omega) _ (hne hne'))
    iFrame
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have heq' : bAt B (i + 2) = bAt B (j + 2) := by simpa using hbr
    wp_steps
    simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_add32 i 2 hi32, zext_add32 j 2 hj32, zext_ofNat32 (i + 2) hi32, zext_ofNat32 (j + 2) hj32, shl1_ofNat64]
    iFocusRo hQ at 2 * (i + 2), 2 as [hq1 hBack]
    · rw [qBytes_length]; omega
    rw [qBytes_get Q (i + 2) hiQ]
    wp_step
    iApplyWand hBack hq1 as hQ
    rw [quad_at Q (i + 2) hiQ]
    wp_steps
    simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_add32 i 2 hi32, zext_add32 j 2 hj32, zext_ofNat32 (i + 2) hi32, zext_ofNat32 (j + 2) hj32, shl1_ofNat64]
    iFocusRo hQ at 2 * (j + 2), 2 as [hq2 hBack]
    · rw [qBytes_length]; omega
    rw [qBytes_get Q (j + 2) hjQ]
    wp_step
    iApplyWand hBack hq2 as hQ
    rw [quad_at Q (j + 2) hjQ]
    wp_steps
    wp_branch hbr2
    · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr2
      have hne2 : qAt Q (i + 2) ≠ qAt Q (j + 2) := by simpa using hbr2
      iApply (ret31n (qAt Q (i + 2)) (qAt Q (j + 2)) (by omega) (by omega) _ (hneq heq' hne2))
      iFrame
    · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr2
      have heq2 : qAt Q (i + 2) = qAt Q (j + 2) := by simpa using hbr2
      iApply (heq heq' heq2)
      iFrame

/-- Place 3 of a round, blocks 19 (`0x19c`) and 20: `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)
return (c1 > c2); s1 = quadrant[i1]; s2 = quadrant[i2]; if (s1 != s2) return (s1 > s2);`
(`blocksort.c:430-433`) with `i1 = i + 3`, `i2 = j + 3`. -/
theorem place3 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a2 a3 a4 a5 w8 : BitVec 64) (B : List (BitVec 8)) (Q : List (BitVec 16)) (dqB dqQ : Dfrac)
    (i j : Nat) (hiB : i + 3 < B.length) (hjB : j + 3 < B.length) (hiQ : i + 3 < Q.length)
    (hjQ : j + 3 < Q.length) (hi32 : i + 3 < 2 ^ 32) (hj32 : j + 3 < 2 ^ 32) (R : SepProp)
    (hne : bAt B (i + 3) ≠ bAt B (j + 3) → (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      post [.i64 (boolRet (decide (bAt B (j + 3) < bAt B (i + 3))))])
    (hneq : bAt B (i + 3) = bAt B (j + 3) → qAt Q (i + 3) ≠ qAt Q (j + 3) → (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      post [.i64 (boolRet (decide (qAt Q (j + 3) < qAt Q (i + 3))))])
    (heq : bAt B (i + 3) = bAt B (j + 3) → qAt Q (i + 3) = qAt Q (j + 3) → (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 21
        [.i64 (BitVec.ofNat 64 i), .i64 (BitVec.ofNat 64 j), .i64 a2, .i64 a3, .i64 a5, .i64 a4, .i64 w8] tailPost) :
    (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 19
        [.i64 (BitVec.ofNat 64 i), .i64 (BitVec.ofNat 64 j), .i64 a2, .i64 a3, .i64 a5, .i64 a4, .i64 w8] tailPost := by
  have hxi := bAt_lt B (i + 3)
  have hxj := bAt_lt B (j + 3)
  have hyi := qAt_lt Q (i + 3)
  have hyj := qAt_lt Q (j + 3)
  iStart as ⟨hB, hQ, hR⟩
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_add32 i 3 hi32, zext_add32 j 3 hj32]
  iFocusRo hB at i + 3, 1 as [hb1 hBack]
  wp_step
  iApplyWand hBack hb1 as hB
  rw [byte_at B (i + 3) hiB]
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_add32 i 3 hi32, zext_add32 j 3 hj32]
  iFocusRo hB at j + 3, 1 as [hb2 hBack]
  wp_step
  iApplyWand hBack hb2 as hB
  rw [byte_at B (j + 3) hjB]
  wp_steps
  wp_branch hbr
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have hne' : bAt B (i + 3) ≠ bAt B (j + 3) := by simpa using hbr
    iApply (ret31n (bAt B (i + 3)) (bAt B (j + 3)) (by omega) (by omega) _ (hne hne'))
    iFrame
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have heq' : bAt B (i + 3) = bAt B (j + 3) := by simpa using hbr
    wp_steps
    simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_add32 i 3 hi32, zext_add32 j 3 hj32, zext_ofNat32 (i + 3) hi32, zext_ofNat32 (j + 3) hj32, shl1_ofNat64]
    iFocusRo hQ at 2 * (i + 3), 2 as [hq1 hBack]
    · rw [qBytes_length]; omega
    rw [qBytes_get Q (i + 3) hiQ]
    wp_step
    iApplyWand hBack hq1 as hQ
    rw [quad_at Q (i + 3) hiQ]
    wp_steps
    simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_add32 i 3 hi32, zext_add32 j 3 hj32, zext_ofNat32 (i + 3) hi32, zext_ofNat32 (j + 3) hj32, shl1_ofNat64]
    iFocusRo hQ at 2 * (j + 3), 2 as [hq2 hBack]
    · rw [qBytes_length]; omega
    rw [qBytes_get Q (j + 3) hjQ]
    wp_step
    iApplyWand hBack hq2 as hQ
    rw [quad_at Q (j + 3) hjQ]
    wp_steps
    wp_branch hbr2
    · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr2
      have hne2 : qAt Q (i + 3) ≠ qAt Q (j + 3) := by simpa using hbr2
      iApply (ret31n (qAt Q (i + 3)) (qAt Q (j + 3)) (by omega) (by omega) _ (hneq heq' hne2))
      iFrame
    · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr2
      have heq2 : qAt Q (i + 3) = qAt Q (j + 3) := by simpa using hbr2
      iApply (heq heq' heq2)
      iFrame

/-- Place 4 of a round, blocks 21 (`0x1c4`) and 22: `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)
return (c1 > c2); s1 = quadrant[i1]; s2 = quadrant[i2]; if (s1 != s2) return (s1 > s2);`
(`blocksort.c:436-439`) with `i1 = i + 4`, `i2 = j + 4`. -/
theorem place4 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a2 a3 a4 a5 w8 : BitVec 64) (B : List (BitVec 8)) (Q : List (BitVec 16)) (dqB dqQ : Dfrac)
    (i j : Nat) (hiB : i + 4 < B.length) (hjB : j + 4 < B.length) (hiQ : i + 4 < Q.length)
    (hjQ : j + 4 < Q.length) (hi32 : i + 4 < 2 ^ 32) (hj32 : j + 4 < 2 ^ 32) (R : SepProp)
    (hne : bAt B (i + 4) ≠ bAt B (j + 4) → (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      post [.i64 (boolRet (decide (bAt B (j + 4) < bAt B (i + 4))))])
    (hneq : bAt B (i + 4) = bAt B (j + 4) → qAt Q (i + 4) ≠ qAt Q (j + 4) → (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      post [.i64 (boolRet (decide (qAt Q (j + 4) < qAt Q (i + 4))))])
    (heq : bAt B (i + 4) = bAt B (j + 4) → qAt Q (i + 4) = qAt Q (j + 4) → (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 23
        [.i64 (BitVec.ofNat 64 i), .i64 (BitVec.ofNat 64 j), .i64 a2, .i64 a3, .i64 a5, .i64 a4, .i64 w8] tailPost) :
    (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 21
        [.i64 (BitVec.ofNat 64 i), .i64 (BitVec.ofNat 64 j), .i64 a2, .i64 a3, .i64 a5, .i64 a4, .i64 w8] tailPost := by
  have hxi := bAt_lt B (i + 4)
  have hxj := bAt_lt B (j + 4)
  have hyi := qAt_lt Q (i + 4)
  have hyj := qAt_lt Q (j + 4)
  iStart as ⟨hB, hQ, hR⟩
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_add32 i 4 hi32, zext_add32 j 4 hj32]
  iFocusRo hB at i + 4, 1 as [hb1 hBack]
  wp_step
  iApplyWand hBack hb1 as hB
  rw [byte_at B (i + 4) hiB]
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_add32 i 4 hi32, zext_add32 j 4 hj32]
  iFocusRo hB at j + 4, 1 as [hb2 hBack]
  wp_step
  iApplyWand hBack hb2 as hB
  rw [byte_at B (j + 4) hjB]
  wp_steps
  wp_branch hbr
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have hne' : bAt B (i + 4) ≠ bAt B (j + 4) := by simpa using hbr
    iApply (ret31n (bAt B (i + 4)) (bAt B (j + 4)) (by omega) (by omega) _ (hne hne'))
    iFrame
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have heq' : bAt B (i + 4) = bAt B (j + 4) := by simpa using hbr
    wp_steps
    simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_add32 i 4 hi32, zext_add32 j 4 hj32, zext_ofNat32 (i + 4) hi32, zext_ofNat32 (j + 4) hj32, shl1_ofNat64]
    iFocusRo hQ at 2 * (i + 4), 2 as [hq1 hBack]
    · rw [qBytes_length]; omega
    rw [qBytes_get Q (i + 4) hiQ]
    wp_step
    iApplyWand hBack hq1 as hQ
    rw [quad_at Q (i + 4) hiQ]
    wp_steps
    simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_add32 i 4 hi32, zext_add32 j 4 hj32, zext_ofNat32 (i + 4) hi32, zext_ofNat32 (j + 4) hj32, shl1_ofNat64]
    iFocusRo hQ at 2 * (j + 4), 2 as [hq2 hBack]
    · rw [qBytes_length]; omega
    rw [qBytes_get Q (j + 4) hjQ]
    wp_step
    iApplyWand hBack hq2 as hQ
    rw [quad_at Q (j + 4) hjQ]
    wp_steps
    wp_branch hbr2
    · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr2
      have hne2 : qAt Q (i + 4) ≠ qAt Q (j + 4) := by simpa using hbr2
      iApply (ret31n (qAt Q (i + 4)) (qAt Q (j + 4)) (by omega) (by omega) _ (hneq heq' hne2))
      iFrame
    · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr2
      have heq2 : qAt Q (i + 4) = qAt Q (j + 4) := by simpa using hbr2
      iApply (heq heq' heq2)
      iFrame

/-- Place 5 of a round, blocks 23 (`0x1ec`) and 24: `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)
return (c1 > c2); s1 = quadrant[i1]; s2 = quadrant[i2]; if (s1 != s2) return (s1 > s2);`
(`blocksort.c:442-445`) with `i1 = i + 5`, `i2 = j + 5`. -/
theorem place5 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a2 a3 a4 a5 w8 : BitVec 64) (B : List (BitVec 8)) (Q : List (BitVec 16)) (dqB dqQ : Dfrac)
    (i j : Nat) (hiB : i + 5 < B.length) (hjB : j + 5 < B.length) (hiQ : i + 5 < Q.length)
    (hjQ : j + 5 < Q.length) (hi32 : i + 5 < 2 ^ 32) (hj32 : j + 5 < 2 ^ 32) (R : SepProp)
    (hne : bAt B (i + 5) ≠ bAt B (j + 5) → (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      post [.i64 (boolRet (decide (bAt B (j + 5) < bAt B (i + 5))))])
    (hneq : bAt B (i + 5) = bAt B (j + 5) → qAt Q (i + 5) ≠ qAt Q (j + 5) → (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      post [.i64 (boolRet (decide (qAt Q (j + 5) < qAt Q (i + 5))))])
    (heq : bAt B (i + 5) = bAt B (j + 5) → qAt Q (i + 5) = qAt Q (j + 5) → (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 25
        [.i64 (BitVec.ofNat 64 i), .i64 (BitVec.ofNat 64 j), .i64 a2, .i64 a3, .i64 a5, .i64 a4, .i64 w8] tailPost) :
    (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 23
        [.i64 (BitVec.ofNat 64 i), .i64 (BitVec.ofNat 64 j), .i64 a2, .i64 a3, .i64 a5, .i64 a4, .i64 w8] tailPost := by
  have hxi := bAt_lt B (i + 5)
  have hxj := bAt_lt B (j + 5)
  have hyi := qAt_lt Q (i + 5)
  have hyj := qAt_lt Q (j + 5)
  iStart as ⟨hB, hQ, hR⟩
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_add32 i 5 hi32, zext_add32 j 5 hj32]
  iFocusRo hB at i + 5, 1 as [hb1 hBack]
  wp_step
  iApplyWand hBack hb1 as hB
  rw [byte_at B (i + 5) hiB]
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_add32 i 5 hi32, zext_add32 j 5 hj32]
  iFocusRo hB at j + 5, 1 as [hb2 hBack]
  wp_step
  iApplyWand hBack hb2 as hB
  rw [byte_at B (j + 5) hjB]
  wp_steps
  wp_branch hbr
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have hne' : bAt B (i + 5) ≠ bAt B (j + 5) := by simpa using hbr
    iApply (ret31n (bAt B (i + 5)) (bAt B (j + 5)) (by omega) (by omega) _ (hne hne'))
    iFrame
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have heq' : bAt B (i + 5) = bAt B (j + 5) := by simpa using hbr
    wp_steps
    simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_add32 i 5 hi32, zext_add32 j 5 hj32, zext_ofNat32 (i + 5) hi32, zext_ofNat32 (j + 5) hj32, shl1_ofNat64]
    iFocusRo hQ at 2 * (i + 5), 2 as [hq1 hBack]
    · rw [qBytes_length]; omega
    rw [qBytes_get Q (i + 5) hiQ]
    wp_step
    iApplyWand hBack hq1 as hQ
    rw [quad_at Q (i + 5) hiQ]
    wp_steps
    simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_add32 i 5 hi32, zext_add32 j 5 hj32, zext_ofNat32 (i + 5) hi32, zext_ofNat32 (j + 5) hj32, shl1_ofNat64]
    iFocusRo hQ at 2 * (j + 5), 2 as [hq2 hBack]
    · rw [qBytes_length]; omega
    rw [qBytes_get Q (j + 5) hjQ]
    wp_step
    iApplyWand hBack hq2 as hQ
    rw [quad_at Q (j + 5) hjQ]
    wp_steps
    wp_branch hbr2
    · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr2
      have hne2 : qAt Q (i + 5) ≠ qAt Q (j + 5) := by simpa using hbr2
      iApply (ret31n (qAt Q (i + 5)) (qAt Q (j + 5)) (by omega) (by omega) _ (hneq heq' hne2))
      iFrame
    · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr2
      have heq2 : qAt Q (i + 5) = qAt Q (j + 5) := by simpa using hbr2
      iApply (heq heq' heq2)
      iFrame

/-- Place 6 of a round, blocks 25 (`0x214`) and 26: `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)
return (c1 > c2); s1 = quadrant[i1]; s2 = quadrant[i2]; if (s1 != s2) return (s1 > s2);`
(`blocksort.c:448-451`) with `i1 = i + 6`, `i2 = j + 6`. -/
theorem place6 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a2 a3 a4 a5 w8 : BitVec 64) (B : List (BitVec 8)) (Q : List (BitVec 16)) (dqB dqQ : Dfrac)
    (i j : Nat) (hiB : i + 6 < B.length) (hjB : j + 6 < B.length) (hiQ : i + 6 < Q.length)
    (hjQ : j + 6 < Q.length) (hi32 : i + 6 < 2 ^ 32) (hj32 : j + 6 < 2 ^ 32) (R : SepProp)
    (hne : bAt B (i + 6) ≠ bAt B (j + 6) → (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      post [.i64 (boolRet (decide (bAt B (j + 6) < bAt B (i + 6))))])
    (hneq : bAt B (i + 6) = bAt B (j + 6) → qAt Q (i + 6) ≠ qAt Q (j + 6) → (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      post [.i64 (boolRet (decide (qAt Q (j + 6) < qAt Q (i + 6))))])
    (heq : bAt B (i + 6) = bAt B (j + 6) → qAt Q (i + 6) = qAt Q (j + 6) → (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 27
        [.i64 (BitVec.ofNat 64 i), .i64 (BitVec.ofNat 64 j), .i64 a2, .i64 a3, .i64 a5, .i64 a4, .i64 w8] tailPost) :
    (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 25
        [.i64 (BitVec.ofNat 64 i), .i64 (BitVec.ofNat 64 j), .i64 a2, .i64 a3, .i64 a5, .i64 a4, .i64 w8] tailPost := by
  have hxi := bAt_lt B (i + 6)
  have hxj := bAt_lt B (j + 6)
  have hyi := qAt_lt Q (i + 6)
  have hyj := qAt_lt Q (j + 6)
  iStart as ⟨hB, hQ, hR⟩
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_add32 i 6 hi32, zext_add32 j 6 hj32]
  iFocusRo hB at i + 6, 1 as [hb1 hBack]
  wp_step
  iApplyWand hBack hb1 as hB
  rw [byte_at B (i + 6) hiB]
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_add32 i 6 hi32, zext_add32 j 6 hj32]
  iFocusRo hB at j + 6, 1 as [hb2 hBack]
  wp_step
  iApplyWand hBack hb2 as hB
  rw [byte_at B (j + 6) hjB]
  wp_steps
  wp_branch hbr
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have hne' : bAt B (i + 6) ≠ bAt B (j + 6) := by simpa using hbr
    iApply (ret31n (bAt B (i + 6)) (bAt B (j + 6)) (by omega) (by omega) _ (hne hne'))
    iFrame
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have heq' : bAt B (i + 6) = bAt B (j + 6) := by simpa using hbr
    wp_steps
    simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_add32 i 6 hi32, zext_add32 j 6 hj32, zext_ofNat32 (i + 6) hi32, zext_ofNat32 (j + 6) hj32, shl1_ofNat64]
    iFocusRo hQ at 2 * (i + 6), 2 as [hq1 hBack]
    · rw [qBytes_length]; omega
    rw [qBytes_get Q (i + 6) hiQ]
    wp_step
    iApplyWand hBack hq1 as hQ
    rw [quad_at Q (i + 6) hiQ]
    wp_steps
    simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_add32 i 6 hi32, zext_add32 j 6 hj32, zext_ofNat32 (i + 6) hi32, zext_ofNat32 (j + 6) hj32, shl1_ofNat64]
    iFocusRo hQ at 2 * (j + 6), 2 as [hq2 hBack]
    · rw [qBytes_length]; omega
    rw [qBytes_get Q (j + 6) hjQ]
    wp_step
    iApplyWand hBack hq2 as hQ
    rw [quad_at Q (j + 6) hjQ]
    wp_steps
    wp_branch hbr2
    · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr2
      have hne2 : qAt Q (i + 6) ≠ qAt Q (j + 6) := by simpa using hbr2
      iApply (ret31n (qAt Q (i + 6)) (qAt Q (j + 6)) (by omega) (by omega) _ (hneq heq' hne2))
      iFrame
    · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr2
      have heq2 : qAt Q (i + 6) = qAt Q (j + 6) := by simpa using hbr2
      iApply (heq heq' heq2)
      iFrame

/-- Place 7 of a round, blocks 27 (`0x23c`) and 28: `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)
return (c1 > c2); s1 = quadrant[i1]; s2 = quadrant[i2]; if (s1 != s2) return (s1 > s2);`
(`blocksort.c:454-457`) with `i1 = i + 7`, `i2 = j + 7`. -/
theorem place7 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a2 a3 a4 a5 w8 : BitVec 64) (B : List (BitVec 8)) (Q : List (BitVec 16)) (dqB dqQ : Dfrac)
    (i j : Nat) (hiB : i + 7 < B.length) (hjB : j + 7 < B.length) (hiQ : i + 7 < Q.length)
    (hjQ : j + 7 < Q.length) (hi32 : i + 7 < 2 ^ 32) (hj32 : j + 7 < 2 ^ 32) (R : SepProp)
    (hne : bAt B (i + 7) ≠ bAt B (j + 7) → (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      post [.i64 (boolRet (decide (bAt B (j + 7) < bAt B (i + 7))))])
    (hneq : bAt B (i + 7) = bAt B (j + 7) → qAt Q (i + 7) ≠ qAt Q (j + 7) → (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      post [.i64 (boolRet (decide (qAt Q (j + 7) < qAt Q (i + 7))))])
    (heq : bAt B (i + 7) = bAt B (j + 7) → qAt Q (i + 7) = qAt Q (j + 7) → (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 29
        [.i64 (BitVec.ofNat 64 i), .i64 (BitVec.ofNat 64 j), .i64 a5, .i64 a4, .i64 w8, .i64 a2, .i64 a3] tailPost) :
    (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 27
        [.i64 (BitVec.ofNat 64 i), .i64 (BitVec.ofNat 64 j), .i64 a2, .i64 a3, .i64 a5, .i64 a4, .i64 w8] tailPost := by
  have hxi := bAt_lt B (i + 7)
  have hxj := bAt_lt B (j + 7)
  have hyi := qAt_lt Q (i + 7)
  have hyj := qAt_lt Q (j + 7)
  iStart as ⟨hB, hQ, hR⟩
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_add32 i 7 hi32, zext_add32 j 7 hj32]
  iFocusRo hB at i + 7, 1 as [hb1 hBack]
  wp_step
  iApplyWand hBack hb1 as hB
  rw [byte_at B (i + 7) hiB]
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_add32 i 7 hi32, zext_add32 j 7 hj32]
  iFocusRo hB at j + 7, 1 as [hb2 hBack]
  wp_step
  iApplyWand hBack hb2 as hB
  rw [byte_at B (j + 7) hjB]
  wp_steps
  wp_branch hbr
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have hne' : bAt B (i + 7) ≠ bAt B (j + 7) := by simpa using hbr
    iApply (ret31n (bAt B (i + 7)) (bAt B (j + 7)) (by omega) (by omega) _ (hne hne'))
    iFrame
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have heq' : bAt B (i + 7) = bAt B (j + 7) := by simpa using hbr
    wp_steps
    simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_add32 i 7 hi32, zext_add32 j 7 hj32, zext_ofNat32 (i + 7) hi32, zext_ofNat32 (j + 7) hj32, shl1_ofNat64]
    iFocusRo hQ at 2 * (i + 7), 2 as [hq1 hBack]
    · rw [qBytes_length]; omega
    rw [qBytes_get Q (i + 7) hiQ]
    wp_step
    iApplyWand hBack hq1 as hQ
    rw [quad_at Q (i + 7) hiQ]
    wp_steps
    simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, zext_add32 i 7 hi32, zext_add32 j 7 hj32, zext_ofNat32 (i + 7) hi32, zext_ofNat32 (j + 7) hj32, shl1_ofNat64]
    iFocusRo hQ at 2 * (j + 7), 2 as [hq2 hBack]
    · rw [qBytes_length]; omega
    rw [qBytes_get Q (j + 7) hjQ]
    wp_step
    iApplyWand hBack hq2 as hQ
    rw [quad_at Q (j + 7) hjQ]
    wp_steps
    wp_branch hbr2
    · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr2
      have hne2 : qAt Q (i + 7) ≠ qAt Q (j + 7) := by simpa using hbr2
      iApply (ret31n (qAt Q (i + 7)) (qAt Q (j + 7)) (by omega) (by omega) _ (hneq heq' hne2))
      iFrame
    · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr2
      have heq2 : qAt Q (i + 7) = qAt Q (j + 7) := by simpa using hbr2
      iApply (heq heq' heq2)
      iFrame

/-- Blocks 13 to 28: a round (`blocksort.c:411-458`, before the places move on). If a byte or a
quadrant value differs, `cmpRound` has the answer and the call returns it (`hsome`); if none does,
block 29 follows (`hnone`). -/
theorem round8 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a2 a3 a4 a5 w8 : BitVec 64) (B : List (BitVec 8)) (Q : List (BitVec 16)) (dqB dqQ : Dfrac)
    (i j : Nat) (hiB : i + 7 < B.length) (hjB : j + 7 < B.length) (hiQ : i + 7 < Q.length)
    (hjQ : j + 7 < Q.length) (hi32 : i + 7 < 2 ^ 32) (hj32 : j + 7 < 2 ^ 32) (R : SepProp)
    (hsome : ∀ v, cmpRound (bAt B) (qAt Q) 8 i j = some v → (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      post [.i64 (boolRet v)])
    (hnone : cmpRound (bAt B) (qAt Q) 8 i j = none → (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 29
        [.i64 (BitVec.ofNat 64 i), .i64 (BitVec.ofNat 64 j), .i64 a5, .i64 a4, .i64 w8, .i64 a2, .i64 a3] tailPost) :
    (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 13
        [.i64 (BitVec.ofNat 64 i), .i64 (BitVec.ofNat 64 j), .i64 a2, .i64 a3, .i64 a5, .i64 a4, .i64 w8] tailPost := by
  apply place0 a2 a3 a4 a5 w8 B Q dqB dqQ i j (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) R
    (fun h => hsome _ (cmpRound_succ_ne_x _ _ 7 i j h))
    (fun h1 h2 => hsome _ (cmpRound_succ_ne_y _ _ 7 i j h1 h2))
  intro e0 f0
  have r0 : cmpRound (bAt B) (qAt Q) 8 i j = cmpRound (bAt B) (qAt Q) 7 (i + 1) (j + 1) :=
    cmpRound_succ_eq _ _ 7 i j e0 f0
  apply place1 a2 a3 a4 a5 w8 B Q dqB dqQ i j (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) R
    (fun h => hsome _ (r0.trans (cmpRound_succ_ne_x _ _ 6 (i + 1) (j + 1) h)))
    (fun h1 h2 => hsome _ (r0.trans (cmpRound_succ_ne_y _ _ 6 (i + 1) (j + 1) h1 h2)))
  intro e1 f1
  have r1 : cmpRound (bAt B) (qAt Q) 8 i j = cmpRound (bAt B) (qAt Q) 6 (i + 2) (j + 2) :=
    r0.trans (cmpRound_succ_eq _ _ 6 (i + 1) (j + 1) e1 f1)
  apply place2 a2 a3 a4 a5 w8 B Q dqB dqQ i j (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) R
    (fun h => hsome _ (r1.trans (cmpRound_succ_ne_x _ _ 5 (i + 2) (j + 2) h)))
    (fun h1 h2 => hsome _ (r1.trans (cmpRound_succ_ne_y _ _ 5 (i + 2) (j + 2) h1 h2)))
  intro e2 f2
  have r2 : cmpRound (bAt B) (qAt Q) 8 i j = cmpRound (bAt B) (qAt Q) 5 (i + 3) (j + 3) :=
    r1.trans (cmpRound_succ_eq _ _ 5 (i + 2) (j + 2) e2 f2)
  apply place3 a2 a3 a4 a5 w8 B Q dqB dqQ i j (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) R
    (fun h => hsome _ (r2.trans (cmpRound_succ_ne_x _ _ 4 (i + 3) (j + 3) h)))
    (fun h1 h2 => hsome _ (r2.trans (cmpRound_succ_ne_y _ _ 4 (i + 3) (j + 3) h1 h2)))
  intro e3 f3
  have r3 : cmpRound (bAt B) (qAt Q) 8 i j = cmpRound (bAt B) (qAt Q) 4 (i + 4) (j + 4) :=
    r2.trans (cmpRound_succ_eq _ _ 4 (i + 3) (j + 3) e3 f3)
  apply place4 a2 a3 a4 a5 w8 B Q dqB dqQ i j (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) R
    (fun h => hsome _ (r3.trans (cmpRound_succ_ne_x _ _ 3 (i + 4) (j + 4) h)))
    (fun h1 h2 => hsome _ (r3.trans (cmpRound_succ_ne_y _ _ 3 (i + 4) (j + 4) h1 h2)))
  intro e4 f4
  have r4 : cmpRound (bAt B) (qAt Q) 8 i j = cmpRound (bAt B) (qAt Q) 3 (i + 5) (j + 5) :=
    r3.trans (cmpRound_succ_eq _ _ 3 (i + 4) (j + 4) e4 f4)
  apply place5 a2 a3 a4 a5 w8 B Q dqB dqQ i j (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) R
    (fun h => hsome _ (r4.trans (cmpRound_succ_ne_x _ _ 2 (i + 5) (j + 5) h)))
    (fun h1 h2 => hsome _ (r4.trans (cmpRound_succ_ne_y _ _ 2 (i + 5) (j + 5) h1 h2)))
  intro e5 f5
  have r5 : cmpRound (bAt B) (qAt Q) 8 i j = cmpRound (bAt B) (qAt Q) 2 (i + 6) (j + 6) :=
    r4.trans (cmpRound_succ_eq _ _ 2 (i + 5) (j + 5) e5 f5)
  apply place6 a2 a3 a4 a5 w8 B Q dqB dqQ i j (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) R
    (fun h => hsome _ (r5.trans (cmpRound_succ_ne_x _ _ 1 (i + 6) (j + 6) h)))
    (fun h1 h2 => hsome _ (r5.trans (cmpRound_succ_ne_y _ _ 1 (i + 6) (j + 6) h1 h2)))
  intro e6 f6
  have r6 : cmpRound (bAt B) (qAt Q) 8 i j = cmpRound (bAt B) (qAt Q) 1 (i + 7) (j + 7) :=
    r5.trans (cmpRound_succ_eq _ _ 1 (i + 6) (j + 6) e6 f6)
  apply place7 a2 a3 a4 a5 w8 B Q dqB dqQ i j (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) R
    (fun h => hsome _ (r6.trans (cmpRound_succ_ne_x _ _ 0 (i + 7) (j + 7) h)))
    (fun h1 h2 => hsome _ (r6.trans (cmpRound_succ_ne_y _ _ 0 (i + 7) (j + 7) h1 h2)))
  intro e7 f7
  have r7 : cmpRound (bAt B) (qAt Q) 8 i j = cmpRound (bAt B) (qAt Q) 0 (i + 8) (j + 8) :=
    r6.trans (cmpRound_succ_eq _ _ 0 (i + 7) (j + 7) e7 f7)
  exact hnone (r7.trans (cmpRound_zero _ _ _ _))

/-- Block 29 (`0x264`): the end of a round with `k = n % 8 + 8 r` (`w8 = k + 8`): the places move
on by 8 and come back below `nblock` (`blocksort.c:458-461`), `*budget` falls by one
(`blocksort.c:464`), `k` by 8 (`blocksort.c:463`); then another round if `r > 0` (`hloop`), else
`return False` (`hexit`, through block 30). -/
theorem end29 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a2 a3 a4 a5 : BitVec 64) (n i j r : Nat) (bud : Int)
    (h4 : a4.setWidth 32 = BitVec.ofNat 32 n) (hi : i + 8 < 2 ^ 32) (hj : j + 8 < 2 ^ 32)
    (hn : n < 2 ^ 32) (hr : n % 8 + 8 * r < 2 ^ 31) (hr' : n % 8 + 8 * (r + 1) < 2 ^ 32)
    (P : SepProp)
    (hloop : 0 < r → (ptsTo a5 .full (leBytes32 (BitVec.ofInt 32 (bud - 1))) ∗ P) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 13
        [.i64 (BitVec.ofNat 64 (wrap n (i + 8))), .i64 (BitVec.ofNat 64 (wrap n (j + 8))), .i64 a2,
          .i64 a3, .i64 a5, .i64 a4, .i64 (BitVec.ofNat 64 (n % 8 + 8 * r))] tailPost)
    (hexit : r = 0 → (ptsTo a5 .full (leBytes32 (BitVec.ofInt 32 (bud - 1))) ∗ P) ⊢
      post [.i64 (boolRet false)]) :
    (ptsTo a5 .full (leBytes32 (BitVec.ofInt 32 bud)) ∗ P) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 29
        [.i64 (BitVec.ofNat 64 i), .i64 (BitVec.ofNat 64 j), .i64 a5, .i64 a4,
          .i64 (BitVec.ofNat 64 (n % 8 + 8 * (r + 1))), .i64 a2, .i64 a3] tailPost := by
  iStart as ⟨hK, hP⟩
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, trunc_ofNat64, h4]
  rw [wrap32 n i hn hi, wrap32 n j hn hj, kstep32 n r hr', budget_dec]
  wp_branch hbr
  · rw [kgt32 n r hr] at hbr
    iApply (hloop (by simpa using hbr))
    iFrame
  · rw [kgt32 n r hr] at hbr
    have h0 : r = 0 := by simpa using hbr
    iApply (ret30 _ (hexit h0))
    iFrame

/-- The places stay below `n + 27` from round to round: `i + 8` comes back by `n` once it reaches
`n`, and `n >= 8`. -/
theorem wrap_le (n i : Nat) (hn : 8 ≤ n) (hi : i ≤ n + 26) : wrap n (i + 8) ≤ n + 26 := by
  unfold wrap
  split <;> omega

/-- The loop (`blocksort.c:410-466`) from the top of a round with `r + 1` rounds left
(`k = n % 8 + 8 r`, `w8 = k + 8`), places `i`, `j` and budget `bud`: whatever `roundsRun` answers,
`F`, is what the call returns, with `F`'s budget in `*budget` (`hk`). -/
theorem rounds_loop {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a2 a3 a4 a5 : BitVec 64) (B : List (BitVec 8)) (Q : List (BitVec 16)) (dqB dqQ : Dfrac)
    (n : Nat) (h4 : a4.setWidth 32 = BitVec.ofNat 32 n) (hn8 : 8 ≤ n) (hn : n + 8 < 2 ^ 31)
    (hB : n + 34 ≤ B.length) (hQ : n + 34 ≤ Q.length) (F : Bool × Int)
    (hk : (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗
        ptsTo a5 .full (leBytes32 (BitVec.ofInt 32 F.2))) ⊢ post [.i64 (boolRet F.1)]) :
    ∀ r i j (bud : Int), i ≤ n + 26 → j ≤ n + 26 → r ≤ n / 8 + 1 →
      roundsRun (bAt B) (qAt Q) n (r + 1) i j bud = F →
      (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q) ∗
          ptsTo a5 .full (leBytes32 (BitVec.ofInt 32 bud))) ⊢
        wpBlock onExit cfg mainGtUIR allocaBase post 13
          [.i64 (BitVec.ofNat 64 i), .i64 (BitVec.ofNat 64 j), .i64 a2, .i64 a3, .i64 a5, .i64 a4,
            .i64 (BitVec.ofNat 64 (n % 8 + 8 * (r + 1)))] tailPost := by
  intro r
  induction r with
  | zero =>
    intro i j bud hi hj hr hF
    apply round8 a2 a3 a4 a5 _ B Q dqB dqQ i j (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) _
    · intro v hv
      rw [roundsRun_some _ _ _ _ _ _ _ _ hv] at hF
      subst hF
      exact hk
    · intro hv
      rw [roundsRun_none _ _ _ _ _ _ _ hv, roundsRun_zero] at hF
      subst hF
      iStart as ⟨hB, hQ, hK⟩
      iApply (end29 a2 a3 a4 a5 n i j 0 bud h4 (by omega) (by omega) (by omega) (by omega)
        (by omega) (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q)) (fun h => absurd h (by omega))
        (fun _ => by iStart as ⟨hK, hB, hQ⟩; iApply (hk); iFrame))
      iFrame
  | succ r ih =>
    intro i j bud hi hj hr hF
    apply round8 a2 a3 a4 a5 _ B Q dqB dqQ i j (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) _
    · intro v hv
      rw [roundsRun_some _ _ _ _ _ _ _ _ hv] at hF
      subst hF
      exact hk
    · intro hv
      rw [roundsRun_none _ _ _ _ _ _ _ hv] at hF
      iStart as ⟨hB, hQ, hK⟩
      iApply (end29 a2 a3 a4 a5 n i j (r + 1) bud h4 (by omega) (by omega) (by omega) (by omega)
        (by omega) (ptsTo a2 dqB B ∗ ptsTo a3 dqQ (qBytes Q))
        (fun _ => by
          iStart as ⟨hK, hB, hQ⟩
          iApply (ih (wrap n (i + 8)) (wrap n (j + 8)) (bud - 1) (wrap_le n i hn8 hi)
            (wrap_le n j hn8 hj) (by omega) hF)
          iFrame)
        (fun h => absurd h (by omega)))
      iFrame

end Bzip2ProofLib.Fn.mainGtU

end
