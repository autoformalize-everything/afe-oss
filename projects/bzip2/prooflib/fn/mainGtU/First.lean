module

public import fn.mainGtU.Arith
public import fn.mainGtU.Decomp
public import Bzip2ProofLib.Atoms.Blocksort
public import ProofLib.VDec.V2
public import ProofLib.ABI.V2
import ProofLib.IPM

/-!
# `mainGtU` blocks 0 to 11, 30 and 31: the first twelve bytes and the returns

clang (`-O2`) gives each of the twelve byte comparisons of `blocksort.c:359-406` a block of its
own, `k = 0 .. 11` at `0x0 .. 0x114` (block `k` compares `block[i1 + k]` with `block[i2 + k]`,
`blocksort.c:360 + 4 k`):

```
add  w8, w0, #k ; add w9, w1, #k          (k > 0)
ldrb w8, [x2, w8, uxtw] ; ldrb w9, [x2, w9, uxtw]
cmp  w8, w9 ; b.ne 0x2a4
```

(block 0 reads `[x2, w0, uxtw]` and `[x2, w1, uxtw]`). A difference goes to block 31
(`0x2a4: cset w0, hi; ret`, `return (c1 > c2)`), else block `k + 1`; block 11 goes on to block 12
(`Machine.lean`). Block 30 (`0x2a0: ret`, `x0` already `0`) is `return False`
(`blocksort.c:468`).

* `ret31`, `ret31n`, `ret30`: the returns, for any postcondition `post`;
* `blk0` .. `blk11`: one block each: `hne` is where it returns, `heq` where it goes on;
* `first12`: the twelve together, against `Model.cmpRun`.
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.mainGtU

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VDec.IR VDec.Lift VDec.V2
open Bzip2ProofLib.Atoms.Blocksort Bzip2ProofLib.Decomp.mainGtU

/-- Block 31 (`cset w0, hi; ret`) after `cmp x, y`: `x0` is whether `x > y`. -/
theorem ret31 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (x y : BitVec 32) (P : SepProp)
    (h : P ⊢ post [.i64 (boolRet (decide (y.toNat < x.toNat)))]) :
    P ⊢ wpBlock onExit cfg mainGtUIR allocaBase post 31 [.flags (subPState x y)] tailPost := by
  iStart as hP
  wp_steps
  rw [cset_hi]
  wp_ret_raw
  iApply (h)
  iExact hP

/-- Block 31 after comparing the numbers `x` and `y` (bytes or quadrant values): `return (x > y)`. -/
theorem ret31n {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (P : SepProp)
    (h : P ⊢ post [.i64 (boolRet (decide (y < x)))]) :
    P ⊢ wpBlock onExit cfg mainGtUIR allocaBase post 31
      [.flags (subPState (BitVec.ofNat 32 x) (BitVec.ofNat 32 y))] tailPost := by
  apply ret31
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  exact h

/-- Block 30 (`ret`, after `mov w0, wzr` in block 29): `return False` (`blocksort.c:468`). -/
theorem ret30 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (P : SepProp) (h : P ⊢ post [.i64 (boolRet false)]) :
    P ⊢ wpBlock onExit cfg mainGtUIR allocaBase post 30 [.i64 (BitVec.setWidth 64 0#32)]
      tailPost := by
  iStart as hP
  wp_steps
  wp_ret_raw
  iApply (h)
  iExact hP

/-- Block 0 (`0x0`): `c1 = block[i1]; c2 = block[i2]; if (c1 != c2) return (c1 > c2);`
(`blocksort.c:360-361`) with `i1 = a + 0`, `i2 = b + 0`. -/
theorem blk0 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a2 a3 a4 a5 : BitVec 64) (B : List (BitVec 8)) (dqB : Dfrac) (a b : Nat)
    (ha : a0.setWidth 32 = BitVec.ofNat 32 a) (hb : a1.setWidth 32 = BitVec.ofNat 32 b)
    (haB : a < B.length) (hbB : b < B.length) (ha32 : a < 2 ^ 32) (hb32 : b < 2 ^ 32)
    (R : SepProp)
    (hne : bAt B a ≠ bAt B b → (ptsTo a2 dqB B ∗ R) ⊢
      post [.i64 (boolRet (decide (bAt B b < bAt B a)))])
    (heq : bAt B a = bAt B b → (ptsTo a2 dqB B ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 1 [.i64 a0, .i64 a1, .i64 a2, .i64 a4, .i64 a3, .i64 a5] tailPost) :
    (ptsTo a2 dqB B ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 0 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] tailPost := by
  have hxa := bAt_lt B (a)
  have hxb := bAt_lt B (b)
  iStart as ⟨hB, hR⟩
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, ha, zext_ofNat32 a ha32]
  iFocusRo hB at a, 1 as [hb1 hBack]
  wp_step
  iApplyWand hBack hb1 as hB
  rw [byte_at B (a) haB]
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, hb, zext_ofNat32 b hb32]
  iFocusRo hB at b, 1 as [hb2 hBack]
  wp_step
  iApplyWand hBack hb2 as hB
  rw [byte_at B (b) hbB]
  wp_steps
  wp_branch hbr
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have hne' : bAt B a ≠ bAt B b := by simpa using hbr
    iApply (ret31n (bAt B a) (bAt B b) (by omega) (by omega) _ (hne hne'))
    iFrame
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have heq' : bAt B a = bAt B b := by simpa using hbr
    iApply (heq heq')
    iFrame

/-- Block 1 (`0x10`): `c1 = block[i1]; c2 = block[i2]; if (c1 != c2) return (c1 > c2);`
(`blocksort.c:364-365`) with `i1 = a + 1`, `i2 = b + 1`. -/
theorem blk1 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a2 a3 a4 a5 : BitVec 64) (B : List (BitVec 8)) (dqB : Dfrac) (a b : Nat)
    (ha : a0.setWidth 32 = BitVec.ofNat 32 a) (hb : a1.setWidth 32 = BitVec.ofNat 32 b)
    (haB : a + 1 < B.length) (hbB : b + 1 < B.length) (ha32 : a + 1 < 2 ^ 32) (hb32 : b + 1 < 2 ^ 32)
    (R : SepProp)
    (hne : bAt B (a + 1) ≠ bAt B (b + 1) → (ptsTo a2 dqB B ∗ R) ⊢
      post [.i64 (boolRet (decide (bAt B (b + 1) < bAt B (a + 1))))])
    (heq : bAt B (a + 1) = bAt B (b + 1) → (ptsTo a2 dqB B ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 2 [.i64 a0, .i64 a1, .i64 a2, .i64 a4, .i64 a3, .i64 a5] tailPost) :
    (ptsTo a2 dqB B ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 1 [.i64 a0, .i64 a1, .i64 a2, .i64 a4, .i64 a3, .i64 a5] tailPost := by
  have hxa := bAt_lt B (a + 1)
  have hxb := bAt_lt B (b + 1)
  iStart as ⟨hB, hR⟩
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, ha, zext_add32 a 1 ha32]
  iFocusRo hB at a + 1, 1 as [hb1 hBack]
  wp_step
  iApplyWand hBack hb1 as hB
  rw [byte_at B (a + 1) haB]
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, hb, zext_add32 b 1 hb32]
  iFocusRo hB at b + 1, 1 as [hb2 hBack]
  wp_step
  iApplyWand hBack hb2 as hB
  rw [byte_at B (b + 1) hbB]
  wp_steps
  wp_branch hbr
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have hne' : bAt B (a + 1) ≠ bAt B (b + 1) := by simpa using hbr
    iApply (ret31n (bAt B (a + 1)) (bAt B (b + 1)) (by omega) (by omega) _ (hne hne'))
    iFrame
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have heq' : bAt B (a + 1) = bAt B (b + 1) := by simpa using hbr
    iApply (heq heq')
    iFrame

/-- Block 2 (`0x28`): `c1 = block[i1]; c2 = block[i2]; if (c1 != c2) return (c1 > c2);`
(`blocksort.c:368-369`) with `i1 = a + 2`, `i2 = b + 2`. -/
theorem blk2 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a2 a3 a4 a5 : BitVec 64) (B : List (BitVec 8)) (dqB : Dfrac) (a b : Nat)
    (ha : a0.setWidth 32 = BitVec.ofNat 32 a) (hb : a1.setWidth 32 = BitVec.ofNat 32 b)
    (haB : a + 2 < B.length) (hbB : b + 2 < B.length) (ha32 : a + 2 < 2 ^ 32) (hb32 : b + 2 < 2 ^ 32)
    (R : SepProp)
    (hne : bAt B (a + 2) ≠ bAt B (b + 2) → (ptsTo a2 dqB B ∗ R) ⊢
      post [.i64 (boolRet (decide (bAt B (b + 2) < bAt B (a + 2))))])
    (heq : bAt B (a + 2) = bAt B (b + 2) → (ptsTo a2 dqB B ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 3 [.i64 a0, .i64 a1, .i64 a2, .i64 a4, .i64 a3, .i64 a5] tailPost) :
    (ptsTo a2 dqB B ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 2 [.i64 a0, .i64 a1, .i64 a2, .i64 a4, .i64 a3, .i64 a5] tailPost := by
  have hxa := bAt_lt B (a + 2)
  have hxb := bAt_lt B (b + 2)
  iStart as ⟨hB, hR⟩
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, ha, zext_add32 a 2 ha32]
  iFocusRo hB at a + 2, 1 as [hb1 hBack]
  wp_step
  iApplyWand hBack hb1 as hB
  rw [byte_at B (a + 2) haB]
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, hb, zext_add32 b 2 hb32]
  iFocusRo hB at b + 2, 1 as [hb2 hBack]
  wp_step
  iApplyWand hBack hb2 as hB
  rw [byte_at B (b + 2) hbB]
  wp_steps
  wp_branch hbr
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have hne' : bAt B (a + 2) ≠ bAt B (b + 2) := by simpa using hbr
    iApply (ret31n (bAt B (a + 2)) (bAt B (b + 2)) (by omega) (by omega) _ (hne hne'))
    iFrame
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have heq' : bAt B (a + 2) = bAt B (b + 2) := by simpa using hbr
    iApply (heq heq')
    iFrame

/-- Block 3 (`0x40`): `c1 = block[i1]; c2 = block[i2]; if (c1 != c2) return (c1 > c2);`
(`blocksort.c:372-373`) with `i1 = a + 3`, `i2 = b + 3`. -/
theorem blk3 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a2 a3 a4 a5 : BitVec 64) (B : List (BitVec 8)) (dqB : Dfrac) (a b : Nat)
    (ha : a0.setWidth 32 = BitVec.ofNat 32 a) (hb : a1.setWidth 32 = BitVec.ofNat 32 b)
    (haB : a + 3 < B.length) (hbB : b + 3 < B.length) (ha32 : a + 3 < 2 ^ 32) (hb32 : b + 3 < 2 ^ 32)
    (R : SepProp)
    (hne : bAt B (a + 3) ≠ bAt B (b + 3) → (ptsTo a2 dqB B ∗ R) ⊢
      post [.i64 (boolRet (decide (bAt B (b + 3) < bAt B (a + 3))))])
    (heq : bAt B (a + 3) = bAt B (b + 3) → (ptsTo a2 dqB B ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 4 [.i64 a0, .i64 a1, .i64 a2, .i64 a4, .i64 a3, .i64 a5] tailPost) :
    (ptsTo a2 dqB B ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 3 [.i64 a0, .i64 a1, .i64 a2, .i64 a4, .i64 a3, .i64 a5] tailPost := by
  have hxa := bAt_lt B (a + 3)
  have hxb := bAt_lt B (b + 3)
  iStart as ⟨hB, hR⟩
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, ha, zext_add32 a 3 ha32]
  iFocusRo hB at a + 3, 1 as [hb1 hBack]
  wp_step
  iApplyWand hBack hb1 as hB
  rw [byte_at B (a + 3) haB]
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, hb, zext_add32 b 3 hb32]
  iFocusRo hB at b + 3, 1 as [hb2 hBack]
  wp_step
  iApplyWand hBack hb2 as hB
  rw [byte_at B (b + 3) hbB]
  wp_steps
  wp_branch hbr
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have hne' : bAt B (a + 3) ≠ bAt B (b + 3) := by simpa using hbr
    iApply (ret31n (bAt B (a + 3)) (bAt B (b + 3)) (by omega) (by omega) _ (hne hne'))
    iFrame
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have heq' : bAt B (a + 3) = bAt B (b + 3) := by simpa using hbr
    iApply (heq heq')
    iFrame

/-- Block 4 (`0x58`): `c1 = block[i1]; c2 = block[i2]; if (c1 != c2) return (c1 > c2);`
(`blocksort.c:376-377`) with `i1 = a + 4`, `i2 = b + 4`. -/
theorem blk4 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a2 a3 a4 a5 : BitVec 64) (B : List (BitVec 8)) (dqB : Dfrac) (a b : Nat)
    (ha : a0.setWidth 32 = BitVec.ofNat 32 a) (hb : a1.setWidth 32 = BitVec.ofNat 32 b)
    (haB : a + 4 < B.length) (hbB : b + 4 < B.length) (ha32 : a + 4 < 2 ^ 32) (hb32 : b + 4 < 2 ^ 32)
    (R : SepProp)
    (hne : bAt B (a + 4) ≠ bAt B (b + 4) → (ptsTo a2 dqB B ∗ R) ⊢
      post [.i64 (boolRet (decide (bAt B (b + 4) < bAt B (a + 4))))])
    (heq : bAt B (a + 4) = bAt B (b + 4) → (ptsTo a2 dqB B ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 5 [.i64 a0, .i64 a1, .i64 a2, .i64 a4, .i64 a3, .i64 a5] tailPost) :
    (ptsTo a2 dqB B ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 4 [.i64 a0, .i64 a1, .i64 a2, .i64 a4, .i64 a3, .i64 a5] tailPost := by
  have hxa := bAt_lt B (a + 4)
  have hxb := bAt_lt B (b + 4)
  iStart as ⟨hB, hR⟩
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, ha, zext_add32 a 4 ha32]
  iFocusRo hB at a + 4, 1 as [hb1 hBack]
  wp_step
  iApplyWand hBack hb1 as hB
  rw [byte_at B (a + 4) haB]
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, hb, zext_add32 b 4 hb32]
  iFocusRo hB at b + 4, 1 as [hb2 hBack]
  wp_step
  iApplyWand hBack hb2 as hB
  rw [byte_at B (b + 4) hbB]
  wp_steps
  wp_branch hbr
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have hne' : bAt B (a + 4) ≠ bAt B (b + 4) := by simpa using hbr
    iApply (ret31n (bAt B (a + 4)) (bAt B (b + 4)) (by omega) (by omega) _ (hne hne'))
    iFrame
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have heq' : bAt B (a + 4) = bAt B (b + 4) := by simpa using hbr
    iApply (heq heq')
    iFrame

/-- Block 5 (`0x70`): `c1 = block[i1]; c2 = block[i2]; if (c1 != c2) return (c1 > c2);`
(`blocksort.c:380-381`) with `i1 = a + 5`, `i2 = b + 5`. -/
theorem blk5 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a2 a3 a4 a5 : BitVec 64) (B : List (BitVec 8)) (dqB : Dfrac) (a b : Nat)
    (ha : a0.setWidth 32 = BitVec.ofNat 32 a) (hb : a1.setWidth 32 = BitVec.ofNat 32 b)
    (haB : a + 5 < B.length) (hbB : b + 5 < B.length) (ha32 : a + 5 < 2 ^ 32) (hb32 : b + 5 < 2 ^ 32)
    (R : SepProp)
    (hne : bAt B (a + 5) ≠ bAt B (b + 5) → (ptsTo a2 dqB B ∗ R) ⊢
      post [.i64 (boolRet (decide (bAt B (b + 5) < bAt B (a + 5))))])
    (heq : bAt B (a + 5) = bAt B (b + 5) → (ptsTo a2 dqB B ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 6 [.i64 a0, .i64 a1, .i64 a2, .i64 a4, .i64 a3, .i64 a5] tailPost) :
    (ptsTo a2 dqB B ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 5 [.i64 a0, .i64 a1, .i64 a2, .i64 a4, .i64 a3, .i64 a5] tailPost := by
  have hxa := bAt_lt B (a + 5)
  have hxb := bAt_lt B (b + 5)
  iStart as ⟨hB, hR⟩
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, ha, zext_add32 a 5 ha32]
  iFocusRo hB at a + 5, 1 as [hb1 hBack]
  wp_step
  iApplyWand hBack hb1 as hB
  rw [byte_at B (a + 5) haB]
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, hb, zext_add32 b 5 hb32]
  iFocusRo hB at b + 5, 1 as [hb2 hBack]
  wp_step
  iApplyWand hBack hb2 as hB
  rw [byte_at B (b + 5) hbB]
  wp_steps
  wp_branch hbr
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have hne' : bAt B (a + 5) ≠ bAt B (b + 5) := by simpa using hbr
    iApply (ret31n (bAt B (a + 5)) (bAt B (b + 5)) (by omega) (by omega) _ (hne hne'))
    iFrame
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have heq' : bAt B (a + 5) = bAt B (b + 5) := by simpa using hbr
    iApply (heq heq')
    iFrame

/-- Block 6 (`0x88`): `c1 = block[i1]; c2 = block[i2]; if (c1 != c2) return (c1 > c2);`
(`blocksort.c:384-385`) with `i1 = a + 6`, `i2 = b + 6`. -/
theorem blk6 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a2 a3 a4 a5 : BitVec 64) (B : List (BitVec 8)) (dqB : Dfrac) (a b : Nat)
    (ha : a0.setWidth 32 = BitVec.ofNat 32 a) (hb : a1.setWidth 32 = BitVec.ofNat 32 b)
    (haB : a + 6 < B.length) (hbB : b + 6 < B.length) (ha32 : a + 6 < 2 ^ 32) (hb32 : b + 6 < 2 ^ 32)
    (R : SepProp)
    (hne : bAt B (a + 6) ≠ bAt B (b + 6) → (ptsTo a2 dqB B ∗ R) ⊢
      post [.i64 (boolRet (decide (bAt B (b + 6) < bAt B (a + 6))))])
    (heq : bAt B (a + 6) = bAt B (b + 6) → (ptsTo a2 dqB B ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 7 [.i64 a0, .i64 a1, .i64 a2, .i64 a4, .i64 a3, .i64 a5] tailPost) :
    (ptsTo a2 dqB B ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 6 [.i64 a0, .i64 a1, .i64 a2, .i64 a4, .i64 a3, .i64 a5] tailPost := by
  have hxa := bAt_lt B (a + 6)
  have hxb := bAt_lt B (b + 6)
  iStart as ⟨hB, hR⟩
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, ha, zext_add32 a 6 ha32]
  iFocusRo hB at a + 6, 1 as [hb1 hBack]
  wp_step
  iApplyWand hBack hb1 as hB
  rw [byte_at B (a + 6) haB]
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, hb, zext_add32 b 6 hb32]
  iFocusRo hB at b + 6, 1 as [hb2 hBack]
  wp_step
  iApplyWand hBack hb2 as hB
  rw [byte_at B (b + 6) hbB]
  wp_steps
  wp_branch hbr
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have hne' : bAt B (a + 6) ≠ bAt B (b + 6) := by simpa using hbr
    iApply (ret31n (bAt B (a + 6)) (bAt B (b + 6)) (by omega) (by omega) _ (hne hne'))
    iFrame
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have heq' : bAt B (a + 6) = bAt B (b + 6) := by simpa using hbr
    iApply (heq heq')
    iFrame

/-- Block 7 (`0xa0`): `c1 = block[i1]; c2 = block[i2]; if (c1 != c2) return (c1 > c2);`
(`blocksort.c:388-389`) with `i1 = a + 7`, `i2 = b + 7`. -/
theorem blk7 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a2 a3 a4 a5 : BitVec 64) (B : List (BitVec 8)) (dqB : Dfrac) (a b : Nat)
    (ha : a0.setWidth 32 = BitVec.ofNat 32 a) (hb : a1.setWidth 32 = BitVec.ofNat 32 b)
    (haB : a + 7 < B.length) (hbB : b + 7 < B.length) (ha32 : a + 7 < 2 ^ 32) (hb32 : b + 7 < 2 ^ 32)
    (R : SepProp)
    (hne : bAt B (a + 7) ≠ bAt B (b + 7) → (ptsTo a2 dqB B ∗ R) ⊢
      post [.i64 (boolRet (decide (bAt B (b + 7) < bAt B (a + 7))))])
    (heq : bAt B (a + 7) = bAt B (b + 7) → (ptsTo a2 dqB B ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 8 [.i64 a0, .i64 a1, .i64 a2, .i64 a4, .i64 a3, .i64 a5] tailPost) :
    (ptsTo a2 dqB B ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 7 [.i64 a0, .i64 a1, .i64 a2, .i64 a4, .i64 a3, .i64 a5] tailPost := by
  have hxa := bAt_lt B (a + 7)
  have hxb := bAt_lt B (b + 7)
  iStart as ⟨hB, hR⟩
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, ha, zext_add32 a 7 ha32]
  iFocusRo hB at a + 7, 1 as [hb1 hBack]
  wp_step
  iApplyWand hBack hb1 as hB
  rw [byte_at B (a + 7) haB]
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, hb, zext_add32 b 7 hb32]
  iFocusRo hB at b + 7, 1 as [hb2 hBack]
  wp_step
  iApplyWand hBack hb2 as hB
  rw [byte_at B (b + 7) hbB]
  wp_steps
  wp_branch hbr
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have hne' : bAt B (a + 7) ≠ bAt B (b + 7) := by simpa using hbr
    iApply (ret31n (bAt B (a + 7)) (bAt B (b + 7)) (by omega) (by omega) _ (hne hne'))
    iFrame
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have heq' : bAt B (a + 7) = bAt B (b + 7) := by simpa using hbr
    iApply (heq heq')
    iFrame

/-- Block 8 (`0xb8`): `c1 = block[i1]; c2 = block[i2]; if (c1 != c2) return (c1 > c2);`
(`blocksort.c:392-393`) with `i1 = a + 8`, `i2 = b + 8`. -/
theorem blk8 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a2 a3 a4 a5 : BitVec 64) (B : List (BitVec 8)) (dqB : Dfrac) (a b : Nat)
    (ha : a0.setWidth 32 = BitVec.ofNat 32 a) (hb : a1.setWidth 32 = BitVec.ofNat 32 b)
    (haB : a + 8 < B.length) (hbB : b + 8 < B.length) (ha32 : a + 8 < 2 ^ 32) (hb32 : b + 8 < 2 ^ 32)
    (R : SepProp)
    (hne : bAt B (a + 8) ≠ bAt B (b + 8) → (ptsTo a2 dqB B ∗ R) ⊢
      post [.i64 (boolRet (decide (bAt B (b + 8) < bAt B (a + 8))))])
    (heq : bAt B (a + 8) = bAt B (b + 8) → (ptsTo a2 dqB B ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 9 [.i64 a0, .i64 a1, .i64 a2, .i64 a4, .i64 a3, .i64 a5] tailPost) :
    (ptsTo a2 dqB B ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 8 [.i64 a0, .i64 a1, .i64 a2, .i64 a4, .i64 a3, .i64 a5] tailPost := by
  have hxa := bAt_lt B (a + 8)
  have hxb := bAt_lt B (b + 8)
  iStart as ⟨hB, hR⟩
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, ha, zext_add32 a 8 ha32]
  iFocusRo hB at a + 8, 1 as [hb1 hBack]
  wp_step
  iApplyWand hBack hb1 as hB
  rw [byte_at B (a + 8) haB]
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, hb, zext_add32 b 8 hb32]
  iFocusRo hB at b + 8, 1 as [hb2 hBack]
  wp_step
  iApplyWand hBack hb2 as hB
  rw [byte_at B (b + 8) hbB]
  wp_steps
  wp_branch hbr
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have hne' : bAt B (a + 8) ≠ bAt B (b + 8) := by simpa using hbr
    iApply (ret31n (bAt B (a + 8)) (bAt B (b + 8)) (by omega) (by omega) _ (hne hne'))
    iFrame
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have heq' : bAt B (a + 8) = bAt B (b + 8) := by simpa using hbr
    iApply (heq heq')
    iFrame

/-- Block 9 (`0xd0`): `c1 = block[i1]; c2 = block[i2]; if (c1 != c2) return (c1 > c2);`
(`blocksort.c:396-397`) with `i1 = a + 9`, `i2 = b + 9`. -/
theorem blk9 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a2 a3 a4 a5 : BitVec 64) (B : List (BitVec 8)) (dqB : Dfrac) (a b : Nat)
    (ha : a0.setWidth 32 = BitVec.ofNat 32 a) (hb : a1.setWidth 32 = BitVec.ofNat 32 b)
    (haB : a + 9 < B.length) (hbB : b + 9 < B.length) (ha32 : a + 9 < 2 ^ 32) (hb32 : b + 9 < 2 ^ 32)
    (R : SepProp)
    (hne : bAt B (a + 9) ≠ bAt B (b + 9) → (ptsTo a2 dqB B ∗ R) ⊢
      post [.i64 (boolRet (decide (bAt B (b + 9) < bAt B (a + 9))))])
    (heq : bAt B (a + 9) = bAt B (b + 9) → (ptsTo a2 dqB B ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 10 [.i64 a0, .i64 a1, .i64 a2, .i64 a4, .i64 a3, .i64 a5] tailPost) :
    (ptsTo a2 dqB B ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 9 [.i64 a0, .i64 a1, .i64 a2, .i64 a4, .i64 a3, .i64 a5] tailPost := by
  have hxa := bAt_lt B (a + 9)
  have hxb := bAt_lt B (b + 9)
  iStart as ⟨hB, hR⟩
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, ha, zext_add32 a 9 ha32]
  iFocusRo hB at a + 9, 1 as [hb1 hBack]
  wp_step
  iApplyWand hBack hb1 as hB
  rw [byte_at B (a + 9) haB]
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, hb, zext_add32 b 9 hb32]
  iFocusRo hB at b + 9, 1 as [hb2 hBack]
  wp_step
  iApplyWand hBack hb2 as hB
  rw [byte_at B (b + 9) hbB]
  wp_steps
  wp_branch hbr
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have hne' : bAt B (a + 9) ≠ bAt B (b + 9) := by simpa using hbr
    iApply (ret31n (bAt B (a + 9)) (bAt B (b + 9)) (by omega) (by omega) _ (hne hne'))
    iFrame
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have heq' : bAt B (a + 9) = bAt B (b + 9) := by simpa using hbr
    iApply (heq heq')
    iFrame

/-- Block 10 (`0xe8`): `c1 = block[i1]; c2 = block[i2]; if (c1 != c2) return (c1 > c2);`
(`blocksort.c:400-401`) with `i1 = a + 10`, `i2 = b + 10`. -/
theorem blk10 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a2 a3 a4 a5 : BitVec 64) (B : List (BitVec 8)) (dqB : Dfrac) (a b : Nat)
    (ha : a0.setWidth 32 = BitVec.ofNat 32 a) (hb : a1.setWidth 32 = BitVec.ofNat 32 b)
    (haB : a + 10 < B.length) (hbB : b + 10 < B.length) (ha32 : a + 10 < 2 ^ 32) (hb32 : b + 10 < 2 ^ 32)
    (R : SepProp)
    (hne : bAt B (a + 10) ≠ bAt B (b + 10) → (ptsTo a2 dqB B ∗ R) ⊢
      post [.i64 (boolRet (decide (bAt B (b + 10) < bAt B (a + 10))))])
    (heq : bAt B (a + 10) = bAt B (b + 10) → (ptsTo a2 dqB B ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 11 [.i64 a0, .i64 a1, .i64 a2, .i64 a4, .i64 a3, .i64 a5] tailPost) :
    (ptsTo a2 dqB B ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 10 [.i64 a0, .i64 a1, .i64 a2, .i64 a4, .i64 a3, .i64 a5] tailPost := by
  have hxa := bAt_lt B (a + 10)
  have hxb := bAt_lt B (b + 10)
  iStart as ⟨hB, hR⟩
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, ha, zext_add32 a 10 ha32]
  iFocusRo hB at a + 10, 1 as [hb1 hBack]
  wp_step
  iApplyWand hBack hb1 as hB
  rw [byte_at B (a + 10) haB]
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, hb, zext_add32 b 10 hb32]
  iFocusRo hB at b + 10, 1 as [hb2 hBack]
  wp_step
  iApplyWand hBack hb2 as hB
  rw [byte_at B (b + 10) hbB]
  wp_steps
  wp_branch hbr
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have hne' : bAt B (a + 10) ≠ bAt B (b + 10) := by simpa using hbr
    iApply (ret31n (bAt B (a + 10)) (bAt B (b + 10)) (by omega) (by omega) _ (hne hne'))
    iFrame
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have heq' : bAt B (a + 10) = bAt B (b + 10) := by simpa using hbr
    iApply (heq heq')
    iFrame

/-- Block 11 (`0x100`): `c1 = block[i1]; c2 = block[i2]; if (c1 != c2) return (c1 > c2);`
(`blocksort.c:404-405`) with `i1 = a + 11`, `i2 = b + 11`. -/
theorem blk11 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a2 a3 a4 a5 : BitVec 64) (B : List (BitVec 8)) (dqB : Dfrac) (a b : Nat)
    (ha : a0.setWidth 32 = BitVec.ofNat 32 a) (hb : a1.setWidth 32 = BitVec.ofNat 32 b)
    (haB : a + 11 < B.length) (hbB : b + 11 < B.length) (ha32 : a + 11 < 2 ^ 32) (hb32 : b + 11 < 2 ^ 32)
    (R : SepProp)
    (hne : bAt B (a + 11) ≠ bAt B (b + 11) → (ptsTo a2 dqB B ∗ R) ⊢
      post [.i64 (boolRet (decide (bAt B (b + 11) < bAt B (a + 11))))])
    (heq : bAt B (a + 11) = bAt B (b + 11) → (ptsTo a2 dqB B ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 12 [.i64 a0, .i64 a1, .i64 a4, .i64 a2, .i64 a3, .i64 a5] tailPost) :
    (ptsTo a2 dqB B ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 11 [.i64 a0, .i64 a1, .i64 a2, .i64 a4, .i64 a3, .i64 a5] tailPost := by
  have hxa := bAt_lt B (a + 11)
  have hxb := bAt_lt B (b + 11)
  iStart as ⟨hB, hR⟩
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, ha, zext_add32 a 11 ha32]
  iFocusRo hB at a + 11, 1 as [hb1 hBack]
  wp_step
  iApplyWand hBack hb1 as hB
  rw [byte_at B (a + 11) haB]
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, hb, zext_add32 b 11 hb32]
  iFocusRo hB at b + 11, 1 as [hb2 hBack]
  wp_step
  iApplyWand hBack hb2 as hB
  rw [byte_at B (b + 11) hbB]
  wp_steps
  wp_branch hbr
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have hne' : bAt B (a + 11) ≠ bAt B (b + 11) := by simpa using hbr
    iApply (ret31n (bAt B (a + 11)) (bAt B (b + 11)) (by omega) (by omega) _ (hne hne'))
    iFrame
  · rw [ofNat32_ne _ _ (by omega) (by omega)] at hbr
    have heq' : bAt B (a + 11) = bAt B (b + 11) := by simpa using hbr
    iApply (heq heq')
    iFrame

/-- Blocks 0 to 11: the first twelve comparisons (`blocksort.c:359-406`). If one of them differs,
`cmpRun` has the answer and the call returns it (`hsome`); if none does, block 12 follows
(`hnone`). -/
theorem first12 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a2 a3 a4 a5 : BitVec 64) (B : List (BitVec 8)) (dqB : Dfrac) (a b : Nat)
    (ha : a0.setWidth 32 = BitVec.ofNat 32 a) (hb : a1.setWidth 32 = BitVec.ofNat 32 b)
    (haB : a + 11 < B.length) (hbB : b + 11 < B.length) (ha32 : a + 11 < 2 ^ 32)
    (hb32 : b + 11 < 2 ^ 32) (R : SepProp)
    (hsome : ∀ v, cmpRun (bAt B) 12 a b = some v → (ptsTo a2 dqB B ∗ R) ⊢
      post [.i64 (boolRet v)])
    (hnone : cmpRun (bAt B) 12 a b = none → (ptsTo a2 dqB B ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 12
        [.i64 a0, .i64 a1, .i64 a4, .i64 a2, .i64 a3, .i64 a5] tailPost) :
    (ptsTo a2 dqB B ∗ R) ⊢
      wpBlock onExit cfg mainGtUIR allocaBase post 0
        [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] tailPost := by
  apply blk0 a0 a1 a2 a3 a4 a5 B dqB a b ha hb (by omega) (by omega) (by omega) (by omega) R
    (fun h => hsome _ (cmpRun_succ_ne _ 11 a b h))
  intro e0
  have r0 : cmpRun (bAt B) 12 a b = cmpRun (bAt B) 11 (a + 1) (b + 1) :=
    cmpRun_succ_eq _ 11 a b e0
  apply blk1 a0 a1 a2 a3 a4 a5 B dqB a b ha hb (by omega) (by omega) (by omega) (by omega) R
    (fun h => hsome _ (r0.trans (cmpRun_succ_ne _ 10 (a + 1) (b + 1) h)))
  intro e1
  have r1 : cmpRun (bAt B) 12 a b = cmpRun (bAt B) 10 (a + 2) (b + 2) :=
    r0.trans (cmpRun_succ_eq _ 10 (a + 1) (b + 1) e1)
  apply blk2 a0 a1 a2 a3 a4 a5 B dqB a b ha hb (by omega) (by omega) (by omega) (by omega) R
    (fun h => hsome _ (r1.trans (cmpRun_succ_ne _ 9 (a + 2) (b + 2) h)))
  intro e2
  have r2 : cmpRun (bAt B) 12 a b = cmpRun (bAt B) 9 (a + 3) (b + 3) :=
    r1.trans (cmpRun_succ_eq _ 9 (a + 2) (b + 2) e2)
  apply blk3 a0 a1 a2 a3 a4 a5 B dqB a b ha hb (by omega) (by omega) (by omega) (by omega) R
    (fun h => hsome _ (r2.trans (cmpRun_succ_ne _ 8 (a + 3) (b + 3) h)))
  intro e3
  have r3 : cmpRun (bAt B) 12 a b = cmpRun (bAt B) 8 (a + 4) (b + 4) :=
    r2.trans (cmpRun_succ_eq _ 8 (a + 3) (b + 3) e3)
  apply blk4 a0 a1 a2 a3 a4 a5 B dqB a b ha hb (by omega) (by omega) (by omega) (by omega) R
    (fun h => hsome _ (r3.trans (cmpRun_succ_ne _ 7 (a + 4) (b + 4) h)))
  intro e4
  have r4 : cmpRun (bAt B) 12 a b = cmpRun (bAt B) 7 (a + 5) (b + 5) :=
    r3.trans (cmpRun_succ_eq _ 7 (a + 4) (b + 4) e4)
  apply blk5 a0 a1 a2 a3 a4 a5 B dqB a b ha hb (by omega) (by omega) (by omega) (by omega) R
    (fun h => hsome _ (r4.trans (cmpRun_succ_ne _ 6 (a + 5) (b + 5) h)))
  intro e5
  have r5 : cmpRun (bAt B) 12 a b = cmpRun (bAt B) 6 (a + 6) (b + 6) :=
    r4.trans (cmpRun_succ_eq _ 6 (a + 5) (b + 5) e5)
  apply blk6 a0 a1 a2 a3 a4 a5 B dqB a b ha hb (by omega) (by omega) (by omega) (by omega) R
    (fun h => hsome _ (r5.trans (cmpRun_succ_ne _ 5 (a + 6) (b + 6) h)))
  intro e6
  have r6 : cmpRun (bAt B) 12 a b = cmpRun (bAt B) 5 (a + 7) (b + 7) :=
    r5.trans (cmpRun_succ_eq _ 5 (a + 6) (b + 6) e6)
  apply blk7 a0 a1 a2 a3 a4 a5 B dqB a b ha hb (by omega) (by omega) (by omega) (by omega) R
    (fun h => hsome _ (r6.trans (cmpRun_succ_ne _ 4 (a + 7) (b + 7) h)))
  intro e7
  have r7 : cmpRun (bAt B) 12 a b = cmpRun (bAt B) 4 (a + 8) (b + 8) :=
    r6.trans (cmpRun_succ_eq _ 4 (a + 7) (b + 7) e7)
  apply blk8 a0 a1 a2 a3 a4 a5 B dqB a b ha hb (by omega) (by omega) (by omega) (by omega) R
    (fun h => hsome _ (r7.trans (cmpRun_succ_ne _ 3 (a + 8) (b + 8) h)))
  intro e8
  have r8 : cmpRun (bAt B) 12 a b = cmpRun (bAt B) 3 (a + 9) (b + 9) :=
    r7.trans (cmpRun_succ_eq _ 3 (a + 8) (b + 8) e8)
  apply blk9 a0 a1 a2 a3 a4 a5 B dqB a b ha hb (by omega) (by omega) (by omega) (by omega) R
    (fun h => hsome _ (r8.trans (cmpRun_succ_ne _ 2 (a + 9) (b + 9) h)))
  intro e9
  have r9 : cmpRun (bAt B) 12 a b = cmpRun (bAt B) 2 (a + 10) (b + 10) :=
    r8.trans (cmpRun_succ_eq _ 2 (a + 9) (b + 9) e9)
  apply blk10 a0 a1 a2 a3 a4 a5 B dqB a b ha hb (by omega) (by omega) (by omega) (by omega) R
    (fun h => hsome _ (r9.trans (cmpRun_succ_ne _ 1 (a + 10) (b + 10) h)))
  intro e10
  have r10 : cmpRun (bAt B) 12 a b = cmpRun (bAt B) 1 (a + 11) (b + 11) :=
    r9.trans (cmpRun_succ_eq _ 1 (a + 10) (b + 10) e10)
  apply blk11 a0 a1 a2 a3 a4 a5 B dqB a b ha hb (by omega) (by omega) (by omega) (by omega) R
    (fun h => hsome _ (r10.trans (cmpRun_succ_ne _ 0 (a + 11) (b + 11) h)))
  intro e11
  have r11 : cmpRun (bAt B) 12 a b = cmpRun (bAt B) 0 (a + 12) (b + 12) :=
    r10.trans (cmpRun_succ_eq _ 0 (a + 11) (b + 11) e11)
  exact hnone (r11.trans (cmpRun_zero _ _ _))

end Bzip2ProofLib.Fn.mainGtU

end
