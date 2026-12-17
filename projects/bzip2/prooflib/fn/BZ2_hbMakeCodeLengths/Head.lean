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
public import fn.BZ2_hbMakeCodeLengths.Lengths
public import fn.BZ2_hbMakeCodeLengths.Tree
public import fn.BZ2_hbMakeCodeLengths.Outer
public import fn.BZ2_hbMakeCodeLengths.Merge
public import fn.BZ2_hbMakeCodeLengths.Pass
import ProofLib.IPM
import ProofLib.VDec.High.Norm

/-!
# `BZ2_hbMakeCodeLengths`: the start of a trip of the outer loop (`huffman.c:84-98`)

Block 5: clang's form of `parent[i] = -1` for `i = 1 .. alphaSize` (`huffman.c:92`) is one call
`memset(&parent[1], 0xff, 4 * alphaSize)`, made through `memsetSpec`, the contract this proof
assumes of the C library's `memset`. Then the heap build (`build_loop`, blocks 6-11), the test of
`AssertH(nHeap < BZ_MAX_ALPHA_SIZE + 2, 2001)` (block 12; the call, block 13, is not made), the
test `nHeap > 1` before the merge loop (block 14), the merge loop (`merge_loop`, blocks 15-42),
and the test of `AssertH(nNodes < 2 * BZ_MAX_ALPHA_SIZE, 2002)` (block 43; the call, block 44, is
not made).
-/

public section
set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VDec.IR VDec.Lift VDec.V2
open Bzip2ProofLib.Atoms.Huffman Bzip2ProofLib.Decomp.BZ2_hbMakeCodeLengths

/-- The contract assumed of the C library's `void *memset(void *s, int c, size_t n)` (C11
7.24.6.1) in AAPCS64, with `sN` bytes of stack: given the `n` bytes at `s` (any contents), it
returns with each of them `(unsigned char) c`. Nothing is said of the result register (the code
ignores it). -/
@[expose] def memsetSpec (sN : Nat) : CallSpec :=
  .fn3 (stackNeed := sN)
    (pre := fun s _ n => ∃ₛ bs : List (BitVec 8), ⌜bs.length = n.toNat⌝ ∗ ptsTo s .full bs)
    (post := fun s c n _ => ptsTo s .full (List.replicate n.toNat (c.setWidth 8)))

theorem memsetSpec_pre (sN : Nat) (args : List AbiVal) :
    (memsetSpec sN).pre args = ∃ₛ bs : List (BitVec 8),
      ⌜bs.length = (CallSpec.a64 args 2).toNat⌝ ∗ ptsTo (CallSpec.a64 args 0) .full bs := rfl

theorem memsetSpec_post (sN : Nat) (args rets : List AbiVal) :
    (memsetSpec sN).post args rets = ptsTo (CallSpec.a64 args 0) .full
      (List.replicate (CallSpec.a64 args 2).toNat ((CallSpec.a64 args 1).setWidth 8)) := rfl

/-- `parent` after block 5's `memset`: words `1 .. α` are `-1`. -/
@[expose] def memsetParents (Pm : List (BitVec 32)) (α : Nat) : List (BitVec 32) :=
  Pm.take 1 ++ List.replicate α 0xffffffff#32 ++ Pm.drop (α + 1)

theorem wordsBytes_replicate_ff (α : Nat) :
    wordsBytes (List.replicate α 0xffffffff#32) = List.replicate (4 * α) 0xff#8 := by
  induction α with
  | zero => rfl
  | succ α ih =>
    rw [List.replicate_succ, wordsBytes_cons, ih,
      show 4 * (α + 1) = 4 * α + 1 + 1 + 1 + 1 by omega]
    simp only [List.replicate_succ]
    rfl

theorem memsetParents_length (Pm : List (BitVec 32)) (α : Nat) (hα : α + 1 ≤ Pm.length) :
    (memsetParents Pm α).length = Pm.length := by
  simp only [memsetParents, List.length_append, List.length_take, List.length_replicate,
    List.length_drop]
  omega

theorem memsetParents_get (Pm : List (BitVec 32)) (α k : Nat) (hα : α + 1 ≤ Pm.length)
    (hk1 : 1 ≤ k) (hkα : k ≤ α) : (memsetParents Pm α)[k]! = 0xffffffff#32 := by
  have hl : (Pm.take 1).length = 1 := by simp; omega
  unfold memsetParents
  rw [List.append_assoc, getElem!_pos _ k (by simp; omega), List.getElem_append_right (by omega),
    List.getElem_append_left (by simp; omega)]
  simp

/-- Block 5, the outer loop's head (`huffman.c:82-92`): `memset(&parent[1], 0xff, 4 * alphaSize)`
through the `memsetSpec` contract in the context, then the heap build's entry (block 8). -/
theorem block5 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (sN α : Nat) (hα : 1 ≤ α) (hα258 : α ≤ 258)
    (lenp x19 x26 x22 x28 : BitVec 64) (Pm : List (BitVec 32)) (hPm : Pm.length = 516)
    (R : SepProp)
    (hchk : cfg.checkCall (some 1) 3 1 (memsetSpec sN).sig false (cfg.symSimdSig 1).1 0 = true)
    (hk : (FnSpecAt onExit (cfg.symAddr 1) (memsetSpec sN) ∗
        ptsTo (allocaBase 0) .full (wordsBytes (memsetParents Pm α)) ∗ R) ⊢
      VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 8
        [.i64 (BitVec.ofNat 64 0), .i64 (BitVec.ofNat 64 (0 + 1)), .i64 (BitVec.ofNat 64 α),
         .i64 (BitVec.ofNat 64 α), .i64 (BitVec.ofNat 64 α), .i64 lenp, .i64 x19, .i64 x26,
         .i64 x22, .i64 x28, .i64 (BitVec.ofNat 64 (4 * α))] tailPost) :
    (FnSpecAt onExit (cfg.symAddr 1) (memsetSpec sN) ∗
      ptsTo (allocaBase 0) .full (wordsBytes Pm) ∗ R) ⊢
      VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 5
        [.i64 (BitVec.ofNat 64 (4 * α)), .i64 (BitVec.ofNat 64 α), .i64 (BitVec.ofNat 64 α),
         .i64 (BitVec.ofNat 64 α), .i64 lenp, .i64 x19, .i64 x26, .i64 x22, .i64 x28]
        tailPost := by
  iStart as ⟨#hms, hPr, hR⟩
  wp_steps
  iFocus hPr at 4, 4 * α as [hm hmback]
  · rw [wordsBytes_length]; omega
  have hbytes : List.take 4 (wordsBytes Pm) ++ List.replicate (4 * α) 0xff#8 ++
      List.drop (4 + 4 * α) (wordsBytes Pm) = wordsBytes (memsetParents Pm α) := by
    have h1 := wordsBytes_take Pm 1
    have h2 := wordsBytes_drop Pm (α + 1)
    rw [show 4 * 1 = 4 from rfl] at h1
    rw [show 4 * (α + 1) = 4 + 4 * α by omega] at h2
    unfold memsetParents
    rw [wordsBytes_append, wordsBytes_append, wordsBytes_replicate_ff, ← h1, ← h2]
  have hn : (BitVec.ofNat 64 (4 * α)).toNat = 4 * α := by
    simp only [BitVec.toNat_ofNat]; omega
  wp_call (memsetSpec sN)
  simp only [memsetSpec_pre, memsetSpec_post, CallSpec.a64, hn]
  iSplitL [hm]
  · iExists (List.take (4 * α) (List.drop 4 (wordsBytes Pm)))
    iSplitL []
    · iPureIntro
      simp only [List.length_take, List.length_drop, wordsBytes_length]
      omega
    · iExact hm
  · iIntros r0 hpost
    rw [show (BitVec.zeroExtend 64 255#32).setWidth 8 = 0xff#8 from by decide]
    iSpecialize hmback with (List.replicate (4 * α) 0xff#8) %(by simp) hpost
    rw [hbytes]
    wp_steps
    wp_jump
    rw [show BitVec.zeroExtend 64 1#32 = BitVec.ofNat 64 (0 + 1) from by decide]
    iApply (hk)
    iFrame


/-- Blocks 12, 14 and 15 after the heap build: `AssertH(nHeap < 260, 2001)` holds (block 12; the
call, block 13, is not made) since `nHeap = alphaSize ≤ 258`; then `nHeap > 1` (block 14) decides
between the merge loop's head (block 18, through block 15) and the lengths loop (block 45). -/
theorem block12 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (α : Nat) (hα : 1 ≤ α) (hα258 : α ≤ 258) (lenp x19 x26 x22 x28 s1 : BitVec 64) (M : SepProp)
    (h45 : α < 2 → M ⊢ VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 45
      [.i64 lenp, .i64 x19, .i64 x26, .i64 x28, .i64 s1, .i64 (BitVec.ofNat 64 α),
       .i64 (BitVec.ofNat 64 α), .i64 (BitVec.ofNat 64 α), .i64 x22] tailPost)
    (h18 : 2 ≤ α → M ⊢ VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 18
      [.i64 (BitVec.ofNat 64 α), .i64 (BitVec.ofNat 64 α), .i64 x22, .i64 lenp, .i64 x19,
       .i64 x26, .i64 x28, .i64 s1, .i64 (BitVec.ofNat 64 α), .i64 (BitVec.ofNat 64 α),
       .i64 (BitVec.ofNat 64 α)] tailPost) :
    M ⊢ VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 12
      [.i64 (BitVec.ofNat 64 α), .i64 (BitVec.ofNat 64 α), .i64 (BitVec.ofNat 64 α), .i64 lenp,
       .i64 x19, .i64 x26, .i64 x22, .i64 x28, .i64 s1] tailPost := by
  iStart as hM
  wp_steps
  wp_branch hbr
  · wp_steps
    wp_branch hbr2
    · rw [conditionHolds_LT_subPState, trunc_ofNat64,
        show (2#32 : BitVec 32) = BitVec.ofNat 32 2 from rfl,
        slt_ofNat32 α 2 (by omega) (by omega)] at hbr2
      iApply (h45 (of_decide_eq_true hbr2))
      iExact hM
    · rw [conditionHolds_LT_subPState, trunc_ofNat64,
        show (2#32 : BitVec 32) = BitVec.ofNat 32 2 from rfl,
        slt_ofNat32 α 2 (by omega) (by omega)] at hbr2
      have h2 : 2 ≤ α := by have := of_decide_eq_false hbr2; omega
      wp_steps
      wp_jump
      iApply (h18 h2)
      iExact hM
  · rw [conditionHolds_CC_subPState_toNat, trunc_ofNat64] at hbr
    simp only [BitVec.toNat_ofNat] at hbr
    have := of_decide_eq_false hbr
    omega

/-- Block 43, after the merge loop: `AssertH(nNodes < 516, 2002)` holds (the call, block 44, is
not made) since the last pass started from `nNodes = N < 515`. -/
theorem block43 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (N : Nat) (hN : N < 515) (lenp x19 x26 x28 s1 x23 x20 s0 x22 : BitVec 64) (M : SepProp)
    (h45 : M ⊢ VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 45
      [.i64 lenp, .i64 x19, .i64 x26, .i64 x28, .i64 s1, .i64 x23, .i64 x20, .i64 s0, .i64 x22]
      tailPost) :
    M ⊢ VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 43
      [.i64 (BitVec.ofNat 64 N), .i64 lenp, .i64 x19, .i64 x26, .i64 x28, .i64 s1, .i64 x23,
       .i64 x20, .i64 s0, .i64 x22] tailPost := by
  iStart as hM
  wp_steps
  wp_branch hbr
  · iApply (h45)
    iExact hM
  · rw [conditionHolds_LT_subPState, show (515#64 : BitVec 64) = BitVec.ofNat 64 515 from rfl,
      slt_ofNat64 N 515 (by omega) (by omega)] at hbr
    have := of_decide_eq_false hbr
    omega

end Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths
