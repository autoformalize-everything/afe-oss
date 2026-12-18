module

public import Bzip2ProofLib.StrictABI
public import ProofLib
public import ProofLib.ABI.V2
public import ProofLib.VDec.V2
public import Bzip2ProofLib.Atoms.Huffman
public import fn.BZ2_hbMakeCodeLengths.Decomp
public import fn.BZ2_hbMakeCodeLengths.Mem
public import fn.BZ2_hbMakeCodeLengths.Model
public import fn.BZ2_hbMakeCodeLengths.Outer
public import fn.BZ2_hbMakeCodeLengths.Head
public import fn.BZ2_hbMakeCodeLengths.Run
public import fn.BZ2_hbMakeCodeLengths.Entry
import ProofLib.IPM

/-!
# `BZ2_hbMakeCodeLengths` (`huffman.c:63-148`) over its AArch64 machine code, model level

`hbMakeCodeLengths_model` is `StrictAbiCallOk` for the 960 bytes (240 instructions) clang emits for the
function, with `modelSpec` as contract: `len` ends up holding `mcl freq maxLen` (`Model.lean`,
the Oracle's `makeCodeLengths` copied), `freq` is unchanged. `Proof.lean` shows `mcl` is the
Oracle's function and so derives the result for `Spec.hbMakeCodeLengthsSpec`. (The Oracle is not
a Lean `module`, so it cannot be imported here.)

The blocks are put together here from the lemmas of the other files:

* the frame (`frame_split`): clang's one 5176-byte alloca holds `parent` (`Int32[516]`, offset
  0), `weight` (`Int32[516]`, offset 2064), `heap` (`Int32[260]`, offset 4128) and 8 bytes it
  never touches; the arrays are given any contents (`iMaterialize`, `exists_wordsBytes`) and
  handed back uninitialised at the return (`ptsTo_uninit_of_full`);
* 0 to 4 (`Entry.lean`, `entry`): `huffman.c:79-80` and the sentinels of `huffman.c:87-89`
  (hoisted by clang), then the outer loop's head, block 5;
* 5 to 52 (`Run.lean`, `outer_run`): the outer loop `huffman.c:82-147`, by strong induction on
  the leaves' total count, then block 53;
* 53 (`ret53`): `huffman.c:148`, the return.

`memset` (block 5: clang's form of `parent[i] = -1`, `huffman.c:92`, for `i = 1 .. alphaSize`) is
the one callee that runs: the two `AssertH` calls (`huffman.c:98`, `112`) are unreachable when
`1 ≤ alphaSize ≤ 258` (`Head.lean`: from block 12 the run never reaches the call of block 13,
nor from block 43 the call of block 44), so the proof needs no contract for
`BZ2_bz__AssertH__fail`.
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VDec.IR VDec.Lift VDec.V2
open Bzip2ProofLib.Atoms.Huffman Bzip2ProofLib.Decomp.BZ2_hbMakeCodeLengths

/-- `UChar len[]` holding the lengths `L`, each mod `2 ^ 8` (`len[i-1] = j`, `huffman.c:119`). -/
@[expose] def lenBytes (L : Array Nat) : List (BitVec 8) := L.toList.map (BitVec.ofNat 8)

/-- `void BZ2_hbMakeCodeLengths(UChar *len, Int32 *freq, Int32 alphaSize, Int32 maxLen)` in
AAPCS64: `x0 = len`, `x1 = freq`, and the `Int32` arguments in the low 32 bits of `x2` and `x3`
(the upper halves are unspecified, as the ABI allows). `alphaSize` is the number of counts,
`F.size`.

Before the call `len` owns `alphaSize` bytes with any contents and `freq` holds the counts `F`
(as `Int32`s) under any fraction `dq` (read only). After it, `len` holds the model's lengths
`mcl F maxLen` and `freq` is unchanged. The stack is the function's 5296-byte frame and `sN`
bytes for `memset`. Everything else (other memory, callee-saved registers, return to `x30`) is
part of `AbiCallOk`. -/
@[expose] def modelSpec (F : Array Nat) (maxLen sN : Nat) (dq : Dfrac) : CallSpec :=
  .fn4_void (stackNeed := 5296 + sN)
    (pre := fun len freq alphaSize maxLenR =>
      ⌜alphaSize.setWidth 32 = BitVec.ofNat 32 F.size ∧
        maxLenR.setWidth 32 = BitVec.ofNat 32 maxLen⌝ ∗
      (∃ₛ bs : List (BitVec 8), ⌜bs.length = F.size⌝ ∗ ptsTo len .full bs) ∗
      ptsTo freq dq (natBytes F))
    (post := fun len freq _ _ =>
      ptsTo len .full (lenBytes (mcl F maxLen)) ∗ ptsTo freq dq (natBytes F))

/-! ## The frame -/

/-- clang's alloca (`hbMakeCodeLengthsIR.allocas = [5176]`): `parent` (2064 bytes) at 0,
`weight` (2064 bytes) at 2064, `heap` (1040 bytes) at 4128, the addresses the blocks use, and 8
bytes no block touches. -/
theorem frame_split (b : BitVec 64) :
    ptsToUninit b 5176 = (ptsToUninit b 2064 ∗ ptsToUninit (b + 2064#64) 2064 ∗
      ptsToUninit (b + 4128#64) 1040 ∗ ptsToUninit (b + 5168#64) 8) := by
  rw [show 5176 = 2064 + (2064 + (1040 + 8)) from rfl, ptsToUninit_split b 2064 _ (by omega),
    ptsToUninit_split_at b 2064 2064 _ (by omega),
    ptsToUninit_split_at b (2064 + 2064) 1040 8 (by omega)]

/-! ## The counts' bound -/

theorem mem_le_sum : ∀ (l : List Nat) (x : Nat), x ∈ l → x ≤ l.sum
  | [], _, h => absurd h List.not_mem_nil
  | y :: ys, x, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with h1 | h1
    · omega
    · have := mem_le_sum ys x h1
      omega

theorem elem_le_sum (F : Array Nat) (i : Nat) (hi : i < F.size) : F[i]! ≤ F.toList.sum := by
  rw [getElem!_pos F i hi]
  exact mem_le_sum _ _ (Array.getElem_mem_toList hi)

/-! ## The return -/

/-- Block 53 (`huffman.c:148`): restore the callee-saved registers and return. -/
theorem ret53 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {tailPost : List Val → SepProp} (Q : SepProp) :
    Q ⊢ VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase (fun _ => Q) 53 [] tailPost := by
  iStart as hQ
  wp_steps
  simp only [hbMakeCodeLengths_ir_53]
  wp_ret_raw
  iExact hQ

/-- The bytes at the return are the model's lengths: `outer_run` gives them entry by entry, as
the outer loop's (`mcl_eq`, `outer_eq`), and there are `alphaSize` of them. -/
theorem lenBytes_eq (F : Array Nat) (maxLen : Nat) (Lb : List (BitVec 8))
    (hLb : Lb.length = F.size)
    (hsz : (outerLoop F.size maxLen (initWeight F) (Array.replicate F.size 0)).2.size = F.size)
    (hk : ∀ k, k < F.size → Lb[k]! = BitVec.ofNat 8
      (outerLoop F.size maxLen (initWeight F) (Array.replicate F.size 0)).2[k]!) :
    Lb = lenBytes (mcl F maxLen) := by
  rw [mcl_eq, outer_eq]
  unfold lenBytes
  apply List.ext_getElem
  · simp only [List.length_map, Array.length_toList, hsz, hLb]
  · intro k h1 h2
    have h := hk k (by omega)
    rw [getElem!_pos Lb k h1] at h
    rw [h, List.getElem_map, Array.getElem_toList, getElem!_pos _ k (by omega)]

/-! ## The whole function -/

/-- The function from its entry (block 0) to its return, for any call configuration whose
`memset` (symbol 1) is called the way `hchk` checks: with `memset`'s contract, `len`'s
`alphaSize` bytes, the counts and the uninitialised frame, the run returns with `len` holding
`mcl F maxLen` and the frame given back. -/
theorem from0 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    (a0 a1 a2 a3 : BitVec 64) (F : Array Nat) (dq : Dfrac) (maxLen sN : Nat)
    (h2 : a2.setWidth 32 = BitVec.ofNat 32 F.size)
    (h3 : a3.setWidth 32 = BitVec.ofNat 32 maxLen)
    (hα : 1 ≤ F.size) (hα258 : F.size ≤ 258) (hsum : F.toList.sum ≤ 2 ^ 22)
    (h15 : 15 ≤ maxLen) (hmax : maxLen < 2 ^ 31)
    (hchk : cfg.checkCall (some 1) 3 1 (memsetSpec sN).sig false (cfg.symSimdSig 1).1 0 = true)
    (Lb : List (BitVec 8)) (hLb : Lb.length = F.size) :
    (FnSpecAt onExit (cfg.symAddr 1) (memsetSpec sN) ∗ ptsTo a0 .full Lb ∗
      ptsTo a1 dq (natBytes F) ∗ ptsToUninit (allocaBase 0) 5176) ⊢
      VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase
        (fun _ => (ptsTo a0 .full (lenBytes (mcl F maxLen)) ∗ ptsTo a1 dq (natBytes F)) ∗
          ptsToUninit (allocaBase 0) 5176 ∗ emp)
        0 [.i64 a0, .i64 a1, .i64 a2, .i64 a3] tailPost := by
  have hF : ∀ i, i < F.size → F[i]! < 2 ^ 23 := fun i hi => by
    have := elem_le_sum F i hi
    omega
  have hT : leafSum (initWeight F) F.size + F.size ≤ 2 ^ 23 := by
    have := leafSum_init F hF
    omega
  -- Block 53: the return, with the arrays given back to the frame.
  have hk53 : ∀ (Lb' : List (BitVec 8)) (Wm' Hm' Pm' : List (BitVec 32)), Lb'.length = F.size →
      (outerLoop F.size maxLen (initWeight F) (Array.replicate F.size 0)).2.size = F.size →
      (∀ k, k < F.size → Lb'[k]! = BitVec.ofNat 8
        (outerLoop F.size maxLen (initWeight F) (Array.replicate F.size 0)).2[k]!) →
      Wm'.length = 516 → Hm'.length = 260 → Pm'.length = 516 →
      (FnSpecAt onExit (cfg.symAddr 1) (memsetSpec sN) ∗
       ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm') ∗
       ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm') ∗
       ptsTo (allocaBase 0) .full (wordsBytes Pm') ∗ ptsTo a0 .full Lb' ∗
       (ptsTo a1 dq (natBytes F) ∗ ptsToUninit (allocaBase 0 + 5168#64) 8)) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase
          (fun _ => (ptsTo a0 .full (lenBytes (mcl F maxLen)) ∗ ptsTo a1 dq (natBytes F)) ∗
            ptsToUninit (allocaBase 0) 5176 ∗ emp) 53 [] tailPost := by
    intro Lb' Wm' Hm' Pm' hLb' hsz hk l1 l2 l3
    have hLbeq := lenBytes_eq F maxLen Lb' hLb' hsz hk
    subst hLbeq
    iStart as ⟨hms, hW, hH, hP, hl, hfreq, hS⟩
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 2064#64) (wordsBytes Wm')) with [hW] as hW
    iMod (ptsTo_uninit_of_full (allocaBase 0 + 4128#64) (wordsBytes Hm')) with [hH] as hH
    iMod (ptsTo_uninit_of_full (allocaBase 0) (wordsBytes Pm')) with [hP] as hP
    rw [wordsBytes_length, wordsBytes_length, wordsBytes_length, l1, l2, l3, frame_split]
    iApply (ret53 _)
    iFrame
  -- Blocks 5 to 52: the outer loop, from the weights of `huffman.c:79-80` and `len` as given.
  have hk5 : ∀ Wm' Hm' Pm' : List (BitVec 32), Wm'.length = 516 → Hm'.length = 260 →
      Pm'.length = 516 → Rel Wm' ((initWeight F).set! 0 0) F.size → Hm'[0]! = 0#32 →
      (ptsTo a1 dq (natBytes F) ∗ ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm') ∗
       ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm') ∗
       ptsTo (allocaBase 0) .full (wordsBytes Pm') ∗
       (FnSpecAt onExit (cfg.symAddr 1) (memsetSpec sN) ∗ ptsTo a0 .full Lb ∗
        ptsToUninit (allocaBase 0 + 5168#64) 8)) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase
          (fun _ => (ptsTo a0 .full (lenBytes (mcl F maxLen)) ∗ ptsTo a1 dq (natBytes F)) ∗
            ptsToUninit (allocaBase 0) 5176 ∗ emp) 5
          [.i64 (BitVec.ofNat 64 (4 * F.size)), .i64 (BitVec.ofNat 64 F.size),
           .i64 (BitVec.ofNat 64 F.size), .i64 (BitVec.ofNat 64 F.size), .i64 a0,
           .i64 (BitVec.ofNat 64 maxLen), .i64 (BitVec.ofNat 64 (F.size + 1)),
           .i64 (BitVec.zeroExtend 64 0xffffffff#32),
           .i64 (BitVec.ofNat 64 (4 * (F.size + 1)))] tailPost := by
    intro Wm' Hm' Pm' l1 l2 l3 hrel hH0
    iStart as ⟨hfreq, hW, hH, hP, hms, hl, hS⟩
    iApply (outer_run sN F.size (leafSum (initWeight F) F.size) maxLen hα hα258 hT hmax h15 a0
      (BitVec.zeroExtend 64 0xffffffff#32) (by decide)
      (ptsTo a1 dq (natBytes F) ∗ ptsToUninit (allocaBase 0 + 5168#64) 8) hchk _ (initWeight F)
      (Array.replicate F.size 0) Wm' Hm' Pm' Lb rfl (initWeight_ok F hF) l1 l2 l3 hrel hH0
      (by simp) hLb hk53)
    iFrame
  -- Blocks 0 to 4, from the frame cut into the three arrays (any contents) and 8 spare bytes.
  iStart as ⟨hms, hl, hfreq, hfr⟩
  iDestruct (frame_split (allocaBase 0)) with [hfr] as ⟨hP, hW, hH, hS⟩
  iMaterialize hP as ⟨%bsP, %hbsP, hP⟩
  iMaterialize hW as ⟨%bsW, %hbsW, hW⟩
  iMaterialize hH as ⟨%bsH, %hbsH, hH⟩
  obtain ⟨Pm, hPm, rfl⟩ := exists_wordsBytes bsP 516 (by omega)
  obtain ⟨Wm, hWm, rfl⟩ := exists_wordsBytes bsW 516 (by omega)
  obtain ⟨Hm, hHm, rfl⟩ := exists_wordsBytes bsH 260 (by omega)
  iApply (entry a0 a1 a2 a3 F dq maxLen h2 h3 hα hα258 hmax hF Wm Hm Pm hWm hHm hPm
    (FnSpecAt onExit (cfg.symAddr 1) (memsetSpec sN) ∗ ptsTo a0 .full Lb ∗
      ptsToUninit (allocaBase 0 + 5168#64) 8) hk5)
  iFrame

/-- The configuration `CallCfg.ofFn` gives the function's calls when callees may use `sN`
bytes of stack. -/
abbrev hbMakeCodeLengthsCfg (pl : LinkPlacement) (sN : Nat) : CallCfg :=
  CallCfg.ofFn pl hbMakeCodeLengthsMachCFG hbMakeCodeLengthsHints sN .sysv

/-- Symbol 1 of the decompiled calls is `memset` (`Decomp.lean`: `symSigs`). -/
theorem cfg_memset (pl : LinkPlacement) (sN : Nat) :
    (hbMakeCodeLengthsCfg pl sN).symAddr 1 = pl.symAddr "memset" := by
  simp [CallCfg.ofFn, symAddrOfSigs, hbMakeCodeLengthsMachCFG, LinkPlacement.targetBase]

/-- The call of block 5 (`bl memset`, three arguments, one result) fits `memsetSpec sN`. -/
theorem cfg_memset_call (pl : LinkPlacement) (sN : Nat) :
    (hbMakeCodeLengthsCfg pl sN).checkCall (some 1) 3 1 (memsetSpec sN).sig false
      ((hbMakeCodeLengthsCfg pl sN).symSimdSig 1).1 0 = true := by
  simp [CallCfg.checkCall, CallCfg.ofFn, hbMakeCodeLengthsMachCFG, CallSig.fitsCall, memsetSpec,
    CallSpec.fn3]
  exact ⟨by decide, ⟨⟨rfl, rfl⟩, Nat.le_refl _⟩, rfl⟩

/-- `FnV2Ok` over the decompiled blocks: `v2_start`, then `from0`. -/
theorem hbMakeCodeLengths_fnV2Ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (F : Array Nat) (maxLen sN : Nat) (dq : Dfrac)
    (hα : 1 ≤ F.size) (hα258 : F.size ≤ 258) (hsum : F.toList.sum ≤ 2 ^ 22)
    (h15 : 15 ≤ maxLen) (hmax : maxLen < 2 ^ 31)
    (hmemset : ctx ⊢ FnSpecAt onExit (pl.symAddr "memset") (memsetSpec sN)) :
    FnV2Ok onExit (hbMakeCodeLengthsCfg pl sN) ctx hbMakeCodeLengthsIR
      (modelSpec F maxLen sN dq) := by
  have hms : ctx ⊢ FnSpecAt onExit ((hbMakeCodeLengthsCfg pl sN).symAddr 1) (memsetSpec sN) := by
    rw [cfg_memset]
    exact hmemset
  have hchk := cfg_memset_call pl sN
  unfold modelSpec
  v2_start as [#hctx [[%hargs [hlen hfreq]] hfr]]
  obtain ⟨h2, h3⟩ := hargs
  iDestruct (hms) with [#hctx] as #hm
  iDestruct hlen as ⟨%Lb, %hLb, hlen⟩
  iApply (from0 (cfg := hbMakeCodeLengthsCfg pl sN) a0 a1 a2 a3 F dq maxLen sN h2 h3 hα hα258
    hsum h15 hmax hchk Lb hLb)
  iFrame

/-- The machine model contract for a `memset` satisfying the current execution anchors. -/
theorem hbMakeCodeLengths_model_withOom (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (F : Array Nat) (maxLen sN : Nat) (dq : Dfrac)
    (hα : 1 ≤ F.size) (hα258 : F.size ≤ 258) (hsum : F.toList.sum ≤ 2 ^ 22)
    (h15 : 15 ≤ maxLen) (hmax : maxLen < 2 ^ 31)
    (hcode : ctx ⊢ CodeAtomLoaded bZ2_hbMakeCodeLengthsAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded bZ2_hbMakeCodeLengthsAtom pl)
    (hmemset : ctx ⊢ FnSpecAt onExit (pl.symAddr "memset") (memsetSpec sN)) :
    AbiCallOk onExit (pl.atomAddr bZ2_hbMakeCodeLengthsAtom.id) ctx
      (modelSpec F maxLen sN dq).toAbiSpec :=
  liftFn_abiCallOk_decompiled_withMaxCalleeStack bZ2_hbMakeCodeLengthsAtom
    hbMakeCodeLengthsMachCFG hbMakeCodeLengthsHints hbMakeCodeLengthsIR (modelSpec F maxLen sN dq)
    sN hcode hven hbMakeCodeLengths_decompiled
    (hbMakeCodeLengths_fnV2Ok onExit pl ctx F maxLen sN dq hα hα258 hsum h15 hmax hmemset)
    (hstack := rfl)
    (hchkShape := by dsimp only [modelSpec, CallSpec.fn4_void, CallSig.c]; decide)

/-- `BZ2_hbMakeCodeLengths` as compiled by clang -O2 for AArch64 meets `modelSpec`, for every
placement of its code atom, under the hypotheses of `Proof.hbMakeCodeLengths_refines`. -/
theorem hbMakeCodeLengths_model (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (F : Array Nat) (maxLen sN : Nat) (dq : Dfrac)
    (hα : 1 ≤ F.size) (hα258 : F.size ≤ 258) (hsum : F.toList.sum ≤ 2 ^ 22)
    (h15 : 15 ≤ maxLen) (hmax : maxLen < 2 ^ 31)
    (hcode : ctx ⊢ CodeAtomLoaded bZ2_hbMakeCodeLengthsAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded bZ2_hbMakeCodeLengthsAtom pl)
    (hmemset : ctx ⊢ StrictFnSpecAt onExit (pl.symAddr "memset") (memsetSpec sN)) :
    StrictAbiCallOk onExit (pl.atomAddr bZ2_hbMakeCodeLengthsAtom.id) ctx
      (modelSpec F maxLen sN dq).toAbiSpec :=
  strict_abi_call_ok_of_context
    (hbMakeCodeLengths_model_withOom onExit pl (strictMode ∗ ctx) F maxLen sN dq hα hα258 hsum h15 hmax
      ((sepConj_elim_right strictMode ctx).trans hcode)
      ((sepConj_elim_right strictMode ctx).trans hven)
      (fn_spec_at_of_strict_context hmemset))

end Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths
