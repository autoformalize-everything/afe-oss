module

public import fn.BZ2_hbCreateDecodeTables.Count
public import fn.BZ2_hbCreateDecodeTables.Perm
public import Bzip2ProofLib.Atoms.Huffman
public import ProofLib.VDec.V2
public import ProofLib.ABI.V2
public import fn.BZ2_hbCreateDecodeTables.Decomp
import fn.BZ2_hbCreateDecodeTables.Arith
import ProofLib.IPM

/-!
# `BZ2_hbCreateDecodeTables` (`huffman.c:170-200`) over its AArch64 machine code, model level

`hbCreateDecodeTables_model` is `AbiCallOk` for the 588 bytes clang emits for the function with
`modelSpec` as contract: `Spec.hbCreateDecodeTablesSpec`'s precondition, and a postcondition
whose tables are the folds of `Model.lean` (`limitOf`, `baseOf`, `permOuter`) of the counts
`countsOf L`. `Proof.lean` shows those are the Oracle's tables and so derives the result for
`Spec.hbCreateDecodeTablesSpec`. (The Oracle is not a Lean `module`, so it cannot be imported here.)

The blocks are clang's (`-O2`); the other files take them in order:

* 0 (`0x0`): `cmp w4, w5; b.le` to 5, else 1 (`minLen > maxLen`: no `perm` entry);
* 5 to 11 (`Perm.lean`): `huffman.c:180-183`, then 1;
* 1 to 4 and 12 (`Count.lean`): `huffman.c:185-186`, then 13;
* 13 (`Tables.lean`): `huffman.c:188-190`, then 14 or 16;
* 14 to 18 (`Tail.lean`): `huffman.c:191-199`, then 19, which returns.
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_hbCreateDecodeTables

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VDec.IR VDec.Lift VDec.V2
open Bzip2ProofLib.Atoms.Huffman Bzip2ProofLib.Decomp.BZ2_hbCreateDecodeTables

/-- The counts `huffman.c:185-186` leave in `base`: `C[l + 1]` symbols have length `l`. -/
@[expose] def countsOf (L : Array UInt8) : Array Int :=
  countFold L 0 L.size (Array.replicate 23 0)

/-- `Spec.hbCreateDecodeTablesSpec` with the model's tables in the postcondition. -/
@[expose] def modelSpec (L : Array UInt8) (P : Array Nat) (mn mx : Nat) (dq : Dfrac) : CallSpec :=
  .fn7_void (stackNeed := 48)
    (pre := fun limit base perm length minLen maxLen alphaSize =>
      ⌜minLen.setWidth 32 = BitVec.ofNat 32 mn ∧ maxLen.setWidth 32 = BitVec.ofNat 32 mx ∧
        alphaSize.setWidth 32 = BitVec.ofNat 32 L.size⌝ ∗
      ptsToUninit limit 92 ∗ ptsToUninit base 92 ∗ ptsTo perm .full (natBytes P) ∗
      ptsTo length dq (lenBytes L))
    (post := fun limit base perm length _ _ _ =>
      ptsTo limit .full (intBytes (limitOf (countsOf L) mn mx)) ∗
      ptsTo base .full (intBytes (baseOf (countsOf L) mn mx)) ∗
      ptsTo perm .full (natBytes (permOuter L mn (mx + 1 - mn) (P, 0)).1) ∗
      ptsTo length dq (lenBytes L))

/-- Block 19 (`huffman.c:200`): restore `x19`..`x23` and return. -/
theorem ret19 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {tailPost : List Val → SepProp} (Q : SepProp) :
    Q ⊢ wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase (fun _ => Q ∗ emp) 19 [] tailPost := by
  iStart as hQ
  wp_steps
  wp_ret

/-- Block 0 (`cmp w4, w5; b.le`: does the loop of `huffman.c:181` run at all?) and everything
after it. -/
theorem from0 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a2 a3 a4 a5 a6 : BitVec 64) (L : Array UInt8) (P : Array Nat) (mn mx : Nat)
    (dq : Dfrac) (h4 : a4.setWidth 32 = BitVec.ofNat 32 mn)
    (h5 : a5.setWidth 32 = BitVec.ofNat 32 mx) (h6 : a6.setWidth 32 = BitVec.ofNat 32 L.size)
    (hmn : mn < 2 ^ 31) (hmx : mx ≤ 21) (hLs : L.size < 2 ^ 31)
    (hL : ∀ i < L.size, L[i]!.toNat ≤ 21) (hP : L.size ≤ P.size)
    (hk : (ptsTo a0 .full (intBytes (limitOf (countsOf L) mn mx)) ∗
        ptsTo a1 .full (intBytes (baseOf (countsOf L) mn mx)) ∗
        ptsTo a2 .full (natBytes (permOuter L mn (mx + 1 - mn) (P, 0)).1) ∗
        ptsTo a3 dq (lenBytes L)) ⊢
      wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 19 [] tailPost) :
    (ptsToUninit a0 92 ∗ ptsToUninit a1 92 ∗ ptsTo a2 .full (natBytes P) ∗
        ptsTo a3 dq (lenBytes L)) ⊢
      wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 0
        [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] tailPost := by
  have k1 := from1 (onExit := onExit) (cfg := cfg) (allocaBase := allocaBase) (post := post)
    (tailPost := tailPost) a0 a1 a3 a4 a5 a6 mn mx h4 h5 hmn hmx L h6 hLs hL dq
    (ptsTo a2 .full (natBytes (permOuter L mn (mx + 1 - mn) (P, 0)).1)) (by
      iStart as ⟨hl, hb, hlen, hp⟩
      iApply (hk)
      iFrame)
  iStart as ⟨hlim, hbase, hperm, hlen⟩
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, h4, h5]
  wp_branch hbr
  · -- `minLen <= maxLen`: the `perm` loops first
    have hle : mn ≤ mx := by
      simp only [AtomSep.conditionHolds_LE_subPState] at hbr
      rw [sle_ofNat32 mn mx hmn (by omega)] at hbr
      simp only [decide_eq_true_eq] at hbr
      exact hbr
    iApply (from5 (onExit := onExit) (cfg := cfg) (allocaBase := allocaBase) (post := post)
      (tailPost := tailPost) a0 a1 a2 a3 a4 a5 a6 L hLs h6 mn mx h4 h5 hle hmx P hP dq
      (ptsToUninit a0 92 ∗ ptsToUninit a1 92) (by
        iStart as ⟨hp, hl, ⟨hu0, hu1⟩⟩
        iApply (k1)
        iFrame))
    iFrame
  · -- `minLen > maxLen`: `perm` is left as it is
    have hgt : mx < mn := by
      simp only [AtomSep.conditionHolds_LE_subPState] at hbr
      rw [sle_ofNat32 mn mx hmn (by omega)] at hbr
      simp only [decide_eq_false_iff_not, Nat.not_le] at hbr
      exact hbr
    have h0 : permOuter L mn (mx + 1 - mn) (P, 0) = (P, 0) := by
      rw [show mx + 1 - mn = 0 by omega]
      rfl
    rw [h0] at k1
    iApply (k1)
    iFrame

private theorem hbCreateDecodeTables_fnV2Ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (L : Array UInt8) (P : Array Nat) (mn mx : Nat) (dq : Dfrac)
    (hmn : mn < 2 ^ 31) (hmx : mx ≤ 21) (hLs : L.size < 2 ^ 31)
    (hL : ∀ i < L.size, L[i]!.toNat ≤ 21) (hP : L.size ≤ P.size) :
    FnV2Ok onExit (CallCfg.ofFn pl hbCreateDecodeTablesMachCFG hbCreateDecodeTablesHints 0 .sysv)
      (CodeAtomLoaded bZ2_hbCreateDecodeTablesAtom pl) hbCreateDecodeTablesIR
      (modelSpec L P mn mx dq) := by
  unfold modelSpec
  v2_start as [#hctx [%hargs [hlim [hbase [hperm hlen]]]]]
  obtain ⟨h4, h5, h6⟩ := hargs
  iApply (from0 a0 a1 a2 a3 a4 a5 a6 L P mn mx dq h4 h5 h6 hmn hmx hLs hL hP (ret19 _))
  iFrame

/-- `BZ2_hbCreateDecodeTables` as compiled by clang -O2 for AArch64 meets `modelSpec`, for every
placement of its code atom, when `minLen < 2 ^ 31`, `maxLen <= 21`, `alphaSize < 2 ^ 31`, every
length is at most 21, and `perm` has at least `alphaSize` entries. -/
theorem hbCreateDecodeTables_model (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (L : Array UInt8) (P : Array Nat) (mn mx : Nat) (dq : Dfrac)
    (hmn : mn < 2 ^ 31) (hmx : mx ≤ 21) (hLs : L.size < 2 ^ 31)
    (hL : ∀ i < L.size, L[i]!.toNat ≤ 21) (hP : L.size ≤ P.size) :
    AbiCallOk onExit (pl.atomAddr bZ2_hbCreateDecodeTablesAtom.id)
      (CodeAtomLoaded bZ2_hbCreateDecodeTablesAtom pl) (modelSpec L P mn mx dq).toAbiSpec :=
  liftFn_abiCallOk_decompiled_noRelocs bZ2_hbCreateDecodeTablesAtom hbCreateDecodeTablesMachCFG
    hbCreateDecodeTablesHints hbCreateDecodeTablesIR (modelSpec L P mn mx dq) Entails.rfl
    hbCreateDecodeTables_decompiled
    (hbCreateDecodeTables_fnV2Ok onExit pl L P mn mx dq hmn hmx hLs hL hP)
    (hchkSpec := by dsimp only [modelSpec, CallSpec.fn7_void]; decide)

end Bzip2ProofLib.Fn.BZ2_hbCreateDecodeTables
