import fn.BZ2_hbAssignCodes.Proof
import fn.BZ2_hbAssignCodes.Codes
import Bzip2.Oracle.Compress.Huffman

/-!
# `BZ2_hbAssignCodes` (`huffman.c:152-166`) computes the Oracle's codes

`hbAssignCodes_refines` is the result: an `AbiCallOk` contract (ProofLib's AAPCS64 call rule,
over the trusted `Arm64.Step` semantics) for the 100 bytes clang emits for the function, with
`Spec.hbAssignCodesSpec` as pre- and postcondition: `code` ends holding the Oracle's
`Bzip2.Oracle.Compress.Huffman.assignCodes length minLen maxLen`, for `length` the `alphaSize`
lengths. `hbAssignCodes_refines_minMax` is its instance at `minLen` and `maxLen` computed as
`sendMTFValues` computes them (`compress.c:482-487`), which are the arguments at which
`Bzip2.Proofs.Huffman.Codes.assignCodes_eq_spec` (`../proofs`, Lean 4.36: it cannot be imported
here) says that `assignCodes` computes the spec's codes, `Spec.Huffman.code`.

How: `Proof.lean` proves `hbAssignCodes_folds` over the machine code, whose postcondition is the
C's loops run from `code`'s initial contents (`Spec.hbAssignCodesFoldSpec`). When every length is
in `[minLen, maxLen]` those loops write every code and end with the Oracle's codes, whatever the
initial contents (`Codes.outerFold_eq_assignCodes`), so the two contracts are equal.

This file is not a `module`: it names the Oracle (`../oracle`), whose files are not modules, and a
module cannot import a non-module. The machine-code proof stays in module files (`Proof.lean`):
made a non-module file, it fails at each `iApply` (`got AtomSep.Entails_seal.1 ...`).
-/

set_option autoImplicit false

namespace Bzip2ProofLib.Spec

open Arm64 AtomSep AtomSep.ABI.V2

/-- `void BZ2_hbAssignCodes(Int32 *code, UChar *length, Int32 minLen, Int32 maxLen,
Int32 alphaSize)` in AAPCS64: `x0 = code`, `x1 = length`, and the `Int32` arguments in the low
32 bits of `x2`, `x3`, `x4` (the upper halves are unspecified, as the ABI allows), with
`alphaSize = L.size`. Before the call `code` holds `alphaSize` codes `c` (owned, any contents)
and `length` holds the `alphaSize` lengths `L` (any fraction `dq`); after it, `code` holds the
Oracle's `assignCodes L minLen maxLen`, each code as an `Int32`, and `length` is unchanged. No
stack is used (`stackNeed := 0`); everything else (other memory, callee-saved registers, return
to `x30`) is part of `AbiCallOk`. -/
def hbAssignCodesSpec (c L : Array Nat) (mn mx : Nat) (dq : Dfrac) : CallSpec :=
  .fn5_void (stackNeed := 0)
    (pre := fun code length minLen maxLen alphaSize =>
      ⌜minLen.setWidth 32 = BitVec.ofNat 32 mn ∧ maxLen.setWidth 32 = BitVec.ofNat 32 mx ∧
        alphaSize.setWidth 32 = BitVec.ofNat 32 L.size⌝ ∗
      ptsTo code .full (codeBytes c) ∗ ptsTo length dq (lengthBytes L))
    (post := fun code length _ _ _ =>
      ptsTo code .full (codeBytes (Bzip2.Oracle.Compress.Huffman.assignCodes L mn mx)) ∗
      ptsTo length dq (lengthBytes L))

end Bzip2ProofLib.Spec

namespace Bzip2ProofLib.HbAssignCodes

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open Bzip2ProofLib.Spec Bzip2ProofLib.Codes Bzip2ProofLib.Atoms.Huffman

/-- **`BZ2_hbAssignCodes`, as compiled by clang -O2 for AArch64, computes the Oracle's codes.**
For every placement `pl` of the function's code atom (the 100 bytes of `.text.BZ2_hbAssignCodes`
in `huffman.o`) and every call that follows AAPCS64 with `code` pointing to `alphaSize` owned
`Int32`s (any contents `c`) and `length` to the `alphaSize` lengths `L` (`alphaSize = L.size ≤
258`, any fraction `dq`; the two disjoint because they are separate `ptsTo` resources),
`minLen ≤ maxLen ≤ 20`, and every length in `[minLen, maxLen]`: the call returns to `x30`
(`AbiCallOk` is total correctness: no fault, and it terminates) with the callee-saved registers
and `sp` preserved, no stack used, all other memory unchanged, `length` unchanged, and `code`
holding `Bzip2.Oracle.Compress.Huffman.assignCodes L minLen maxLen`, each code as an `Int32`. -/
theorem hbAssignCodes_refines (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {c L : Array Nat} (dq : Dfrac) (mn mx : Nat)
    (hc : c.size = L.size) (ha : L.size ≤ 258) (hmn : mn ≤ mx) (hmx : mx ≤ 20)
    (hL : ∀ i < L.size, mn ≤ L[i]! ∧ L[i]! ≤ mx) :
    AbiCallOk onExit (pl.atomAddr bZ2_hbAssignCodesAtom.id)
      (CodeAtomLoaded bZ2_hbAssignCodesAtom pl) (hbAssignCodesSpec c L mn mx dq).toAbiSpec := by
  have hspec : hbAssignCodesSpec c L mn mx dq = hbAssignCodesFoldSpec c L mn mx L.size dq := by
    unfold hbAssignCodesSpec hbAssignCodesFoldSpec
    rw [outerFold_eq_assignCodes L c mn mx hc hL]
  rw [hspec]
  exact hbAssignCodes_folds onExit pl dq L.size mn mx ha hmn hmx
    (fun i hi => by have := (hL i hi).2; omega) (Nat.le_refl _) (by omega)

/-- **The call `sendMTFValues` makes** (`compress.c:490-491`): `minLen` and `maxLen` are the
least and greatest length, computed from `32` and `0` as `compress.c:482-487` computes them.
These are the arguments of `Bzip2.Proofs.Huffman.Codes.assignCodes_eq_spec` (`../proofs`), which
says `(assignCodes L (L.foldl min 32) (L.foldl max 0)).toList =
(List.range L.size).map (Spec.Huffman.code L.toList)`: `code` ends holding the spec's codes.
Every length is then in `[minLen, maxLen]`; what remains is `1 ≤ alphaSize ≤ 258`
(`alphaSize = nInUse + 2`, `compress.c:266`) and lengths at most 20 (`compress.c:488` asserts
`maxLen ≤ 17`). -/
theorem hbAssignCodes_refines_minMax (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {c L : Array Nat} (dq : Dfrac)
    (hc : c.size = L.size) (h1 : 1 ≤ L.size) (ha : L.size ≤ 258)
    (hL : ∀ i < L.size, L[i]! ≤ 20) :
    AbiCallOk onExit (pl.atomAddr bZ2_hbAssignCodesAtom.id)
      (CodeAtomLoaded bZ2_hbAssignCodesAtom pl)
      (hbAssignCodesSpec c L (L.foldl min 32) (L.foldl max 0) dq).toAbiSpec :=
  hbAssignCodes_refines onExit pl dq _ _ hc ha
    (Nat.le_trans (foldl_min_le_getElem L 0 h1) (getElem_le_foldl_max L 0 h1))
    (foldl_max_le L 20 hL)
    (fun i hi => ⟨foldl_min_le_getElem L i hi, getElem_le_foldl_max L i hi⟩)

end Bzip2ProofLib.HbAssignCodes
