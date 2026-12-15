module

public import ProofLib
public import ProofLib.ABI.V2

/-!
# The contract of `BZ2_hbAssignCodes` (`huffman.c:152-166`)

The Lean side of the statement in `HbAssignCodes.lean`:

* `assignStep`, `innerFold`, `outerFold`: the Oracle's loops (`Oracle.Compress.Huffman.assignCodes`)
  as folds, started from any codes and `vec`. They are the same definitions as PR #62's
  (`bridge/Bzip2/Bridge/Proofs/HbAssignCodes.lean`, `Proofs/Huffman/Codes.lean`), copied because
  this project is on Lean 4.35 (ProofLib's toolchain) and the bzip2 project on 4.36.
* `codeBytes`, `lengthBytes`: how the C arrays `Int32 code[]` and `UChar length[]` sit in memory.
* `hbAssignCodesSpec`: an AAPCS64 `CallSpec` (ProofLib V2): five argument registers, no result.

Choices: the arrays are `Array Nat`, as in PR #62, so the statements can be compared; in memory a
code is its value mod `2 ^ 32` (`Int32`, little-endian) and a length its value mod `256`.
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Spec

open Arm64 AtomSep AtomSep.ABI.V2

/-- One symbol of the inner loop of `assignCodes` for length `n`. -/
@[expose] def assignStep (length : Array Nat) (n : Nat) (b : Array Nat × Nat) (i : Nat) :
    Array Nat × Nat :=
  if (length[i]! == n) = true then (b.1.set! i b.2, b.2 + 1) else b

/-- The inner loop over the symbols `j ..< j + r` for length `n`. -/
@[expose] def innerFold (L : Array Nat) (n j r : Nat) (b : Array Nat × Nat) : Array Nat × Nat :=
  (List.range' j r).foldl (assignStep L n) b

/-- The outer loop over the lengths `n ..< n + s`, `a` symbols each, from any codes and `vec`. -/
@[expose] def outerFold (L : Array Nat) (a n s : Nat) (b : Array Nat × Nat) : Array Nat × Nat :=
  (List.range' n s).foldl (fun b n => let r := innerFold L n 0 a b; (r.1, r.2 <<< 1)) b

/-- `Int32 code[]` in memory: each element as a 32-bit little-endian word (its value mod
`2 ^ 32`). -/
@[expose] def codeBytes (c : Array Nat) : List (BitVec 8) :=
  c.toList.flatMap fun v => leBytes32 (BitVec.ofNat 32 v)

/-- `UChar length[]` in memory: one byte per element. -/
@[expose] def lengthBytes (L : Array Nat) : List (BitVec 8) :=
  L.toList.map fun v => BitVec.ofNat 8 v

/-- `void BZ2_hbAssignCodes(Int32 *code, UChar *length, Int32 minLen, Int32 maxLen,
Int32 alphaSize)` in AAPCS64: `x0 = code`, `x1 = length`, and the `Int32` arguments in the low
32 bits of `x2`, `x3`, `x4` (the upper halves are unspecified, as the ABI allows). Before the call
`code` holds `c` (owned) and `length` holds `L` (any fraction `dq`); after it, `code` holds the
codes of the Oracle's loops started from `c` and `vec = 0`, and `length` is unchanged. No stack is
used (`stackNeed := 0`); everything else (other memory, callee-saved registers, return to `x30`)
is part of `AbiCallOk`. -/
@[expose] def hbAssignCodesSpec (c L : Array Nat) (mn mx a : Nat) (dq : Dfrac) : CallSpec :=
  .fn5_void (stackNeed := 0)
    (pre := fun code length minLen maxLen alphaSize =>
      ⌜minLen.setWidth 32 = BitVec.ofNat 32 mn ∧ maxLen.setWidth 32 = BitVec.ofNat 32 mx ∧
        alphaSize.setWidth 32 = BitVec.ofNat 32 a⌝ ∗
      ptsTo code .full (codeBytes c) ∗ ptsTo length dq (lengthBytes L))
    (post := fun code length _ _ _ =>
      ptsTo code .full (codeBytes (outerFold L a mn (mx + 1 - mn) (c, 0)).1) ∗
      ptsTo length dq (lengthBytes L))

/- Lengths `[2, 1, 2]` from `minLen = 1` to `maxLen = 2` get the canonical codes `[10, 0, 11]`. -/
example : (outerFold #[2, 1, 2] 3 1 2 (#[0, 0, 0], 0)).1 = #[2, 0, 3] := by decide

end Bzip2ProofLib.Spec
