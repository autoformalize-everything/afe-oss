module

public import ProofLib
public import ProofLib.ABI.V2

/-!
# The machine-level contract of `BZ2_hbAssignCodes` (`huffman.c:152-166`)

The Lean side of the statement in `Proof.lean`:

* `assignStep`, `innerFold`, `outerFold`: the C's loops (`huffman.c:160-165`) as folds, started
  from any codes and `vec`, with their unfolding equations. `assignStep` is
  `Bzip2.Proofs.Huffman.Codes.assignStep` (`proofs/Bzip2/Proofs/Huffman/Codes.lean`), `innerFold`
  and `outerFold` are the bridge track's (`bridge/fn/BZ2_hbAssignCodes/Proof.lean`); they are
  copied because those projects use Mathlib, which this one does not have (and until the move to
  code-verification `d0650dd` this one was on Lean 4.35, ProofLib's toolchain then).
* `codeBytes`, `lengthBytes`: how the C arrays `Int32 code[]` and `UChar length[]` sit in memory.
* `hbAssignCodesFoldSpec`: an AAPCS64 `CallSpec` (ProofLib V2): five argument registers, no
  result; `code` ends holding the folds run from its initial contents.

The contract with the Oracle's codes, `hbAssignCodesSpec`, is in `Refines.lean`, with the proof
that this one gives it. It cannot be here: it names the Oracle (`../oracle`), whose files are not
`module`s, and a module cannot import a non-module; and the machine-code proof needs module files
(made a non-module file, `Proof.lean` fails at each `iApply` with `term must have type P ⊢ Q or
P = Q, got AtomSep.Entails_seal.1 ...`).

Choices: the arrays are `Array Nat`, as in the Oracle; in memory a code is its value mod `2 ^ 32`
(`Int32`, little-endian) and a length its value mod `256`.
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

theorem innerFold_succ (L : Array Nat) (n j r : Nat) (b : Array Nat × Nat) :
    innerFold L n j (r + 1) b = innerFold L n (j + 1) r (assignStep L n b j) := by
  simp only [innerFold, List.range'_succ, List.foldl_cons]

theorem assignStep_size (L : Array Nat) (n : Nat) (b : Array Nat × Nat) (j : Nat) :
    (assignStep L n b j).1.size = b.1.size := by
  unfold assignStep; split <;> simp

theorem outerFold_succ (L : Array Nat) (a n s : Nat) (b : Array Nat × Nat) :
    outerFold L a n (s + 1) b =
      outerFold L a (n + 1) s ((innerFold L n 0 a b).1, (innerFold L n 0 a b).2 <<< 1) := by
  simp only [outerFold, List.range'_succ, List.foldl_cons]

theorem innerFold_size (L : Array Nat) (n : Nat) :
    ∀ r j (b : Array Nat × Nat), (innerFold L n j r b).1.size = b.1.size := by
  intro r
  induction r with
  | zero => intro j b; rfl
  | succ r ih => intro j b; rw [innerFold_succ, ih, assignStep_size]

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
codes of the C's loops over `a` symbols started from `c` and `vec = 0`, and `length` is unchanged.
No stack is used (`stackNeed := 0`); everything else (other memory, callee-saved registers, return
to `x30`) is part of `AbiCallOk`. -/
@[expose] def hbAssignCodesFoldSpec (c L : Array Nat) (mn mx a : Nat) (dq : Dfrac) : CallSpec :=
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
