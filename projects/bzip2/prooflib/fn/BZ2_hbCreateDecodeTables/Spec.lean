import ProofLib
import ProofLib.ABI.V2
import Bzip2.Oracle.Decompress.Huffman
import fn.BZ2_hbCreateDecodeTables.Bytes

/-!
# The contract of `BZ2_hbCreateDecodeTables` (`huffman.c:170-200`)

The Lean side of the statement proved in `Proof.lean`:

* `intBytes`, `natBytes`, `lenBytes` (`Bytes.lean`): how the C arrays `Int32 limit[]`, `base[]`,
  `perm[]` and `UChar length[]` sit in memory; `Int32` entries are the Oracle's `Int`s (`limit`,
  `base`) or `Nat`s (`perm`) mod `2 ^ 32`.
* `permCount`: how many entries of `perm` the function writes (`huffman.c:181-183`): the symbols
  whose length is in `minLen..maxLen`.
* `permAfter`: `perm` after the call: those entries are the Oracle's, the others are left as they
  were (the Oracle's `perm` has 258 entries, the unused ones 0; the C code does not touch them).
* `hbCreateDecodeTablesSpec`: an AAPCS64 `CallSpec` (ProofLib V2): seven argument registers, no
  result, 48 bytes of stack (clang spills `x19`..`x23`).

This file is not a Lean `module` because it imports the Oracle (`../oracle`), which is not one.
-/

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_hbCreateDecodeTables

open Arm64 AtomSep AtomSep.ABI.V2
open Bzip2.Oracle.Decompress.Huffman

/-- The number of symbols whose code length is in `mn..mx`: the entries of `perm` that
`huffman.c:181-183` writes. -/
def permCount (L : Array UInt8) (mn mx : Nat) : Nat :=
  (L.toList.filter fun l => decide (mn ≤ l.toNat ∧ l.toNat ≤ mx)).length

/-- `perm` after the call, from its contents `P` before: the first `permCount L mn mx` entries are
the Oracle's, the others are left as they were (`huffman.c:183` writes only `perm[0 .. pp-1]`). -/
def permAfter (L : Array UInt8) (mn mx : Nat) (P : Array Nat) : Array Nat :=
  (createDecodeTables L mn mx).perm.extract 0 (permCount L mn mx) ++
    P.extract (permCount L mn mx) P.size

/-- `void BZ2_hbCreateDecodeTables(Int32 *limit, Int32 *base, Int32 *perm, UChar *length,
Int32 minLen, Int32 maxLen, Int32 alphaSize)` in AAPCS64: `x0 = limit`, `x1 = base`, `x2 = perm`,
`x3 = length`, and the `Int32` arguments in the low 32 bits of `x4`, `x5`, `x6` (the upper halves
are unspecified, as the ABI allows). `alphaSize` is the number of lengths, `L.size`.

Before the call `limit` and `base` own their `BZ_MAX_CODE_LEN = 23` entries (92 bytes) with any
contents, `perm` owns the entries of `P` (the theorem in `Proof.lean` asks for at least
`alphaSize`), and `length` holds `L` under any fraction `dq` (read only). After it, `limit` and `base` hold the Oracle's tables, `perm` holds
`permAfter L mn mx P`, and `length` is unchanged. Everything else (other memory, callee-saved
registers, return to `x30`, the 48 bytes of stack below `sp`) is part of `AbiCallOk`. -/
def hbCreateDecodeTablesSpec (L : Array UInt8) (P : Array Nat) (mn mx : Nat) (dq : Dfrac) :
    CallSpec :=
  .fn7_void (stackNeed := 48)
    (pre := fun limit base perm length minLen maxLen alphaSize =>
      ⌜minLen.setWidth 32 = BitVec.ofNat 32 mn ∧ maxLen.setWidth 32 = BitVec.ofNat 32 mx ∧
        alphaSize.setWidth 32 = BitVec.ofNat 32 L.size⌝ ∗
      ptsToUninit limit 92 ∗ ptsToUninit base 92 ∗ ptsTo perm .full (natBytes P) ∗
      ptsTo length dq (lenBytes L))
    (post := fun limit base perm length _ _ _ =>
      ptsTo limit .full (intBytes (createDecodeTables L mn mx).limit) ∗
      ptsTo base .full (intBytes (createDecodeTables L mn mx).base) ∗
      ptsTo perm .full (natBytes (permAfter L mn mx P)) ∗
      ptsTo length dq (lenBytes L))

end Bzip2ProofLib.Fn.BZ2_hbCreateDecodeTables
