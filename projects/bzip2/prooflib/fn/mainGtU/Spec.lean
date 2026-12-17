import Lean
import ProofLib
import ProofLib.ABI.V2
import Bzip2.Oracle.Compress.MainSort
import fn.mainGtU.Model

/-!
# The contract of `mainGtU` (`blocksort.c:345-469`) against the Oracle's `gt`

The Oracle function is `Bzip2.Oracle.Compress.MainSort.gt`
(`oracle/Bzip2/Oracle/Compress/MainSort.lean:27`), the port of `mainGtU`: from the places `a` and
`b` of `block` and `quadrant` (each with the 34 overshoot entries after the `n` of the block), it
returns whether the rotation at `a` is the greater, and the budget lowered by one per round
(`trial/oracle-map.tsv:23`: `(Bool, *budget) = Bool x Int`).

`gt` is `private`. Lean names a private declaration `_private.<module>.0.<name>`, and only code in
its own file can write its short name. Batteries' `open private` reaches it from elsewhere, but
this package does not depend on Batteries, and Lean core has no such command. `oracle_gt%` below
elaborates to the constant itself, `_private.Bzip2.Oracle.Compress.MainSort.0.Bzip2.Oracle.Compress.
MainSort.gt`, so the statements here apply the Oracle's own `gt`, not a copy. (A term elaborator is
what `open private` does too: it makes the private constant usable by name.)

* `byteArrayOf`, `quadOf`: the Oracle's inputs decoded from memory: the bytes of `block` as a
  `ByteArray`, the `UInt16` entries of `quadrant` as an `Array Nat`.
* `mainGtUSpec`: the AAPCS64 contract, whose postcondition is the Oracle's `gt` of the decoded
  inputs.

This file is not a Lean `module`: it imports the Oracle, whose files are not modules.
-/

set_option autoImplicit false

open Lean Elab Term in
/-- The Oracle's `gt` (`Bzip2.Oracle.Compress.MainSort.gt`, which is `private`), as the constant
`_private.Bzip2.Oracle.Compress.MainSort.0.Bzip2.Oracle.Compress.MainSort.gt`. -/
elab "oracle_gt%" : term => do
  let n := Name.mkNum `_private.Bzip2.Oracle.Compress.MainSort 0 ++
    `Bzip2.Oracle.Compress.MainSort.gt
  unless (← getEnv).contains n do
    throwError "oracle_gt%: no constant {n} (is Bzip2.Oracle.Compress.MainSort imported?)"
  return mkConst n

namespace Bzip2ProofLib.Fn.mainGtU

open Arm64 AtomSep AtomSep.ABI.V2

/-- Bytes as `ptsTo` holds them (`List (BitVec 8)`), as the Oracle's `ByteArray`. -/
def byteArrayOf (l : List (BitVec 8)) : ByteArray := ⟨(l.map UInt8.ofBitVec).toArray⟩

/-- `UInt16` entries as the Oracle's `Array Nat`. -/
def quadOf (Q : List (BitVec 16)) : Array Nat := (Q.map BitVec.toNat).toArray

/-- `Bool mainGtU(UInt32 i1, UInt32 i2, UChar* block, UInt16* quadrant, UInt32 nblock,
Int32* budget)` in AAPCS64: `i1 = a`, `i2 = b` and `nblock = n` in the low 32 bits of `x0`, `x1`
and `x4` (the upper halves are unspecified, as the ABI allows), the pointers in `x2`, `x3`, `x5`.

Before the call `block` points to the bytes `B` and `quadrant` to the 16-bit entries `Q` (each
under any fraction: read only), and `*budget` holds the `Int32` `bv`. After it, with
`(r, budget') = gt (byteArrayOf B) (quadOf Q) n a b bv.toInt` (the Oracle's `gt`):

* `x0` is the C `Bool` `r`: `1` or `0`;
* `*budget` holds `budget'` as an `Int32` (mod `2 ^ 32`);
* `B` and `Q` are unchanged.

No stack is used; everything else (other memory, callee-saved registers, `sp`, the return to
`x30`) is part of `AbiCallOk`. -/
def mainGtUSpec (B : List (BitVec 8)) (Q : List (BitVec 16)) (a b n : Nat) (bv : BitVec 32)
    (dqB dqQ : Dfrac) : CallSpec :=
  .fn6 (stackNeed := 0)
    (pre := fun i1 i2 block quadrant nblock budget =>
      ⌜i1.setWidth 32 = BitVec.ofNat 32 a ∧ i2.setWidth 32 = BitVec.ofNat 32 b ∧
        nblock.setWidth 32 = BitVec.ofNat 32 n⌝ ∗
      ptsTo block dqB B ∗ ptsTo quadrant dqQ (qBytes Q) ∗ ptsTo budget .full (leBytes32 bv))
    (post := fun _ _ block quadrant _ budget ret =>
      ⌜ret = boolRet (oracle_gt% (byteArrayOf B) (quadOf Q) n a b bv.toInt).1⌝ ∗
      ptsTo block dqB B ∗ ptsTo quadrant dqQ (qBytes Q) ∗
      ptsTo budget .full
        (leBytes32 (BitVec.ofInt 32 (oracle_gt% (byteArrayOf B) (quadOf Q) n a b bv.toInt).2)))

end Bzip2ProofLib.Fn.mainGtU
