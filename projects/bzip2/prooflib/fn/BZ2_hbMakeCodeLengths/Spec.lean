import ProofLib
import ProofLib.ABI.V2
import Bzip2.Oracle.Compress.Huffman
import fn.BZ2_hbMakeCodeLengths.Machine

/-!
# The contract of `BZ2_hbMakeCodeLengths` (`huffman.c:63-148`)

The Lean side of the statement proved in `Proof.lean`:

* `natBytes` (`Mem.lean`): how `Int32 freq[]` sits in memory, the counts mod `2 ^ 32`, four
  bytes each, little-endian;
* `lenBytes` (`Machine.lean`): how `UChar len[]` sits in memory, each length mod `2 ^ 8`;
* `memsetSpec` (`Head.lean`): the contract the C library's `memset` is assumed to meet (it has
  no code here): `memset(s, c, n)`, with the `n` bytes at `s` owned, writes `n` copies of the low
  byte of `c` there and returns, using at most `sN` bytes of stack;
* `hbMakeCodeLengthsSpec`: an AAPCS64 `CallSpec` (ProofLib V2): four argument registers, no
  result, the function's 5296-byte frame plus `sN` bytes for `memset`.

This file is not a Lean `module` because it imports the Oracle (`../oracle`), which is not one.
-/

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths

open Arm64 AtomSep AtomSep.ABI.V2
open Bzip2.Oracle.Compress.Huffman

/-- `void BZ2_hbMakeCodeLengths(UChar *len, Int32 *freq, Int32 alphaSize, Int32 maxLen)` in
AAPCS64: `x0 = len`, `x1 = freq`, and the `Int32` arguments in the low 32 bits of `x2` and `x3`
(the upper halves are unspecified, as the ABI allows). `alphaSize` is the number of counts,
`F.size`.

Before the call `len` owns `alphaSize` bytes with any contents (it is an out-parameter) and
`freq` holds the counts `F` under any fraction `dq` (read only). After it, `len` holds the
Oracle's `makeCodeLengths F maxLen`, one byte per symbol, and `freq` is unchanged. Everything
else (other memory, callee-saved registers, `sp`, return to `x30`, the `5296 + sN` bytes of stack
below `sp`) is part of `AbiCallOk`. -/
def hbMakeCodeLengthsSpec (F : Array Nat) (maxLen sN : Nat) (dq : Dfrac) : CallSpec :=
  .fn4_void (stackNeed := 5296 + sN)
    (pre := fun len freq alphaSize maxLenR =>
      ⌜alphaSize.setWidth 32 = BitVec.ofNat 32 F.size ∧
        maxLenR.setWidth 32 = BitVec.ofNat 32 maxLen⌝ ∗
      (∃ₛ bs : List (BitVec 8), ⌜bs.length = F.size⌝ ∗ ptsTo len .full bs) ∗
      ptsTo freq dq (natBytes F))
    (post := fun len freq _ _ =>
      ptsTo len .full (lenBytes (makeCodeLengths F maxLen)) ∗ ptsTo freq dq (natBytes F))

end Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths
