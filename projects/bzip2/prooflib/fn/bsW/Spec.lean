import ProofLib
import ProofLib.ABI.V2
import Bzip2.Oracle.BitIO
import fn.bsW.Model

/-!
# The contract of `bsW` (`compress.c:71-78`) against the Oracle's bit writer

```c
static __inline__ void bsW ( EState* s, Int32 n, UInt32 v )
{
   bsNEEDW ( n );                                  /* compress.c:58-67 */
   s->bsBuff |= (v << (32 - s->bsLive - n));
   s->bsLive += n;
}
```

The Oracle function is `Bzip2.Oracle.BitIO.BitWriter.writeBits`
(`oracle/Bzip2/Oracle/BitIO.lean:109`). The two writers hold their bits differently. The C keeps
the bytes written so far in `zbits[0 .. numZ)` and up to 32 more bits at the top of `bsBuff`
(`bsLive` of them), and moves the whole bytes of `bsBuff` to `zbits` only when a write needs the
room (`bsNEEDW`). The Oracle pushes every whole byte at once and keeps fewer than 8 pending bits
in `acc`.

* `writerOf`: the abstraction function, the Oracle writer a C state stands for. Its bytes are
  `zbits[0 .. numZ)` then the whole bytes of the `bsLive` live bits, its pending bits the
  remaining `bsLive % 8`; it holds the bits `zbits[0 .. numZ)` then the top `bsLive` bits of
  `bsBuff` (`Writer.view_writerOf`), as `trial/oracle-map.tsv` asks.
* `bsWSpec`: the AAPCS64 contract, whose postcondition is the Oracle's `writeBits` of the writer
  the state stands for.

This file is not a Lean `module`: it names the Oracle (`../oracle`), whose files are not modules,
and a module cannot import a non-module (as `fn/BZ2_hbAssignCodes/Spec.lean` found).
-/

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.bsW

open Arm64 AtomSep AtomSep.ABI.V2
open Bzip2.Oracle.BitIO

/-- Bytes as `ptsTo` holds them (`List (BitVec 8)`), as a `ByteArray`. -/
def byteArrayOf (l : List (BitVec 8)) : ByteArray := ⟨(l.map UInt8.ofBitVec).toArray⟩

/-- The Oracle writer that the C bit writer stands for, from `zbits[0 .. numZ) = Z`,
`bsBuff = buff` and `bsLive = live`: the bytes `Z`, then the `live / 8` whole bytes at the top of
`buff` (those `bsNEEDW` would move, `Model.needwBytes`); pending, the `live % 8` bits below them. -/
def writerOf (Z : List (BitVec 8)) (buff : BitVec 32) (live : Nat) : BitWriter :=
  { buf := byteArrayOf (Z ++ needwBytes buff (live / 8))
    acc := ((buff.toNat / 2 ^ (32 - live)) % 2 ^ (live % 8)).toUInt64
    nbits := live % 8 }

/-- `void bsW(EState* s, Int32 n, UInt32 v)` in AAPCS64: `x0 = s`, `n` and `v` in the low 32 bits
of `x1` and `x2` (the upper halves are unspecified, as the ABI allows).

Before the call `s` owns the four fields of the bit writer (`bzlib_private.h:219-242`, offsets
from the code: `Model.lean`): `zbits = zp` (under any fraction `dq`: read only), `numZ =
Z.length`, `bsBuff = buff` and `bsLive = live`; and `zp` points to `Z ++ R`, the bytes written so
far and then the room after them.

After it the fields hold `zbits = zp`, `numZ = Z'.length`, `bsBuff = buff'` and `bsLive = live'`,
and `zp` points to `Z' ++ R'`, where

* the state stands for the Oracle's result: `writerOf Z' buff' live' = (writerOf Z buff live).
  writeBits n v`;
* the writer is well formed again (`bsBuffOk buff' live'`), so it can be written to again;
* `Z' = Z ++ D` for bytes `D` written over the first `D.length` bytes of `R`, the rest of `R`
  unchanged (`R' = R.drop D.length`).

No stack is used; everything else (other memory, callee-saved registers, `sp`, the return to
`x30`) is part of `AbiCallOk`. -/
def bsWSpec (zp : BitVec 64) (Z R : List (BitVec 8)) (buff : BitVec 32) (live n : Nat)
    (v : UInt32) (dq : Dfrac) : CallSpec :=
  .fn3_void (stackNeed := 0)
    (pre := fun s nr vr =>
      ⌜nr.setWidth 32 = BitVec.ofNat 32 n ∧ vr.setWidth 32 = v.toBitVec⌝ ∗
      ptsTo (s + 0x50#64) dq (leBytes64 zp) ∗
      ptsTo (s + 0x74#64) .full (leBytes32 (BitVec.ofNat 32 Z.length)) ∗
      ptsTo (s + 0x280#64) .full (leBytes32 buff) ∗
      ptsTo (s + 0x284#64) .full (leBytes32 (BitVec.ofNat 32 live)) ∗
      ptsTo zp .full (Z ++ R))
    (post := fun s _ _ =>
      ∃ₛ (Z' R' : List (BitVec 8)) (buff' : BitVec 32) (live' : Nat),
        ⌜writerOf Z' buff' live' = (writerOf Z buff live).writeBits n v ∧
          bsBuffOk buff' live' ∧
          ∃ D : List (BitVec 8), Z' = Z ++ D ∧ D.length ≤ R.length ∧ R' = R.drop D.length⌝ ∗
        ptsTo (s + 0x50#64) dq (leBytes64 zp) ∗
        ptsTo (s + 0x74#64) .full (leBytes32 (BitVec.ofNat 32 Z'.length)) ∗
        ptsTo (s + 0x280#64) .full (leBytes32 buff') ∗
        ptsTo (s + 0x284#64) .full (leBytes32 (BitVec.ofNat 32 live')) ∗
        ptsTo zp .full (Z' ++ R'))

end Bzip2ProofLib.Fn.bsW
