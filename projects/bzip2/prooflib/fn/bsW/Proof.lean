import fn.bsW.Spec
import fn.bsW.Writer
import fn.bsW.Machine

/-!
# `bsW` (`compress.c:71-78`) over its AArch64 machine code is the Oracle's `writeBits`

`bsW_refines` is the result: an `AbiCallOk` contract (ProofLib's AAPCS64 call rule, over the
trusted `Arm64` semantics) for the 112 bytes clang emits for `bsW`, with `Spec.bsWSpec` as pre-
and postcondition. After the call, the C bit writer (`zbits[0 .. numZ)`, `bsBuff`, `bsLive`)
stands for `Bzip2.Oracle.BitIO.BitWriter.writeBits n v` of the writer it stood for before.

How: `Machine.bsW_model` proves the same call over the blocks for every property `P` of the state
the C code leaves; `bsWSpec` is `bsWModelSpec` at one `P` (`bsWSpec_eq`, by `rfl`), and
`Writer.writerOf_bsW` and `Bits.bsW_bsBuffOk` show that the state the C code leaves has it.

This file is not a Lean `module`: it imports the Oracle (through `Spec.lean`). The machine-code
proof is in module files (`Machine.lean`), where the IPM tactics work.
-/

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.bsW

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open Bzip2ProofLib.Atoms.Compress
open Bzip2.Oracle.BitIO

/-- The Oracle contract is the machine-level one at the Oracle's property. -/
theorem bsWSpec_eq (zp : BitVec 64) (Z R : List (BitVec 8)) (buff : BitVec 32) (live n : Nat)
    (v : UInt32) (dq : Dfrac) :
    bsWSpec zp Z R buff live n v dq =
      bsWModelSpec (fun Z' R' buff' live' =>
          writerOf Z' buff' live' = (writerOf Z buff live).writeBits n v ∧
          bsBuffOk buff' live' ∧
          ∃ D : List (BitVec 8), Z' = Z ++ D ∧ D.length ≤ R.length ∧ R' = R.drop D.length)
        zp Z R buff live n v.toBitVec dq :=
  rfl

/-- **`bsW`, as compiled by clang -O2 for AArch64, is the Oracle's `writeBits`.** For every
placement `pl` of its code atom (the 112 bytes of `.text.bsW` in `compress.o`) and every call that
follows AAPCS64 with `s` owning the bit writer's fields (`zbits = zp` under any fraction, `numZ =
Z.length`, `bsBuff = buff`, `bsLive = live`) and `zp` pointing to `Z ++ R`, when

* the writer is well formed (`bsBuffOk`: `bsLive ≤ 32`, the bits of `bsBuff` below the live ones
  zero; `BZ2_bsInitWrite` makes it so, `compress.c:39-40`, and every `bsW` keeps it);
* the `bsLive % 8` bits `bsNEEDW` leaves and the `n` new ones fit in the 32 bits of `bsBuff`
  (`live % 8 + n ≤ 32`; `n ≤ 25` is enough, and every call in `compress.c` passes `n ≤ 24`);
* `v < 2 ^ n` (`compress.c:76` ors `v` in unmasked; the Oracle masks it);
* `R` has room for the `live / 8` bytes `bsNEEDW` writes, and `numZ + live / 8 < 2 ^ 31` (the
  index of every byte written, `zbits[numZ]` with `numZ` an `Int32`, is non-negative and
  `numZ++` does not overflow),

the call returns to `x30` (`AbiCallOk` is total correctness: no fault, and it terminates) with
the callee-saved registers and `sp` preserved, no stack used, all other memory unchanged, and a
bit writer that stands for `(writerOf Z buff live).writeBits n v` (`Spec.bsWSpec`). -/
theorem bsW_refines (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (zp : BitVec 64)
    (Z R : List (BitVec 8)) (buff : BitVec 32) (live n : Nat) (v : UInt32) (dq : Dfrac)
    (hok : bsBuffOk buff live) (hn : live % 8 + n ≤ 32) (hv : v.toNat < 2 ^ n)
    (hR : live / 8 ≤ R.length) (hZ : Z.length + live / 8 < 2 ^ 31) :
    AbiCallOk onExit (pl.atomAddr bsWAtom.id) (CodeAtomLoaded bsWAtom pl)
      (bsWSpec zp Z R buff live n v dq).toAbiSpec := by
  rw [bsWSpec_eq]
  exact bsW_model onExit pl _ zp Z R buff live n v.toBitVec dq hok.1 hn hR hZ
    ⟨writerOf_bsW Z buff live n v hok hn hv, bsW_bsBuffOk buff v.toBitVec live n hok hn hv,
      needwBytes buff (live / 8), rfl, by rw [needwBytes_length]; exact hR,
      by rw [needwBytes_length]⟩

end Bzip2ProofLib.Fn.bsW
