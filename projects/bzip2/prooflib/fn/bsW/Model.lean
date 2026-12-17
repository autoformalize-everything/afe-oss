module

public import ProofLib
public import ProofLib.ABI.V2

/-!
# The C bit writer, and the machine-level contract of `bsW` (`compress.c:71-78`)

```c
static __inline__ void bsW ( EState* s, Int32 n, UInt32 v )
{
   bsNEEDW ( n );                                  /* compress.c:58-67 */
   s->bsBuff |= (v << (32 - s->bsLive - n));
   s->bsLive += n;
}
```

The C bit writer is four fields of `EState` (`bzlib_private.h:219-242`) and the output buffer:
`UChar* zbits` (offset `0x50`), `Int32 numZ` (`0x74`), `UInt32 bsBuff` (`0x280`) and
`Int32 bsLive` (`0x284`), the offsets the code uses (`ldr x9, [x0, #0x50]`, `ldr w10, [x0, #0x74]`,
`ldr w8, [x0, #0x280]`, `ldr w9, [x0, #0x284]` in `Decomp.lean`). Its bits are the bytes
`zbits[0 .. numZ)`, each most significant bit first, then the top `bsLive` bits of `bsBuff`
(`cBits`); the bits of `bsBuff` below those are zero (`bsBuffOk`). `bsNEEDW` moves the whole
bytes from the top of `bsBuff` to `zbits[numZ ..]` (`needwBytes`), then `bsW` ors `v` in just
below the live bits.

* `written n x`: the low `n` bits of `x`, most significant first (the same definition as
  `Bzip2.Proofs.Huffman.Tables.written`, `proofs/Bzip2/Proofs/Huffman/Tables.lean:152`, which
  cannot be imported here: `../proofs` is Lean 4.36 + Mathlib).
* `bsWModelSpec P`: an AAPCS64 `CallSpec` whose postcondition is a state of the four fields and
  the bytes with property `P`. No Oracle here: a Lean `module` cannot import the Oracle, whose
  files are not modules, and the machine-code proof has to be a module (its IPM tactics fail in a
  plain file, as round 0 found: `fn/BZ2_hbAssignCodes/Spec.lean:22-24`). `Machine.lean` proves it
  for every `P` that holds of the state the C code leaves (`bsW_model`); `Spec.lean` and
  `Proof.lean`, plain files, take for `P` the Oracle's `BitWriter.writeBits`.
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.bsW

open Arm64 AtomSep AtomSep.ABI.V2

/-- The low `n` bits of `x`, most significant first. -/
@[expose] def written (n x : Nat) : List Bool := (List.range n).reverse.map (fun k => x.testBit k)

/-- The bits of the bytes `zbits[0 .. numZ)`, each byte most significant bit first. -/
@[expose] def zBits (Z : List (BitVec 8)) : List Bool := Z.flatMap fun b => written 8 b.toNat

/-- The bits the C bit writer holds: the bytes `Z = zbits[0 .. numZ)`, then the top `live` bits
of `buff` (`bsBuff`), most significant first. -/
@[expose] def cBits (Z : List (BitVec 8)) (buff : BitVec 32) (live : Nat) : List Bool :=
  zBits Z ++ written live (buff.toNat / 2 ^ (32 - live))

/-- The C bit writer's invariant: `bsLive` is in `0 .. 32` and the bits of `bsBuff` below the
`bsLive` live ones are zero (`BZ2_bsInitWrite` sets both to 0, `compress.c:39-40`; `bsW` keeps it:
`bsNEEDW` shifts zeros in, `compress.c:64`, and `v < 2 ^ n` fills just the `n` bits below the
live ones, `compress.c:76`). -/
@[expose] def bsBuffOk (buff : BitVec 32) (live : Nat) : Prop :=
  live ≤ 32 ∧ buff.toNat % 2 ^ (32 - live) = 0

/-- The `k` bytes `bsNEEDW` moves from the top of `bsBuff = buff` to `zbits`: byte `i` is
`(UChar)(bsBuff >> 24)` after `i` shifts by 8 (`compress.c:61-64`). -/
@[expose] def needwBytes (buff : BitVec 32) (k : Nat) : List (BitVec 8) :=
  (List.range k).map fun i => ((buff <<< (8 * i)) >>> 24).setWidth 8

/-- `void bsW(EState* s, Int32 n, UInt32 v)` in AAPCS64: `x0 = s`, `n` and `v` in the low 32 bits
of `x1` and `x2` (the upper halves are unspecified). Before the call `s` owns the fields `zbits`
(any fraction `dq`: read only), `numZ = Z.length`, `bsBuff = buff` and `bsLive = live`, and
`zbits` points to the bytes `Z ++ R`. After it, the fields hold `zbits` unchanged, `numZ =
Z'.length`, `bsBuff = buff'` and `bsLive = live'`, and `zbits` points to `Z' ++ R'`, for some
`Z' R' buff' live'` with `P Z' R' buff' live'`. `Machine.lean` proves it for every `P` that holds
of the state the C code leaves (`bsW_model`): `Z' = Z ++ needwBytes buff (live / 8)` (`bsNEEDW`
moves `live / 8` bytes), `R' = R.drop (live / 8)`, `buff' = (buff <<< 8 * (live / 8)) ||| (v <<<
(32 - (live % 8 + n)) % 32)` (the shift amount `32 - bsLive - n` mod 32: `lsl w10, w2, w10` with
`w10 = -(bsLive + n)`, and AArch64's `LSLV` uses the low five bits of the amount), and
`live' = live % 8 + n`. No stack is used. -/
@[expose] def bsWModelSpec (P : List (BitVec 8) → List (BitVec 8) → BitVec 32 → Nat → Prop)
    (zp : BitVec 64) (Z R : List (BitVec 8)) (buff : BitVec 32) (live n : Nat) (v : BitVec 32)
    (dq : Dfrac) : CallSpec :=
  .fn3_void (stackNeed := 0)
    (pre := fun s nr vr =>
      ⌜nr.setWidth 32 = BitVec.ofNat 32 n ∧ vr.setWidth 32 = v⌝ ∗
      ptsTo (s + 0x50#64) dq (leBytes64 zp) ∗
      ptsTo (s + 0x74#64) .full (leBytes32 (BitVec.ofNat 32 Z.length)) ∗
      ptsTo (s + 0x280#64) .full (leBytes32 buff) ∗
      ptsTo (s + 0x284#64) .full (leBytes32 (BitVec.ofNat 32 live)) ∗
      ptsTo zp .full (Z ++ R))
    (post := fun s _ _ =>
      ∃ₛ (Z' R' : List (BitVec 8)) (buff' : BitVec 32) (live' : Nat),
        ⌜P Z' R' buff' live'⌝ ∗
        ptsTo (s + 0x50#64) dq (leBytes64 zp) ∗
        ptsTo (s + 0x74#64) .full (leBytes32 (BitVec.ofNat 32 Z'.length)) ∗
        ptsTo (s + 0x280#64) .full (leBytes32 buff') ∗
        ptsTo (s + 0x284#64) .full (leBytes32 (BitVec.ofNat 32 live')) ∗
        ptsTo zp .full (Z' ++ R'))

end Bzip2ProofLib.Fn.bsW
