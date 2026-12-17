module

public import ProofLib
public import ProofLib.ABI.V2

/-!
# The machine-level contract of `add_pair_to_block` (`bzlib.c:215-247`)

```c
static
void add_pair_to_block ( EState* s )
{
   Int32 i;
   UChar ch = (UChar)(s->state_in_ch);
   for (i = 0; i < s->state_in_len; i++) {
      BZ_UPDATE_CRC( s->blockCRC, ch );
   }
   s->inUse[s->state_in_ch] = True;
   switch (s->state_in_len) {
      case 1:  /* one copy of ch */                ...
      case 2:  /* two */                           ...
      case 3:  /* three */                         ...
      default:
         s->inUse[s->state_in_len-4] = True;
         /* four copies of ch, then */
         s->block[s->nblock] = ((UChar)(s->state_in_len-4));
         s->nblock++;
         break;
   }
}
```

Each copy is `s->block[s->nblock] = (UChar)ch; s->nblock++;` (`bzlib.c:226`, `229-230`,
`233-235`, `239-242`). The function uses six fields of `EState` (`bzlib_private.h:196-266`), at
the offsets the code uses (`Decomp.lean`, or `llvm-objdump` of `.text.add_pair_to_block` in
`objects/build/bzlib.o`): `UChar* block` (`bzlib_private.h:217`, offset `0x40`:
`ldr x9, [x0, #0x40]`), `UInt32 state_in_ch` (`:225`, `0x5c`) and `Int32 state_in_len` (`:226`,
`0x60`), loaded together by `ldp w8, w9, [x0, #0x5c]`, `Int32 nblock` (`:230`, `0x6c`),
`Bool inUse[256]` (`:237`, `0x80`: `add x10, x0, #0x80`) and `UInt32 blockCRC` (`:245`, `0x288`).
It also reads `BZ2_crc32Table` (`bzlib_private.h:155`, defined at `crctable.c:31`) through
`BZ_UPDATE_CRC` (`bzlib_private.h:167-172`).

* `wordsBytes`: words as the bytes of a little-endian `UInt32` array (the table's 1024 bytes).
* `crcStep`: `BZ_UPDATE_CRC` on a word holding the byte, `crc << 8 ^ T[(crc >> 24) ^ ch]`;
  `crcRun T ch n crc`: `n` of them (the loop, `bzlib.c:220-222`).
* `runLen len`, `runBytes c len`: how many bytes the `switch` writes, and which: `len` copies of
  `c` if `len ≤ 3`, else four copies and the byte `len - 4`.
* `useBytes U ch len`: `inUse` afterwards: the byte `ch` set to `True` (`1`,
  `bzlib_private.h:49`; `bzlib.c:223`), and for `len ≥ 4` the byte `len - 4` too (`bzlib.c:238`).
* `modelFields`, `modelSpec`: the six fields, and an AAPCS64 `CallSpec` from given values of the
  fields, the block buffer and the table to given values. `Machine.lean` proves it with the
  values the C code leaves (`add_pair_to_block_model`). No Oracle here: a Lean `module` cannot
  import the Oracle, whose files are not modules, and the machine-code proof has to be a module
  (its IPM tactics fail in a plain file, as round 0 found: `fn/BZ2_hbAssignCodes/Spec.lean:22-24`).
  `Spec.lean` and `Proof.lean`, plain files, state and prove the contract against
  `Bzip2.Oracle.Compress.Blocks.addPairToBlock`.
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.add_pair_to_block

open Arm64 AtomSep AtomSep.ABI.V2

/-- Words as the bytes of a little-endian `UInt32` array. -/
@[expose] def wordsBytes (ws : List (BitVec 32)) : List (BitVec 8) := ws.flatMap leBytes32

/-- `BZ_UPDATE_CRC(crc, ch)` (`bzlib_private.h:167-172`) with the table `T` and `ch` in a word
(`chw`, below 256), in the order the code computes it (`eor w14, w10, w11, lsr #24`;
`ldr w14, [x12, w14, uxtw #2]`; `eor w11, w14, w11, lsl #8`). An index past `T` reads `0`; the
proofs only use indices below 256 with `T.length = 256`. -/
@[expose] def crcStep (T : List (BitVec 32)) (chw crc : BitVec 32) : BitVec 32 :=
  T[(chw ^^^ crc >>> 24).toNat]?.getD 0 ^^^ crc <<< 8

/-- `n` passes of the loop `bzlib.c:220-222`. -/
@[expose] def crcRun (T : List (BitVec 32)) (chw : BitVec 32) : Nat → BitVec 32 → BitVec 32
  | 0, crc => crc
  | n + 1, crc => crcStep T chw (crcRun T chw n crc)

/-- The number of bytes the `switch` (`bzlib.c:224-246`) writes for a run of `len`. -/
@[expose] def runLen (len : Nat) : Nat := if len ≤ 3 then len else 5

/-- The bytes the `switch` (`bzlib.c:224-246`) writes for a run of `len` bytes `c`. -/
@[expose] def runBytes (c : BitVec 8) (len : Nat) : List (BitVec 8) :=
  if len ≤ 3 then List.replicate len c else List.replicate 4 c ++ [BitVec.ofNat 8 (len - 4)]

/-- `inUse` after `bzlib.c:223` and, for `len ≥ 4`, `bzlib.c:238`. -/
@[expose] def useBytes (U : List (BitVec 8)) (ch len : Nat) : List (BitVec 8) :=
  if len ≤ 3 then U.set ch 1#8 else (U.set ch 1#8).set (len - 4) 1#8

/-- The six `EState` fields `add_pair_to_block` uses, at `s`: `block` (the pointer `bp`),
`state_in_ch` (`chw`), `state_in_len` (`lenw`), `nblock` (`nb`), `inUse` (`U`) and `blockCRC`
(`crc`). The three it only reads are held at any fraction `dq`. -/
@[expose] def modelFields (s bp : BitVec 64) (chw lenw : BitVec 32) (nb : Nat)
    (U : List (BitVec 8)) (crc : BitVec 32) (dq : Dfrac) : SepProp :=
  ptsTo (s + 0x40#64) dq (leBytes64 bp) ∗
  ptsTo (s + 0x5c#64) dq (leBytes32 chw) ∗
  ptsTo (s + 0x60#64) dq (leBytes32 lenw) ∗
  ptsTo (s + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 nb)) ∗
  ptsTo (s + 0x80#64) .full U ∗
  ptsTo (s + 0x288#64) .full (leBytes32 crc)

/-- The call `add_pair_to_block(s)` from the fields (`chw`, `lenw`, `nb`, `U`, `crc`), the block
buffer `W` at `bp` and the table bytes `TB` at `tbl` (held at any fraction `dqT`), to the fields
`nb'`, `U'`, `crc'` and the buffer `W'`; it returns nothing and needs no stack. -/
@[expose] def modelSpec (tbl bp : BitVec 64) (TB : List (BitVec 8)) (chw lenw : BitVec 32)
    (nb : Nat) (U : List (BitVec 8)) (crc : BitVec 32) (W : List (BitVec 8))
    (nb' : Nat) (U' : List (BitVec 8)) (crc' : BitVec 32) (W' : List (BitVec 8))
    (dq dqT : Dfrac) : CallSpec :=
  .fn1_void (stackNeed := 0)
    (pre := fun s => modelFields s bp chw lenw nb U crc dq ∗ ptsTo bp .full W ∗ ptsTo tbl dqT TB)
    (post := fun s =>
      modelFields s bp chw lenw nb' U' crc' dq ∗ ptsTo bp .full W' ∗ ptsTo tbl dqT TB)

end Bzip2ProofLib.Fn.add_pair_to_block

end
