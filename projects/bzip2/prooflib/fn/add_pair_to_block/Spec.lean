import ProofLib
import ProofLib.ABI.V2
import Bzip2.Oracle.Compress.Blocks
import fn.add_pair_to_block.Model

/-!
# The contract of `add_pair_to_block` (`bzlib.c:215-247`) against the Oracle's `addPairToBlock`

The Oracle function is `Bzip2.Oracle.Compress.Blocks.addPairToBlock`
(`oracle/Bzip2/Oracle/Compress/Blocks.lean:83`), over `Blocks.State`
(`Blocks.lean:69-79`): the block being filled (`block`, `s->block[0 .. nblock)`), its CRC not yet
finalised (`crc`, `s->blockCRC`), the 256 flags `inUse` (`s->inUse`) and the pending run (`ch`,
`len`: `s->state_in_ch`, with `none` for 256, and `s->state_in_len`).

* `fields`: the abstraction, the six fields of `EState` holding a `Blocks.State`: `state_in_ch`
  is `chWord st.ch`, `state_in_len` and `nblock` are `st.len` and `st.block.size` as 32-bit
  words, `inUse` is `st.inUse` as bytes `1`/`0` (`True`/`False`, `bzlib_private.h:49-50`; the
  only values the library stores there: `bzlib.c:124`, `223`, `238`, `268`), `blockCRC` is
  `st.crc`. The block's bytes are at `s->block` (`blockBytes`).
* `addPairToBlockSpec`: the AAPCS64 contract, whose postcondition is the Oracle's
  `addPairToBlock st` of the state `st` before.

The table `BZ2_crc32Table` is the Oracle's `Crc.table` as bytes (`crcTableBytes`): the
function reads it, so the contract holds a fraction of it, and the bytes the library's data
atom starts with are those (`Proof.crcTableBytes_eq_atom`).

This file is not a Lean `module`: it names the Oracle (`../oracle`), whose files are not modules,
and a module cannot import a non-module (as `fn/BZ2_hbAssignCodes/Spec.lean:20-24` found).
-/

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.add_pair_to_block

open Arm64 AtomSep AtomSep.ABI.V2
open Bzip2.Oracle Bzip2.Oracle.Compress.Blocks

/-- `s->state_in_ch` for the Oracle's pending byte: the byte, or 256 for none
(`init_RL`, `bzlib.c:133`). -/
def chWord : Option UInt8 → BitVec 32
  | none => 256#32
  | some c => BitVec.ofNat 32 c.toNat

/-- `s->inUse` (`Bool inUse[256]`) for the Oracle's flags: `True` is `1`, `False` is `0`
(`bzlib_private.h:49-50`). -/
def inUseBytes (u : Array Bool) : List (BitVec 8) := u.toList.map fun b => if b then 1#8 else 0#8

/-- The bytes of the Oracle's block, as `ptsTo` holds them. -/
def blockBytes (b : ByteArray) : List (BitVec 8) := b.data.toList.map UInt8.toBitVec

/-- The Oracle's CRC table (`Bzip2.Oracle.Crc.table`) as 32-bit words. -/
def crcTableWords : List (BitVec 32) := Crc.table.toList.map UInt32.toBitVec

/-- The Oracle's CRC table as the bytes of `UInt32 BZ2_crc32Table[256]` (`crctable.c:31-99`),
little-endian. -/
def crcTableBytes : List (BitVec 8) := wordsBytes crcTableWords

/-- The six fields of the `EState` at `s` that `add_pair_to_block` uses (`bzlib_private.h:217`,
`225`, `226`, `230`, `237`, `245`; offsets from the code, `Model.lean`), holding the Oracle state
`st`, with `block = bp`. The three the function only reads (`block`, `state_in_ch`,
`state_in_len`) are held at any fraction `dq`. -/
def fields (s bp : BitVec 64) (st : Compress.Blocks.State) (dq : Dfrac) : SepProp :=
  ptsTo (s + 0x40#64) dq (leBytes64 bp) ∗
  ptsTo (s + 0x5c#64) dq (leBytes32 (chWord st.ch)) ∗
  ptsTo (s + 0x60#64) dq (leBytes32 (BitVec.ofNat 32 st.len)) ∗
  ptsTo (s + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 st.block.size)) ∗
  ptsTo (s + 0x80#64) .full (inUseBytes st.inUse) ∗
  ptsTo (s + 0x288#64) .full (leBytes32 st.crc.toBitVec)

/-- `void add_pair_to_block(EState* s)` in AAPCS64: `x0 = s`.

Before the call `s` owns the six fields holding the Oracle state `st` (`fields`, with
`block = bp`); `bp` points to the block's bytes `st.block` and then `R`, the rest of the buffer;
and `tbl` (`BZ2_crc32Table`) points to the CRC table, held at any fraction `dqT`.

After it the fields hold `addPairToBlock st`, the Oracle's state after the call (the pending run
`state_in_ch`, `state_in_len` unchanged; `nblock`, `inUse` and `blockCRC` updated), `bp` points
to the bytes of its block and then `R` without the bytes the run's bytes were written over (the
first `(addPairToBlock st).block.size - st.block.size`), and the table is unchanged.

No stack is used; everything else (other memory, callee-saved registers, `sp`, the return to
`x30`) is part of `AbiCallOk`. -/
def addPairToBlockSpec (tbl bp : BitVec 64) (st : Compress.Blocks.State) (R : List (BitVec 8))
    (dq dqT : Dfrac) : CallSpec :=
  .fn1_void (stackNeed := 0)
    (pre := fun s =>
      fields s bp st dq ∗ ptsTo bp .full (blockBytes st.block ++ R) ∗ ptsTo tbl dqT crcTableBytes)
    (post := fun s =>
      fields s bp (addPairToBlock st) dq ∗
      ptsTo bp .full (blockBytes (addPairToBlock st).block ++
        R.drop ((addPairToBlock st).block.size - st.block.size)) ∗
      ptsTo tbl dqT crcTableBytes)

end Bzip2ProofLib.Fn.add_pair_to_block
