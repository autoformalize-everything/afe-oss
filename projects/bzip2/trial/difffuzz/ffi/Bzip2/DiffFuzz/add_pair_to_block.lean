import Bzip2.Oracle.Compress.Blocks
import Bzip2.Ffi.Unit.Bytes

/-!
The Oracle function of `add_pair_to_block` (`bzlib.c:215-247`),
`Bzip2.Oracle.Compress.Blocks.addPairToBlock`, and the CRC table its CRC step reads,
`Bzip2.Oracle.Crc.table`, for `trial/difffuzz/add_pair_to_block.c`, which compares them with their
Rocq copies (`rocqspec/theories/AddPairToBlock.v`, extracted to OCaml).
-/

namespace Bzip2.DiffFuzz.add_pair_to_block

open Bzip2.Ffi.Unit
open Bzip2.Oracle.Compress.Blocks (State)

/-- A `State` as 32-bit little-endian words: the sizes of `block` and `inUse`, then `crc`, `ch`
(256 for `none`, as the C's `state_in_ch`) and `len`, then `block`, one byte per word, and
`inUse`, one flag per word (1 for `true`). Every number is below `2 ^ 32` (`len` is at most 255
in the harness), so each word is the number itself. -/
def stateWords (s : State) : ByteArray :=
  Bytes.ofNats (#[s.block.size, s.inUse.size, s.crc.toNat, (s.ch.map (·.toNat)).getD 256, s.len] ++
    s.block.data.map (·.toNat) ++ s.inUse.map (fun b => if b then 1 else 0))

/-- `addPairToBlock` of the state with `block` (one byte each), `crc`, `inUse` (one byte each,
nonzero for `true`), `ch` (`none` from 256 up, as the C's `state_in_ch`) and `len`, in the format
of `stateWords`. -/
@[export bzip2_difffuzz_lean_add_pair_to_block]
def addPairToBlock (block : ByteArray) (crc : UInt32) (inUse : ByteArray) (ch len : UInt32) :
    ByteArray :=
  stateWords (Bzip2.Oracle.Compress.Blocks.addPairToBlock
    { block, crc, inUse := inUse.data.map (· != 0),
      ch := if ch < 256 then some ch.toUInt8 else none, len := len.toNat })

/-- `Crc.table`, one word per entry. The argument is ignored: it makes the export a function,
which the harness calls once. -/
@[export bzip2_difffuzz_lean_crc_table]
def crcTable (_ : Unit) : ByteArray :=
  Bytes.ofNats (Bzip2.Oracle.Crc.table.map (·.toNat))

end Bzip2.DiffFuzz.add_pair_to_block
