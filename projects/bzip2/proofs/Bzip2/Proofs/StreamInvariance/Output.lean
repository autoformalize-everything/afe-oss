import Bzip2.Oracle.Stream.Decompress.Output
import Bzip2.Oracle.Decompress.Block

/-!
# Stream invariance: the output stage writes the block as `unRLE` does (STUB)

STUB: statements only, owned by the fork that proves them. `rem o` is what the output stage still
has to write from the state `o` and whether the walk then ends in a cut-off run; both loops of
`Bzip2.Oracle.Stream.Decompress.Output.run` refine it, whatever the room of each call.
-/

namespace Bzip2.Proofs.StreamInvariance.Output

open Bzip2.Oracle Bzip2.Oracle.Decompress.Block Bzip2.Oracle.Stream.Decompress

/-- The bytes the output stage still has to write from `o` (the pending copies of `stateOutCh`,
then what `Block.unRLE` writes from the walk and `k0`) and whether the walk ends in a run cut off
by the end of the block (`unRLE`'s error). -/
opaque rem : Output.State → List UInt8 × Bool

/-- The output state `Parser.finishBlock` hands over (`decompress.c:524-584`): the links in `tt`,
the walk after its first step with the byte `k0` read, nothing pending, the CRC state fresh. -/
def start (tt : Array UInt32) (rnd : Bool) (nb : Nat) (w : Walk) (k0 : UInt8)
    (storedCrc : UInt32) : Output.State :=
  { tt := tt, randomised := rnd, nblock := nb, walk := w, k0 := k0, stateOutLen := 0,
    stateOutCh := 0, crc := Crc.init, storedCrc := storedCrc }

/-- One call of the output loop, small or fast, that does not report the block corrupt, writes
the first `avail` bytes of `rem o` and leaves a state whose `rem` is the rest. -/
theorem run_spec (small : Bool) (o : Output.State) (avail : Nat)
    (h : (Output.run small o avail).corrupt = false) :
    (Output.run small o avail).bytes.toList = (rem o).1.take avail ∧
    rem (Output.run small o avail).state = ((rem o).1.drop avail, (rem o).2) ∧
    (Output.run small o avail).state.crc =
      ((rem o).1.take avail).foldl Crc.updateByte o.crc ∧
    (Output.run small o avail).avail = avail - min avail (rem o).1.length ∧
    (Output.run small o avail).state.tt = o.tt ∧
    (Output.run small o avail).state.randomised = o.randomised ∧
    (Output.run small o avail).state.nblock = o.nblock ∧
    (Output.run small o avail).state.storedCrc = o.storedCrc := by
  sorry

/-- A block whose walk does not end in a cut-off run is never reported corrupt, whatever the mode
and the room of the call. -/
theorem corrupt_false_of_flag (small : Bool) (o : Output.State) (avail : Nat)
    (h : (rem o).2 = false) : (Output.run small o avail).corrupt = false := by
  sorry

/-- A block is written out (`Output.State.finished`, what `BZ2_bzDecompress` tests before the
block CRC) exactly when nothing is left to write and the walk does not end cut off. -/
theorem finished_iff (o : Output.State) : o.finished = true ↔ rem o = ([], false) := by
  sorry

/-- From the state `Parser.finishBlock` makes (`decompress.c:524-584`), when the whole block can
be written (`rem` ends no cut-off run), `Block.unRLE` on the same walk gives the same bytes and
the CRC state of folding them in. -/
theorem unRLE_of_rem (tt : Array UInt32) (rnd : Bool) (nb : Nat) (w : Walk) (k0 : UInt8)
    (storedCrc : UInt32) (bytes : List UInt8)
    (h : rem (start tt rnd nb w k0 storedCrc) = (bytes, false)) :
    ∃ out : ByteArray, out.toList = bytes ∧
      unRLE tt rnd nb w k0 (ByteArray.emptyWithCapacity nb) Crc.init (nb + 1) =
        .ok (out, bytes.foldl Crc.updateByte Crc.init) := by
  sorry

end Bzip2.Proofs.StreamInvariance.Output
