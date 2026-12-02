import Bzip2.Proofs.StreamInvariance.Header
import Bzip2.Proofs.StreamInvariance.Output
import Bzip2.Oracle.Decompress.Block

/-!
# Stream invariance: the parser's symbol arms read what `Symbols.decode` reads (STUB)

STUB: statements only, owned by the fork that proves them. `outInit` is final.
-/

namespace Bzip2.Proofs.StreamInvariance.Symbols

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Stream.Decompress
  Bzip2.Oracle.Stream.Decompress.Machine Bzip2.Oracle.Decompress.Header
  Bzip2.Oracle.Decompress.Block Bzip2.Proofs.StreamInvariance.Machine
  Bzip2.Proofs.StreamInvariance.Header

/-- The output state `Parser.finishBlock` hands over (`decompress.c:497-584`): what
`Block.output` computes before its run-length decoding, from the header and the block's symbols,
or the error it gives. -/
def outInit (h : Header) (b : Bzip2.Oracle.Decompress.Symbols.Block) :
    Except Error Output.State := do
  let nblock := b.tt.size
  if h.origPtr ≥ nblock then throw (.data "Block: origPtr not below nblock")
  let c ← cftab b.unzftab nblock
  let tt := links b.tt c
  let w : Walk := { tPos := (tt[h.origPtr]! >>> 8).toNat, used := 0, rand := Rand.init }
  let (k0, w) := w.next tt h.blockRandomised
  return Bzip2.Proofs.StreamInvariance.Output.start tt h.blockRandomised nblock w k0
    h.storedBlockCRC

/-- The arms from `.mtf1` to the block's end read the symbols as `Symbols.decode` does, and
`Parser.finishBlock` hands over `outInit`'s state (`decompress.c:354-584`). -/
theorem symbols_phase (level : Nat) (hdr : Header) (r : BitReader) (m₁ : State)
    (hS : SymStart level hdr r m₁) {pc₂ : Pc} {m₂ : State} {o : Output.State} {m₃ : State}
    (hs : Steps .mtf1 m₁ pc₂ m₂) (hh : Halts pc₂ m₂ (.block o) m₃) :
    ∃ (b : Bzip2.Oracle.Decompress.Symbols.Block) (r' : BitReader),
      Bzip2.Oracle.Decompress.Symbols.decode level hdr r = .ok (b, r') ∧ outInit hdr b = .ok o ∧
      Reads m₃ r' ∧ m₃.blockSize100k = m₁.blockSize100k := by
  sorry

/-- If the whole block can be written, and its bytes have the stored CRC, `Block.output` gives
those bytes: it is `outInit` followed by `unRLE` (`bzlib.c:536-682`, `bzlib.c:824-831`). -/
theorem block_output_of_outInit {h : Header} {b : Bzip2.Oracle.Decompress.Symbols.Block}
    {o : Output.State} (ho : outInit h b = .ok o) (bytes : List UInt8)
    (hrem : Bzip2.Proofs.StreamInvariance.Output.rem o = (bytes, false))
    (hcrc : Crc.finalise (bytes.foldl Crc.updateByte Crc.init) = h.storedBlockCRC) :
    ∃ out : Bzip2.Oracle.Decompress.Block.Output,
      Bzip2.Oracle.Decompress.Block.output h b = .ok out ∧ out.bytes.toList = bytes ∧
        out.blockCRC = h.storedBlockCRC := by
  sorry

end Bzip2.Proofs.StreamInvariance.Symbols
