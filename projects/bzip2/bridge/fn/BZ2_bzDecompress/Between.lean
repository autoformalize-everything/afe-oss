import fn.BZ2_bzDecompress.BetweenState
import fn.BZ2_bzDecompress.BetweenOutput
import fn.BZ2_bzDecompress.BetweenParse
import fn.BZ2_bzDecompress.BetweenCrc
import fn.BZ2_bzDecompress.BetweenCall
import fn.BZ2_bzDecompress.BetweenEnd
import fn.BZ2_decompress.Spec

/-!
# `BZ2_bzDecompress`: the memory between two calls

`Handle L g s m` (`BetweenState.lean`): the memory `m` holds the Oracle's state `s` between two
calls of `BZ2_bzDecompress` (`bzlib.c:808-858`). `s` is `Bzip2.Oracle.Stream.Decompress.State`,
and each theorem below is one move of its `loop` and `stepAt`:

* the first state: `handle_initialized` (`BetweenCall.lean`);
* the caller's moves: `Handle.frame` (`BetweenState.lean`) and `Handle.idle_parser`
  (`BetweenParse.lean`);
* the parser: `Handle.between` (`BetweenCall.lean`) and `Handle.parsed` (`BetweenParse.lean`),
  put together here as **`Handle.call`**;
* the output stage: `Handle.output_fast` and `Handle.output_small` (`BetweenOutput.lean`);
* a finished block: `Handle.nextBlock` and `Handle.blockCrc` (`BetweenCrc.lean`);
* teardown: `Handle.closePre` and `Failed.closePre` (`BetweenEnd.lean`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzDecompress

open Bzip2.Bridge
open Bzip2.Oracle
open Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream.Decompress.Machine
open Bzip2.Proofs.StreamInvariance.Resume.Read (bits)
open Bzip2.Bridge.Fn.BZ2_decompress (Layout Ghost At Reg Cursor Input Callees CallEnv
  retCode armMax outMax idx BZ2_decompress_refines)

/-- **A `BZ2_decompress` call from the relation** (`bzlib.c:841-842`): in the parsing stage, with
the caller's input window `inp[pos, inEnd)` in the stream, the lifted `BZ2_decompress` returns the
Oracle's code, and the relation holds for the Oracle's next state. The hypotheses beyond the
relation and the window are those of `BZ2_decompress_refines` on the environment: the callees'
contracts, the stack room, `CallEnv` (allocator, `stderr`, `BZ2_rNums`) and `currBlockNo` below
`INT_MAX`. -/
theorem Handle.call (E : Env) (hc : Callees E) {L : Layout} {g : Ghost} {s : OState} {m : Mem}
    (h : Handle L g s m) (stage : s.stage = .parsing)
    (ib io st : Nat) (nx : List Byte) (inp : ByteArray) (pos inEnd : Nat)
    (a : Bzip2.Oracle.Stream.Alloc)
    (h1 : pos ≤ inEnd) (h2 : inEnd ≤ inp.size) (h3 : inEnd - pos < 2 ^ 32)
    (availIn : At m L.sb (L.s + 8) (encode 32 (BitVec.ofNat 32 (inEnd - pos))))
    (cursor : Cursor (renewLayout L m.size ib io st nx) pos inEnd m)
    (input : pos < inEnd →
      Input (renewLayout L m.size ib io st nx) (renewState s.parser inp pos inEnd a) m)
    (hstack : StackRoom E m 16)
    (henv : CallEnv E (renewLayout L m.size ib io st nx) g (renewState s.parser inp pos inEnd a) m)
    (hblk : idx s.parser.pc ≤ 9 → g.currBlockNo ≠ BitVec.intMax 32) :
    ∃ k ≤ (bits (renewState s.parser inp pos inEnd a) + 2) * armMax + outMax + 5,
    ∃ (r : Bits 32) (m' : Mem) (L' : Layout) (g' : Ghost),
      (∀ fuel, (BZ2_decompress.lifted E (fuel + k) L.dp).run m = .ok (r, m')) ∧
      r = Bits.ofBitVec
        (retCode (Parser.run (renewState s.parser inp pos inEnd a)).1) ∧
      g'.verbosity = g.verbosity ∧
      L' = { renewLayout L m.size ib io st nx with
        tb := L'.tb, t := L'.t, lb := L'.lb, l := L'.l } ∧
      Handle L' g'
        (BZ2_bzDecompress.parsed s (Parser.run (renewState s.parser inp pos inEnd a))) m' := by
  obtain ⟨inv, x, t, _, pre⟩ :=
    h.between stage ib io st nx inp pos inEnd a h1 h2 h3 availIn cursor input
  have env : CallEnv E (renewLayout L m.size ib io st nx) { g with totalIn := t }
      (renewState s.parser inp pos inEnd a) m :=
    ⟨henv.alloc, henv.apart, henv.printing, henv.rand⟩
  obtain ⟨k, hk, r, m', run, post⟩ := BZ2_decompress_refines E hc _ _ x _ m hstack inv pre env hblk
  obtain ⟨hr, L', g', hv, hl, hh⟩ := h.parsed stage inv pre post
  exact ⟨k, hk, r, m', L', g', run, hr, hv, hl, hh⟩

end Bzip2.Bridge.Fn.BZ2_bzDecompress
