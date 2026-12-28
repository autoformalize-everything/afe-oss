import fn.BZ2_bzwrite.Lifted
import fn.BZ2_bzWrite.Example

/-! # Both returns and the stack limit on the linked library

Start with the lifted `BZ2_bzWriteOpen`. The ordinary calls below compare the
return, last error and file with the Oracle after each call on the same handle.
For the stack boundary only, reuse the callee's `small` fixture. It lowers
`nblockMAX` to 1 so that two bytes close a block. This tests the unconditional
stack theorem outside the functional precondition.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzwrite.Example

open Bzip2.Bridge
open BZ2_bzWrite.Example (Now env start bytesAt file word small closed)

def run (stack : Nat) (n : Now) (len : Int) : Except Stop (Bits 32 × Mem) :=
  (lifted (env stack) 1 (.mem n.hb 0) (bytesAt 0) (BitVec.ofInt 32 len)).run n.m

def check (len expected : Int) (n : Now) : Option Now :=
  let r := Oracle.Stdio.bzwrite (some n.h) (some "AB".toUTF8) len {}
  match run 5328 n len, r.handle with
  | .ok (v, m), some h =>
    if r.value == expected && v == Bits.ofBitVec (BitVec.ofInt 32 r.value) &&
        word m n.hb 5096 == some (BitVec.ofInt 32 h.lastErr.value) &&
        file m == r.file && Mem.stackUse m == 0 && !m[n.m.size]!.live then
      some ⟨m, n.hb, h⟩
    else none
  | _, _ => none

-- A rejected length distinct from -1, then an empty write and a nonempty one.
#guard ((start {} "AB".toUTF8).bind (check (-2) (-1)) |>.bind (check 0 0)
  |>.bind (check 2 2)).isSome

def tight (n : Now) : Bool :=
  let input := small n
  match run 5328 input 2, run 5312 input 2, closed n with
  | .ok (v, m), .error .stack, some state =>
    Mem.stackUse input.m == 0 && (env 5328).stack == 5328 && (env 5312).stack == 5312 &&
      v == Bits.ofBitVec (2 : BitVec 32) && word m n.hb 5096 == some 0 &&
      0 < state.zbits.size && file m == some { n.h.file with written := state.zbits } &&
      Mem.stackUse m == 0 && !m[input.m.size]!.live
  | _, _, _ => false

#guard (start {} "AB".toUTF8).any tight

end Bzip2.Bridge.Fn.BZ2_bzwrite.Example
