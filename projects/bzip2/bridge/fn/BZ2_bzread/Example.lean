import fn.BZ2_bzread.Stack
import fn.BZ2_bzRead.Example

/-!
# The 32-byte bound is tight with the lifted callees

Use bzRead's small compressed input, the model of stdin, and the handle and
four-byte buffer left by the lifted bzReadOpen.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzread.Example

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_bzRead.Example (opened hi badCrc bytes)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen.Example (eb)

def env (room : Nat) : Env :=
  let base := BZ2_bzRead.Example.env room
  { base with call := fun
    | "BZ2_bzRead", args => BZ2_bzRead.entry base 200 args
    | f, args => base.call f args }

/-- Observe each return and the four bytes at buf, including bytes that
the decompressor may write before detecting a bad CRC. -/
def run (file : Bzip2.Oracle.Stdio.File) (room : Nat) (lens : List Int) :
    Except Stop (List Int × List Byte × Nat) := do
  let (p, m) ← opened file
  let mut mem := m
  let mut results := []
  for len in lens do
    let (r, next) ← (lifted (env room) 3 p (.mem (eb + 1) 0)
      (Bits.ofBitVec (BitVec.ofInt 32 len))).run mem
    results := r.val.toInt :: results
    mem := next
  pure (results.reverse, mem[eb + 1]!.bytes.toList, Mem.stackUse mem)

#guard (opened hi).toOption.map (fun (_, m) => Mem.stackUse m) == some 0
-- A full buffer, then stream end, then an early return even with negative len.
#guard (run hi 32 [1, 4, -1]).toOption == some ([1, 1, 0], bytes [0x69, 7, 7, 7], 0)
#guard (run hi 32 [0, -1]).toOption == some ([0, -1], bytes [7, 7, 7, 7], 0)
#guard (run badCrc 32 [4]).toOption == some ([-1], bytes [0x68, 0x69, 7, 7], 0)
#guard (match run hi 16 [1, 4, -1] with
  | .error .stack => true
  | _ => false)

end Bzip2.Bridge.Fn.BZ2_bzread.Example
