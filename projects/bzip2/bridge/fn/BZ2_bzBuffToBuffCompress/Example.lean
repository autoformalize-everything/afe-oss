import fn.BZ2_bzBuffToBuffCompress.Stack
import fn.BZ2_bzCompress.Example
import fn.BZ2_bzCompressInit.Lifted
import fn.BZ2_bzCompressEnd.Lifted
import fn.bz_config_ok.Lifted
import fn.default_bzalloc.Lifted
import fn.default_bzfree.Lifted

/-! One byte exercises the compressor's deepest stack path. -/
namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress.Example

open Bzip2.Bridge

set_option maxRecDepth 100000

def env (room : Nat) : Env :=
  let child := BZ2_bzCompress.Example.env room
  let base := { child with call := Libc.ext fun _ _ => ub "unexpected external call" }
  let init := { base with call := fun
    | "bz_config_ok", args => bz_config_ok.entry base 1 args
    | "default_bzalloc", args => default_bzalloc.entry base 1 args
    | "default_bzfree", args => default_bzfree.entry base 3 args
    | "init_RL", args => init_RL.entry base 1 args
    | "prepare_new_block", args => prepare_new_block.entry base 515 args
    | name, args => base.call name args }
  { init with call := fun
    | "BZ2_bzCompressInit", args => BZ2_bzCompressInit.entry init 20 args
    | "BZ2_bzCompress", args => BZ2_bzCompress.entry child 15 args
    | "BZ2_bzCompressEnd", args => BZ2_bzCompressEnd.entry init 11 args
    | name, args => init.call name args }

def test (room capacity : Nat) (expected : Int) (input := "A".toUTF8) : Except Stop Bool := do
  let bytes := handle_compress.Example.bytes
  let gap := bytes []
  let m : Mem := #[bytes (List.replicate 100 .undef), bytes (encode 32 (BitVec.ofNat 32 capacity)),
    bytes (input.data.toList.map fun x => Byte.val x.toBitVec), gap, gap,
    Globals.BZ2_crc32Table.obj fun _ => .null, gap, gap,
    Globals.blocksort_incs.obj fun _ => .null]
  let (rv, m') ← (lifted (env room) 5 (.mem 0 0) (.mem 1 0) (.mem 2 0)
    (BitVec.ofNat 32 input.size) (1 : BitVec 32) (0 : BitVec 32) (0 : BitVec 32)).run m
  let out := (Bzip2.Oracle.Stream.Compress.step { level := 1, workFactor := 30 }
    .finish input capacity { live := 4 }).1.produced
  let n := if expected = 0 then out.size else capacity
  return Mem.stackUse m == 0 && (env room).stack == room &&
    rv.full && rv.val.toInt == expected &&
    readBytes m'[1]!.bytes 0 4 == encode 32 (BitVec.ofNat 32 n) &&
    readBytes m'[0]!.bytes 0 out.size == out.data.toList.map (fun x => Byte.val x.toBitVec) &&
    (List.range m'.size).all (fun b => m'[b]!.live == decide (b < m.size))

#guard (test 5408 100 0).toOption == some true
#guard (test 5408 2 (-8)).toOption == some true
-- With zero capacity the one-byte input makes progress. Empty input does not
-- (bzlib.c:456-459), so the wrapper passes the sequence error through.
#guard (test 5408 0 (-8)).toOption == some true
#guard (test 5408 0 (-1) .empty).toOption == some true
#guard match test 5392 100 0 with | .error .stack => true | _ => false

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress.Example
