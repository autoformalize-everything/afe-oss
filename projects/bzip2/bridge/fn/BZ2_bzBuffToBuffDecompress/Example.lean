import Bzip2.Bridge.Link
import fn.BZ2_bzBuffToBuffDecompress.Stack
import fn.BZ2_bzDecompressInit.Lifted
import fn.BZ2_bzDecompressEnd.Lifted
import fn.BZ2_bzDecompress.Lifted
import fn.BZ2_decompress.Lifted
import fn.bz_config_ok.Lifted
import fn.default_bzalloc.Lifted
import fn.default_bzfree.Lifted

/-!
# Three calls, and the stack bound of 112 bytes is tight

`BZ2_bzBuffToBuffDecompress` with every library callee its lifted code, and `malloc` and `free` the
bridge's (`Libc.ext`). The caller's objects are a buffer of 4 bytes (0), `*destLen` (1), which says
4, and `source` (2).

* The empty stream `BZh1`, with its end marker and a combined CRC of 0: `BZ_OK`, with `*destLen` 0.
* Its first two bytes: `BZ_UNEXPECTED_EOF` (`bzlib.c:1339-1343`), with `*destLen` as it was.
* Two other bytes: `BZ_DATA_ERROR_MAGIC`, from the call (`bzlib.c:1348-1350`).

After each the caller's objects are the only live ones: all that was allocated is freed.

The bound of `BZ2_bzBuffToBuffDecompress_stack` is 96 bytes for the `bz_stream` and 16 for the
`pos` of `BZ2_decompress`. It is the least: the runs return with exactly that room, and stop with
`Stop.stack` with 16 bytes less.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress.Example

open Bzip2.Bridge

/-- An object of the caller's with these bytes. -/
def object (bytes : List Nat) : Obj :=
  { bytes := (bytes.map fun b => Byte.val (BitVec.ofNat 8 b)).toArray, kind := .heap }

/-- The memory of the caller: the buffer, `*destLen` and `source`. -/
def mem (source : List Nat) : Mem := #[object [7, 7, 7, 7], object [4, 0, 0, 0], object source]

/-- `malloc` and `free`, with `room` bytes of stack left in `mem source`. -/
def libc (source : List Nat) (room : Nat) : Env where
  glob _ := .null
  call := Libc.ext fun _ _ => ub "unexpected call"
  arb _ := 0
  stack := Mem.stackUse (mem source) + room

/-- `E`, with the callees that call nothing of the library but the default allocator's `malloc`
and `free`. -/
def leaves (E : Env) : Env :=
  { E with call := fun
      | "bz_config_ok", args => Fn.bz_config_ok.entry E 10 args
      | "default_bzalloc", args => Fn.default_bzalloc.entry E 10 args
      | "default_bzfree", args => Fn.default_bzfree.entry E 10 args
      | name, args => E.call name args }

/-- And with the functions that call those. -/
def middle (E : Env) : Env :=
  { E with call := fun
      | "BZ2_bzDecompressInit", args => Fn.BZ2_bzDecompressInit.entry E 20 args
      | "BZ2_decompress", args => Fn.BZ2_decompress.entry E 1000 args
      | "BZ2_bzDecompressEnd", args => Fn.BZ2_bzDecompressEnd.entry E 20 args
      | name, args => E.call name args }

/-- And with `BZ2_bzDecompress`: the environment that the function runs in. -/
def linked (E : Env) : Env :=
  { E with call := fun
      | "BZ2_bzDecompress", args => Fn.BZ2_bzDecompress.entry E 50 args
      | name, args => E.call name args }

/-- The run on `source`, in the fast mode, with `room` bytes of stack left. -/
def run (source : List Nat) (room : Nat) : Except Stop (Bits 32 × Mem) :=
  (lifted (linked (middle (leaves (libc source room)))) 20 (.mem 0 0) (.mem 1 0) (.mem 2 0)
    (Bits.ofBitVec (BitVec.ofNat 32 source.length)) 0 0).run (mem source)

/-- What the run returns, the buffer and `*destLen` after it, and the objects that are live. -/
def after? (source : List Nat) (room : Nat) :
    Option (BitVec 32 × Array Byte × Array Byte × List Nat) :=
  match run source room with
  | .ok (r, m) => some (r.val, m[0]!.bytes, m[1]!.bytes,
      (List.range m.size).filter fun b => m[b]!.live)
  | .error _ => none

/-- How the run stops, if it does. -/
def stop? (source : List Nat) (room : Nat) : Option Stop :=
  match run source room with
  | .error e => some e
  | .ok _ => none

/-- The empty stream at level 1: the header, the end marker and the combined CRC. -/
def empty : List Nat :=
  [0x42, 0x5a, 0x68, 0x31, 0x17, 0x72, 0x45, 0x38, 0x50, 0x90, 0, 0, 0, 0]

/-- What is left of the caller's objects, with `n` in `*destLen`, and nothing else live. -/
def leaves? (code : Int) (n : Nat) : Option (BitVec 32 × Array Byte × Array Byte × List Nat) :=
  some (BitVec.ofInt 32 code, (object [7, 7, 7, 7]).bytes, (object [n, 0, 0, 0]).bytes, [0, 1, 2])

/-- The room is exactly 112 bytes, and with 16 less there is no room for 112. -/
theorem room_exact : StackRoom (libc empty 112) (mem empty) 112 ∧
    ¬ StackRoom (libc empty 96) (mem empty) 112 := ⟨by decide, by decide⟩

-- With exactly 112 bytes the three calls return.
#guard after? empty 112 == leaves? 0 0
#guard after? [0x42, 0x5a] 112 == leaves? (-7) 4
#guard after? [0x42, 0x42] 112 == leaves? (-5) 4
-- With 16 bytes less they stop with `Stop.stack`, in `BZ2_decompress`.
#guard stop? empty 96 == some .stack
#guard stop? [0x42, 0x5a] 96 == some .stack

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress.Example
