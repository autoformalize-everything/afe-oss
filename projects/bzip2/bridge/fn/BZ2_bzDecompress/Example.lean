import fn.BZ2_bzDecompress.Stack
import fn.BZ2_decompress.Example

/-!
# A first call, and the stack bound of 16 bytes is tight

`BZ2_bzDecompress (strm)` on the memory of `fn/BZ2_decompress/Example.lean`, with `strm->state`
set: a `DState` as at the start of a stream (`BZ_X_MAGIC_1`), an 80-byte `bz_stream` and the two
bytes `"BZ"` of input. The parameter checks pass (`bzlib.c:812-815`), and `BZ2_decompress` (here
its lifted code, linked in as the callee) reads the two bytes and returns `BZ_OK` for want of
input, which is what the wrapper returns (`bzlib.c:851`).

The wrapper has no stack object of its own. The 16 bytes of `BZ2_bzDecompress_stack` are
`BZ2_decompress`'s: the run returns with exactly that room, and stops with `Stop.stack` with 16
bytes less.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzDecompress.Example

open Bzip2.Bridge

/-- The memory of `BZ2_decompress`'s example, with `strm->state` (stream byte 48) the `DState`. -/
def mem : Mem :=
  Fn.BZ2_decompress.Example.mem.modify 1 fun o =>
    { o with bytes := writeBytes o.bytes 48 (encodePtr (.mem 0 0)) }

/-- An `Env` with `room` bytes of stack left in `mem`, where `BZ2_decompress` is its lifted code. -/
def env (room : Nat) : Env :=
  let base : Env := { Fn.BZ2_decompress.Example.env with stack := Mem.stackUse mem + room }
  { base with call := fun
      | "BZ2_decompress", args => Fn.BZ2_decompress.entry base 1000 args
      | name, args => base.call name args }

/-- The run of the wrapper on the stream, with `room` bytes of stack left. -/
def run (room : Nat) : Except Stop (Bits 32 × Mem) := (lifted (env room) 20 (.mem 1 0)).run mem

/-- What the run returns and the memory after it, if it returns. -/
def after? (room : Nat) : Option (BitVec 32 × Mem) :=
  match run room with
  | .ok (r, m') => some (r.val, m')
  | .error _ => none

/-- How the run stops, if it does. -/
def stop? (room : Nat) : Option Stop :=
  match run room with
  | .error e => some e
  | .ok _ => none

/-- The room is exactly 16 bytes, and with 16 less there is no room for 16. -/
theorem room_exact : StackRoom (env 16) mem 16 ∧ ¬ StackRoom (env 0) mem 16 :=
  ⟨by decide, by decide⟩

-- With exactly 16 bytes the call returns `BZ_OK`, at `BZ_X_MAGIC_3` (12), with the two bytes
-- consumed: `next_in` past them, `avail_in` 0, `total_in_lo32` 2.
#guard (after? 16).map (·.1) == some 0
#guard (after? 16).map (fun r => readBytes r.2[0]!.bytes 8 4) == some (encode 32 12)
#guard (after? 16).map (fun r => readBytes r.2[1]!.bytes 0 8) == some (encodePtr (.mem 2 2))
#guard (after? 16).map (fun r => readBytes r.2[1]!.bytes 8 4) == some (encode 32 0)
#guard (after? 16).map (fun r => readBytes r.2[1]!.bytes 12 4) == some (encode 32 2)
#guard (after? 16).map (fun r => Mem.stackUse r.2) == some (Mem.stackUse mem)
-- With 16 bytes less it stops with `Stop.stack`, in `BZ2_decompress`.
#guard stop? 0 == some .stack

end Bzip2.Bridge.Fn.BZ2_bzDecompress.Example
