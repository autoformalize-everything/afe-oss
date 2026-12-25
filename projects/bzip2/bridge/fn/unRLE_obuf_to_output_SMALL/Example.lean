import fn.unRLE_obuf_to_output_SMALL.Spec
import fn.unRLE_obuf_to_output_SMALL.Stack
import fn.BZ2_indexIntoF.Stack

/-!
# A one-byte block, and the stack bound of 0 bytes

`unRLE_obuf_to_output_SMALL (s)` on a plain (not randomised) `DState` whose block is the single
byte `'x'` (`0x78`), in the state the decoder leaves after its first `BZ_GET_SMALL`
(`decompress.c:555-560`): `k0 = 'x'`, `nblock_used = 1`, `tPos = 0`, `state_out_len = 0`,
`save_nblock = 1`. The tables are those of `decompress.c:507-561` for this block: `cftab[j] = 0`
for `j <= 0x78` and `1` above, `ll16[0] = 0`, `ll4[0] = 0` (the link of entry 0 is 0). The call
of `BZ2_indexIntoF` is the lifted callee's `entry` (`fn/BZ2_indexIntoF/Lifted.lean`).

With 10 bytes of room the function reads one more step of the walk (`bzlib.c:776-781`), which
ends the block, writes `'x'` once and returns `False` (0) with `avail_out = 9`
(`bzlib.c:763-779`), as the `#guard`s run it. `BZ2_crc32Table` is a table of zeros here (only
the CRC's value depends on it).

The last section is the stack: the bound of `unRLE_obuf_to_output_SMALL_stack` is 0 bytes (the
function allocates no stack object and its callee none), and the same run returns with no stack
at all.
-/

namespace Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL

/-- The `DState`: 64100 bytes, all 0 but `strm` (0, object 1), `blockSize100k` (40, 1), `tPos`
(60, 0), `k0` (64, `'x'`), `nblock_used` (1092, 1), `cftab` (1096), `ll16` (3160, object 2),
`ll4` (3168, object 3) and `save_nblock` (64080, 1). -/
def dsBytes : Array Byte := Id.run do
  let mut z : Array Byte := Array.replicate 64100 (.val 0)
  z := writeBytes z 0 (encodePtr (.mem 1 0))
  z := writeBytes z 40 (encode 32 (BitVec.ofNat 32 1))
  z := writeBytes z 64 (encode 32 (BitVec.ofNat 32 0x78))
  z := writeBytes z 1092 (encode 32 (BitVec.ofNat 32 1))
  for j in [0x79:257] do
    z := writeBytes z (1096 + 4 * j) (encode 32 (BitVec.ofNat 32 1))
  z := writeBytes z 3160 (encodePtr (.mem 2 0))
  z := writeBytes z 3168 (encodePtr (.mem 3 0))
  z := writeBytes z 64080 (encode 32 (BitVec.ofNat 32 1))
  return z

/-- The `bz_stream`: 48 bytes, all 0 but `next_out` (24, object 4) and `avail_out` (32, 10). -/
def zsBytes : Array Byte :=
  writeBytes (writeBytes (Array.replicate 48 (.val 0)) 24 (encodePtr (.mem 4 0))) 32
    (encode 32 (BitVec.ofNat 32 10))

/-- The memory: the `DState`, the stream, `ll16`, `ll4`, the output buffer and the CRC table. -/
def mem : Mem :=
  #[{ bytes := dsBytes, kind := .heap }, { bytes := zsBytes, kind := .heap },
    { bytes := Array.replicate 2 (.val 0), kind := .heap },
    { bytes := Array.replicate 1 (.val 0), kind := .heap },
    { bytes := Array.replicate 10 (.val 0), kind := .heap },
    { bytes := Array.replicate 1024 (.val 0), kind := .global, writable := false }]

/-- The `Env` of the callee: it reads no global and calls nothing, and has no stack. -/
def idxEnv : Env where
  glob _ := .null
  call _ _ := ub "no call"
  arb _ := 0
  stack := 0

/-- An `Env` whose only callee is the lifted `BZ2_indexIntoF`, and with no stack at all. -/
def env : Env where
  glob g := if g = "BZ2_crc32Table" then .mem 5 0 else .null
  call f args := if f = "BZ2_indexIntoF" then Fn.BZ2_indexIntoF.entry idxEnv 20 args
    else ub "no call"
  arb _ := 0
  stack := 0

/-- What the run returns, and the memory after it, with enough fuel. -/
def after? : Option (BitVec 8 × Mem) :=
  match (lifted env 1000 (.mem 0 0)).run mem with
  | .ok (r, m') => some (r.val, m')
  | .error _ => none

-- The run returns `False`, writes `'x'` once, and leaves 9 bytes of room and one byte counted
-- in `total_out_lo32`; `nblock_used` is `save_nblock + 1` and `state_out_len` is 0.
#guard (after? ).map (·.1) == some 0
#guard (after? ).map (fun r => r.2[4]!.bytes[0]!) == some (.val 0x78)
#guard (after? ).map (fun r => readBytes r.2[1]!.bytes 32 4) == some (encode 32 9)
#guard (after? ).map (fun r => readBytes r.2[1]!.bytes 36 4) == some (encode 32 1)
#guard (after? ).map (fun r => readBytes r.2[0]!.bytes 1092 4) == some (encode 32 2)
#guard (after? ).map (fun r => readBytes r.2[0]!.bytes 16 4) == some (encode 32 0)

/-! ## The stack bound is tight

`unRLE_obuf_to_output_SMALL_stack` takes `StackRoom E m 0` and `E.CallsFit
[("BZ2_indexIntoF", 0)]`: the function allocates no stack object and neither does its callee,
so the bound is 0 bytes, the least a bound can be. Here it is reached with nothing to spare: `env`
has no stack at all (`E.stack = 0`) and `mem` has no stack object, so `StackRoom env mem 0` holds
with equality, and the run above returns. -/

/-- The room is exactly 0 bytes: `stackUse mem + 0 = env.stack`. -/
theorem room : StackRoom env mem 0 ∧ Mem.stackUse mem = env.stack := ⟨by decide, by decide⟩

/-- The call of `BZ2_indexIntoF` fits in 0 bytes: `BZ2_indexIntoF_stack`. -/
theorem fits : env.CallsFit [("BZ2_indexIntoF", 0)] := by
  intro f Y hf
  simp only [List.mem_singleton, Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ | ⟨h, _⟩ := hf
  · exact Env.CallFits.of_stack (F := idxEnv) (fuel := 20) (entry := Fn.BZ2_indexIntoF.entry)
      (by funext args; simp [env]) rfl
      (fun m args fuel hs => Fn.BZ2_indexIntoF.BZ2_indexIntoF_stack idxEnv m args fuel hs)
  · exact absurd h (by decide)

/-- What `unRLE_obuf_to_output_SMALL_stack` says of any run from `mem` in `env`. -/
theorem no_stop (args : List Val) (fuel : Nat) :
    (entry env fuel args).run mem ≠ .error .stack :=
  (unRLE_obuf_to_output_SMALL_stack env fits mem args fuel room.1).1

-- The run returns with no room to spare.
#guard (after? ).isSome

end Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL.Example
