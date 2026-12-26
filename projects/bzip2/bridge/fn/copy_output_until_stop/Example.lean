import fn.copy_output_until_stop.Spec
import fn.copy_output_until_stop.Stack

/-!
# Calls laid out as the library lays them out, with no stack at all

Object 0 is the start of a `bzFile` (`bzlib.c:892-902`) cut down to an 8-byte buffer: the buffer
at byte 0 and the `bz_stream` at byte 8, so `next_out` points into the object that holds the
stream, as in `BZ2_bzWrite` (`bzlib.c:989`). Object 1 is the `EState`'s first 124 bytes, object 2
holds `zbits`: `[10, 11, 12, undef, 14]`, with `state_out_pos = 1` and `numZ = 5`.

`total_out` starts at `2 ^ 32 - 2`, so the second byte carries into `total_out_hi32`
(`bzlib.c:352`). `hyps3` and `hyps0` show that `Hyps` holds with room for 3 bytes and, with a null
`next_out`, for none, so the theorems are not vacuous. `StackRoom` holds with `stack := 0`: the
bound of `copy_output_until_stop_stack` is the least there can be.
-/

namespace Bzip2.Bridge.Fn.copy_output_until_stop.Example

open Bzip2.Bridge

set_option maxRecDepth 4000

/-- An `Env` with no stack at all. -/
def noStack : Env where
  glob _ := .null
  call _ _ := ub "unexpected call"
  arb _ := 0
  stack := 0

/-- The buffer and the stream after it, with `next_out = next` and `avail_out = avail`. -/
def file (next : Ptr) (avail : Nat) : Obj :=
  { kind := .heap
    bytes := (List.replicate 32 Byte.undef ++ encodePtr next ++ encode 32 (BitVec.ofNat 32 avail) ++
      encode 32 (BitVec.ofNat 32 (2 ^ 32 - 2)) ++ encode 32 (BitVec.ofNat 32 0)).toArray }

/-- The `EState` up to `state_out_pos`. -/
def state : Obj :=
  { kind := .heap
    bytes := (encodePtr (.mem 0 8) ++ List.replicate 72 Byte.undef ++ encodePtr (.mem 2 0) ++
      List.replicate 28 Byte.undef ++ encode 32 (BitVec.ofNat 32 5) ++
      encode 32 (BitVec.ofNat 32 1)).toArray }

def zbits : Obj := { kind := .heap, bytes := #[.val 10, .val 11, .val 12, .undef, .val 14] }

def mem (next : Ptr) (avail : Nat) : Mem := #[file next avail, state, zbits]

/-- The layout of the calls. -/
def lay (next : Ptr) (avail : Nat) : Lay :=
  { sb := 1, so := 0, os := state, zb := 0, zo := 8, oz := file next avail, cb := 2, co := 0,
    oc := zbits, ob := 0, oo := 0, oout := file next avail }

/-- The room is exactly 0 bytes. -/
theorem room (next : Ptr) (avail : Nat) : StackRoom noStack (mem next avail) 0 :=
  Nat.le_of_eq rfl

theorem head3 : Head (mem (.mem 0 0) 3) 1 0 state 0 8 (file (.mem 0 0) 3) 3 1 5 := by
  constructor <;> decide

/-- The preconditions hold with room for 3 bytes. -/
theorem hyps3 : Hyps (mem (.mem 0 0) 3) (lay (.mem 0 0) 3) 3 1 5 (2 ^ 32 - 2) where
  head := head3
  copying _ := by
    constructor <;> first | decide | (unfold Apart; decide)

/-- With no room, `next_out` may be null. -/
theorem hyps0 : Hyps (mem .null 0) (lay .null 0) 0 1 5 (2 ^ 32 - 2) where
  head := by constructor <;> decide
  copying h := absurd h (by decide)

/-- What the theorem says of the first call. -/
example : (lifted noStack 19 (.mem 1 0)).run (mem (.mem 0 0) 3) =
    .ok ((1 : BitVec 8), after (mem (.mem 0 0) 3) (lay (.mem 0 0) 3) 3 1 5 (2 ^ 32 - 2)) :=
  copy_output_until_stop_safe noStack _ _ 3 1 5 _ (room _ _) hyps3 19 (by decide)

/-- And of the second: nothing changes. -/
example : (lifted noStack 4 (.mem 1 0)).run (mem .null 0) = .ok ((0 : BitVec 8), mem .null 0) :=
  copy_output_until_stop_safe noStack _ _ 0 1 5 _ (room _ _) hyps0 4 (by decide)

/-- The lifted code run on the first call. -/
def ran : Option (Bits 8 × Mem) :=
  match (lifted noStack 19 (.mem 1 0)).run (mem (.mem 0 0) 3) with
  | .ok r => some r
  | .error _ => none

-- It returns 1, and the output is `zbits[1..4)`, its undefined byte included.
#guard ran.map (·.1) == some (Bits.ofBitVec (1 : BitVec 8))
#guard ran.map (fun r => readBytes r.2[0]!.bytes 0 4) == some [.val 11, .val 12, .undef, .undef]
-- `next_out` is 3 further, `avail_out = 0`, `total_out_lo32 = 1`, `total_out_hi32 = 1`.
#guard ran.map (fun r => readBytes r.2[0]!.bytes 32 8) == some (encodePtr (.mem 0 3))
#guard ran.map (fun r => readBytes r.2[0]!.bytes 40 12) ==
  some (encode 32 0 ++ encode 32 1 ++ encode 32 1)
-- `state_out_pos = 4`.
#guard ran.map (fun r => readBytes r.2[1]!.bytes 120 4) == some (encode 32 4)

end Bzip2.Bridge.Fn.copy_output_until_stop.Example
