import fn.bsPutUChar.Spec
import fn.bsPutUChar.Stack
import fn.bsW.Example

/-!
# A call laid out as the compressor lays it out

The memory is `bsW`'s example (`fn/bsW/Example.lean`), laid out as `BZ2_compressBlock` lays it
out: object 1 is the `EState` (`zbits` points at byte 4 of object 2, `numZ = 2`, `bsBuff` holds
the 13 bits `1010110010111` at its top and zeros below, `bsLive = 13`); object 2 holds four other
bytes, then `zbits[0..2) = [0xAB, 0xCD]`, then three `undef` bytes. The call is
`bsPutUChar (s, 0x5A)`.

The `Env` is any whose `bsW` is the lifted `bsW` (`env`): `hbsW` shows that it meets `bsW`'s
`Spec`, the one hypothesis the theorems make of it. `hyps` shows that `bsW`'s `Hyps` holds for the
call `bsW (s, 8, 0x5A)` that `bsPutUChar` makes, so the theorems are not vacuous, and the
`#guard`s run the lifted code on it: it moves the whole byte `0xAC` of `bsBuff` to `zbits[2]` and
leaves `numZ = 3`, `bsLive = 13` and the 13 bits `1011101011010` at the top of `bsBuff`, the
memory `after` of `bsPutUChar_refines`. The Oracle's writer of that state is `writeByte 0x5A` of
the old state's: the bytes `[0xAB, 0xCD, 0xAC, 0xBA]` and the 5 pending bits `11010`.
-/

namespace Bzip2.Bridge.Fn.bsPutUChar.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.bsPutUChar
open Bzip2.Oracle.BitIO
open Bzip2.Bridge.Fn.bsW.Example (mem es zs Z buff fields)

/-- The `Env` `bsW` runs in, with `st` bytes of stack: it calls nothing. -/
def base (st : Nat) : Env where
  glob _ := .null
  call _ _ := ub "no call"
  arb _ := 0
  stack := st

/-- The `Env` `bsPutUChar` runs in, with `st` bytes of stack: its `bsW` is the lifted `bsW`. -/
def env (st : Nat) : Env :=
  { base st with
    call := fun f args => if f = "bsW" then Fn.bsW.entry (base st) Fn.bsW.fuelBound args
      else ub "no call" }

/-- `env`'s `bsW` meets `bsW`'s `Spec` (`Fn.bsW.entry_spec`). -/
theorem hbsW (st : Nat) : Fn.bsW.Spec (env st) ((env st).call "bsW") :=
  Fn.bsW.entry_spec (base st) Fn.bsW.fuelBound le_rfl

/-- The call `bsW (s, 8, 0x5A)` meets `bsW`'s preconditions: `bsW`'s example's `Hyps`, with the
width 8 and the value `0x5A`. -/
theorem hyps : Fn.bsW.Hyps mem 1 0 2 4 es zs Z buff 13 8 (0x5A : UInt8).toUInt32 :=
  { Fn.bsW.Example.hyps with
    n_pos := byte_n_pos 13
    n_le := byte_n_le 13
    v_lt := byte_v_lt 0x5A }

/-- What `bsPutUChar_refines` gives for this call, with the default stack: the run returns and
leaves `after`. -/
theorem run_mem (hstack : StackRoom (env (8 * 2 ^ 20)) mem 0) (fuel : Nat) :
    (lifted (env (8 * 2 ^ 20)) (fuel + 1) (.mem 1 0) (0x5A : UInt8).toBitVec).run mem =
      .ok ((), Fn.bsW.after mem 1 0 2 4 es zs Z buff 13 8 (0x5A : UInt8).toUInt32) :=
  run_eq _ (hbsW _) hyps hstack fuel

/-- The memory after running the lifted code on the call, with `st` bytes of stack and enough
fuel. -/
def run (st : Nat) : Option Mem :=
  match (lifted (env st) fuelBound (.mem 1 0) (0x5A : UInt8).toBitVec).run mem with
  | .ok ((), m') => some m'
  | .error _ => none

-- The run moves `0xAC` to `zbits[2]` and changes nothing else in `zbits`'s object.
#guard (run (8 * 2 ^ 20)).map (fun m => m[2]!.bytes) ==
  some #[.val 1, .val 2, .val 3, .val 4, .val 0xAB, .val 0xCD, .val 0xAC, .undef, .undef]
-- `numZ = 3`, `bsBuff` holds `1011101011010` at its top, `bsLive = 13`.
#guard (run (8 * 2 ^ 20)).map (fun m => (readBytes m[1]!.bytes 116 4, readBytes m[1]!.bytes 640 4,
    readBytes m[1]!.bytes 644 4)) ==
  some (encode 32 (BitVec.ofNat 32 3), encode 32 (BitVec.ofNat 32 (0b1011101011010 * 2 ^ 19)),
    encode 32 (BitVec.ofNat 32 13))
-- That is the memory the theorems give.
#guard run (8 * 2 ^ 20) == some (Fn.bsW.after mem 1 0 2 4 es zs Z buff 13 8 (0x5A : UInt8).toUInt32)
-- The Oracle's writers: the old state's, `writeByte 0x5A` of it, and the new state's.
#guard fields (Fn.bsW.writer Z buff 13) == ([0xAB, 0xCD, 0xAC], 0b10111, 5)
#guard fields ((Fn.bsW.writer Z buff 13).writeByte 0x5A) == ([0xAB, 0xCD, 0xAC, 0xBA], 0b11010, 5)
#guard fields (Fn.bsW.writer (Fn.bsW.newZ Z buff 13)
    (Fn.bsW.newBuff buff 13 8 (0x5A : UInt8).toUInt32) (13 % 8 + 8)) ==
  fields ((Fn.bsW.writer Z buff 13).writeByte 0x5A)

/-! ## The stack bound is tight

`bsPutUChar_stack` takes `StackRoom E m 0`: neither `bsPutUChar` nor `bsW` allocates a stack
object, so the bound is 0 bytes, the least a bound can be. Here it is reached with nothing to
spare: `env 0` has no stack at all and `mem` has no stack object, so `StackRoom (env 0) mem 0`
holds with equality, and the run still returns, with the same memory. -/

/-- The room is exactly 0 bytes: `stackUse mem + 0 = (env 0).stack`. -/
theorem room : StackRoom (env 0) mem 0 ∧ Mem.stackUse mem = (env 0).stack := ⟨by decide, rfl⟩

/-- `env 0`'s call of `bsW` fits in 0 bytes (`bsW_stack`). -/
theorem fits : (env 0).CallsFit [("bsW", 0)] := by
  intro f Y hf args m hs
  simp only [List.mem_singleton, Prod.mk.injEq, String.reduceEq, false_and, or_false] at hf
  obtain ⟨rfl, rfl⟩ := hf
  have hcall : (env 0).call "bsW" = Fn.bsW.entry (base 0) Fn.bsW.fuelBound := rfl
  obtain ⟨h1, h2⟩ := Fn.bsW.bsW_stack (base 0) m args Fn.bsW.fuelBound hs
  rw [hcall]
  exact ⟨h1, fun r m' e => (h2 r m' e).2⟩

/-- What `bsPutUChar_stack` says of any run from `mem` in `env 0`. -/
theorem no_stop (args : List Val) (fuel : Nat) :
    (entry (env 0) fuel args).run mem ≠ .error .stack :=
  (bsPutUChar_stack (env 0) fits mem args fuel room.1).1

/-- What `bsPutUChar_refines` gives for this call with no room to spare. -/
theorem run_noStack (fuel : Nat) :
    (lifted (env 0) (fuel + 1) (.mem 1 0) (0x5A : UInt8).toBitVec).run mem =
      .ok ((), Fn.bsW.after mem 1 0 2 4 es zs Z buff 13 8 (0x5A : UInt8).toUInt32) :=
  run_eq _ (hbsW 0) hyps room.1 fuel

-- The run returns with no room to spare, leaving the same memory.
#guard (run 0).isSome && run 0 == run (8 * 2 ^ 20)

end Bzip2.Bridge.Fn.bsPutUChar.Example
