import Bzip2.Bridge.Link
import fn.BZ2_bzCompress.Lifted
import fn.BZ2_bzCompressEnd.Lifted
import fn.BZ2_bzDecompress.Lifted
import fn.BZ2_bzDecompressEnd.Lifted

/-!
# The owner check of a copied stream (`trial/bugs.toml`, `bzip2-owner-check-dangling-pointer`)

`BZ2_bzCompress` (`bzlib.c:414`), `BZ2_bzCompressEnd` (`:474`), `BZ2_bzDecompress` (`:815`) and
`BZ2_bzDecompressEnd` (`:868`) each run `if (s->strm != strm) return BZ_PARAM_ERROR;`, where
`s->strm` is the stream the state was made for. If that stream was copied and the original's
lifetime has ended, the comparison uses a pointer that is indeterminate (C11 6.2.4p2).

Each lifted function runs here on a memory of three objects: the stream (object 0, its `state`
field at byte 48 holding object 1, its `bzfree` at byte 64 the function `bzfree`), the state
(object 1, its first field, the owner, holding `owner`; the field after it, `mode` or `state`, holds
1, "idle") and an object the owner may point into (object 2, which the allocator placed at an
address: `Obj.addr`).

* The strict semantics (the quirk `cmpDeadPtr` off, the default): with that object alive, or the
  owner null, the check does its job and the call returns `BZ_PARAM_ERROR` (`-2`). With its
  lifetime ended, the run stops with undefined behaviour at the comparison, whatever address the
  object had, and the message names the quirk.
* With `cmpDeadPtr` on, the comparison with the dead owner is one of addresses. At another address
  than the stream's the check catches the stale owner (`-2`). At the stream's own address (the
  allocator gave the stream the memory the original had) it passes, and each function goes on: the
  two that start a sequence return `BZ_SEQUENCE_ERROR` (`-1`, the state is idle), the two that end
  one return `BZ_OK` after `bzfree` freed the state, the object the owner is not.

`fn/BZ2_bzCompressEnd/Example.lean` has the same cases for `BZ2_bzCompressEnd`, with the theorems
that cover them. Each `#guard` runs the lifted code: `lake env lean bridge/tests/DeadOwner.lean`
(`bridge/tests/run-rules.sh` runs it).
-/

open Bzip2.Bridge

namespace Bzip2.Bridge.DeadOwner

/-- The only external function is `bzfree`, which frees its second argument (`Libc.free`); the quirk
`cmpDeadPtr` is `q`. Each run stops at the owner check, or returns, or calls `bzfree`. -/
def env (q : Bool) : Env where
  glob _ := .null
  call f args :=
    match f, args with
    | "bzfree", [_, .ptr p] => do Libc.free p; pure .void
    | _, _ => ub s!"{f} called"
  arb _ := 0
  quirks := { cmpDeadPtr := q }

/-- A null pointer, as it lies in memory. -/
def nullBytes : Array Byte := (encodePtr .null).toArray

/-- The memory above: the stream, its state (3200 bytes, enough for the fields of both kinds of
state) with `owner` in the first field, "idle" after it and null in the pointer fields the
functions test (`arr1`, `arr2`, `ftab` of the compressor's state, `tt`, `ll16`, `ll4` of the
decompressor's), and the object the owner may point into (`live` or not, placed at `placedAt`, if
given). -/
def mem (owner : Ptr) (live : Bool) (placedAt : Option Nat := none) : Mem :=
  #[{ bytes := Array.replicate 48 (.val 0) ++ (encodePtr (.mem 1 0)).toArray ++ nullBytes ++
        (encodePtr (.fn "bzfree")).toArray ++ nullBytes, kind := .heap },
    { bytes := (encodePtr owner).toArray ++ #[.val 1, .val 0, .val 0, .val 0] ++
        Array.replicate 12 (.val 0) ++ nullBytes ++ nullBytes ++ nullBytes ++
        Array.replicate 3104 (.val 0) ++ nullBytes ++ nullBytes ++ nullBytes ++
        Array.replicate 24 (.val 0), kind := .heap },
    { bytes := Array.replicate 80 (.val 0), kind := .heap, live := live, addr := placedAt }]

/-- The address of the stream, object 0: the first object, at `addrBase`. -/
def streamAt : Nat := (env false).addr (mem .null true) 0

/-- End the original stream's lifetime before placing the copy at its address. The state points
back to object 0, the dead original. The copy and state are objects 1 and 2. -/
def reused : Mem :=
  let base := (env false).addrBase
  let setup : M Unit := do
    let original ← Libc.mallocAt (Placement.reuse base) 80
    Libc.free original
    let copy ← Libc.mallocAt (Placement.reuse base) 80
    let _ ← Libc.malloc 3200
    let fixture := mem original true
    modify fun m => (m.modify 1 fun o => { o with bytes := fixture[0]!.bytes }).modify 2
      fun o => { o with bytes := fixture[1]!.bytes }
    storePtr (.mem 2 0) (← gep copy [48]) 8
  ((setup.run #[]).toOption.map Prod.snd).getD #[]

/-- The status a run returns, if it does. -/
def status (r : Except Stop (Bits 32 × Mem)) : Option Int :=
  match r with
  | .ok (v, _) => some v.val.toInt
  | .error _ => none

/-- The message of the UB a run stops with, if it does. -/
def ubMsg (r : Except Stop (Bits 32 × Mem)) : Option String :=
  match r with
  | .error (.ub s) => some s
  | _ => none

/-- What the comparison of a pointer to an object whose lifetime ended stops with, the quirk off:
its message names the quirk. -/
def dead : String :=
  "comparison of a pointer to an object whose lifetime ended (C11 6.2.4p2; defined under quirk \
    cmpDeadPtr)"

/-- The four lifted functions on the stream, object 0, with the quirk `cmpDeadPtr` set to `q`
(`BZ2_bzCompress` with `BZ_RUN`). -/
def compress (q : Bool) (m : Mem) (stream : Nat := 0) :=
  (Fn.BZ2_bzCompress.lifted (env q) 30 (.mem stream 0) 0).run m
def compressEnd (q : Bool) (m : Mem) (stream : Nat := 0) :=
  (Fn.BZ2_bzCompressEnd.lifted (env q) 30 (.mem stream 0)).run m
def decompress (q : Bool) (m : Mem) (stream : Nat := 0) :=
  (Fn.BZ2_bzDecompress.lifted (env q) 30 (.mem stream 0)).run m
def decompressEnd (q : Bool) (m : Mem) (stream : Nat := 0) :=
  (Fn.BZ2_bzDecompressEnd.lifted (env q) 30 (.mem stream 0)).run m

-- The owner is another live object, or null: `BZ_PARAM_ERROR`, with the quirk off or on.
#guard status (compress false (mem (.mem 2 0) true)) == some (-2)
#guard status (compress false (mem .null true)) == some (-2)
#guard status (compressEnd false (mem (.mem 2 0) true)) == some (-2)
#guard status (compressEnd false (mem .null true)) == some (-2)
#guard status (decompress false (mem (.mem 2 0) true)) == some (-2)
#guard status (decompress false (mem .null true)) == some (-2)
#guard status (decompressEnd false (mem (.mem 2 0) true)) == some (-2)
#guard status (decompressEnd false (mem .null true)) == some (-2)
#guard status (compress true (mem (.mem 2 0) true)) == some (-2)
#guard status (compressEnd true (mem (.mem 2 0) true)) == some (-2)
#guard status (decompress true (mem (.mem 2 0) true)) == some (-2)
#guard status (decompressEnd true (mem (.mem 2 0) true)) == some (-2)

-- The owner's object has had its lifetime ended, the quirk off: undefined behaviour at the
-- comparison, whatever address the object had. The message names the quirk.
#guard ubMsg (compress false (mem (.mem 2 0) false)) == some dead
#guard ubMsg (compressEnd false (mem (.mem 2 0) false)) == some dead
#guard ubMsg (decompress false (mem (.mem 2 0) false)) == some dead
#guard ubMsg (decompressEnd false (mem (.mem 2 0) false)) == some dead
#guard ubMsg (compress false reused 1) == some dead
#guard ubMsg (compressEnd false reused 1) == some dead
#guard ubMsg (decompress false reused 1) == some dead
#guard ubMsg (decompressEnd false reused 1) == some dead

-- The quirk on, the dead owner at another address than the stream's: the check catches it.
#guard status (compress true (mem (.mem 2 0) false (some (streamAt + 4096)))) == some (-2)
#guard status (compressEnd true (mem (.mem 2 0) false (some (streamAt + 4096)))) == some (-2)
#guard status (decompress true (mem (.mem 2 0) false (some (streamAt + 4096)))) == some (-2)
#guard status (decompressEnd true (mem (.mem 2 0) false (some (streamAt + 4096)))) == some (-2)
-- Not recording an address puts the dead object above the other two: another address as well.
#guard status (compressEnd true (mem (.mem 2 0) false)) == some (-2)

-- The quirk on, the dead owner at the stream's address: the check passes, and the function goes
-- on as for a state that is the stream's. `BZ_SEQUENCE_ERROR` for the two that start a sequence
-- (the state is idle), `BZ_OK` for the two that end it: `bzfree` frees the state (object 2).
#guard status (compress true reused 1) == some (-1)
#guard status (decompress true reused 1) == some (-1)
#guard status (compressEnd true reused 1) == some 0
#guard status (decompressEnd true reused 1) == some 0
#guard (match compressEnd true reused 1 with
    | .ok (_, m) => some (m.map (·.live))
    | .error _ => none) == some #[false, true, false]
#guard (match decompressEnd true reused 1 with
    | .ok (_, m) => some (m.map (·.live))
    | .error _ => none) == some #[false, true, false]

end Bzip2.Bridge.DeadOwner
