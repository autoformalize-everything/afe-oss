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
field at byte 48 holding object 1), the state (object 1, its first field, the owner, holding
`owner`) and an object the owner may point into (object 2). With that object alive, or the owner
null, the check does its job and the call returns `BZ_PARAM_ERROR` (`-2`). With its lifetime ended,
the run stops with undefined behaviour at the comparison. `fn/BZ2_bzCompressEnd/Example.lean` has
the same case for `BZ2_bzCompressEnd`, with the theorem that its parameter-error statement does not
cover it. Each `#guard` runs the lifted code: `lake env lean bridge/tests/DeadOwner.lean`
(`bridge/tests/run-rules.sh` runs it).
-/

open Bzip2.Bridge

namespace Bzip2.Bridge.DeadOwner

/-- No external function: each run stops at the owner check or returns before any call. -/
def env : Env where
  glob _ := .null
  call f _ := ub s!"{f} called"
  arb _ := 0

/-- The memory above: the stream, its state with `owner` in the first field, and the object the
owner may point into (`live` or not). -/
def mem (owner : Ptr) (live : Bool) : Mem :=
  #[{ bytes := Array.replicate 48 (.val 0) ++ (encodePtr (.mem 1 0)).toArray ++
        Array.replicate 24 (.val 0), kind := .heap },
    { bytes := (encodePtr owner).toArray ++ Array.replicate 40 (.val 0), kind := .heap },
    { bytes := Array.replicate 8 (.val 0), kind := .heap, live := live }]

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

/-- What the comparison of a pointer to an object whose lifetime ended stops with. -/
def dead : String := "comparison of a pointer to an object whose lifetime ended (C11 6.2.4p2)"

/-- The four lifted functions on the stream, object 0 (`BZ2_bzCompress` with `BZ_RUN`). -/
def compress (m : Mem) := (Fn.BZ2_bzCompress.lifted env 30 (.mem 0 0) 0).run m
def compressEnd (m : Mem) := (Fn.BZ2_bzCompressEnd.lifted env 30 (.mem 0 0)).run m
def decompress (m : Mem) := (Fn.BZ2_bzDecompress.lifted env 30 (.mem 0 0)).run m
def decompressEnd (m : Mem) := (Fn.BZ2_bzDecompressEnd.lifted env 30 (.mem 0 0)).run m

-- The owner is another live object, or null: `BZ_PARAM_ERROR`.
#guard status (compress (mem (.mem 2 0) true)) == some (-2)
#guard status (compress (mem .null true)) == some (-2)
#guard status (compressEnd (mem (.mem 2 0) true)) == some (-2)
#guard status (compressEnd (mem .null true)) == some (-2)
#guard status (decompress (mem (.mem 2 0) true)) == some (-2)
#guard status (decompress (mem .null true)) == some (-2)
#guard status (decompressEnd (mem (.mem 2 0) true)) == some (-2)
#guard status (decompressEnd (mem .null true)) == some (-2)

-- The owner's object has had its lifetime ended: undefined behaviour at the comparison.
#guard ubMsg (compress (mem (.mem 2 0) false)) == some dead
#guard ubMsg (compressEnd (mem (.mem 2 0) false)) == some dead
#guard ubMsg (decompress (mem (.mem 2 0) false)) == some dead
#guard ubMsg (decompressEnd (mem (.mem 2 0) false)) == some dead

end Bzip2.Bridge.DeadOwner
