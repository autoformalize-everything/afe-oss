import fn.BZ2_bzCompressInit.Lifted
import fn.bz_config_ok.Lifted
import fn.default_bzalloc.Lifted
import fn.default_bzfree.Lifted
import fn.init_RL.Lifted
import fn.prepare_new_block.Lifted
import Bzip2.Bridge.Link

/-!
# Init, run with zero stack bytes

The lifted initializer with its lifted callees and `Libc`'s `malloc` and `free`, on a stream with
null callbacks, as the library's callers make it (`bzlib.c:946-948`, `bzlib.c:1270-1272`). The
stack holds 0 bytes, which is the bound of `BZ2_bzCompressInit_stack`. `malloc` returns null for
chosen sizes, so each allocation of level 1 can be made to fail: 55768 bytes for the state,
400000 for `arr1`, 400136 for `arr2`, 262148 for `ftab`.

`Default.lean` proves that the premises of the theorems hold for such a `malloc`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzCompressInit.Example

open Bzip2.Bridge

/-- No stack, and a `malloc` that fails for the sizes in `bad`. -/
def base (bad : List Nat) : Env where
  glob _ := .null
  arb _ := 0
  stack := 0
  call
    | "malloc", [.int 64 n] =>
      if n.val.toNat ∈ bad then pure (.ptr .null)
      else Libc.ext (fun _ _ => ub "unexpected call") "malloc" [.int 64 n]
    | f, args => Libc.ext (fun _ _ => ub "unexpected call") f args

/-- The lifted callees on top of it. -/
def env (bad : List Nat) : Env :=
  { base bad with call := fun
      | "bz_config_ok", args => Fn.bz_config_ok.entry (base bad) 1 args
      | "default_bzalloc", args => Fn.default_bzalloc.entry (base bad) 1 args
      | "default_bzfree", args => Fn.default_bzfree.entry (base bad) 3 args
      | "init_RL", args => Fn.init_RL.entry (base bad) 1 args
      | "prepare_new_block", args => Fn.prepare_new_block.entry (base bad) 515 args
      | name, args => (base bad).call name args }

/-- An 80-byte stream with null callbacks and opaque pointer, and the other bytes undefined. -/
def mem : Mem :=
  #[{ bytes := Array.replicate 56 .undef ++
        (encodePtr .null ++ encodePtr .null ++ encodePtr .null).toArray, kind := .heap }]

/-- The memory has room for exactly 0 bytes of stack objects. -/
theorem room : StackRoom (env []) mem 0 ∧ Mem.stackUse mem = (env []).stack := ⟨by decide, rfl⟩

/-- The status, and which objects are live afterwards, with twenty blocks of fuel. -/
def result (bad : List Nat) (arg : Ptr) (level wf : BitVec 32) : Option (BitVec 32 × List Bool) :=
  match (lifted (env bad) 20 arg level (0 : BitVec 32) wf).run mem with
  | .ok (r, m) => some (r.val, m.toList.map (·.live))
  | .error _ => none

-- `BZ_OK`: the stream, the state and the three workspaces are live.
#guard result [] (.mem 0 0) 1 0 == some (0, [true, true, true, true, true])
-- `BZ_MEM_ERROR` for each allocation that can fail: only the stream is live afterwards.
#guard result [55768] (.mem 0 0) 1 0 == some (BitVec.ofInt 32 (-3), [true])
#guard result [400000] (.mem 0 0) 1 0 == some (BitVec.ofInt 32 (-3), [true, false, false, false])
#guard result [400136] (.mem 0 0) 1 0 == some (BitVec.ofInt 32 (-3), [true, false, false, false])
#guard result [262148] (.mem 0 0) 1 0 == some (BitVec.ofInt 32 (-3), [true, false, false, false])
-- Two workspaces fail in one call, which the Oracle's allocator cannot describe.
#guard result [400000, 400136] (.mem 0 0) 1 0 == some (BitVec.ofInt 32 (-3), [true, false, false])
-- `BZ_PARAM_ERROR`: a null stream, a level or a work factor out of range, negative included.
#guard result [] .null 1 0 == some (BitVec.ofInt 32 (-2), [true])
#guard result [] (.mem 0 0) 10 0 == some (BitVec.ofInt 32 (-2), [true])
#guard result [] (.mem 0 0) 1 (-1) == some (BitVec.ofInt 32 (-2), [true])

/-- The state's fields after success: `nblockMAX`, `workFactor`, `blockNo` and `state_in_ch`. -/
def fields : Option (List (Option (BitVec 32))) :=
  match (lifted (env []) 20 (.mem 0 0) (1 : BitVec 32) (0 : BitVec 32) (0 : BitVec 32)).run mem with
  | .ok (_, m) => m[1]?.map fun o => [112, 88, 660, 92].map fun i => decode 32 (readBytes o.bytes i 4)
  | .error _ => none

#guard fields == some [some 99981, some 30, some 1, some 256]

end Bzip2.Bridge.Fn.BZ2_bzCompressInit.Example
