import fn.BZ2_bzDecompressInit.Lifted
import fn.bz_config_ok.Lifted
import fn.default_bzalloc.Lifted

/-!
# Initialization with zero stack bytes

The stream starts with null callbacks, as in the library wrappers (`bzlib.c:1123-1125`
and `bzlib.c:1319-1321`). The allocation fails, so the initializer returns `BZ_MEM_ERROR`
after installing the two default callbacks (`bzlib.c:505-509`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzDecompressInit.Example

open Bzip2.Bridge

/-- A zero-stack allocator environment in which malloc fails. -/
private def base : Env where
  glob _ := .null
  arb _ := 0
  stack := 0
  call
    | "malloc", [.int 64 n] =>
      if n.val == 64144 then pure (.ptr .null) else ub "unexpected allocation size"
    | _, _ => ub "unexpected call"

/-- The environment linked to the lifted config check and default allocator. -/
private def env : Env :=
  { base with call := fun
      | "bz_config_ok", args => Fn.bz_config_ok.entry base 1 args
      | "default_bzalloc", args => Fn.default_bzalloc.entry base 1 args
      | name, args => base.call name args }

/-- An 80-byte heap-backed stream with null callbacks and context. -/
private def memory : Mem :=
  #[{ kind := .heap, bytes := Array.replicate 56 .undef ++
      (encodePtr .null ++ encodePtr .null ++ encodePtr .null).toArray }]

/-- The expected bytes after the default callbacks are installed. -/
private def withDefaults : Mem :=
  memory.modify 0 fun obj =>
    let bytes := writeBytes obj.bytes 56 (encodePtr (.fn "default_bzalloc"))
    { obj with bytes := writeBytes bytes 64 (encodePtr (.fn "default_bzfree")) }

example : Mem.stackUse memory = env.stack := by decide

#guard ((lifted env 11 (.mem 0 0) 4 1).run memory).toOption ==
  some (Bits.ofBitVec (BitVec.ofInt 32 (-3)), withDefaults)

#guard ((lifted env 11 (.mem 0 0) 5 1).run memory).toOption ==
  some (Bits.ofBitVec (BitVec.ofInt 32 (-2)), memory)

end Bzip2.Bridge.Fn.BZ2_bzDecompressInit.Example
