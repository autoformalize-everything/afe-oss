import fn.BZ2_bzReadOpen.Stack

namespace Bzip2.Bridge.Fn.BZ2_bzReadOpen.Example

open Bzip2.Bridge

/-- A zero-stack environment; the null-file path makes no calls. -/
private def env : Env where
  glob _ := .null
  arb _ := 0
  stack := 0
  call _ _ := ub "unexpected call"

example : Mem.stackUse (#[] : Mem) = env.stack := by decide

-- A null file is rejected in six blocks without allocating memory.
#guard ((lifted env 6 .null .null 0 0 .null 0).run (#[] : Mem)).toOption ==
  some (.null, (#[] : Mem))

end Bzip2.Bridge.Fn.BZ2_bzReadOpen.Example
