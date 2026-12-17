import Bzip2.Bridge.Semantics

/-!
# The stdio calls of `myfeof` (`bzlib.c:906-912`)

The lifted function passes the stream pointer straight to the environment. We describe
the two calls on that pointer so callers can supply their own model of the stream and its
buffers. Only a non-EOF read requires a call to `ungetc`, whose return value is ignored.
-/

namespace Bzip2.Bridge.Fn.myfeof

open Bzip2.Bridge

/-- The external calls that must return an `int` for this stream and initial memory.
The second call uses the character and memory produced by the first. -/
def Callees (E : Env) (f : Ptr) (m : Mem) : Prop :=
  ∃ c m₁, (E.call "fgetc" [.ptr f]).run m = .ok (.int 32 c, m₁) ∧
    (c ≠ BitVec.ofInt 32 (-1) → ∃ u m₂,
      (E.call "ungetc" [.int 32 c, .ptr f]).run m₁ = .ok (.int 32 u, m₂))

/-- The result byte and the memory left by the last stdio call on each path. -/
def Post (E : Env) (f : Ptr) (m : Mem) (r : BitVec 8) (m' : Mem) : Prop :=
  (r = 1 ∧ (E.call "fgetc" [.ptr f]).run m = .ok (.int 32 (BitVec.ofInt 32 (-1)), m')) ∨
  (r = 0 ∧ ∃ c m₁ u, (E.call "fgetc" [.ptr f]).run m = .ok (.int 32 c, m₁) ∧
    c ≠ BitVec.ofInt 32 (-1) ∧
    (E.call "ungetc" [.int 32 c, .ptr f]).run m₁ = .ok (.int 32 u, m'))

/-- What `BZ2_bzRead` can assume at its calls with `bzf->handle` (`bzlib.c:1192`,
`bzlib.c:1207`), given the behaviour of the two stdio functions in `E`. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ f m, Callees E f m → ∃ r m',
    (call [.ptr f]).run m = .ok (.int 8 r, m') ∧ Post E f m r m'

end Bzip2.Bridge.Fn.myfeof
