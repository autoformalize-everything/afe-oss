import Bzip2.Bridge.Semantics

/-!
# The stdio calls of `myfeof` (`bzlib.c:906-912`)

The lifted function passes the stream pointer straight to the environment. We describe
the two calls on that pointer so callers can supply their own model of the stream and its
buffers. Only a non-EOF read requires a call to `ungetc`, whose return value is ignored.
-/

namespace Bzip2.Bridge.Fn.myfeof

open Bzip2.Bridge

/-- The external calls that must return an `int` for this stream and initial memory (`callExt`:
the stream pointer must be one that may be used, the character a fully defined `int`).
Only the character tested against EOF must be defined. The second call uses that
character and the memory produced by the first. Its return mask is unconstrained. -/
def Callees (E : Env) (f : Ptr) (m : Mem) : Prop :=
  ∃ (c : Bits 32) (m₁ : Mem), c.mask = BitVec.allOnes 32 ∧
    (callExt E "fgetc" [.ptr f]).run m = .ok (.int 32 c, m₁) ∧
    (c.val ≠ BitVec.ofInt 32 (-1) → ∃ (u : Bits 32) (m₂ : Mem),
      (callExt E "ungetc" [.int 32 c, .ptr f]).run m₁ = .ok (.int 32 u, m₂))

/-- The result byte and the memory left by the last stdio call on each path. -/
def Post (E : Env) (f : Ptr) (m : Mem) (r : BitVec 8) (m' : Mem) : Prop :=
  ∃ c : Bits 32, c.mask = BitVec.allOnes 32 ∧
    ((r = 1 ∧ c.val = BitVec.ofInt 32 (-1) ∧
      (callExt E "fgetc" [.ptr f]).run m = .ok (.int 32 c, m')) ∨
    (r = 0 ∧ c.val ≠ BitVec.ofInt 32 (-1) ∧ ∃ (m₁ : Mem) (u : Bits 32),
      (callExt E "fgetc" [.ptr f]).run m = .ok (.int 32 c, m₁) ∧
      (callExt E "ungetc" [.int 32 c, .ptr f]).run m₁ = .ok (.int 32 u, m')))

/-- What `BZ2_bzRead` can assume at its calls with `bzf->handle` (`bzlib.c:1192`,
`bzlib.c:1207`), given the behaviour of the two stdio functions in `E`, from a memory with room for
the function's stack objects (`StackRoom E m 0`: it has none). -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ f m, StackRoom E m 0 → Callees E f m → ∃ (r : BitVec 8) (m' : Mem),
    (call [.ptr f]).run m = .ok (.int 8 r, m') ∧ Post E f m r m'

end Bzip2.Bridge.Fn.myfeof
