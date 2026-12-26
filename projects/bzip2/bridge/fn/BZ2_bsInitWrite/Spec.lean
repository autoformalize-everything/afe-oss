import fn.BZ2_bsInitWrite.Lifted
import fn.bsW.Layout

/-! The writable EState and the two fields initialized by `BZ2_bsInitWrite`.
The struct may start inside a larger object; its old field bytes need not be defined. -/

namespace Bzip2.Bridge.Fn.BZ2_bsInitWrite

open Bzip2.Bridge

structure Writable (m : Mem) (sb so : Nat) (os : Obj) : Prop where
  object_at : m[sb]? = some os
  live : os.live = true
  writable : os.writable = true
  aligned : so % 8 = 0
  fits : so + 648 ≤ os.bytes.size

/-- At the first-block call site, `numZ` is zero and `zbits` designates an object.
The old `bsBuff` and `bsLive` bytes are unrestricted. -/
structure EmptySource (m : Mem) (sb so zb zo : Nat) (os oz : Obj) : Prop where
  state : Writable m sb so os
  numZ_zero : readBytes os.bytes (so + 116) 4 = encode 32 (0 : BitVec 32)
  zbits_ptr : readBytes os.bytes (so + 80) 8 = encodePtr (.mem zb zo)
  z_obj : m[zb]? = some oz
  separate : zb ≠ sb
  z_fits : zo ≤ oz.bytes.size

/-- The exact memory after the two stores at `compress.c:39-40`. -/
def after (m : Mem) (sb so : Nat) (os : Obj) : Mem :=
  let bytes := writeBytes (writeBytes os.bytes (so + 644) (encode 32 (0 : BitVec 32)))
    (so + 640) (encode 32 (0 : BitVec 32))
  m.set! sb { os with bytes := bytes }

/-- The initializer's call arguments. -/
def callArgs (sb so : Nat) : List Val := [.ptr (.mem sb (so : Int))]

/-- A caller's input for the safety and exact-memory guarantees. -/
def Pre (args : List Val) (m : Mem) : Prop :=
  ∃ sb so os, args = callArgs sb so ∧ Writable m sb so os

/-- The exact result on every readable instance of the input. -/
def Post (args : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  ∀ sb so os, args = callArgs sb so → Writable m sb so os →
    r = .void ∧ m' = after m sb so os

/-- What a caller may assume of `E.call "BZ2_bsInitWrite"`. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 0 → Pre args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ Post args m r m'

end Bzip2.Bridge.Fn.BZ2_bsInitWrite
