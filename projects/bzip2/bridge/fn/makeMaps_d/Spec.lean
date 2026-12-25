import Bzip2.Bridge.Semantics

/-!
# What a caller may assume of `makeMaps_d` (`decompress.c:26-36`)

`BZ2_decompress` calls `makeMaps_d(s)` once per block (`decompress.c:282`), after it has set every
`s->inUse[i]` to `False` or `True` (`decompress.c:274-280`). `s` is the `DState` that
`BZ2_bzDecompressInit` allocates (`bzlib.c:508`). The call leaves in `s->nInUse` the number `n` of
the `i < 256` with `inUse[i] ≠ 0`, and in `s->seqToUnseq[0 ..< n]` those `i` in increasing order
(`bytesAt`). No other byte changes.

The offsets are the lifted code's (`Lifted.lean`, from the IR's `getelementptr`s):
`nInUse` at 3192, `inUse` at 3196 and `seqToUnseq` at 3468 (`bzlib_private.h:394-397`).
-/

namespace Bzip2.Bridge.Fn.makeMaps_d

open Bzip2.Bridge

/-! ## What the loop computes -/

/-- The indices `i < j` with `inUse[i] ≠ 0`, in increasing order. -/
def usedUpTo (u : Nat → BitVec 8) (j : Nat) : List Nat :=
  (List.range j).filter (fun i => u i != 0)

/-- The bytes of `seqToUnseq` that hold the indices `l`. -/
def seqBytes (l : List Nat) : List Byte := l.map fun i => .val (BitVec.ofNat 8 i)

/-- The `DState` object's bytes `B`, `DState` at byte `so`, with `seqToUnseq[0 ..< l.length]`
holding `l` and `nInUse` holding `l.length`. -/
def bytesAt (B : Array Byte) (so : Nat) (l : List Nat) : Array Byte :=
  writeBytes (writeBytes B (so + 3468) (seqBytes l)) (so + 3192)
    (encode 32 (BitVec.ofNat 32 l.length))

/-! ## The preconditions -/

/-- What a call `makeMaps_d(s)` needs, with `s` at byte `so` of object `sb` of `m`: the object
`o` is live and writable, `so` is a multiple of 8 (the alignment of `nInUse`), the object has the
bytes up to the end of `seqToUnseq` (`so + 3724`), and `inUse[i]` holds the defined byte `u i`
for each `i < 256`. -/
structure Hyps (m : Mem) (sb so : Nat) (o : Obj) (u : Nat → BitVec 8) : Prop where
  obj : m[sb]? = some o
  live : o.live = true
  writable : o.writable = true
  align : so % 8 = 0
  size : so + 3724 ≤ o.bytes.size
  inUse : ∀ i < 256, o.bytes[so + 3196 + i]! = .val (u i)

/-- The `DState` object after the call: `nInUse` and `seqToUnseq` written for all 256 indices. -/
def after (m : Mem) (sb so : Nat) (o : Obj) (u : Nat → BitVec 8) : Mem :=
  m.set! sb { o with bytes := bytesAt o.bytes so (usedUpTo u 256) }

/-- What a caller may assume of `E.call "makeMaps_d"`, from a memory with room for the
function's stack objects (`StackRoom E m 0`: it has none). -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ (m : Mem) (sb so : Nat) (o : Obj) (u : Nat → BitVec 8), StackRoom E m 0 → Hyps m sb so o u →
    (call [.ptr (.mem sb (so : Int))]).run m = .ok (.void, after m sb so o u)

end Bzip2.Bridge.Fn.makeMaps_d
