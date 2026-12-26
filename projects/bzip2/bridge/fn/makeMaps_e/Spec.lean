import Bzip2.Bridge.Semantics
import Bzip2.Oracle.Compress.Mtf

/-!
# What a caller may assume of `makeMaps_e` (`compress.c:105-115`)

`generateMTFValues` calls `makeMaps_e(s)` once per block (`compress.c:154`), with `s` its
`EState`, which `BZ2_bzCompressInit` allocates (`bzlib.c:168`). Every `s->inUse[i]` is a `Bool`:
`prepare_new_block` sets all 256 to `False` (`bzlib.c:124`) and `ADD_CHAR_TO_BLOCK` sets some to
`True` (`bzlib.c:223`, `bzlib.c:238`, `bzlib.c:268`).

The call computes the Oracle's `Bzip2.Oracle.Compress.Mtf.makeMaps` of the flags
`inUseOf u` (`inUse[i] ≠ 0`): `s->nInUse` holds its count, and `s->unseqToSeq[i]` holds its map's
entry for every `i` in use. The other entries of `unseqToSeq` keep their old bytes (the Oracle has
`0` there; `trial/oracle-map.tsv`: compare the used entries only), and no other byte changes
(`bytesOf`).

The offsets are the lifted code's (`Lifted.lean`, from the IR's `getelementptr`s): `nInUse` at 124,
`inUse` at 128 and `unseqToSeq` at 384 (`bzlib_private.h:236-238`).
-/

namespace Bzip2.Bridge.Fn.makeMaps_e

open Bzip2.Bridge
open Bzip2.Oracle.Compress.Mtf (makeMaps)

/-! ## The Oracle's input and output, in the `EState`'s bytes -/

/-- The flags `s->inUse` as the Oracle takes them: `inUse[i]` is true when its byte `u i` is
nonzero, as the C's test `if (s->inUse[i])` reads it (`compress.c:111`). -/
def inUseOf (u : Nat → BitVec 8) : Array Bool := Array.ofFn (n := 256) fun i => u i.1 != 0

/-- The `EState`'s bytes `B`, the `EState` at byte `so`, after the Oracle's state `r` (the map and
the count) for the indices `i < j`: `nInUse` (bytes `so + 124 ..< so + 128`) holds `r.2` as a
little-endian `i32`, `unseqToSeq[i]` (byte `so + 384 + i`) holds `r.1[i]` for each `i < j` in use,
and every other byte is `B`'s. -/
def bytesOf (B : Array Byte) (so : Nat) (inUse : Array Bool) (r : Array UInt8 × Nat) (j : Nat) :
    Array Byte :=
  Array.ofFn (n := B.size) fun p =>
    if so + 124 ≤ p.1 ∧ p.1 < so + 128 then
      .val ((BitVec.ofNat 32 r.2).extractLsb' (8 * (p.1 - (so + 124))) 8)
    else if so + 384 ≤ p.1 ∧ p.1 < so + 384 + j ∧ inUse[p.1 - (so + 384)]! = true then
      .val (r.1[p.1 - (so + 384)]!).toBitVec
    else B[p.1]!

/-! ## The preconditions -/

/-- What a call `makeMaps_e(s)` needs, with `s` at byte `so` of object `sb` of `m`: the object
`o` is live and writable, `so` is a multiple of 4 (the alignment of the `i32` field `nInUse`), the
object has the bytes up to the end of `unseqToSeq` (`so + 640`), and `inUse[i]` holds the defined
byte `u i` for each `i < 256`. -/
structure Hyps (m : Mem) (sb so : Nat) (o : Obj) (u : Nat → BitVec 8) : Prop where
  obj : m[sb]? = some o
  live : o.live = true
  writable : o.writable = true
  align : so % 4 = 0
  size : so + 640 ≤ o.bytes.size
  inUse : ∀ i < 256, o.bytes[so + 128 + i]! = .val (u i)

/-- The memory after the call: the `EState`'s object with `nInUse` and the used entries of
`unseqToSeq` as the Oracle's `makeMaps (inUseOf u)` gives them, all 256 indices done. -/
def after (m : Mem) (sb so : Nat) (o : Obj) (u : Nat → BitVec 8) : Mem :=
  m.set! sb { o with bytes := bytesOf o.bytes so (inUseOf u) (makeMaps (inUseOf u)) 256 }

/-- What a caller may assume of `E.call "makeMaps_e"`, from a memory with room for the
function's stack objects (`StackRoom E m 0`: it has none). -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ (m : Mem) (sb so : Nat) (o : Obj) (u : Nat → BitVec 8), StackRoom E m 0 → Hyps m sb so o u →
    (call [.ptr (.mem sb (so : Int))]).run m = .ok (.void, after m sb so o u)

end Bzip2.Bridge.Fn.makeMaps_e
