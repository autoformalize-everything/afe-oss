import Batteries.Tactic.OpenPrivate
import Bzip2.Bridge.Proofs.Ops
import Bzip2.Oracle.Compress.MainSort

/-!
# What a caller may assume of `mainGtU`

`mainGtU (i1, i2, block, quadrant, nblock, budget)` (`blocksort.c:345-469`) compares the
rotations that start at `i1` and `i2`: first twelve bytes (`blocksort.c:360-406`), then rounds
of eight bytes, each byte followed by the quadrant values at its place (`blocksort.c:410-466`),
the places brought back into the block after each round (`blocksort.c:460-461`). It returns
`True` (1) if the first difference is greater at `i1`, `False` (0) if it is smaller or if
`nblock + 8` bytes and quadrant values agree, and lowers `*budget` by one per round
(`blocksort.c:464`). It reads `block` and `quadrant` and writes only `*budget`.

The Oracle function is `Bzip2.Oracle.Compress.MainSort.gt`, which is `private`: it is reached
with `open private gt from Bzip2.Oracle.Compress.MainSort`. It returns the answer and the
budget, `Bool × Int`; its `block` and `quadrant` carry the 34 overshoot entries
(`BZ_N_OVERSHOOT`, `bzlib_private.h:186-189`) that the C reads past `nblock`
(`trial/oracle-map.tsv`).

The only caller, `mainSimpleSort` (`blocksort.c:514-516`, `528-530`, `542-544`), passes
`ptr[j-h]+d` and `v+d` with `ptr` entries below `nblock` and `d ≤ 15`, the `block` and
`quadrant` pointers it is given, which `BZ2_blockSort` sets to two places of one object
(`s->arr2`, `blocksort.c:1052-1054`, `bzlib.c:178`, `bzlib.c:198`), and a pointer to
`BZ2_blockSort`'s local `budget` (`blocksort.c:1040`, `blocksort.c:1068`), an object of its
own. `Hyps` is what the theorems assume of such a call; `Spec E` is what `E.call "mainGtU"` must
do, from a memory with room for the function's stack objects (`StackRoom E m 0`: it has none),
proved of the lifted `entry` in `Proof.lean` (`entry_spec`).
-/

namespace Bzip2.Bridge.Fn.mainGtU

open Bzip2.Bridge
open private gt from Bzip2.Oracle.Compress.MainSort

/-- The memory `m` with the budget's four bytes, bytes `od ..< od + 4` of object `kd` (the
object `obd` in `m`), holding `B` as a little-endian `Int32`; every other byte, of that object
and of every other, as in `m`. -/
def withBudget (m : Mem) (kd od : Nat) (obd : Obj) (B : Int) : Mem :=
  m.set! kd { obd with bytes := writeBytes obd.bytes od (encode 32 (BitVec.ofInt 32 B)) }

/-- What `mainGtU` returns for the answer `b`: `True` is 1, `False` is 0 (`Bool` is an
`unsigned char`, `bzlib_private.h:42`, `bzlib_private.h:49-50`). -/
def ret8 (b : Bool) : BitVec 8 := if b then 1 else 0

/-- The preconditions of a call `mainGtU (i1, i2, block, quadrant, nblock, budget)` with
`nblock = n`, `block` at byte `ob` of object `kb` (`obk` in `m`), `quadrant` at byte `oq` of
object `kq` (`obq` in `m`) and `budget` at byte `od` of object `kd` (`obd` in `m`). `block`,
`quadrant` and `budget` are what the memory holds there, as the Oracle's arguments. -/
structure Hyps (m : Mem) (kb ob kq oq kd od : Nat) (obk obq obd : Obj) (block : ByteArray)
    (quadrant : Array Nat) (n i1 i2 : Nat) (budget : Int) : Prop where
  /-- `block` points into the live object `obk`, ... -/
  blk_obj : m[kb]? = some obk
  blk_live : obk.live = true
  /-- ... with room for the `nblock + 34` bytes of the block and its overshoot ... -/
  blk_size : ob + (n + 34) ≤ obk.bytes.size
  /-- ... which are integer bytes, the Oracle's `block`. -/
  blk_bytes : ∀ i < n + 34, obk.bytes[ob + i]! = .val (block.get! i).toBitVec
  /-- `quadrant` points into the live object `obq` (possibly `obk`), ... -/
  quad_obj : m[kq]? = some obq
  quad_live : obq.live = true
  /-- ... at an even byte (a `UInt16`'s alignment), ... -/
  quad_align : oq % 2 = 0
  /-- ... with room for `nblock + 34` 16-bit values ... -/
  quad_size : oq + 2 * (n + 34) ≤ obq.bytes.size
  /-- ... which are the Oracle's `quadrant`, as little-endian `UInt16`s. -/
  quad_bytes : ∀ i < n + 34,
    readBytes obq.bytes (oq + 2 * i) 2 = encode 16 (BitVec.ofNat 16 quadrant[i]!)
  quad_lt : ∀ i < n + 34, quadrant[i]! < 2 ^ 16
  /-- `budget` points into the live, writable object `obd`, ... -/
  bud_obj : m[kd]? = some obd
  bud_live : obd.live = true
  bud_writable : obd.writable = true
  /-- ... at a multiple of 4 (an `Int32`'s alignment), with room for an `Int32` ... -/
  bud_align : od % 4 = 0
  bud_size : od + 4 ≤ obd.bytes.size
  /-- ... which holds `budget`, as a little-endian `Int32`. -/
  bud_bytes : readBytes obd.bytes od 4 = encode 32 (BitVec.ofInt 32 budget)
  /-- The budget is in an object of its own: not `block`'s, not `quadrant`'s. -/
  bud_ne_blk : kd ≠ kb
  bud_ne_quad : kd ≠ kq
  /-- `nblock` is at least 8, so that a place brought back into the block after a round is
  below `nblock + 27` again, and `nblock + 8` is an `Int32` (`k`, `blocksort.c:408`). -/
  n_ge : 8 ≤ n
  n_lt : n + 8 < 2 ^ 31
  /-- The two places start at most 14 past the end of the block (`ptr[...] + d` with `d ≤ 15`
  in `mainSimpleSort`), so that every place read is below `nblock + 34`. -/
  i1_lt : i1 < n + 15
  i2_lt : i2 < n + 15
  /-- The budget is an `Int32` ... -/
  budget_lt : budget < 2 ^ 31
  /-- ... and its decrements do not overflow: the budget the call leaves is an `Int32` too
  (`(*budget)--` is a signed decrement, `blocksort.c:464`). -/
  budget_ge : -2 ^ 31 ≤ (gt block quadrant n i1 i2 budget).2

/-- The arguments of the call, as the lifted caller passes them. -/
def callArgs (kb ob kq oq kd od : Nat) (n i1 i2 : Nat) : List Val :=
  [.int 32 (BitVec.ofNat 32 i1), .int 32 (BitVec.ofNat 32 i2), .ptr (.mem kb ob),
    .ptr (.mem kq oq), .int 32 (BitVec.ofNat 32 n), .ptr (.mem kd od)]

/-- The calls `Spec` speaks of: those whose arguments and memory meet `Hyps`. -/
def Pre (args : List Val) (m : Mem) : Prop :=
  ∃ (kb ob kq oq kd od : Nat) (obk obq obd : Obj) (block : ByteArray) (quadrant : Array Nat)
    (n i1 i2 : Nat) (budget : Int),
    args = callArgs kb ob kq oq kd od n i1 i2 ∧
      Hyps m kb ob kq oq kd od obk obq obd block quadrant n i1 i2 budget

/-- What such a call does, for every reading of its arguments and memory that meets `Hyps`:
it returns the Oracle's answer, 1 or 0, and changes only the budget's four bytes, which hold
the Oracle's budget. -/
def Post (args : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  ∀ (kb ob kq oq kd od : Nat) (obk obq obd : Obj) (block : ByteArray) (quadrant : Array Nat)
    (n i1 i2 : Nat) (budget : Int),
    args = callArgs kb ob kq oq kd od n i1 i2 →
      Hyps m kb ob kq oq kd od obk obq obd block quadrant n i1 i2 budget →
      r = .int 8 (ret8 (gt block quadrant n i1 i2 budget).1) ∧
        m' = withBudget m kd od obd (gt block quadrant n i1 i2 budget).2

/-- What a caller may assume of `E.call "mainGtU"`: from a memory with room for its stack objects
(`StackRoom E m 0`: it has none). -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 0 → Pre args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ Post args m r m'

end Bzip2.Bridge.Fn.mainGtU
