import Batteries.Tactic.OpenPrivate
import fn.mainGtU.Spec
import Bzip2.Bridge.Proofs.Ops
import Bzip2.Oracle.Compress.MainSort

/-!
# What a caller may assume of `mainSimpleSort`

`mainSimpleSort (ptr, block, quadrant, nblock, lo, hi, d, budget)` (`blocksort.c:484-555`) sorts
the entries `ptr[lo..hi]`, starts of rotations, by the rotations from their byte `d` on: a Shell
sort with the gaps of the global `incs` (`blocksort.c:479-482`), whose comparison is `mainGtU`
(`blocksort.c:345-469`). It writes `ptr[lo..hi]` and `*budget`, and reads `block`, `quadrant` and
`incs`.

The Oracle function is `Bzip2.Oracle.Compress.MainSort.simpleSort`, which is `private`: it is
reached with `open private simpleSort from Bzip2.Oracle.Compress.MainSort`. It returns the rotation
map and the budget, `Array Nat × Int`.

The only caller, `mainQSort3` (`blocksort.c:651`), passes on the `ptr`, `block`, `quadrant`,
`nblock` and `budget` it is given: `ptr` is `s->arr1` (`bzlib.c:201`), `block` and `quadrant` are
two places of `s->arr2` (`bzlib.c:198`, `blocksort.c:1052-1054`), and `budget` points at a local
of `BZ2_blockSort` (`blocksort.c:1040`, `blocksort.c:1068`). `Hyps` is what the theorems assume of
such a call; `Spec E` is what `E.call "mainSimpleSort"` must do, from a memory with room for the
function's stack objects (`StackRoom E m 0`: it has none), proved of the lifted `entry` in
`Proof.lean` (`entry_spec`).
-/

namespace Bzip2.Bridge.Fn.mainSimpleSort

open Bzip2.Bridge
open Bzip2.Bridge.Fn.mainGtU (withBudget)
open private simpleSort gaps from Bzip2.Oracle.Compress.MainSort

/-- The bytes `bs` with the words `q` written from byte `op` on, as little-endian `UInt32`s: word
`i`, bytes `op + 4 * i ..< op + 4 * i + 4`, holds `q[i]!`. Every other byte is as in `bs`. -/
def putWords (bs : Array Byte) (op : Nat) (q : Array Nat) : Array Byte :=
  bs.mapIdx fun k b =>
    if op ≤ k ∧ k < op + 4 * q.size then
      (encode 32 (BitVec.ofNat 32 q[(k - op) / 4]!))[(k - op) % 4]!
    else b

/-- The memory `m` with the rotation map `r.1` in the words from byte `op` of object `kp` on (the
object `obp` in `m`), and the budget `r.2` in the four bytes from byte `od` of object `kd` on
(`obd` in `m`); every other byte, of those objects and of every other, as in `m`. -/
def after (m : Mem) (kp op kd od : Nat) (obp obd : Obj) (r : Array Nat × Int) : Mem :=
  withBudget (m.set! kp { obp with bytes := putWords obp.bytes op r.1 }) kd od obd r.2

/-- The places and objects of a call: `ptr` at byte `op` of object `kp` (`obp` in the memory),
`block` at byte `ob` of `kb` (`obk`), `quadrant` at byte `oq` of `kq` (`obq`), `budget` at byte
`od` of `kd` (`obd`), and the table `incs`, object `kg` (`obg`). -/
structure Lay where
  (kp op kb ob kq oq kd od kg : Nat)
  (obp obk obq obd obg : Obj)

/-- The preconditions of a call `mainSimpleSort (ptr, block, quadrant, nblock, lo, hi, d, budget)`
with `nblock = n` and the memory laid out as `L`. `p`, `block`, `quadrant` and `budget` are what
the memory holds, as the Oracle's arguments. -/
structure Hyps (glob : String → Ptr) (m : Mem) (L : Lay) (p : Array Nat) (block : ByteArray)
    (quadrant : Array Nat) (n : Nat) (lo hi : Int) (d : Nat) (budget : Int) : Prop where
  /-- `ptr` points into the live, writable object `obp`, ... -/
  ptr_obj : m[L.kp]? = some L.obp
  ptr_live : L.obp.live = true
  ptr_writable : L.obp.writable = true
  /-- ... at a multiple of 4 (a `UInt32`'s alignment), with room for `p.size` words ... -/
  ptr_align : L.op % 4 = 0
  ptr_size : L.op + 4 * p.size ≤ L.obp.bytes.size
  /-- ... which are `p`, the Oracle's rotation map, as little-endian `UInt32`s. -/
  ptr_words : ∀ i < p.size,
    readBytes L.obp.bytes (L.op + 4 * i) 4 = encode 32 (BitVec.ofNat 32 p[i]!)
  /-- `block` points into the live object `obk`, with room for the `nblock + 34` bytes of the
  block and its overshoot ... -/
  blk_obj : m[L.kb]? = some L.obk
  blk_live : L.obk.live = true
  blk_size : L.ob + (n + 34) ≤ L.obk.bytes.size
  /-- ... which are integer bytes, the Oracle's `block`. -/
  blk_bytes : ∀ i < n + 34, L.obk.bytes[L.ob + i]! = .val (block.get! i).toBitVec
  /-- `quadrant` points into the live object `obq` (possibly `obk`), at an even byte, with room
  for `nblock + 34` 16-bit values ... -/
  quad_obj : m[L.kq]? = some L.obq
  quad_live : L.obq.live = true
  quad_align : L.oq % 2 = 0
  quad_size : L.oq + 2 * (n + 34) ≤ L.obq.bytes.size
  /-- ... which are the Oracle's `quadrant`, as little-endian `UInt16`s. -/
  quad_bytes : ∀ i < n + 34,
    readBytes L.obq.bytes (L.oq + 2 * i) 2 = encode 16 (BitVec.ofNat 16 quadrant[i]!)
  quad_lt : ∀ i < n + 34, quadrant[i]! < 2 ^ 16
  /-- `budget` points into the live, writable object `obd`, at a multiple of 4, with room for an
  `Int32`, which holds `budget`. -/
  bud_obj : m[L.kd]? = some L.obd
  bud_live : L.obd.live = true
  bud_writable : L.obd.writable = true
  bud_align : L.od % 4 = 0
  bud_size : L.od + 4 ≤ L.obd.bytes.size
  bud_bytes : readBytes L.obd.bytes L.od 4 = encode 32 (BitVec.ofInt 32 budget)
  /-- The table `incs` is the live object `obg`, and holds the 14 gaps (`blocksort.c:480-482`; it
  is not `const`, so its contents are an assumption). -/
  incs_glob : glob "blocksort.c:incs" = .mem L.kg 0
  incs_obj : m[L.kg]? = some L.obg
  incs_live : L.obg.live = true
  incs_size : 56 ≤ L.obg.bytes.size
  incs_words : ∀ k < 14, readBytes L.obg.bytes (4 * k) 4 = encode 32 (BitVec.ofNat 32 gaps[k]!)
  /-- What the function writes, `ptr`'s object and the budget's, are two objects, and neither is
  one it reads. -/
  ptr_ne_blk : L.kp ≠ L.kb
  ptr_ne_quad : L.kp ≠ L.kq
  ptr_ne_bud : L.kp ≠ L.kd
  ptr_ne_incs : L.kp ≠ L.kg
  bud_ne_blk : L.kd ≠ L.kb
  bud_ne_quad : L.kd ≠ L.kq
  bud_ne_incs : L.kd ≠ L.kg
  /-- `nblock` is what `mainGtU` needs. -/
  n_ge : 8 ≤ n
  n_lt : n + 8 < 2 ^ 31
  /-- The places `lo .. hi` are places of `p`. They may be none: `mainQSort3` calls with
  `hi = lo - 1` for an empty part, `lo` maybe 0 (`blocksort.c:699-704`, `651`). -/
  lo_ge : 0 ≤ lo
  lo_lt : lo < 2 ^ 31
  hi_ge : -1 ≤ hi
  hi_lt : hi < p.size
  /-- `i++` past the last place does not overflow (`blocksort.c:522`, `536`, `550`). -/
  hi_lt31 : hi + 1 < 2 ^ 31
  /-- They are at most the last gap, so that the search for the first gap stops inside `incs`
  (`blocksort.c:501`). -/
  size_le : hi - lo + 1 ≤ 2391484
  /-- The entries there are places of the block. -/
  ptr_lt : ∀ i : Nat, lo ≤ i → i ≤ hi → p[i]! < n
  /-- The depth is at most 15, so that `ptr[...] + d` stays in the overshoot. -/
  d_le : d ≤ 15
  /-- The budget is an `Int32` ... -/
  budget_lt : budget < 2 ^ 31
  /-- ... and so is the one the sort leaves: `mainGtU`'s signed decrements of it
  (`blocksort.c:464`) do not overflow. -/
  budget_ge : -2 ^ 31 ≤ (simpleSort p block quadrant n lo hi d budget).2

/-- The arguments of the call, as the lifted caller passes them. -/
def callArgs (L : Lay) (n : Nat) (lo hi : Int) (d : Nat) : List Val :=
  [.ptr (.mem L.kp L.op), .ptr (.mem L.kb L.ob), .ptr (.mem L.kq L.oq),
    .int 32 (BitVec.ofNat 32 n), .int 32 (BitVec.ofInt 32 lo), .int 32 (BitVec.ofInt 32 hi),
    .int 32 (BitVec.ofNat 32 d), .ptr (.mem L.kd L.od)]

/-- The calls `Spec` speaks of: those whose arguments and memory meet `Hyps`. -/
def Pre (glob : String → Ptr) (args : List Val) (m : Mem) : Prop :=
  ∃ (L : Lay) (p : Array Nat) (block : ByteArray) (quadrant : Array Nat) (n : Nat) (lo hi : Int)
    (d : Nat) (budget : Int),
    args = callArgs L n lo hi d ∧ Hyps glob m L p block quadrant n lo hi d budget

/-- What such a call does, for every reading of its arguments and memory that meets `Hyps`: it
returns, and changes only the rotation map and the budget, which are then the Oracle's. -/
def Post (glob : String → Ptr) (args : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  ∀ (L : Lay) (p : Array Nat) (block : ByteArray) (quadrant : Array Nat) (n : Nat) (lo hi : Int)
    (d : Nat) (budget : Int),
    args = callArgs L n lo hi d → Hyps glob m L p block quadrant n lo hi d budget →
      r = .void ∧
        m' = after m L.kp L.op L.kd L.od L.obp L.obd
          (simpleSort p block quadrant n lo hi d budget)

/-- What a caller may assume of `E.call "mainSimpleSort"`: from a memory with room for its stack
objects (`StackRoom E m 0`: it has none). -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 0 → Pre E.glob args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ Post E.glob args m r m'

end Bzip2.Bridge.Fn.mainSimpleSort
