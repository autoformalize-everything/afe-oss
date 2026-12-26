import Batteries.Tactic.OpenPrivate
import fn.mainSimpleSort.Spec
import Bzip2.Bridge.Proofs.Ops
import Bzip2.Oracle.Compress.MainSort

/-!
# What a caller may assume of `mainQSort3`

`mainQSort3 (ptr, block, quadrant, nblock, loSt, hiSt, dSt, budget)` (`blocksort.c:620-717`) sorts
the entries `ptr[loSt..hiSt]`, starts of rotations, by the rotations from their byte `dSt` on: a
three-way string quicksort, which leaves small ranges to `mainSimpleSort`. It writes
`ptr[loSt..hiSt]` and `*budget`, and reads `block` and, through `mainSimpleSort`, `quadrant` and the
global `incs`.

The Oracle function is `Bzip2.Oracle.Compress.MainSort.quickSort`, which is `private`: it is
reached with `open private quickSort from Bzip2.Oracle.Compress.MainSort`. It returns the rotation
map and the budget, `Array Nat × Int`.

The only caller, `mainSort` (`blocksort.c:897-900`), passes on the `ptr`, `block`, `quadrant`,
`nblock` and `budget` it is given, and `dSt = BZ_N_RADIX = 2`. `Hyps` is what the theorems assume
of such a call. `Spec E` is what `E.call "mainQSort3"` must do, from a memory with room for the
function's six arrays (`StackRoom E m 1296`), proved of the lifted `entry` in `Proof.lean`
(`entry_spec`).

The memory a call leaves is `after m .. r ++ dead E m S`: the caller's objects, changed only in the
rotation map and the budget (`mainSimpleSort.after`), then the six arrays of the call
(`blocksort.c:633-639`), dead, at the addresses `E.stackPlace` gave them, with some contents `S`.
-/

namespace Bzip2.Bridge.Fn.mainQSort3

open Bzip2.Bridge
open Bzip2.Bridge.Fn.mainSimpleSort (Lay after)
open private quickSort gaps from Bzip2.Oracle.Compress.MainSort

/-! ## The six local arrays -/

/-- The words of the local array `k`, in the order of the `alloca`s: `stackLo`, `stackHi` and
`stackD` have 100 (`blocksort.c:633-635`), `nextLo`, `nextHi` and `nextD` have 3
(`blocksort.c:637-639`). -/
def len (k : Nat) : Nat := if k < 3 then 100 else 3

/-- Byte `k` of a word: of a defined one, its `k`-th little-endian byte, else undefined. -/
def wbyte (o : Option (BitVec 32)) (k : Nat) : Byte :=
  match o with
  | some v => (encode 32 v)[k]!
  | none => .undef

/-- A stack object at the address `a` that holds the `n` 32-bit words `f 0 .. f (n - 1)`, each
defined (`some v`) or not (`none`: four undefined bytes). -/
def arr (a n : Nat) (f : Nat → Option (BitVec 32)) : Obj :=
  { bytes := Array.ofFn (n := 4 * n) fun i => wbyte (f (i.1 / 4)) (i.1 % 4)
    kind := .stack
    addr := some a }

/-- The memory `m` with the first `k` of the six arrays allocated, and nothing stored in them. -/
def fresh (E : Env) (m : Mem) : Nat → Mem
  | 0 => m
  | k + 1 => (fresh E m k).push
      (arr (E.stackPlace (fresh E m k) (4 * len k)) (len k) fun _ => none)

/-- The address the stack placement gives the array `k`, when the function runs from `m`. -/
def addr (E : Env) (m : Mem) (k : Nat) : Nat := E.stackPlace (fresh E m k) (4 * len k)

/-- The six arrays of a call from `m`, dead: word `j` of the array `k` was `S k j`. -/
def dead (E : Env) (m : Mem) (S : Nat → Nat → Option (BitVec 32)) : Array Obj :=
  Array.ofFn (n := 6) fun k => { arr (addr E m k) (len k) (S k) with live := false }

/-! ## The calls -/

/-- The preconditions of a call `mainQSort3 (ptr, block, quadrant, nblock, loSt, hiSt, dSt, budget)`
with `nblock = n`, `loSt = lo`, `hiSt = hi`, `dSt = d` and the memory laid out as `L`. `p`, `block`,
`quadrant` and `budget` are what the memory holds, as the Oracle's arguments. The first part, up to
`n_lt`, is about the memory, and is as in `mainSimpleSort.Hyps`. -/
structure Hyps (glob : String → Ptr) (m : Mem) (L : Lay) (p : Array Nat) (block : ByteArray)
    (quadrant : Array Nat) (n lo hi d : Nat) (budget : Int) : Prop where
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
  /-- The table `incs` that `mainSimpleSort` reads is the live object `obg`, and holds the 14 gaps
  (`blocksort.c:480-482`; it is not `const`, so its contents are an assumption). -/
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
  /-- `nblock` is what `mainGtU`, which `mainSimpleSort` calls, needs. -/
  n_ge : 8 ≤ n
  n_lt : n + 8 < 2 ^ 31
  /-- The places `lo .. hi` are places of `p`; there may be none. -/
  lo_le : lo ≤ hi + 1
  hi_lt : hi < p.size
  /-- `lo + hi` and `lo + unLo` do not overflow (`blocksort.c:658`, `blocksort.c:699`). -/
  hi_lt30 : hi < 2 ^ 30
  /-- They are at most the last gap of `incs`: a range can go to `mainSimpleSort` whole, when it is
  15 bytes deep (`blocksort.c:649-651`). -/
  size_le : hi + 1 - lo ≤ 2391484
  /-- The entries there are places of the block. -/
  ptr_lt : ∀ i, lo ≤ i → i ≤ hi → p[i]! < n
  /-- The depth is at most 15, so that `ptr[...] + d` stays in the overshoot. -/
  d_le : d ≤ 15
  /-- The budget is an `Int32` ... -/
  budget_lt : budget < 2 ^ 31
  /-- ... and so is the one the sort leaves: `mainGtU`'s signed decrements of it
  (`blocksort.c:464`) do not overflow. -/
  budget_ge : -2 ^ 31 ≤ (quickSort p block quadrant n lo hi d budget).2

/-- The arguments of the call, as the lifted caller passes them. -/
def callArgs (L : Lay) (n lo hi d : Nat) : List Val :=
  [.ptr (.mem L.kp L.op), .ptr (.mem L.kb L.ob), .ptr (.mem L.kq L.oq),
    .int 32 (BitVec.ofNat 32 n), .int 32 (BitVec.ofNat 32 lo), .int 32 (BitVec.ofNat 32 hi),
    .int 32 (BitVec.ofNat 32 d), .ptr (.mem L.kd L.od)]

/-- The calls `Spec` speaks of: those whose arguments and memory meet `Hyps`. -/
def Pre (glob : String → Ptr) (args : List Val) (m : Mem) : Prop :=
  ∃ (L : Lay) (p : Array Nat) (block : ByteArray) (quadrant : Array Nat) (n lo hi d : Nat)
    (budget : Int),
    args = callArgs L n lo hi d ∧ Hyps glob m L p block quadrant n lo hi d budget

/-- What such a call does, for every reading of its arguments and memory that meets `Hyps`: it
returns, and changes only the rotation map and the budget, which are then the Oracle's. After the
caller's objects come its own six arrays, dead. -/
def Post (E : Env) (args : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  ∀ (L : Lay) (p : Array Nat) (block : ByteArray) (quadrant : Array Nat) (n lo hi d : Nat)
    (budget : Int),
    args = callArgs L n lo hi d → Hyps E.glob m L p block quadrant n lo hi d budget →
      r = .void ∧ ∃ S, m' = after m L.kp L.op L.kd L.od L.obp L.obd
        (quickSort p block quadrant n lo hi d budget) ++ dead E m S

/-- What a caller may assume of `E.call "mainQSort3"`, from a memory with room for its six
arrays. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 1296 → Pre E.glob args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ Post E args m r m'

end Bzip2.Bridge.Fn.mainQSort3
