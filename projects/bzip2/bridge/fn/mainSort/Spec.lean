import fn.mainSort.BucketsTrip

/-!
# What a caller may assume of `mainSort`

`mainSort (ptr, block, quadrant, ftab, nblock, verb, budget)` (`blocksort.c:751-1011`) sorts the
rotations of the block and leaves their starts in `ptr[0 .. nblock-1]`, or gives up when its work
budget is spent, and then leaves `*budget < 0`. It also writes the 34 bytes after the block, the
`nblock + 34` values of `quadrant` and `ftab`.

The Oracle function is `Bzip2.Oracle.Compress.MainSort.sort?`. It takes the work factor and makes
the budget itself, `n * budgetPerByte wf`, as `BZ2_blockSort` does before the call
(`blocksort.c:1063-1066`), and returns `none` where the C leaves `*budget < 0`.

The only caller is `BZ2_blockSort` (`blocksort.c:1068`). `Call` is what the theorems assume of the
memory and the arguments, and `Returned` what the call leaves. `Spec E` is what
`E.call "mainSort"` must do for a `verb` below 4, from a memory with 4688 bytes of stack. It is
proved of the lifted `entry` in `Proof.lean` (`entry_spec`).

After a spent budget `BZ2_blockSort` runs `fallbackSort` on the same arrays
(`blocksort.c:1075-1080`). `Returned` gives what that needs (`Caller.lean`): the four objects are
still there, as large, live and writable, and the block's bytes are unchanged.
-/

namespace Bzip2.Bridge.Fn.mainSort

open Bzip2.Bridge
open private gaps from Bzip2.Oracle.Compress.MainSort

/-- The preconditions of a call on the block `w`, of `nblock = w.size` bytes, with the work factor
`wf`. `A` says where the arguments point and `O` what the objects there are. -/
structure Call (glob : String → Ptr) (m : Mem) (A : Args) (O : Objs) (w : ByteArray) (wf : Nat) :
    Prop where
  /-- The main sort runs only from 10000 bytes on (`blocksort.c:1044`), and a block has at most
  900000. -/
  n_ge : 10000 ≤ w.size
  n_le : w.size ≤ 900000
  /-- `ptr` is the start of a live, writable object with room for `nblock` words. -/
  ptr_obj : m[A.pb]? = some O.ptr
  ptr_live : O.ptr.live = true
  ptr_writable : O.ptr.writable = true
  ptr_size : 4 * w.size ≤ O.ptr.bytes.size
  /-- `block` is the start of a live, writable object, which holds the block. -/
  block_obj : m[A.bb]? = some O.block
  block_live : O.block.live = true
  block_writable : O.block.writable = true
  block_bytes : Words 8 O.block.bytes 0 (Array.ofFn (n := w.size) fun i => (w.get! i.1).toNat)
  /-- `quadrant` is an even offset of the same object, past the block and the 34 bytes of the
  overshoot (`blocksort.c:1052-1054`), with room for `nblock + 34` 16-bit values. -/
  quad_after : w.size + 34 ≤ A.qo
  quad_align : A.qo % 2 = 0
  quad_size : A.qo + 2 * (w.size + 34) ≤ O.block.bytes.size
  /-- `ftab` is the start of a live, writable object with room for 65537 words. -/
  ftab_obj : m[A.fb]? = some O.ftab
  ftab_live : O.ftab.live = true
  ftab_writable : O.ftab.writable = true
  ftab_size : 4 * 65537 ≤ O.ftab.bytes.size
  /-- `budget` is the start of a live, writable object, which holds `budgetInit`
  (`blocksort.c:1063-1066`). -/
  budget_obj : m[A.kb]? = some O.budget
  budget_live : O.budget.live = true
  budget_writable : O.budget.writable = true
  budget_size : 4 ≤ O.budget.bytes.size
  budget_bytes : Cell 32 O.budget.bytes 0 0
    (w.size * Bzip2.Oracle.Compress.MainSort.budgetPerByte wf)
  /-- The four are different objects. -/
  pb_ne_bb : A.pb ≠ A.bb
  pb_ne_fb : A.pb ≠ A.fb
  pb_ne_kb : A.pb ≠ A.kb
  bb_ne_fb : A.bb ≠ A.fb
  bb_ne_kb : A.bb ≠ A.kb
  fb_ne_kb : A.fb ≠ A.kb
  /-- The table `incs` (`blocksort.c:480-482`), which `mainSimpleSort` reads, is a live object of
  its own and holds the gaps. It is not `const`, so this is an assumption about memory. -/
  incs : ∃ (kg : Nat) (obg : Obj), glob "blocksort.c:incs" = .mem kg 0 ∧ m[kg]? = some obg ∧
    obg.live = true ∧ 56 ≤ obg.bytes.size ∧
    (∀ k < 14, readBytes obg.bytes (4 * k) 4 = encode 32 (BitVec.ofNat 32 gaps[k]!)) ∧
    A.pb ≠ kg ∧ A.bb ≠ kg ∧ A.fb ≠ kg ∧ A.kb ≠ kg

/-- **What the call leaves**, with `r` the Oracle's `sort? w wf`. -/
structure Returned (E : Env) (m : Mem) (A : Args) (O : Objs) (w : ByteArray) (wf : Nat)
    (r : Option (Array Nat)) (m' : Mem) : Prop where
  /-- The memory: `m` with the bytes of the four objects replaced by `X`'s, then the four local
  arrays, where `E.stackPlace` put them, and the arrays of the calls of `mainQSort3`, all dead.
  `X` holds the state `final w wf` in which the Oracle's loop ends. -/
  memory : ∃ X dead, DeadStack dead ∧ m' = killStack m.size (mem E m A X ++ dead) ∧
    Left O w A (final w wf) X
  /-- `ptr[0 .. nblock-1]` holds integers. If the budget lasted, they are the Oracle's rotation
  map. No other byte of the object has changed. -/
  ptr : ∃ (P : Array Byte) (p : Array Nat), m'[A.pb]? = some { O.ptr with bytes := P } ∧
    Outside P O.ptr.bytes 0 (4 * w.size) ∧ p.size = w.size ∧ Words 32 P 0 p ∧
    ∀ q, r = some q → p = q
  /-- The block is as it was, and so is what is neither the block, the 34 bytes after it nor
  `quadrant`. -/
  block : ∃ K : Array Byte, m'[A.bb]? = some { O.block with bytes := K } ∧
    K.size = O.block.bytes.size ∧ (∀ k < w.size, K[k]! = O.block.bytes[k]!) ∧
    ∀ k, w.size + 34 ≤ k → (k < A.qo ∨ A.qo + 2 * (w.size + 34) ≤ k) →
      K[k]! = O.block.bytes[k]!
  /-- `ftab[0 .. 65536]` holds integers. -/
  ftab : ∃ (F : Array Byte) (t : Array Nat), m'[A.fb]? = some { O.ftab with bytes := F } ∧
    Outside F O.ftab.bytes 0 (4 * 65537) ∧ t.size = 65537 ∧ Words 32 F 0 t
  /-- `*budget` is an `Int32`, negative exactly if the Oracle gave up. -/
  budget : ∃ (B : Array Byte) (b : Int), m'[A.kb]? = some { O.budget with bytes := B } ∧
    Outside B O.budget.bytes 0 4 ∧ readBytes B 0 4 = encode 32 (BitVec.ofInt 32 b) ∧
    -2 ^ 31 ≤ b ∧ b < 2 ^ 31 ∧ (b < 0 ↔ r = none)
  /-- Every other object of the caller is as it was. -/
  other : ∀ k < m.size, k ≠ A.pb → k ≠ A.bb → k ≠ A.fb → k ≠ A.kb → m'[k]? = m[k]?
  /-- The live stack objects are the caller's. -/
  same : Mem.Same m m'

/-- The arguments of the call, as the lifted caller passes them. -/
def callArgs (A : Args) (w : ByteArray) (verb : BitVec 32) : List Val :=
  [.ptr (.mem A.pb 0), .ptr (.mem A.bb 0), .ptr (.mem A.bb (A.qo : Int)), .ptr (.mem A.fb 0),
    .int 32 (BitVec.ofNat 32 w.size), .int 32 verb, .ptr (.mem A.kb 0)]

/-- The calls `Spec` speaks of. -/
def Pre (glob : String → Ptr) (args : List Val) (m : Mem) : Prop :=
  ∃ (A : Args) (O : Objs) (w : ByteArray) (wf : Nat) (verb : BitVec 32),
    args = callArgs A w verb ∧ verb.toInt < 4 ∧ Call glob m A O w wf

/-- What such a call does, for every reading of its arguments and memory that meets `Call`. -/
def Post (E : Env) (args : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  ∀ (A : Args) (O : Objs) (w : ByteArray) (wf : Nat) (verb : BitVec 32),
    args = callArgs A w verb → verb.toInt < 4 → Call E.glob m A O w wf →
      r = .void ∧ Returned E m A O w wf (Bzip2.Oracle.Compress.MainSort.sort? w wf) m'

/-- What a caller may assume of `E.call "mainSort"`. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 4688 → Pre E.glob args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ Post E args m r m'

end Bzip2.Bridge.Fn.mainSort
