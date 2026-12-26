import fn.mainSort.Lifted
import Bzip2.Bridge.Proofs.Ops
import Bzip2.Proofs.Compress.MainSort.Sort

/-!
# `mainSort`: what memory holds at the start of each trip of the main loop

`mainSort` (`blocksort.c:751-1011`) is split at the start of its main loop (`blocksort.c:868`).
This module says what a call needs (`Hyps`), restates the Oracle's `sort?` by the trips of that
loop (`rest`, `sort?_eq_rest`), and says what memory and the locals hold when trip `i` begins
(`LoopAt`). `Radix.lean` proves that a call reaches `LoopAt 0`.

The call. `ptr`, `block`, `ftab` and `budget` are objects `pb`, `bb`, `fb` and `kb`, pointed to at
offset 0, as `BZ2_blockSort` passes them (`blocksort.c:1033-1035`, `blocksort.c:1068`).
`quadrant` is the offset `qo` of the object of `block` (`blocksort.c:1052-1054`). The block is
`w`, of `n = w.size` bytes, with `10000 ≤ n` (`blocksort.c:1044`) and `n ≤ 900000`.

Trip `i`. The Oracle's state is the proofs library's `Model.MainState`,
`(exit, quadrant, p, bigDone, smallDone, budget)`; `order` is `Model.runOrder (Model.counts w)`
and `count` is `Model.counts w`, which the trips do not change. Memory is `mem`: the call's
memory with the four local arrays pushed on it and the bytes of the objects the function writes
replaced. After those objects come the dead stack objects (`DeadStack`) of the calls that have
returned: `mainQSort3` (`blocksort.c:897-900`) has local arrays, which stay in memory when it
returns. The first half leaves none. `Words` says what integers a region of bytes holds.
-/

namespace Bzip2.Bridge.Fn.mainSort

open Bzip2.Bridge
open Bzip2.Proofs.Compress.MainSort
open Bzip2.Proofs.Compress.MainSort.Sort (MainInv)

/-! ## Arrays of integers in bytes -/

/-- The `j`-th `w`-bit cell from the offset `off` of `B` holds the integer `v`. -/
def Cell (w : Nat) (B : Array Byte) (off j v : Nat) : Prop :=
  readBytes B (off + w / 8 * j) (w / 8) = encode w (BitVec.ofNat w v)

/-- From the offset `off`, `B` holds the array `a` of `w`-bit integers. -/
def Words (w : Nat) (B : Array Byte) (off : Nat) (a : Array Nat) : Prop :=
  off + w / 8 * a.size ≤ B.size ∧ ∀ j < a.size, Cell w B off j a[j]!

/-- `B` has the size of `B0`, and its bytes outside `lo ≤ k < hi` are `B0`'s. -/
def Outside (B B0 : Array Byte) (lo hi : Nat) : Prop :=
  B.size = B0.size ∧ ∀ k, k < lo ∨ hi ≤ k → B[k]! = B0[k]!

/-! ## The call -/

/-- Where the arguments point: the objects of `ptr`, `block`, `ftab` and `budget`, and the offset
of `quadrant` in the object of `block`. -/
structure Args where
  pb : Nat
  bb : Nat
  qo : Nat
  fb : Nat
  kb : Nat

/-- The objects the arguments point to, as they are on entry. -/
structure Objs where
  ptr : Obj
  block : Obj
  ftab : Obj
  budget : Obj

/-- The bytes `mainSort`'s four local arrays take on the stack: `runningOrder`, `bigDone`,
`copyStart` and `copyEnd` (`blocksort.c:760-763`), 1040 + 272 + 1040 + 1040. -/
def frameBytes : Nat := 3392

/-- What a call of `mainSort` needs of memory `m`: `ptr` holds `n` words, `block` holds the block
`w` with room for the 34 bytes of the overshoot, `quadrant` is after those in the same object and
2-byte aligned, `ftab` holds 65537 words, `budget` holds `n * budgetPerByte workFactor`
(`blocksort.c:1063-1066`), the four are different objects, and the stack has room for the local
arrays. -/
structure Hyps (E : Env) (m : Mem) (A : Args) (O : Objs) (w : ByteArray) (workFactor : Nat) :
    Prop where
  n_ge : 10000 ≤ w.size
  n_le : w.size ≤ 900000
  ptr_obj : m[A.pb]? = some O.ptr
  ptr_live : O.ptr.live = true
  ptr_writable : O.ptr.writable = true
  ptr_size : 4 * w.size ≤ O.ptr.bytes.size
  block_obj : m[A.bb]? = some O.block
  block_live : O.block.live = true
  block_writable : O.block.writable = true
  block_bytes : Words 8 O.block.bytes 0 (Array.ofFn (n := w.size) fun i => (w.get! i.1).toNat)
  quad_after : w.size + 34 ≤ A.qo
  quad_align : A.qo % 2 = 0
  quad_size : A.qo + 2 * (w.size + 34) ≤ O.block.bytes.size
  ftab_obj : m[A.fb]? = some O.ftab
  ftab_live : O.ftab.live = true
  ftab_writable : O.ftab.writable = true
  ftab_size : 4 * 65537 ≤ O.ftab.bytes.size
  budget_obj : m[A.kb]? = some O.budget
  budget_live : O.budget.live = true
  budget_writable : O.budget.writable = true
  budget_size : 4 ≤ O.budget.bytes.size
  budget_bytes : Cell 32 O.budget.bytes 0 0
    (w.size * Bzip2.Oracle.Compress.MainSort.budgetPerByte workFactor)
  pb_ne_bb : A.pb ≠ A.bb
  pb_ne_fb : A.pb ≠ A.fb
  pb_ne_kb : A.pb ≠ A.kb
  bb_ne_fb : A.bb ≠ A.fb
  bb_ne_kb : A.bb ≠ A.kb
  fb_ne_kb : A.fb ≠ A.kb
  stack : StackRoom E m frameBytes

/-! ## The Oracle's loop by trips -/

/-- The state of the Oracle's loop over the big buckets when it starts, with the budget `b`. -/
def initState (w : ByteArray) (b : Int) : Model.MainState :=
  (none, Array.replicate (w.size + 34) 0, Model.radixed w, Array.replicate 256 false,
    Array.replicate 65536 false, b)

/-- The order of the big buckets (`blocksort.c:837-860`). -/
def order (w : ByteArray) : Array Nat := Model.runOrder (Model.counts w)

/-- One trip of the Oracle's loop (`blocksort.c:868-1006`). -/
def body (w : ByteArray) (i : Nat) (s : Model.MainState) : Id (ForInStep Model.MainState) :=
  Model.mainBody w (Model.extend w) w.size (Model.counts w) (order w) i s

/-- The Oracle's loop from the trip `i` on, started in the state `s`. -/
def rest (w : ByteArray) (i : Nat) (s : Model.MainState) : Model.MainState :=
  forIn (m := Id) [i:256] s (body w)

/-- What `sort?` returns from the state its loop leaves. -/
def result (s : Model.MainState) : Option (Array Nat) :=
  Break.runK s.1 (fun _ => some s.2.2.1) (fun r => r)

/-- The Oracle's `sort?` is its loop from the trip 0, for every work factor. -/
theorem sort?_eq_rest (w : ByteArray) (workFactor : Nat) (hw : w.size ≠ 0) :
    Bzip2.Oracle.Compress.MainSort.sort? w workFactor =
      result (rest w 0 (initState w
        ((w.size : Int) * (Bzip2.Oracle.Compress.MainSort.budgetPerByte workFactor : Int)))) := by
  have h : Bzip2.Oracle.Compress.MainSort.sort? w workFactor =
      if (w.size == 0) = true then some #[]
      else result (rest w 0 (initState w
        ((w.size : Int) * (Bzip2.Oracle.Compress.MainSort.budgetPerByte workFactor : Int)))) := by
    unfold Bzip2.Oracle.Compress.MainSort.sort?
    unfold result rest body order initState Model.mainBody Model.step1 Model.step2 Model.step3
      Model.copyInit Model.fwdScan Model.bwdScan Model.markSmall Model.shiftsOf Model.runOrder
      Model.counts Model.radixed Model.place Model.prefixSums Model.hist Model.extend
    dsimp only [Id.run, bind, pure]
    rfl
  rw [h, ite_eq_right (by simpa using hw)]

private theorem range_cons (i : Nat) (hi : i < 256) :
    List.range' i ([i:256] : Std.Legacy.Range).size 1 =
      i :: List.range' (i + 1) ([i + 1:256] : Std.Legacy.Range).size 1 := by
  have h1 : ([i:256] : Std.Legacy.Range).size = (256 - (i + 1)) + 1 := by
    simp [Std.Legacy.Range.size]; omega
  have h2 : ([i + 1:256] : Std.Legacy.Range).size = 256 - (i + 1) := by
    simp [Std.Legacy.Range.size]
  rw [h1, h2, List.range'_succ]

/-- A trip that goes on. -/
theorem rest_yield {w : ByteArray} {i : Nat} {s s' : Model.MainState} (hi : i < 256)
    (h : body w i s = .yield s') : rest w i s = rest w (i + 1) s' := by
  unfold rest
  rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
  show forIn (m := Id) (List.range' i _ 1) s (body w) =
    forIn (m := Id) (List.range' (i + 1) _ 1) s' (body w)
  rw [range_cons i hi, List.forIn_cons, h]
  rfl

/-- A trip that ends the loop, as when the budget is used up (`blocksort.c:902`). -/
theorem rest_done {w : ByteArray} {i : Nat} {s s' : Model.MainState} (hi : i < 256)
    (h : body w i s = .done s') : rest w i s = s' := by
  unfold rest
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  show forIn (m := Id) (List.range' i _ 1) s (body w) = s'
  rw [range_cons i hi, List.forIn_cons, h]
  rfl

/-- After the last trip. -/
theorem rest_end (w : ByteArray) (s : Model.MainState) : rest w 256 s = s := by
  unfold rest
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

/-! ## Memory -/

/-- `m` with the bytes of the object `b` replaced by `B`. -/
def upd (m : Mem) (b : Nat) (B : Array Byte) : Mem := m.modify b fun o => { o with bytes := B }

/-- A new local array of `n` bytes, pushed on `m` as `alloca` does. -/
def local_ (E : Env) (m : Mem) (n : Nat) : Obj :=
  { bytes := Array.replicate n .undef, kind := .stack, addr := some (E.stackPlace m n) }

/-- The memory after the four `alloca`s of the entry block: `runningOrder` is the object
`m.size`, `bigDone` `m.size + 1`, `copyStart` `m.size + 2` and `copyEnd` `m.size + 3`. -/
def allocs (E : Env) (m : Mem) : Mem :=
  let m1 := m.push (local_ E m 1024)
  let m2 := m1.push (local_ E m1 256)
  let m3 := m2.push (local_ E m2 1024)
  m3.push (local_ E m3 1024)

/-- The bytes of the objects `mainSort` writes: `ptr` (`P`), `block` and `quadrant` (`K`), `ftab`
(`F`), `budget` (`B`), `runningOrder` (`I`), `bigDone` (`J`), `copyStart` (`C`) and `copyEnd`
(`D`). -/
structure Bytes where
  P : Array Byte
  K : Array Byte
  F : Array Byte
  B : Array Byte
  I : Array Byte
  J : Array Byte
  C : Array Byte
  D : Array Byte

/-- The memory during a call on `m`: every other object is as `allocs E m` has it. `n0` is the
number of objects of `m`. -/
def mem (E : Env) (m : Mem) (A : Args) (X : Bytes) : Mem :=
  upd (upd (upd (upd (upd (upd (upd (upd (allocs E m) A.pb X.P) A.bb X.K) A.fb X.F) A.kb X.B)
    m.size X.I) (m.size + 1) X.J) (m.size + 2) X.C) (m.size + 3) X.D

/-- Every object of `dead` is a stack object whose lifetime has ended, as a returned call leaves
its local arrays. -/
def DeadStack (dead : Mem) : Prop := ∀ o ∈ dead, o.kind = .stack ∧ o.live = false

/-! ## `LoopAt` -/

/-- `ftab` during the main loop: the first place of each small bucket, and `SETMASK`
(`blocksort.c:747`) on those that `smallDone` marks. The entry 65536 is never marked. -/
def ftabWords (count : Array Nat) (smallDone : Array Bool) : Array Nat :=
  Array.ofFn (n := 65537) fun x => count[x.1]! + if smallDone[x.1]! then 2097152 else 0

/-- What the bytes hold when the trip `i` of the main loop begins, the Oracle's state being `s`.
The regions the function never writes hold what they held on entry; the contents of `copyStart`
and `copyEnd` are not known (every trip fills them before it reads them). -/
structure Holds (O : Objs) (w : ByteArray) (A : Args) (s : Model.MainState) (X : Bytes) :
    Prop where
  /-- `ptr[0 .. n-1]` is `p` -/
  p : Words 32 X.P 0 s.2.2.1
  p_outside : Outside X.P O.ptr.bytes 0 (4 * w.size)
  /-- `block` and the 34 bytes after it (`blocksort.c:795-798`) -/
  block : Words 8 X.K 0 (Array.ofFn (n := w.size + 34) fun i => (w.get! (i.1 % w.size)).toNat)
  /-- `quadrant[0 .. n+33]` -/
  quad : Words 16 X.K A.qo s.2.1
  /-- the rest of the object of `block` -/
  block_outside : X.K.size = O.block.bytes.size ∧ ∀ k, w.size + 34 ≤ k →
    (k < A.qo ∨ A.qo + 2 * (w.size + 34) ≤ k) → X.K[k]! = O.block.bytes[k]!
  /-- `ftab` -/
  ftab : Words 32 X.F 0 (ftabWords (Model.counts w) s.2.2.2.2.1)
  ftab_outside : Outside X.F O.ftab.bytes 0 (4 * 65537)
  /-- `*budget` -/
  budget : Cell 32 X.B 0 0 s.2.2.2.2.2.toNat
  budget_outside : Outside X.B O.budget.bytes 0 4
  /-- `runningOrder` -/
  order : Words 32 X.I 0 (order w)
  order_size : X.I.size = 1024
  /-- `bigDone`, one byte 0 or 1 each -/
  bigDone : Words 8 X.J 0 (s.2.2.2.1.map Bool.toNat)
  bigDone_size : X.J.size = 256
  copyStart_size : X.C.size = 1024
  copyEnd_size : X.D.size = 1024

/-- The label of the head of the main loop (`blocksort.c:868`), block `bb357`, with the loop's
`i` and `numQSorted = q`. -/
def headLabel (m : Mem) (A : Args) (w : ByteArray) (verb : BitVec 32) (i q : Nat) : Label :=
  .bb357 (BitVec.ofNat 32 i) (BitVec.ofNat 32 q) (.mem A.pb 0) (.mem A.bb 0)
    (.mem A.bb (A.qo : Int)) (.mem A.fb 0) (BitVec.ofNat 32 w.size) verb (.mem A.kb 0)
    (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (.mem (m.size + 3) 0)

/-- **What holds when the trip `i` of the main loop begins**, after a call on `m`: the memory
`mm` and the locals `i` and `numQSorted = q` of `headLabel`, against the Oracle's state `s`. -/
structure LoopAt (E : Env) (m : Mem) (A : Args) (O : Objs) (w : ByteArray) (workFactor i q : Nat)
    (s : Model.MainState) (mm : Mem) : Prop where
  /-- the memory, from the bytes of the objects the function writes; after them, the dead stack
  objects that the calls of the earlier trips have left (`killStack_call`) -/
  memory : ∃ X dead, mm = mem E m A X ++ dead ∧ DeadStack dead ∧ Holds O w A s X
  /-- the Oracle's loop from `s` at the trip `i` is its whole loop (`sort?_eq_rest`) -/
  oracle : rest w i s = rest w 0 (initState w
    ((w.size : Int) * (Bzip2.Oracle.Compress.MainSort.budgetPerByte workFactor : Int)))
  /-- what the proofs library keeps over the trips (`MainSort.Sort.main_step` keeps it): the
  rotation map is in the order of its buckets, the quadrant values are right, `bigDone` marks
  the first `i` of the order, `smallDone` follows from it, and the budget is not negative -/
  inv : MainInv w (Model.counts w) (order w) i s
  /-- `runningOrder` lists every byte once -/
  orderPerm : Basic.OrderPerm (order w)
  /-- `count` is the table of the first places of the buckets -/
  counts : Basic.Counts w (Model.counts w)
  i_le : i ≤ 256
  /-- `numQSorted += hi - lo + 1` does not overflow (`blocksort.c:901`) -/
  q_le : q ≤ i * w.size
  /-- the budget only goes down -/
  budget_le : s.2.2.2.2.2 ≤
    (w.size : Int) * (Bzip2.Oracle.Compress.MainSort.budgetPerByte workFactor : Int)

end Bzip2.Bridge.Fn.mainSort
