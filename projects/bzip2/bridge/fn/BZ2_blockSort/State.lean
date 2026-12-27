import fn.BZ2_blockSort.Search
import fn.mainSort.Caller
import fn.mainSort.Proof
import fn.fallbackSort.Spec
import fn.BZ2_bz__AssertH__fail.Proof
import Bzip2.Oracle.Compress.ExactBwt

/-!
# `BZ2_blockSort`: what a call finds and leaves

`Pre` is what the theorems assume of the `EState` and the arrays, and `Post` what the call leaves,
in terms of the Oracle's `ExactBwt.bwt`. `Held` describes the memory during the run, once the local
`budget` is on the stack.
-/

namespace Bzip2.Bridge.Fn.BZ2_blockSort

open Bzip2.Bridge
open Bzip2.Oracle.Compress
open mainSort (Words Outside)
open private gaps from Bzip2.Oracle.Compress.MainSort

/-- The `verbosity` for which the call prints nothing. `fallbackSort` prints from 4 on
(`blocksort.c:229`, `:263`, `:308`, `:320`), `BZ2_blockSort` from 3 on after the main sort
(`blocksort.c:1069-1074`), and from 2 on when the budget is spent (`blocksort.c:1076-1078`). A
`verbosity` below 2 is always enough (`quiet_of_lt_two`). -/
def Quiet (w : ByteArray) (wf : Nat) (verb : BitVec 32) : Prop :=
  verb.toInt < if w.size < 10000 then 4 else if MainSort.sort? w wf = none then 2 else 3

theorem quiet_of_lt_two {w : ByteArray} {wf : Nat} {verb : BitVec 32} (h : verb.toInt < 2) :
    Quiet w wf verb := by
  unfold Quiet; split
  · omega
  · split <;> omega

theorem Quiet.lt_three {w : ByteArray} {wf : Nat} {verb : BitVec 32} (h : Quiet w wf verb)
    (hn : 10000 ≤ w.size) : verb.toInt < 3 := by
  unfold Quiet at h; rw [ite_eq_right (by omega)] at h; split at h <;> omega

theorem Quiet.lt_four {w : ByteArray} {wf : Nat} {verb : BitVec 32} (h : Quiet w wf verb) :
    verb.toInt < 4 := by
  unfold Quiet at h; split at h
  · omega
  · split at h <;> omega

theorem Quiet.lt_two {w : ByteArray} {wf : Nat} {verb : BitVec 32} (h : Quiet w wf verb)
    (hn : 10000 ≤ w.size) (hr : MainSort.sort? w wf = none) : verb.toInt < 2 := by
  unfold Quiet at h; rw [ite_eq_right (by omega), ite_eq_left hr] at h; exact h

/-- What the call `BZ2_blockSort (s)` finds. `s` is the start of the object `sb`. `s->arr1`,
`s->arr2` and `s->ftab` are the starts of `pb`, `bb` and `fb` (`bzlib.c:177-179`); `s->ptr` is
`s->arr1` and `s->block` is `s->arr2` (`bzlib.c:198`, `:201`). -/
structure Pre (glob : String → Ptr) (m : Mem) (sb pb bb fb : Nat) (s op ob oh : Obj)
    (w : ByteArray) (wf : Nat) (verb : BitVec 32) : Prop where
  s_obj : m[sb]? = some s
  s_live : s.live = true
  s_writable : s.writable = true
  s_size : 660 ≤ s.bytes.size
  f_arr1 : readBytes s.bytes 24 8 = encodePtr (.mem pb 0)
  f_arr2 : readBytes s.bytes 32 8 = encodePtr (.mem bb 0)
  f_ftab : readBytes s.bytes 40 8 = encodePtr (.mem fb 0)
  f_ptr : readBytes s.bytes 56 8 = encodePtr (.mem pb 0)
  f_block : readBytes s.bytes 64 8 = encodePtr (.mem bb 0)
  f_wf : decode 32 (readBytes s.bytes 88 4) = some (BitVec.ofNat 32 wf)
  f_nblock : decode 32 (readBytes s.bytes 108 4) = some (BitVec.ofNat 32 w.size)
  f_verb : decode 32 (readBytes s.bytes 656 4) = some verb
  wf_lt : wf < 2 ^ 31
  quiet : Quiet w wf verb
  /-- An empty block has no row for `s->origPtr`, and the assertion fails (`blocksort.c:1088`). -/
  n_pos : 0 < w.size
  n_le : w.size ≤ 900000
  p_obj : m[pb]? = some op
  p_live : op.live = true
  p_writable : op.writable = true
  p_size : 4 * w.size ≤ op.bytes.size
  b_obj : m[bb]? = some ob
  b_live : ob.live = true
  b_writable : ob.writable = true
  /-- `arr2` has `BZ_N_OVERSHOOT = 34` words more than the largest block (`bzlib.c:178`). -/
  b_size : 4 * (w.size + 34) ≤ ob.bytes.size
  b_bytes : Words 8 ob.bytes 0 (Array.ofFn (n := w.size) fun i => (w.get! i.1).toNat)
  h_obj : m[fb]? = some oh
  h_live : oh.live = true
  h_writable : oh.writable = true
  h_size : 4 * 65537 ≤ oh.bytes.size
  /-- Below 10000 bytes, the word of `ftab` that `fallbackSort` updates without having set it
  (`fallbackSort.Input`) holds no byte of a stored pointer. It may be undefined. -/
  h_clean : w.size < 10000 → ∀ x, 4 * (2 + w.size / 32) ≤ x → x < 4 * ((w.size + 63) / 32 + 1) →
    (oh.bytes[x]!).bits ≠ none
  sb_ne_pb : sb ≠ pb
  sb_ne_bb : sb ≠ bb
  sb_ne_fb : sb ≠ fb
  pb_ne_bb : pb ≠ bb
  pb_ne_fb : pb ≠ fb
  bb_ne_fb : bb ≠ fb
  /-- The table `incs` (`blocksort.c:480-482`), as `mainSort.Call` has it. -/
  incs : ∃ (kg : Nat) (obg : Obj), glob "blocksort.c:incs" = .mem kg 0 ∧ m[kg]? = some obg ∧
    obg.live = true ∧ 56 ≤ obg.bytes.size ∧
    (∀ k < 14, readBytes obg.bytes (4 * k) 4 = encode 32 (BitVec.ofNat 32 gaps[k]!)) ∧
    pb ≠ kg ∧ bb ≠ kg ∧ fb ≠ kg

/-- What the call leaves of `m`. -/
structure Post (m : Mem) (sb pb bb fb : Nat) (s op ob oh : Obj) (w : ByteArray) (wf : Nat)
    (m' : Mem) : Prop where
  /-- `ptr[0 .. nblock-1]` lists each start of a rotation once. The byte of the block before the
  start in row `i` is the Oracle's last column at `i`, and the start in the row of the Oracle's
  pointer is 0. -/
  ptr : ∃ (P : Array Byte) (p : Array Nat), m'[pb]? = some { op with bytes := P } ∧
    P.size = op.bytes.size ∧ Words 32 P 0 p ∧ p.toList.Perm (List.range w.size) ∧
    (∀ i < w.size, (ExactBwt.bwt w wf).1.data[i]? =
      some (w.get! ((p[i]! + w.size - 1) % w.size))) ∧
    p[(ExactBwt.bwt w wf).2]? = some 0
  /-- `s->origPtr` is the Oracle's pointer, and the rest of `s` is as it was. -/
  origPtr : ∃ S, m'[sb]? = some { s with bytes := S } ∧ Outside S s.bytes 48 52 ∧
    (ExactBwt.bwt w wf).2 < w.size ∧
    decode 32 (readBytes S 48 4) = some (BitVec.ofNat 32 (ExactBwt.bwt w wf).2)
  /-- The block is as it was. -/
  block : ∃ K, m'[bb]? = some { ob with bytes := K } ∧ K.size = ob.bytes.size ∧
    ∀ k < w.size, K[k]! = ob.bytes[k]!
  /-- `ftab` is as large as it was, and has no byte of a stored pointer where it had none, as the
  next call needs. -/
  ftab : ∃ F, m'[fb]? = some { oh with bytes := F } ∧ F.size = oh.bytes.size ∧
    ∀ x : Nat, (oh.bytes[x]!).bits ≠ none → (F[x]!).bits ≠ none
  /-- Every other object of the caller is as it was. -/
  other : ∀ k < m.size, k ≠ sb → k ≠ pb → k ≠ bb → k ≠ fb → m'[k]? = m[k]?
  /-- The live stack objects are the caller's. -/
  same : Mem.Same m m'
  /-- Every object that was not in `m` is dead: the call leaves no new live object of any kind. -/
  dead : ∀ (b : Nat) (o : Obj), m.size ≤ b → m'[b]? = some o → o.live = false

/-- The memory `M` during the run, from the entry block to the search: the caller's memory `m`
with other bytes in the three arrays, the block as it was, and more objects after it, each a stack
object or dead. -/
structure Held (m : Mem) (sb pb bb fb : Nat) (s op ob oh : Obj) (w : ByteArray) (M : Mem) :
    Prop where
  size : m.size < M.size
  st : M[sb]? = some s
  ptr : ∃ P, M[pb]? = some { op with bytes := P } ∧ P.size = op.bytes.size
  block : ∃ K, M[bb]? = some { ob with bytes := K } ∧ K.size = ob.bytes.size ∧
    ∀ k < w.size, K[k]! = ob.bytes[k]!
  ftab : ∃ F, M[fb]? = some { oh with bytes := F } ∧ F.size = oh.bytes.size ∧
    ∀ x : Nat, (oh.bytes[x]!).bits ≠ none → (F[x]!).bits ≠ none
  other : ∀ k < m.size, k ≠ sb → k ≠ pb → k ≠ bb → k ≠ fb → M[k]? = m[k]?
  stack : ∀ k < m.size, Mem.stackSize M k = Mem.stackSize m k
  /-- So the return, which kills the stack objects of the frame, leaves nothing new live. -/
  dead : ∀ (b : Nat) (o : Obj), m.size ≤ b → M[b]? = some o → o.kind = .stack ∨ o.live = false

/-- `ptr[0 .. nblock-1]` holds the order `p` in the memory `M`. -/
def Holds (pb : Nat) (op : Obj) (p : Array Nat) (M : Mem) : Prop :=
  ∃ P, M[pb]? = some { op with bytes := P } ∧ Words 32 P 0 p

end Bzip2.Bridge.Fn.BZ2_blockSort
