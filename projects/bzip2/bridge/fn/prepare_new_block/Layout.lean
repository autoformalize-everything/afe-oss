import fn.prepare_new_block.Mem
import Bzip2.Oracle.Stream.Compress

/-!
# `prepare_new_block`: the `EState` in memory

`prepare_new_block (EState* s)` (`bzlib.c:116-126`) writes these fields of `*s`
(`bzlib_private.h:196-266`; the offsets are the IR's, `fn/prepare_new_block/Lifted.lean`), and
reads only `blockNo`:

| field | offset | C | Oracle (`Stream.Compress.State`) |
|---|---|---|---|
| `Int32 nblock` | 108 | `= 0` (`bzlib.c:120`) | `rl.block.size` |
| `Int32 numZ` | 116 | `= 0` (`bzlib.c:121`) | `zbits.size` |
| `Int32 state_out_pos` | 120 | `= 0` (`bzlib.c:122`) | `stateOutPos` |
| `Bool inUse[256]` | 128 | `= False` (`bzlib.c:124`) | `rl.inUse` (`True` 1, `False` 0) |
| `UInt32 blockCRC` | 648 | `= 0xffffffff` (`bzlib.c:123`, `bzlib_private.h:157-160`) | `rl.crc` |
| `Int32 blockNo` | 660 | `++` (`bzlib.c:125`) | `blockNo` |

This module describes the memory before, during and after the call:

* `est bs so T`: the `EState`'s bytes `bs` (the struct at byte `so`) with the six fields above
  holding those of the Oracle state `T`, every other byte as in `bs`;
* `zeroed bs so j`: `bs` with `inUse[0 .. j-1]` cleared, the loop of `bzlib.c:124` after `j`
  iterations;
* `cur m sb os B`: the memory `m` with the `EState`'s object `os` (object `sb`) holding the bytes
  `B`;
* `Hyps`: what the proof assumes of the call, with the Oracle state `S` the `EState` holds.

Then each operation the lifted code performs on the `EState` is stated on `cur`
(`gep_cur`, `store_cur`, `load_blockNo`).
-/

namespace Bzip2.Bridge.Fn.prepare_new_block

open Bzip2.Bridge
open Bzip2.Oracle Bzip2.Oracle.Stream.Compress

/-! ## The views -/

/-- Byte `p` of a little-endian 32-bit field at byte `o` holding `v`. -/
def fieldByte (o : Nat) (v : BitVec 32) (p : Nat) : Byte := .val (v.extractLsb' (8 * (p - o)) 8)

/-- Byte `p` of `est`: see `est`. -/
def estByte (so : Nat) (T : State) (p : Nat) (b : Byte) : Byte :=
  if so + 108 ≤ p ∧ p < so + 112 then fieldByte (so + 108) (BitVec.ofNat 32 T.rl.block.size) p
  else if so + 116 ≤ p ∧ p < so + 120 then fieldByte (so + 116) (BitVec.ofNat 32 T.zbits.size) p
  else if so + 120 ≤ p ∧ p < so + 124 then
    fieldByte (so + 120) (BitVec.ofNat 32 T.stateOutPos) p
  else if so + 128 ≤ p ∧ p < so + 384 then .val (if T.rl.inUse[p - (so + 128)]! then 1 else 0)
  else if so + 648 ≤ p ∧ p < so + 652 then fieldByte (so + 648) T.rl.crc.toBitVec p
  else if so + 660 ≤ p ∧ p < so + 664 then fieldByte (so + 660) (BitVec.ofNat 32 T.blockNo) p
  else b

/-- The `EState`'s bytes `bs` (the struct at byte `so`) with the fields `prepare_new_block`
writes holding those of the Oracle state `T`, little-endian: `nblock` (bytes
`so + 108 ..< so + 112`) the size of `T`'s block `T.rl.block`, `numZ` (`so + 116 ..< so + 120`)
the size of `T.zbits`, `state_out_pos` (`so + 120 ..< so + 124`) `T.stateOutPos`, the flags
`inUse[0 .. 255]` (`so + 128 ..< so + 384`) `T.rl.inUse` (`True` as 1, `False` as 0),
`blockCRC` (`so + 648 ..< so + 652`) `T.rl.crc` and `blockNo` (`so + 660 ..< so + 664`)
`T.blockNo`; every other byte as in `bs`. -/
def est (bs : Array Byte) (so : Nat) (T : State) : Array Byte :=
  bs.mapIdx (estByte so T)

/-- `bs` with `inUse[i]` (byte `so + 128 + i`) cleared for `i < j`. -/
def zeroed (bs : Array Byte) (so j : Nat) : Array Byte :=
  bs.mapIdx fun p b => if so + 128 ≤ p ∧ p < so + 128 + j then .val 0 else b

/-- The memory `m` with the object `sb`, `os` before the call, holding the bytes `B`. -/
def cur (m : Mem) (sb : Nat) (os : Obj) (B : Array Byte) : Mem :=
  m.set! sb { os with bytes := B }

section views
variable {bs : Array Byte} {so : Nat} {T : State}

@[simp] theorem est_size : (est bs so T).size = bs.size := by simp [est]

theorem est_get! {p : Nat} (hp : p < bs.size) : (est bs so T)[p]! = estByte so T p bs[p]! := by
  rw [getElem!_pos _ p (by simpa using hp), getElem!_pos bs p hp]
  simp [est, Array.getElem_mapIdx]

/-- Outside the six fields, the bytes are `bs`'s. -/
theorem est_other {p : Nat}
    (hp : ¬ (so + 108 ≤ p ∧ p < so + 112) ∧ ¬ (so + 116 ≤ p ∧ p < so + 124) ∧
      ¬ (so + 128 ≤ p ∧ p < so + 384) ∧ ¬ (so + 648 ≤ p ∧ p < so + 652) ∧
      ¬ (so + 660 ≤ p ∧ p < so + 664)) :
    (est bs so T)[p]! = bs[p]! := by
  by_cases hs : p < bs.size
  · rw [est_get! hs, estByte, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
      ite_neg (by omega), ite_neg (by omega), ite_neg (by omega)]
  · rw [getElem!_neg _ p (by simpa using hs), getElem!_neg bs p hs]

theorem est_u {i : Nat} (hi : i < 256) (hs : so + 664 ≤ bs.size) :
    (est bs so T)[so + 128 + i]! = .val (if T.rl.inUse[i]! then 1 else 0) := by
  rw [est_get! (by omega), estByte, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
    ite_pos (by omega), show so + 128 + i - (so + 128) = i by omega]

/-- A 32-bit field of `est`, read back. -/
theorem readBytes_field {o : Nat} {v : BitVec 32} (hs : o + 4 ≤ (est bs so T).size)
    (h : ∀ k < 4, (est bs so T)[o + k]! = fieldByte o v (o + k)) :
    readBytes (est bs so T) o 4 = encode 32 v := by
  refine (readBytes_four_eq _ _ _ hs).mpr fun k hk => ?_
  rw [h k hk, fieldByte, show o + k - o = k by omega]

theorem readBytes_est_nblock (hs : so + 664 ≤ bs.size) :
    readBytes (est bs so T) (so + 108) 4 = encode 32 (BitVec.ofNat 32 T.rl.block.size) :=
  readBytes_field (by simp; omega) fun k hk => by
    rw [est_get! (by omega), estByte, ite_pos (by omega)]

theorem readBytes_est_numZ (hs : so + 664 ≤ bs.size) :
    readBytes (est bs so T) (so + 116) 4 = encode 32 (BitVec.ofNat 32 T.zbits.size) :=
  readBytes_field (by simp; omega) fun k hk => by
    rw [est_get! (by omega), estByte, ite_neg (by omega), ite_pos (by omega)]

theorem readBytes_est_outPos (hs : so + 664 ≤ bs.size) :
    readBytes (est bs so T) (so + 120) 4 = encode 32 (BitVec.ofNat 32 T.stateOutPos) :=
  readBytes_field (by simp; omega) fun k hk => by
    rw [est_get! (by omega), estByte, ite_neg (by omega), ite_neg (by omega), ite_pos (by omega)]

theorem readBytes_est_crc (hs : so + 664 ≤ bs.size) :
    readBytes (est bs so T) (so + 648) 4 = encode 32 T.rl.crc.toBitVec :=
  readBytes_field (by simp; omega) fun k hk => by
    rw [est_get! (by omega), estByte, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
      ite_neg (by omega), ite_pos (by omega)]

theorem readBytes_est_blockNo (hs : so + 664 ≤ bs.size) :
    readBytes (est bs so T) (so + 660) 4 = encode 32 (BitVec.ofNat 32 T.blockNo) :=
  readBytes_field (by simp; omega) fun k hk => by
    rw [est_get! (by omega), estByte, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
      ite_neg (by omega), ite_neg (by omega), ite_pos (by omega)]

@[simp] theorem zeroed_size {j : Nat} : (zeroed bs so j).size = bs.size := by simp [zeroed]

theorem zeroed_get! {j p : Nat} (hp : p < bs.size) :
    (zeroed bs so j)[p]! = if so + 128 ≤ p ∧ p < so + 128 + j then .val 0 else bs[p]! := by
  rw [getElem!_pos _ p (by simpa using hp), getElem!_pos bs p hp]
  simp [zeroed, Array.getElem_mapIdx]

theorem zeroed_zero : zeroed bs so 0 = bs := by
  apply ext!
  · simp
  · intro p hp
    rw [zeroed_get! (by simpa using hp), ite_neg (by omega)]

/-- One iteration of the loop of `bzlib.c:124`: `inUse[j] = False`. -/
theorem write_zeroed {j : Nat} (o : Int) (ho : o = (so : Int) + 128 + j) :
    writeBytes (zeroed bs so j) o.toNat (encode 8 0) = zeroed bs so (j + 1) := by
  apply ext!
  · simp [writeBytes_size]
  · intro p hp
    have hp' : p < bs.size := by simpa [writeBytes_size] using hp
    rw [writeBytes_get! _ _ _ _ (by simpa using hp'), zeroed_get! hp', zeroed_get! hp', encode8]
    simp only [List.length_cons, List.length_nil]
    by_cases h1 : p = so + 128 + j
    · rw [ite_pos (by omega), ite_pos (by omega), show p - o.toNat = 0 by omega]
      rfl
    · rw [ite_neg (by omega)]
      by_cases h2 : so + 128 ≤ p ∧ p < so + 128 + j
      · rw [ite_pos h2, ite_pos (by omega)]
      · rw [ite_neg h2, ite_neg (by omega)]

/-- Bytes the loop does not reach read as they were. -/
theorem readBytes_zeroed {j o n : Nat} (hn : o + n ≤ bs.size)
    (hout : so + 128 + j ≤ o) :
    readBytes (zeroed bs so j) o n = readBytes bs o n :=
  readBytes_congr _ _ _ _ (by simpa using hn) hn fun i _ => by
    rw [zeroed_get! (by omega), ite_neg (by omega)]

end views

/-! ## What the proof assumes -/

/-- What `prepare_new_block_refines` assumes of the call `prepare_new_block (s)` and the Oracle
state `S` the `EState` holds. -/
structure Hyps (m : Mem) (sb so : Nat) (os : Obj) (S : State) : Prop where
  /-- `s` points at byte `so`, a multiple of 8, of the live, writable object `os`, ... -/
  s_obj : m[sb]? = some os
  s_live : os.live = true
  s_writable : os.writable = true
  s_align : so % 8 = 0
  /-- ... which holds the struct's fields up to `blockNo`. -/
  s_size : so + 664 ≤ os.bytes.size
  /-- `blockNo` holds the Oracle's block number, ... -/
  blockNo_bytes : readBytes os.bytes (so + 660) 4 = encode 32 (BitVec.ofNat 32 S.blockNo)
  /-- ... and `blockNo++` does not overflow (`Int32`, `bzlib_private.h:250`). -/
  blockNo_lt : S.blockNo + 1 < 2 ^ 31

/-- The memory `m` with the `EState`'s six fields holding those of the Oracle state `T`; every
other byte, and every other object, unchanged. The call leaves
`after m sb so os S.prepareNewBlock` (`prepare_new_block_refines`). -/
def after (m : Mem) (sb so : Nat) (os : Obj) (T : State) : Mem :=
  m.set! sb { os with bytes := est os.bytes so T }

/-! ## The operations, on `cur` -/

section ops
variable {m : Mem} {sb so : Nat} {os : Obj} {S : State}

theorem cur_get (h : Hyps m sb so os S) (B : Array Byte) :
    (cur m sb os B)[sb]? = some { os with bytes := B } :=
  get?_set!_self (lt_size_of_get? h.s_obj) _

theorem cur_self (h : Hyps m sb so os S) : cur m sb os os.bytes = m :=
  set!_self h.s_obj

theorem gep_cur (h : Hyps m sb so os S) {B : Array Byte} (hB : B.size = os.bytes.size) {o : Int}
    {ds : List Int} (hin : inbounds os.bytes.size o ds = true) :
    (gep (.mem sb o) ds).run (cur m sb os B) = .ok (.mem sb (o + ds.sum), cur m sb os B) :=
  run_gep (cur_get h B) h.s_live (by simpa [hB] using hin)

theorem store_cur (h : Hyps m sb so os S) {B : Array Byte} (hB : B.size = os.bytes.size)
    {w : Nat} {v : BitVec w} {o : Int} {al : Nat} (h0 : 0 ≤ o) (hn : o + w / 8 ≤ os.bytes.size)
    (ha : o % al = 0) :
    (store (Bits.ofBitVec v) (.mem sb o) al).run (cur m sb os B) =
      .ok ((), cur m sb os (writeBytes B o.toNat (encode w v))) := by
  rw [run_store (cur_get h B) h.s_live h.s_writable h0 (by simpa [hB] using hn) ha]
  simp only [cur, set!_set!_self]

/-- `s->blockNo`, after the loop, from bytes that hold there what `os` held: the Oracle's block
number. -/
theorem load_blockNo (h : Hyps m sb so os S) {B : Array Byte} (hB : B.size = os.bytes.size)
    (hr : readBytes B (so + 660) 4 = readBytes os.bytes (so + 660) 4) :
    (load 32 (.mem sb ((so : Int) + 660)) 4).run (cur m sb os (zeroed B so 256)) =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 S.blockNo), cur m sb os (zeroed B so 256)) := by
  have := h.s_size
  have := h.s_align
  apply run_load (cur_get h (zeroed B so 256)) h.s_live (by omega) (by simp [hB]; omega) (by omega)
  rw [show ((so : Int) + 660).toNat = so + 660 by omega,
    readBytes_zeroed (by omega) (by omega), hr, h.blockNo_bytes, decode_encode32]

end ops

end Bzip2.Bridge.Fn.prepare_new_block
