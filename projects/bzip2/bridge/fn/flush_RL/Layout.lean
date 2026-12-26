import fn.add_pair_to_block.Spec
import fn.init_RL.Spec
import Bzip2.Oracle.Stream.Compress

/-!
# `flush_RL`: the `EState` and the block in memory, as the Oracle state sees them

`flush_RL (EState* s)` (`bzlib.c:251-256`) reads `state_in_ch` (offset 92), calls
`add_pair_to_block (s)` when it is below 256 (`bzlib.c:254`) and then `init_RL (s)`
(`bzlib.c:255`). Between them, the two calls write these fields of `*s`
(`bzlib_private.h:196-266`, offsets as in the IR):

| field | offset | written by |
|---|---|---|
| `block[nblock ..]` | (the bytes `block` points at) | `add_pair_to_block` |
| `UInt32 state_in_ch` | 92 | `init_RL` |
| `Int32 state_in_len` | 96 | `init_RL` |
| `Int32 nblock` | 108 | `add_pair_to_block` |
| `Bool inUse[256]` | 128 | `add_pair_to_block` |
| `UInt32 blockCRC` | 648 | `add_pair_to_block` |

The Oracle state is `Bzip2.Oracle.Stream.Compress.State`, of which `flush_RL` changes only `rl`
(`State.flushRL`), the `Blocks.State` that these six fields hold. This module gives:

* `estBytes bs so T`: the `EState`'s bytes `bs` with those five fields of `*s` holding the
  fields of the `Blocks.State` `T` (`nblock` its block's size, `inUse` its flags, `blockCRC` its
  CRC, `state_in_ch` its pending byte or 256 for none, `state_in_len` its length), every other
  byte as in `bs`;
* `after m sb so bk bo n0 T`: the memory `m` with the `EState` (object `sb`) so written, and the
  block's bytes `block[n0 ..]` (object `bk`, from byte `bo`) holding `T`'s block from position
  `n0` on, every other byte of every object as in `m`;
* `Hyps`: what the proof assumes of the call.
-/

namespace Bzip2.Bridge.Fn.flush_RL

open Bzip2.Bridge
open Bzip2.Oracle Bzip2.Oracle.Compress.Blocks

/-! ## The view -/

/-- What `state_in_ch` holds for the Oracle's pending byte: the byte, or 256 for none
(`Blocks.State.ch`'s doc, `bzlib.c:133`). -/
def chWord : Option UInt8 → BitVec 32
  | none => 256
  | some c => BitVec.ofNat 32 c.toNat

/-- The `EState`'s bytes `bs` (the struct at byte `so`) with `nblock`, `inUse[0 .. 255]` and
`blockCRC` holding `T`'s block size, flags and CRC (`add_pair_to_block.est`), and then
`state_in_ch` and `state_in_len` holding `chWord T.ch` and `T.len`, 32-bit little-endian; every
other byte as in `bs`. -/
def estBytes (bs : Array Byte) (so : Nat) (T : State) : Array Byte :=
  writeBytes (writeBytes (add_pair_to_block.est bs so (BitVec.ofNat 32 T.block.size)
      (fun i => T.inUse[i]!) T.crc.toBitVec) (so + 92) (encode 32 (chWord T.ch)))
    (so + 96) (encode 32 (BitVec.ofNat 32 T.len))

/-- The memory `m` with the `EState` (object `sb`, the struct at byte `so`) holding the
`Blocks.State` `T` (`estBytes`), and the block (object `bk`, `block[0]` at byte `bo`) holding
`T`'s block at the positions from `n0` on (`add_pair_to_block.blk`); every other byte of every
object as in `m`. -/
def after (m : Mem) (sb so bk bo n0 : Nat) (T : State) : Mem :=
  (m.modify sb fun os => { os with bytes := estBytes os.bytes so T }).modify bk
    fun ob => { ob with bytes := add_pair_to_block.blk ob.bytes bo n0 T.block.data.toList }

/-! ## The precondition -/

/-- No run is pending (`state_in_ch` holds 256), and the `EState`'s `nblock`, `blockCRC` and
`inUse[0 .. 255]` hold the block size, CRC and flags of the Oracle's `R`, as in
`add_pair_to_block.Hyps`. `flush_RL` reads none of these but `state_in_ch`; the others say that
the `EState` holds `R`, so that the memory after the call is `R.flushRL`'s. -/
structure Empty (os : Obj) (so : Nat) (R : State) : Prop where
  ch_bytes : readBytes os.bytes (so + 92) 4 = encode 32 (256 : BitVec 32)
  s_size : so + 652 ≤ os.bytes.size
  nblock_bytes : readBytes os.bytes (so + 108) 4 = encode 32 (BitVec.ofNat 32 R.block.size)
  crc_bytes : readBytes os.bytes (so + 648) 4 = encode 32 R.crc.toBitVec
  inUse_bytes : ∀ i < 256, os.bytes[so + 128 + i]! = .val (if R.inUse[i]! then 1 else 0)

/-- The preconditions of `flush_RL (s)`, for `s` at byte `so` of object `sb` (`os` in `m`),
`s->block` at byte `bo` of object `bk` (`ob` in `m`) and the Oracle state `S` the `EState`
holds:
* `init`: what `init_RL` needs (a live, writable object, `so` a multiple of 8, the bytes of
  `state_in_ch` and `state_in_len`);
* `pending`: when the Oracle has a run of `c` pending, what `add_pair_to_block` needs, with
  `S.rl` as its state (which includes that `state_in_ch` holds `c`);
* `empty`: when none is pending, `state_in_ch` holds 256 and the `EState` holds `S.rl`'s block
  size, CRC and flags (`Empty`). -/
structure Hyps (glob : String → Ptr) (m : Mem) (sb so bk bo : Nat) (os ob : Obj)
    (S : Stream.Compress.State) : Prop where
  init : init_RL.Hyps m sb so os
  pending : ∀ c, S.rl.ch = some c → add_pair_to_block.Hyps glob m sb so bk bo os ob S.rl c
  empty : S.rl.ch = none → Empty os so S.rl

/-! ## Lemmas about the view -/

/-- Four bytes read as `encode 32 v`, one at a time. -/
theorem get!_of_readBytes {bs : Array Byte} {o : Nat} {v : BitVec 32}
    (h : readBytes bs o 4 = encode 32 v) (hs : o + 4 ≤ bs.size) (j : Nat) (hj : j < 4) :
    bs[o + j]! = .val (v.extractLsb' (8 * j) 8) := by
  have e := congrArg (fun l => l[j]?) h
  simp only [readBytes, encode, List.getElem?_map, Nat.reduceDiv] at e
  rw [List.getElem?_range hj, Array.getElem?_toList, Array.getElem?_extract] at e
  simp only [Option.map_some, show j < min (o + 4) bs.size - o by omega, ↓reduceIte,
    Array.getElem?_eq_getElem (show o + j < bs.size by omega)] at e
  rw [getElem!_pos bs (o + j) (by omega)]
  exact Option.some.inj e

/-- Writing a `Blocks.State`'s block size, CRC and flags into an `EState` that holds them
changes nothing. -/
theorem est_self {os : Obj} {so : Nat} {R : State} (h : Empty os so R) :
    add_pair_to_block.est os.bytes so (BitVec.ofNat 32 R.block.size) (fun i => R.inUse[i]!)
      R.crc.toBitVec = os.bytes := by
  apply Array.ext (by simp)
  intro p hp _
  simp only [add_pair_to_block.est, Array.getElem_mapIdx, add_pair_to_block.estByte]
  have hs := h.s_size
  by_cases h1 : so + 108 ≤ p ∧ p < so + 112
  · simp only [h1, and_self, ↓reduceIte]
    have := get!_of_readBytes h.nblock_bytes (by omega) (p - (so + 108)) (by omega)
    rw [show so + 108 + (p - (so + 108)) = p by omega, getElem!_pos _ p (by omega)] at this
    exact this.symm
  simp only [h1, ↓reduceIte]
  by_cases h2 : so + 128 ≤ p ∧ p < so + 384
  · simp only [h2, and_self, ↓reduceIte]
    have := h.inUse_bytes (p - (so + 128)) (by omega)
    rw [show so + 128 + (p - (so + 128)) = p by omega, getElem!_pos _ p (by omega)] at this
    exact this.symm
  simp only [h2, ↓reduceIte]
  by_cases h3 : so + 648 ≤ p ∧ p < so + 652
  · simp only [h3, and_self, ↓reduceIte]
    have := get!_of_readBytes h.crc_bytes (by omega) (p - (so + 648)) (by omega)
    rw [show so + 648 + (p - (so + 648)) = p by omega, getElem!_pos _ p (by omega)] at this
    exact this.symm
  simp only [h3, ↓reduceIte]

/-- The block with no new bytes is as it was. -/
theorem blk_self (bs : Array Byte) (bo n0 : Nat) (d : List UInt8) (hd : d.length ≤ n0) :
    add_pair_to_block.blk bs bo n0 d = bs := by
  apply Array.ext (by simp [add_pair_to_block.blk])
  intro p hp _
  simp only [add_pair_to_block.blk, Array.getElem_mapIdx, add_pair_to_block.blkByte]
  simp only [show ¬(bo + n0 ≤ p ∧ p < bo + d.length) by omega, ↓reduceIte]

/-- `estBytes` for a state with no run pending and length 0 is `init_RL`'s `newBytes` on top of
`add_pair_to_block.est`. -/
theorem estBytes_none (bs : Array Byte) (so : Nat) (T : State) (hch : T.ch = none)
    (hlen : T.len = 0) :
    estBytes bs so T = init_RL.newBytes (add_pair_to_block.est bs so
      (BitVec.ofNat 32 T.block.size) (fun i => T.inUse[i]!) T.crc.toBitVec) so := by
  simp only [estBytes, init_RL.newBytes, hch, hlen, chWord]
  rfl

theorem modify_of_get? {m : Mem} {b : Nat} {o : Obj} (h : m[b]? = some o) (f : Obj → Obj) :
    m.modify b f = m.set! b (f o) := by
  apply Array.ext_getElem?
  intro j
  rw [Array.getElem?_modify, Array.set!, Array.getElem?_setIfInBounds]
  by_cases hj : b = j
  · subst hj
    have hlt := add_pair_to_block.lt_size_of_get? h
    rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at h
    simp [hlt, h]
  · simp [hj]

theorem modify_id {m : Mem} {b : Nat} (f : Obj → Obj) (hf : ∀ o, f o = o) : m.modify b f = m := by
  apply Array.ext_getElem?
  intro j
  rw [Array.getElem?_modify]
  split
  · cases m[j]? <;> simp [hf]
  · rfl

/-! ## The Oracle's `flushRL` on `rl` -/

section oracle
variable (S : Stream.Compress.State)

@[simp] theorem flushRL_ch : S.flushRL.rl.ch = none := rfl
@[simp] theorem flushRL_len : S.flushRL.rl.len = 0 := rfl
@[simp] theorem flushRL_block : S.flushRL.rl.block = (addPairToBlock S.rl).block := rfl
@[simp] theorem flushRL_crc : S.flushRL.rl.crc = (addPairToBlock S.rl).crc := rfl
@[simp] theorem flushRL_inUse : S.flushRL.rl.inUse = (addPairToBlock S.rl).inUse := rfl

/-- With no run pending, `addPairToBlock` changes nothing. -/
theorem addPairToBlock_none {R : State} (h : R.ch = none) : addPairToBlock R = R := by
  simp [addPairToBlock, h]

end oracle

end Bzip2.Bridge.Fn.flush_RL
