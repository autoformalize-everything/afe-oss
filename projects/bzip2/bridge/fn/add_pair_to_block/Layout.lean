import fn.add_pair_to_block.Mem
import Bzip2.Oracle.Compress.Blocks

/-!
# `add_pair_to_block`: the `EState` and the block in memory

`add_pair_to_block (EState* s)` (`bzlib.c:215-247`) reads and writes these fields of `*s`
(`bzlib_private.h:196-266`; the offsets are the IR's, `fn/add_pair_to_block/Lifted.lean`):

| field | offset | read | written |
|---|---|---|---|
| `UChar* block` | 64 | the pointer | the bytes `block[nblock ..]` |
| `UInt32 state_in_ch` | 92 | yes | no |
| `Int32 state_in_len` | 96 | yes | no |
| `Int32 nblock` | 108 | yes | yes |
| `Bool inUse[256]` | 128 | no | `inUse[state_in_ch]`, `inUse[state_in_len - 4]` |
| `UInt32 blockCRC` | 648 | yes | yes |

and the global `BZ2_crc32Table` (`bzlib_private.h:155`, `crctable.c`), which it only reads.

This module describes the memory during and after the call:

* `est bs so nb u crc`: the `EState`'s bytes `bs` (the struct at byte `so`), with `nblock`
  holding `nb`, the 256 `inUse` flags holding `u` (`True` as 1, `False` as 0, as
  `bzlib_private.h` defines them) and `blockCRC` holding `crc`, every other byte as in `bs`;
* `blk bs bo n0 d`: the block object's bytes `bs`, with the block from byte `bo` holding the
  bytes `d` at the positions `n0 ..< d.length`, every other byte as in `bs`;
* `cur`: the memory `m` with both objects so described;
* `Hyps`: what the proof assumes of the call, with the Oracle state `S` that the `EState` holds.

Then each operation the lifted code performs on these fields is stated as a rewrite of `cur`
without side conditions (`gep_s`, `load_len`, `store_crc`, ...), as round 0's proof does
(`RECIPES.md`, step 2).
-/

namespace Bzip2.Bridge.Fn.add_pair_to_block

open Bzip2.Bridge
open Bzip2.Oracle Bzip2.Oracle.Compress.Blocks

/-! ## The views -/

/-- Byte `p` of `est`: see `est`. -/
def estByte (so : Nat) (nb : BitVec 32) (u : Nat → Bool) (crc : BitVec 32) (p : Nat) (b : Byte) :
    Byte :=
  if so + 108 ≤ p ∧ p < so + 112 then .val (nb.extractLsb' (8 * (p - (so + 108))) 8)
  else if so + 128 ≤ p ∧ p < so + 384 then .val (if u (p - (so + 128)) then 1 else 0)
  else if so + 648 ≤ p ∧ p < so + 652 then .val (crc.extractLsb' (8 * (p - (so + 648))) 8)
  else b

/-- The `EState`'s bytes `bs` (the struct at byte `so`) with `nblock` (bytes
`so + 108 ..< so + 112`) holding `nb`, the flags `inUse[0 .. 255]` (bytes `so + 128 ..< so + 384`)
holding `u` (`True` as 1, `False` as 0) and `blockCRC` (bytes `so + 648 ..< so + 652`) holding
`crc`, little-endian; every other byte as in `bs`. -/
def est (bs : Array Byte) (so : Nat) (nb : BitVec 32) (u : Nat → Bool) (crc : BitVec 32) :
    Array Byte :=
  bs.mapIdx (estByte so nb u crc)

/-- Byte `p` of `blk`: see `blk`. -/
def blkByte (bo n0 : Nat) (d : List UInt8) (p : Nat) (b : Byte) : Byte :=
  if bo + n0 ≤ p ∧ p < bo + d.length then .val d[p - bo]!.toBitVec else b

/-- The block object's bytes `bs`, the block starting at byte `bo`, with `block[i]` holding
`d[i]` for `n0 ≤ i < d.length`; every other byte as in `bs`. -/
def blk (bs : Array Byte) (bo n0 : Nat) (d : List UInt8) : Array Byte :=
  bs.mapIdx (blkByte bo n0 d)

section views
variable {bs : Array Byte} {so : Nat} {nb : BitVec 32} {u : Nat → Bool} {crc : BitVec 32}

@[simp] theorem est_size : (est bs so nb u crc).size = bs.size := by simp [est]

theorem est_get! {p : Nat} (hp : p < bs.size) :
    (est bs so nb u crc)[p]! = estByte so nb u crc p bs[p]! := by
  rw [getElem!_pos _ p (by simpa using hp), getElem!_pos bs p hp]
  simp [est, Array.getElem_mapIdx]

theorem est_nb {k : Nat} (hk : k < 4) (hs : so + 652 ≤ bs.size) :
    (est bs so nb u crc)[so + 108 + k]! = .val (nb.extractLsb' (8 * k) 8) := by
  have := hs
  rw [est_get! (by omega), estByte, ite_pos (by omega), show so + 108 + k - (so + 108) = k by omega]

theorem est_u {i : Nat} (hi : i < 256) (hs : so + 652 ≤ bs.size) :
    (est bs so nb u crc)[so + 128 + i]! = .val (if u i then 1 else 0) := by
  have := hs
  rw [est_get! (by omega), estByte, ite_neg (by omega), ite_pos (by omega),
    show so + 128 + i - (so + 128) = i by omega]

theorem est_crc {k : Nat} (hk : k < 4) (hs : so + 652 ≤ bs.size) :
    (est bs so nb u crc)[so + 648 + k]! = .val (crc.extractLsb' (8 * k) 8) := by
  have := hs
  rw [est_get! (by omega), estByte, ite_neg (by omega), ite_neg (by omega), ite_pos (by omega),
    show so + 648 + k - (so + 648) = k by omega]

/-- Below `nblock`, the bytes are `bs`'s. -/
theorem est_low {p : Nat} (hp : p < so + 108) : (est bs so nb u crc)[p]! = bs[p]! := by
  by_cases hs : p < bs.size
  · rw [est_get! hs, estByte, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega)]
  · rw [getElem!_neg _ p (by simpa using hs), getElem!_neg bs p hs]

theorem readBytes_est_nb (hs : so + 652 ≤ bs.size) :
    readBytes (est bs so nb u crc) (so + 108) 4 = encode 32 nb :=
  (readBytes_four_eq _ _ _ (by simp; omega)).mpr fun _ hk => est_nb hk hs

theorem readBytes_est_crc (hs : so + 652 ≤ bs.size) :
    readBytes (est bs so nb u crc) (so + 648) 4 = encode 32 crc :=
  (readBytes_four_eq _ _ _ (by simp; omega)).mpr fun _ hk => est_crc hk hs

theorem readBytes_est_low {p n : Nat} (hp : p + n ≤ so + 108) (hs : so + 652 ≤ bs.size) :
    readBytes (est bs so nb u crc) p n = readBytes bs p n :=
  readBytes_congr _ _ _ _ (by have := hs; simp; omega) (by omega) fun i _ => est_low (by omega)

theorem write_est_nb (v : BitVec 32) :
    writeBytes (est bs so nb u crc) (so + 108) (encode 32 v) = est bs so v u crc := by
  apply ext!
  · simp [writeBytes_size]
  · intro p hp
    have hp' : p < bs.size := by simpa [writeBytes_size] using hp
    rw [writeBytes_get! _ _ _ _ (by simpa using hp'), est_get! hp', est_get! hp', encode32_length]
    by_cases h1 : so + 108 ≤ p ∧ p < so + 112
    · rw [ite_pos (by omega), estByte, ite_pos h1, encode32_get! _ _ (by omega)]
    · rw [ite_neg (by omega), estByte, estByte, ite_neg h1, ite_neg h1]

theorem write_est_crc (v : BitVec 32) :
    writeBytes (est bs so nb u crc) (so + 648) (encode 32 v) = est bs so nb u v := by
  apply ext!
  · simp [writeBytes_size]
  · intro p hp
    have hp' : p < bs.size := by simpa [writeBytes_size] using hp
    rw [writeBytes_get! _ _ _ _ (by simpa using hp'), est_get! hp', est_get! hp', encode32_length]
    by_cases h1 : so + 648 ≤ p ∧ p < so + 652
    · rw [ite_pos (by omega), estByte, ite_neg (by omega), ite_neg (by omega),
        ite_pos h1, encode32_get! _ _ (by omega)]
    · rw [ite_neg (by omega), estByte, estByte, ite_neg h1, ite_neg h1]

theorem write_est_u {i : Nat} (hi : i < 256) :
    writeBytes (est bs so nb u crc) (so + 128 + i) [.val 1] =
      est bs so nb (fun j => j == i || u j) crc := by
  apply ext!
  · simp [writeBytes_size]
  · intro p hp
    have hp' : p < bs.size := by simpa [writeBytes_size] using hp
    rw [writeBytes_get! _ _ _ _ (by simpa using hp'), est_get! hp', est_get! hp']
    simp only [List.length_cons, List.length_nil]
    by_cases h1 : p = so + 128 + i
    · rw [h1, ite_pos (by omega), estByte, ite_neg (by omega), ite_pos (by omega), Nat.sub_self,
        show so + 128 + i - (so + 128) = i by omega]
      simp
    · rw [ite_neg (by omega), estByte, estByte]
      by_cases h2 : so + 128 ≤ p ∧ p < so + 384
      · have hne : (p - (so + 128) == i) = false := by simp; omega
        simp only [hne, Bool.false_or]
      · rw [ite_neg h2, ite_neg h2]

/-- `est` depends only on the 256 flags. -/
theorem est_congr_u {u' : Nat → Bool} (h : ∀ i < 256, u i = u' i) :
    est bs so nb u crc = est bs so nb u' crc := by
  apply ext!
  · simp
  · intro p hp
    have hp' : p < bs.size := by simpa using hp
    rw [est_get! hp', est_get! hp', estByte, estByte]
    by_cases h2 : so + 128 ≤ p ∧ p < so + 384
    · rw [h _ (by omega)]
    · rw [ite_neg h2, ite_neg h2]

/-- Bytes that already hold the fields: `est` changes nothing. -/
theorem est_self (hs : so + 652 ≤ bs.size) (hnb : readBytes bs (so + 108) 4 = encode 32 nb)
    (hu : ∀ i < 256, bs[so + 128 + i]! = .val (if u i then 1 else 0))
    (hcrc : readBytes bs (so + 648) 4 = encode 32 crc) : est bs so nb u crc = bs := by
  have hnb' := (readBytes_four_eq _ _ _ (by omega)).mp hnb
  have hcrc' := (readBytes_four_eq _ _ _ (by omega)).mp hcrc
  apply ext!
  · simp
  · intro p hp
    have hp' : p < bs.size := by simpa using hp
    rw [est_get! hp', estByte]
    by_cases h1 : so + 108 ≤ p ∧ p < so + 112
    · rw [ite_pos h1, ← hnb' (p - (so + 108)) (by omega), show so + 108 + (p - (so + 108)) = p by
        omega]
    · rw [ite_neg h1]
      by_cases h2 : so + 128 ≤ p ∧ p < so + 384
      · rw [ite_pos h2, ← hu (p - (so + 128)) (by omega),
          show so + 128 + (p - (so + 128)) = p by omega]
      · rw [ite_neg h2]
        by_cases h3 : so + 648 ≤ p ∧ p < so + 652
        · rw [ite_pos h3, ← hcrc' (p - (so + 648)) (by omega),
            show so + 648 + (p - (so + 648)) = p by omega]
        · rw [ite_neg h3]

end views

section block
variable {bs : Array Byte} {bo n0 : Nat} {d : List UInt8}

@[simp] theorem blk_size : (blk bs bo n0 d).size = bs.size := by simp [blk]

theorem blk_get! {p : Nat} (hp : p < bs.size) :
    (blk bs bo n0 d)[p]! = blkByte bo n0 d p bs[p]! := by
  rw [getElem!_pos _ p (by simpa using hp), getElem!_pos bs p hp]
  simp [blk, Array.getElem_mapIdx]

/-- No byte past `n0` yet: `blk` changes nothing. -/
theorem blk_self (h : d.length ≤ n0) : blk bs bo n0 d = bs := by
  apply ext!
  · simp
  · intro p hp
    have hp' : p < bs.size := by simpa using hp
    rw [blk_get! hp', blkByte, ite_neg (by omega)]

/-- Storing the byte `x` at `block[d.length]` appends it to `d`. -/
theorem write_blk (x : UInt8) (hn : n0 ≤ d.length) :
    writeBytes (blk bs bo n0 d) (bo + d.length) [.val x.toBitVec] = blk bs bo n0 (d ++ [x]) := by
  apply ext!
  · simp [writeBytes_size]
  · intro p hp
    have hp' : p < bs.size := by simpa [writeBytes_size] using hp
    have hl : (d ++ [x]).length = d.length + 1 := by simp
    rw [writeBytes_get! _ _ _ _ (by simpa using hp'), blk_get! hp', blk_get! hp']
    simp only [List.length_cons, List.length_nil]
    by_cases h1 : p = bo + d.length
    · subst h1
      rw [ite_pos (by omega), blkByte, ite_pos (by omega), Nat.sub_self,
        show bo + d.length - bo = d.length by omega]
      simp
    · rw [ite_neg (by omega), blkByte, blkByte]
      by_cases h2 : bo + n0 ≤ p ∧ p < bo + d.length
      · rw [ite_pos h2, ite_pos (by omega)]
        congr 2
        rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
          List.getElem?_append_left (by omega)]
      · rw [ite_neg h2, ite_neg (by omega)]

end block

/-! ## What the proof assumes -/

/-- How many bytes `add_pair_to_block` appends to the block for a run of `len` bytes: the run
itself if `len ≤ 3`, else four bytes and the count byte (`bzlib.c:224-246`). -/
def runBytes (len : Nat) : Nat := if len ≤ 3 then len else 5

/-- `BZ2_crc32Table` (`bzlib_private.h:155`, `crctable.c`), as the function reads it: at
`glob "BZ2_crc32Table"`, byte `tof` (a multiple of 4) of the live object `tb`, which is not the
`EState`'s object `sb`, the 256 entries of the Oracle's table `Crc.table`, little-endian.
The library's own global meets it: `table_of_obj` (`CrcTable.lean`) proves it for the object
`Global.obj` makes of `Globals.BZ2_crc32Table`, at the address `globalAddr Globals.all` gives. -/
structure Table (glob : String → Ptr) (m : Mem) (sb tb tof : Nat) (ot : Obj) : Prop where
  glob_eq : glob "BZ2_crc32Table" = .mem tb tof
  obj : m[tb]? = some ot
  live : ot.live = true
  ne : tb ≠ sb
  align : tof % 4 = 0
  size : tof + 1024 ≤ ot.bytes.size
  entries : ∀ i < 256, readBytes ot.bytes (tof + 4 * i) 4 = encode 32 (Crc.table[i]!).toBitVec

/-- The preconditions of `add_pair_to_block (s)`, for `s` at byte `so` of object `sb` (`os` in
`m`), `s->block` at byte `bo` of object `bk` (`ob` in `m`), and the Oracle state `S` (the
compressor's input state, `Blocks.State`) that the `EState` holds, with the run of `c` pending.
The callers meet each one (`flush_RL`, `bzlib.c:254`; `ADD_CHAR_TO_BLOCK`, `bzlib.c:277`; the
results record says how). -/
structure Hyps (glob : String → Ptr) (m : Mem) (sb so bk bo : Nat) (os ob : Obj) (S : State)
    (c : UInt8) : Prop where
  /-- `s` points at byte `so`, a multiple of 8, of the live, writable object `os`, ... -/
  s_obj : m[sb]? = some os
  s_live : os.live = true
  s_writable : os.writable = true
  s_align : so % 8 = 0
  /-- ... which holds the struct's fields up to `blockCRC`. -/
  s_size : so + 652 ≤ os.bytes.size
  /-- A run is pending (the callers' test `state_in_ch < 256`): `state_in_ch` holds `c`, ... -/
  ch_eq : S.ch = some c
  ch_bytes : readBytes os.bytes (so + 92) 4 = encode 32 (BitVec.ofNat 32 c.toNat)
  /-- ... and `state_in_len` holds its length, from 1 to 255. -/
  len_bytes : readBytes os.bytes (so + 96) 4 = encode 32 (BitVec.ofNat 32 S.len)
  len_pos : 1 ≤ S.len
  len_le : S.len ≤ 255
  /-- `nblock` holds the block's size, `blockCRC` its CRC so far, ... -/
  nblock_bytes : readBytes os.bytes (so + 108) 4 = encode 32 (BitVec.ofNat 32 S.block.size)
  crc_bytes : readBytes os.bytes (so + 648) 4 = encode 32 S.crc.toBitVec
  /-- ... and `inUse` its 256 flags, as 0 and 1. -/
  inUse_size : S.inUse.size = 256
  inUse_bytes : ∀ i < 256, os.bytes[so + 128 + i]! = .val (if S.inUse[i]! then 1 else 0)
  /-- `block` points at byte `bo` of the live, writable object `ob`, not `s`'s, ... -/
  block_ptr : readBytes os.bytes (so + 64) 8 = encodePtr (.mem bk bo)
  b_obj : m[bk]? = some ob
  b_live : ob.live = true
  b_writable : ob.writable = true
  b_ne : bk ≠ sb
  /-- ... with room for the bytes the call appends; `nblock` stays below `2 ^ 31`. -/
  b_room : bo + S.block.size + runBytes S.len ≤ ob.bytes.size
  nblock_lt : S.block.size + runBytes S.len < 2 ^ 31
  /-- `BZ2_crc32Table` holds the CRC table. -/
  table : ∃ tb tof ot, Table glob m sb tb tof ot

/-- The memory during the call: `m` with the `EState` (struct at byte `so` of object `sb`)
holding `nb`, `u` and `crc` in `nblock`, `inUse` and `blockCRC` (`est`), and the block's object
`bk` holding the bytes `D`. -/
def cur (m : Mem) (sb so : Nat) (os : Obj) (bk : Nat) (ob : Obj) (nb : BitVec 32) (u : Nat → Bool)
    (crc : BitVec 32) (D : Array Byte) : Mem :=
  (m.set! sb { os with bytes := est os.bytes so nb u crc }).set! bk { ob with bytes := D }

theorem lt_size_of_get? {α : Type} {a : Array α} {i : Nat} {x : α} (h : a[i]? = some x) :
    i < a.size := by
  rcases Nat.lt_or_ge i a.size with h' | h'
  · exact h'
  · simp [Array.getElem?_eq_none h'] at h

/-! ## The operations, on `cur` -/

section ops
variable {glob : String → Ptr} {m : Mem} {sb so bk bo : Nat} {os ob : Obj} {S : State}
  {c : UInt8}

theorem cur_sb (h : Hyps glob m sb so bk bo os ob S c) (nb : BitVec 32) (u : Nat → Bool)
    (crc : BitVec 32) (D : Array Byte) :
    (cur m sb so os bk ob nb u crc D)[sb]? =
      some { os with bytes := est os.bytes so nb u crc } := by
  have := lt_size_of_get? h.s_obj
  simp [cur, Array.set!, h.b_ne, this]

theorem cur_bb (h : Hyps glob m sb so bk bo os ob S c) (nb : BitVec 32) (u : Nat → Bool)
    (crc : BitVec 32) (D : Array Byte) :
    (cur m sb so os bk ob nb u crc D)[bk]? = some { ob with bytes := D } := by
  have := lt_size_of_get? h.b_obj
  simp [cur, Array.set!, this]

/-- The table's object, while the block's bytes are as in `m`. -/
theorem cur_tb (h : Hyps glob m sb so bk bo os ob S c) {tb tof : Nat} {ot : Obj}
    (ht : Table glob m sb tb tof ot) (nb : BitVec 32) (u : Nat → Bool) (crc : BitVec 32) :
    (cur m sb so os bk ob nb u crc ob.bytes)[tb]? = some ot := by
  by_cases hb : tb = bk
  · subst hb
    rw [cur_bb h]
    have := ht.obj
    rw [h.b_obj] at this
    rw [← Option.some.inj this]
  · have := ht.ne
    simp only [cur, Array.set!, Array.getElem?_setIfInBounds_ne (Ne.symm hb),
      Array.getElem?_setIfInBounds_ne (Ne.symm this)]
    exact ht.obj

theorem cur_set_sb (h : Hyps glob m sb so bk bo os ob S c) (nb : BitVec 32) (u : Nat → Bool)
    (crc : BitVec 32) (D : Array Byte) (o : Obj) (B : Array Byte)
    (ho : o = { os with bytes := B }) :
    (cur m sb so os bk ob nb u crc D).set! sb o =
      (m.set! sb { os with bytes := B }).set! bk { ob with bytes := D } := by
  subst ho
  have hne := h.b_ne
  apply Array.ext_getElem?
  intro i
  simp only [cur, Array.set!, Array.getElem?_setIfInBounds, Array.size_setIfInBounds]
  split_ifs <;> simp_all

theorem cur_set_bb (nb : BitVec 32) (u : Nat → Bool) (crc : BitVec 32) (D : Array Byte) (o : Obj)
    (D' : Array Byte) (ho : o = { ob with bytes := D' }) :
    (cur m sb so os bk ob nb u crc D).set! bk o = cur m sb so os bk ob nb u crc D' := by
  subst ho
  simp [cur, Array.set!]

variable (E : Env)

/-! ### `getelementptr` on the `EState` -/

theorem gep_s (h : Hyps glob m sb so bk bo os ob S c) (d : Int) (h0 : 0 ≤ d) (hd : d ≤ 652)
    (nb : BitVec 32) (u : Nat → Bool) (crc : BitVec 32) (D : Array Byte) :
    (gep (.mem sb so) [d]).run (cur m sb so os bk ob nb u crc D) =
      .ok (.mem sb (so + d), cur m sb so os bk ob nb u crc D) := by
  have := h.s_size
  rw [run_gep (cur_sb h nb u crc D) h.s_live (by simp [inbounds]; omega)]
  simp

/-! ### Loads and stores of the `EState`'s fields -/

/-- `s->state_in_ch`. -/
theorem load_ch (h : Hyps glob m sb so bk bo os ob S c) (nb : BitVec 32) (u : Nat → Bool)
    (crc : BitVec 32) (D : Array Byte) :
    (load 32 (.mem sb (so + 92)) 4).run (cur m sb so os bk ob nb u crc D) =
      .ok (BitVec.ofNat 32 c.toNat, cur m sb so os bk ob nb u crc D) := by
  have := h.s_size
  have := h.s_align
  apply run_load (cur_sb h nb u crc D) h.s_live (by omega) (by simp; omega) (by omega)
  rw [show ((so : Int) + 92).toNat = so + 92 by omega, readBytes_est_low (by omega) h.s_size,
    h.ch_bytes, decode_encode32]

/-- `s->state_in_len`. -/
theorem load_len (h : Hyps glob m sb so bk bo os ob S c) (nb : BitVec 32) (u : Nat → Bool)
    (crc : BitVec 32) (D : Array Byte) :
    (load 32 (.mem sb (so + 96)) 8).run (cur m sb so os bk ob nb u crc D) =
      .ok (BitVec.ofNat 32 S.len, cur m sb so os bk ob nb u crc D) := by
  have := h.s_size
  have := h.s_align
  apply run_load (cur_sb h nb u crc D) h.s_live (by omega) (by simp; omega) (by omega)
  rw [show ((so : Int) + 96).toNat = so + 96 by omega, readBytes_est_low (by omega) h.s_size,
    h.len_bytes, decode_encode32]

/-- `s->nblock`. -/
theorem load_nb (h : Hyps glob m sb so bk bo os ob S c) (nb : BitVec 32) (u : Nat → Bool)
    (crc : BitVec 32) (D : Array Byte) :
    (load 32 (.mem sb (so + 108)) 4).run (cur m sb so os bk ob nb u crc D) =
      .ok (nb, cur m sb so os bk ob nb u crc D) := by
  have := h.s_size
  have := h.s_align
  apply run_load (cur_sb h nb u crc D) h.s_live (by omega) (by simp; omega) (by omega)
  rw [show ((so : Int) + 108).toNat = so + 108 by omega, readBytes_est_nb h.s_size,
    decode_encode32]

/-- `s->blockCRC`. -/
theorem load_crc (h : Hyps glob m sb so bk bo os ob S c) (nb : BitVec 32) (u : Nat → Bool)
    (crc : BitVec 32) (D : Array Byte) :
    (load 32 (.mem sb (so + 648)) 8).run (cur m sb so os bk ob nb u crc D) =
      .ok (crc, cur m sb so os bk ob nb u crc D) := by
  have := h.s_size
  have := h.s_align
  apply run_load (cur_sb h nb u crc D) h.s_live (by omega) (by simp; omega) (by omega)
  rw [show ((so : Int) + 648).toNat = so + 648 by omega, readBytes_est_crc h.s_size,
    decode_encode32]

/-- `s->block`. -/
theorem loadPtr_block (h : Hyps glob m sb so bk bo os ob S c) (nb : BitVec 32) (u : Nat → Bool)
    (crc : BitVec 32) (D : Array Byte) :
    (loadPtr (.mem sb (so + 64)) 8).run (cur m sb so os bk ob nb u crc D) =
      .ok (.mem bk bo, cur m sb so os bk ob nb u crc D) := by
  have := h.s_size
  have := h.s_align
  apply run_loadPtr (cur_sb h nb u crc D) h.s_live (by omega) (by simp; omega) (by omega)
  rw [show ((so : Int) + 64).toNat = so + 64 by omega, readBytes_est_low (by omega) h.s_size,
    h.block_ptr, decodePtr_encodePtr]

/-- `s->blockCRC = v`. -/
theorem store_crc (h : Hyps glob m sb so bk bo os ob S c) (nb : BitVec 32) (u : Nat → Bool)
    (crc : BitVec 32) (D : Array Byte) (v : BitVec 32) :
    (store (Bits.ofBitVec v) (.mem sb (so + 648)) 8).run (cur m sb so os bk ob nb u crc D) =
      .ok ((), cur m sb so os bk ob nb u v D) := by
  have := h.s_size
  have := h.s_align
  rw [run_store (cur_sb h nb u crc D) h.s_live h.s_writable (by omega) (by simp; omega)
    (by omega), cur_set_sb h nb u crc D _ (est os.bytes so nb u v)]
  · rfl
  · simp only [show ((so : Int) + 648).toNat = so + 648 by omega, write_est_crc]

/-- `s->nblock = v`. -/
theorem store_nb (h : Hyps glob m sb so bk bo os ob S c) (nb : BitVec 32) (u : Nat → Bool)
    (crc : BitVec 32) (D : Array Byte) (v : BitVec 32) :
    (store (Bits.ofBitVec v) (.mem sb (so + 108)) 4).run (cur m sb so os bk ob nb u crc D) =
      .ok ((), cur m sb so os bk ob v u crc D) := by
  have := h.s_size
  have := h.s_align
  rw [run_store (cur_sb h nb u crc D) h.s_live h.s_writable (by omega) (by simp; omega)
    (by omega), cur_set_sb h nb u crc D _ (est os.bytes so v u crc)]
  · rfl
  · simp only [show ((so : Int) + 108).toNat = so + 108 by omega, write_est_nb]

/-- `&s->inUse[i]`. -/
theorem gep_u (h : Hyps glob m sb so bk bo os ob S c) (i : Nat) (hi : i < 256) (nb : BitVec 32)
    (u : Nat → Bool) (crc : BitVec 32) (D : Array Byte) :
    (gep (.mem sb (so + 128)) [(i : Int)]).run (cur m sb so os bk ob nb u crc D) =
      .ok (.mem sb (so + 128 + i), cur m sb so os bk ob nb u crc D) := by
  have := h.s_size
  rw [run_gep (cur_sb h nb u crc D) h.s_live (by simp [inbounds]; omega)]
  simp

/-- `s->inUse[i] = True`. -/
theorem store_u (h : Hyps glob m sb so bk bo os ob S c) (i : Nat) (hi : i < 256) (nb : BitVec 32)
    (u : Nat → Bool) (crc : BitVec 32) (D : Array Byte) :
    (store (Bits.ofBitVec (1 : BitVec 8)) (.mem sb (so + 128 + i)) 1).run
        (cur m sb so os bk ob nb u crc D) =
      .ok ((), cur m sb so os bk ob nb (fun j => j == i || u j) crc D) := by
  have := h.s_size
  rw [run_store (cur_sb h nb u crc D) h.s_live h.s_writable (by omega) (by simp; omega)
    (by omega), cur_set_sb h nb u crc D _ (est os.bytes so nb (fun j => j == i || u j) crc)]
  · rfl
  · simp only [show ((so : Int) + 128 + i).toNat = so + 128 + i by omega, encode8,
      write_est_u hi]

/-! ### The block -/

/-- `&s->block[n]`. -/
theorem gep_blk (h : Hyps glob m sb so bk bo os ob S c) (n : Nat)
    (hn : n ≤ S.block.size + runBytes S.len) (nb : BitVec 32) (u : Nat → Bool) (crc : BitVec 32)
    (d : List UInt8) :
    (gep (.mem bk bo) [((BitVec.ofNat 32 n).signExtend 64).toInt]).run
        (cur m sb so os bk ob nb u crc (blk ob.bytes bo S.block.size d)) =
      .ok (.mem bk (bo + n), cur m sb so os bk ob nb u crc (blk ob.bytes bo S.block.size d)) := by
  have := h.b_room
  have := h.nblock_lt
  rw [run_gep (cur_bb h nb u crc (blk ob.bytes bo S.block.size d)) h.b_live
    (by simp [inbounds, toInt_signExtend_ofNat32 n (by omega)]; omega)]
  simp [toInt_signExtend_ofNat32 n (by omega)]

/-- `s->block[n] = x`, where `n = d.length`: `x` is appended to the block. -/
theorem store_blk (h : Hyps glob m sb so bk bo os ob S c) (n : Nat) (d : List UInt8)
    (hd : d.length = n) (hn : S.block.size ≤ n) (hn' : n < S.block.size + runBytes S.len)
    (x : UInt8) (nb : BitVec 32) (u : Nat → Bool) (crc : BitVec 32) :
    (store (Bits.ofBitVec x.toBitVec) (.mem bk (bo + n)) 1).run
        (cur m sb so os bk ob nb u crc (blk ob.bytes bo S.block.size d)) =
      .ok ((), cur m sb so os bk ob nb u crc (blk ob.bytes bo S.block.size (d ++ [x]))) := by
  have := h.b_room
  rw [run_store (cur_bb h nb u crc (blk ob.bytes bo S.block.size d)) h.b_live h.b_writable
    (by omega) (by simp; omega)
    (by omega), cur_set_bb nb u crc _ _ (blk ob.bytes bo S.block.size (d ++ [x]))]
  simp only [show ((bo : Int) + n).toNat = bo + d.length by omega, encode8,
    write_blk x (show S.block.size ≤ d.length by omega)]

/-! ### `BZ2_crc32Table` -/

/-- `&BZ2_crc32Table[i]`. -/
theorem gep_table {tb tof : Nat} {ot : Obj} (ht : Table glob m sb tb tof ot) (v : BitVec 32)
    (hv : v.toNat < 256) (X : Mem) (hX : X[tb]? = some ot) :
    (gep (glob "BZ2_crc32Table") [(v.setWidth 64).toInt * 4]).run X =
      .ok (.mem tb ((tof + 4 * v.toNat : Nat) : Int), X) := by
  have := ht.size
  have hi : (v.setWidth 64).toInt = (v.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega)]
    split <;> omega
  rw [ht.glob_eq, run_gep hX ht.live (by simp [inbounds, hi]; omega)]
  simp [hi]
  omega

/-- `BZ2_crc32Table[i]`: the Oracle's table entry. -/
theorem load_table {tb tof : Nat} {ot : Obj} (ht : Table glob m sb tb tof ot) (i : Nat)
    (hi : i < 256) (X : Mem) (hX : X[tb]? = some ot) :
    (load 32 (.mem tb ((tof + 4 * i : Nat) : Int)) 4).run X =
      .ok ((Crc.table[i]!).toBitVec, X) := by
  have := ht.size
  have := ht.align
  apply run_load hX ht.live (by omega) (by simp; omega) (by omega)
  rw [show ((tof + 4 * i : Nat) : Int).toNat = tof + 4 * i by omega, ht.entries i hi,
    decode_encode32]

end ops

end Bzip2.Bridge.Fn.add_pair_to_block
