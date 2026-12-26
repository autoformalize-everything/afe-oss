import fn.add_pair_to_block.Spec
import fn.copy_input_until_stop.Lifted

/-!
# `copy_input_until_stop`: the memory during a call

`copy_input_until_stop (EState* s)` (`bzlib.c:288-329`), with the macro `ADD_CHAR_TO_BLOCK`
(`bzlib.c:260-284`), uses these fields. The offsets are the lifted IR's (`Lifted.lean`); the
structs are `bzlib_private.h:196-266` and `bzlib.h:57-75`.

| field | offset | read | written |
|---|---|---|---|
| `s->strm` | 0 | yes | no |
| `s->mode` | 8 | yes | no |
| `s->avail_in_expect` | 16 | unless running | unless running |
| `s->block` | 64 | yes | the bytes `block[nblock ..]` |
| `s->state_in_ch`, `s->state_in_len` | 92, 96 | yes | yes |
| `s->nblock` | 108 | yes | yes |
| `s->nblockMAX` | 112 | yes | no |
| `s->inUse[256]` | 128 | no | yes |
| `s->blockCRC` | 648 | yes | yes |
| `strm->next_in`, `strm->avail_in` | 0, 8 | yes | yes |
| `strm->total_in_lo32`, `strm->total_in_hi32` | 12, 16 | yes | yes |

* `Lay`: the objects and offsets. `Vals`: the values of the written fields.
* `cur m L V`: the memory `m` with the values `V` in place, every other byte as in `m`. `nblock`,
  `inUse`, `blockCRC` and the block's bytes are written with `add_pair_to_block`'s `est` and `blk`,
  so that its `Spec` applies to `cur` as it is.
* `Wf`: what the operations need of the objects. Each operation of the lifted code is then a
  rewrite of `cur`.

The general byte lemmas at the top belong in `Bzip2/Bridge/Proofs/`.
-/

namespace Bzip2.Bridge.Fn.copy_input_until_stop

open Bzip2.Bridge
open Bzip2.Bridge.Fn.add_pair_to_block (writeBytes_size writeBytes_get! readBytes_congr
  encode8 encode32_length decode_encode32 decodePtr_encodePtr est blk est_size blk_size est_get!
  blk_get! estByte blkByte est_low readBytes_est_nb readBytes_est_crc readBytes_est_low
  write_est_nb write_est_crc write_est_u write_blk lt_size_of_get? Table)

/-! ## Bytes -/

theorem encodePtr_length (p : Ptr) : (encodePtr p).length = 8 := by simp [encodePtr]

/-- A load that shares no byte with a store reads what was there. -/
theorem read_write_ne {a : Array Byte} {o o' n : Nat} {w : List Byte} (hs : o' + n ≤ a.size)
    (h : o' + n ≤ o ∨ o + w.length ≤ o') :
    readBytes (writeBytes a o w) o' n = readBytes a o' n :=
  readBytes_congr _ _ _ _ (by rw [writeBytes_size]; exact hs) hs fun i hi => by
    rw [writeBytes_get! _ _ _ _ (by omega), ite_neg (by omega)]

/-- A load of what was stored. -/
theorem read_write_eq {a : Array Byte} {o n : Nat} {w : List Byte} (hn : w.length = n)
    (hs : o + n ≤ a.size) : readBytes (writeBytes a o w) o n = w := by
  subst hn
  rw [add_pair_to_block.readBytes_eq _ _ _ (by rw [writeBytes_size]; exact hs)]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range, writeBytes_get! _ _ _ _ (by omega),
      ite_pos (by omega), Nat.add_sub_cancel_left, getElem!_pos w i h2]

theorem write_comm {a : Array Byte} {o o' : Nat} {w w' : List Byte}
    (h : o + w.length ≤ o' ∨ o' + w'.length ≤ o) :
    writeBytes (writeBytes a o w) o' w' = writeBytes (writeBytes a o' w') o w := by
  apply ext!
  · simp [writeBytes_size]
  · intro p hp
    have hp' : p < a.size := by simpa [writeBytes_size] using hp
    rw [writeBytes_get! _ _ _ _ (by rwa [writeBytes_size]), writeBytes_get! _ _ _ _ hp',
      writeBytes_get! _ _ _ _ (by rwa [writeBytes_size]), writeBytes_get! _ _ _ _ hp']
    split_ifs <;> first | rfl | (exfalso; omega)

theorem write_over {a : Array Byte} {o : Nat} {w w' : List Byte} (h : w.length = w'.length) :
    writeBytes (writeBytes a o w) o w' = writeBytes a o w' := by
  apply ext!
  · simp [writeBytes_size]
  · intro p hp
    have hp' : p < a.size := by simpa [writeBytes_size] using hp
    rw [writeBytes_get! _ _ _ _ (by rwa [writeBytes_size]), writeBytes_get! _ _ _ _ hp',
      writeBytes_get! _ _ _ _ hp']
    split_ifs <;> first | rfl | (exfalso; omega)

/-- Storing what is there changes nothing. -/
theorem write_self {a : Array Byte} {o n : Nat} {w : List Byte} (hs : o + n ≤ a.size)
    (h : readBytes a o n = w) : writeBytes a o w = a := by
  have hl : w.length = n := by rw [← h, readBytes_length _ _ _ hs]
  apply ext!
  · simp [writeBytes_size]
  · intro p hp
    have hp' : p < a.size := by simpa [writeBytes_size] using hp
    rw [writeBytes_get! _ _ _ _ hp']
    split_ifs with h1
    · rw [← h, add_pair_to_block.readBytes_eq _ _ _ hs, getElem!_pos _ (p - o) (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range, show o + (p - o) = p by omega]
    · rfl

section est
variable {bs : Array Byte} {so : Nat} {nb : BitVec 32} {u : Nat → Bool} {crc : BitVec 32}

/-- A store below `nblock` goes under `est`. -/
theorem write_est_low {o : Nat} {w : List Byte} (h : o + w.length ≤ so + 108) :
    writeBytes (est bs so nb u crc) o w = est (writeBytes bs o w) so nb u crc := by
  apply ext!
  · simp [writeBytes_size]
  · intro p hp
    have hp' : p < bs.size := by simpa [writeBytes_size] using hp
    rw [writeBytes_get! _ _ _ _ (by simpa using hp'), est_get! hp',
      est_get! (by rwa [writeBytes_size]), writeBytes_get! _ _ _ _ hp']
    unfold estByte
    split_ifs <;> first | rfl | (exfalso; omega)

theorem est_est {nb' : BitVec 32} {u' : Nat → Bool} {crc' : BitVec 32} :
    est (est bs so nb u crc) so nb' u' crc' = est bs so nb' u' crc' := by
  apply ext!
  · simp
  · intro p hp
    have hp' : p < bs.size := by simpa using hp
    rw [est_get! (by simpa using hp'), est_get! hp', est_get! hp']
    unfold estByte
    split_ifs <;> rfl

/-- `nblockMAX`, between `nblock` and `inUse`, is as it was. -/
theorem read_est_lim (hs : so + 652 ≤ bs.size) :
    readBytes (est bs so nb u crc) (so + 112) 4 = readBytes bs (so + 112) 4 :=
  readBytes_congr _ _ _ _ (by simp; omega) (by omega) fun i hi => by
    rw [est_get! (by omega), estByte, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega)]

end est

/-- Appending to the block twice is appending once. -/
theorem blk_blk {bs : Array Byte} {bo n0 : Nat} {d e : List UInt8} (h : n0 ≤ d.length) :
    blk (blk bs bo n0 d) bo d.length (d ++ e) = blk bs bo n0 (d ++ e) := by
  apply ext!
  · simp
  · intro p hp
    have hp' : p < bs.size := by simpa using hp
    rw [blk_get! (by simpa using hp'), blk_get! hp', blk_get! hp']
    unfold blkByte
    have hl : (d ++ e).length = d.length + e.length := by simp
    split_ifs <;> try first | rfl | (exfalso; omega)
    rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]

/-! ## The layout -/

/-- The `EState` is at byte `so` of object `sb`, `s->block` at byte `bo` of object `bk`, the
`bz_stream` at byte `zo` of object `zb`, and `next_in`, as the call finds it, points at byte `io`
of object `ib`. The block holds `n0` bytes when the call starts. -/
structure Lay where
  sb : Nat
  so : Nat
  os : Obj
  bk : Nat
  bo : Nat
  ob : Obj
  zb : Nat
  zo : Nat
  oz : Obj
  ib : Nat
  io : Nat
  n0 : Nat

/-- The values of the fields the call writes. `aie` is `avail_in_expect`, or `none` when the field
is left as it is (while the stream is running); `d` is the block's contents. -/
structure Vals where
  aie : Option (BitVec 32)
  ch : BitVec 32
  len : BitVec 32
  nb : BitVec 32
  u : Nat → Bool
  crc : BitVec 32
  d : List UInt8
  next : Ptr
  avail : BitVec 32
  lo : BitVec 32
  hi : BitVec 32

/-- `avail_in_expect` in place, if it is written. -/
def aieBytes (bs : Array Byte) (so : Nat) : Option (BitVec 32) → Array Byte
  | none => bs
  | some x => writeBytes bs (so + 16) (encode 32 x)

theorem aieBytes_size (bs : Array Byte) (so : Nat) (x : Option (BitVec 32)) :
    (aieBytes bs so x).size = bs.size := by
  cases x <;> simp [aieBytes, writeBytes_size]

/-- The written fields below `nblock`. -/
def lowBytes (bs : Array Byte) (so : Nat) (V : Vals) : Array Byte :=
  writeBytes (writeBytes (aieBytes bs so V.aie) (so + 92) (encode 32 V.ch)) (so + 96)
    (encode 32 V.len)

theorem lowBytes_size (bs : Array Byte) (so : Nat) (V : Vals) :
    (lowBytes bs so V).size = bs.size := by
  simp [lowBytes, writeBytes_size, aieBytes_size]

/-- The `EState`'s object: `bs` with `avail_in_expect`, `state_in_ch`, `state_in_len`, `nblock`,
`inUse` and `blockCRC` holding the values `V`. -/
def esBytes (bs : Array Byte) (so : Nat) (V : Vals) : Array Byte :=
  est (lowBytes bs so V) so V.nb V.u V.crc

@[simp] theorem esBytes_size (bs : Array Byte) (so : Nat) (V : Vals) :
    (esBytes bs so V).size = bs.size := by
  simp [esBytes, lowBytes_size]

/-- The stream's object: `bs` with `next_in`, `avail_in`, `total_in_lo32` and `total_in_hi32`
holding the values `V`. -/
def zBytes (bs : Array Byte) (zo : Nat) (V : Vals) : Array Byte :=
  writeBytes (writeBytes (writeBytes (writeBytes bs zo (encodePtr V.next)) (zo + 8)
    (encode 32 V.avail)) (zo + 12) (encode 32 V.lo)) (zo + 16) (encode 32 V.hi)

@[simp] theorem zBytes_size (bs : Array Byte) (zo : Nat) (V : Vals) :
    (zBytes bs zo V).size = bs.size := by
  simp [zBytes, writeBytes_size]

/-- The memory `m` with the values `V` in place. -/
def cur (m : Mem) (L : Lay) (V : Vals) : Mem :=
  ((m.set! L.sb { L.os with bytes := esBytes L.os.bytes L.so V }).set! L.bk
    { L.ob with bytes := blk L.ob.bytes L.bo L.n0 V.d }).set! L.zb
    { L.oz with bytes := zBytes L.oz.bytes L.zo V }

/-- What the operations need of the objects. -/
structure Wf (glob : String → Ptr) (m : Mem) (L : Lay) : Prop where
  /-- `s` points at byte `so`, a multiple of 8, of a live, writable object that holds the struct's
  fields up to `blockCRC`. -/
  s_obj : m[L.sb]? = some L.os
  s_live : L.os.live = true
  s_writable : L.os.writable = true
  s_align : L.so % 8 = 0
  s_size : L.so + 652 ≤ L.os.bytes.size
  /-- `s->strm` points at byte `zo`, a multiple of 8, of a live, writable object that holds the
  struct's fields up to `total_in_hi32`. -/
  strm_ptr : readBytes L.os.bytes L.so 8 = encodePtr (.mem L.zb L.zo)
  z_obj : m[L.zb]? = some L.oz
  z_live : L.oz.live = true
  z_writable : L.oz.writable = true
  z_align : L.zo % 8 = 0
  z_size : L.zo + 20 ≤ L.oz.bytes.size
  /-- `s->block` points at byte `bo` of a live, writable object. -/
  block_ptr : readBytes L.os.bytes (L.so + 64) 8 = encodePtr (.mem L.bk L.bo)
  b_obj : m[L.bk]? = some L.ob
  b_live : L.ob.live = true
  b_writable : L.ob.writable = true
  /-- The three are different objects. -/
  b_ne : L.bk ≠ L.sb
  zs_ne : L.zb ≠ L.sb
  zb_ne : L.zb ≠ L.bk
  /-- `BZ2_crc32Table` holds the CRC table, in an object that is none of the three. -/
  table : ∃ tb tof ot, Table glob m L.sb tb tof ot ∧ tb ≠ L.bk ∧ tb ≠ L.zb

/-! ## Reading the written objects -/

section reads
variable {bs : Array Byte} {so zo : Nat} {V : Vals}

/-- Fields below `nblock` that no store touches. -/
theorem read_es_same {o n : Nat} (hs : so + 652 ≤ bs.size) (h1 : o + n ≤ so + 92)
    (h2 : o + n ≤ so + 16 ∨ so + 20 ≤ o) :
    readBytes (esBytes bs so V) o n = readBytes bs o n := by
  have hs1 := aieBytes_size bs so V.aie
  rw [esBytes, readBytes_est_low (by omega) (by rw [lowBytes_size]; exact hs), lowBytes,
    read_write_ne (by rw [writeBytes_size]; omega) (by omega), read_write_ne (by omega) (by omega)]
  cases V.aie with
  | none => rfl
  | some x => exact read_write_ne (by omega) (by rw [encode32_length]; omega)

/-- A byte outside every field written in the EState remains available as input even when
`next_in` points into the EState's backing object. -/
theorem esBytes_get_same {p : Nat} (hp : p < bs.size)
    (ha : p < so + 16 ∨ so + 20 ≤ p)
    (hc : p < so + 92 ∨ so + 100 ≤ p)
    (hn : p < so + 108 ∨ so + 112 ≤ p)
    (hu : p < so + 128 ∨ so + 384 ≤ p)
    (hr : p < so + 648 ∨ so + 652 ≤ p) :
    (esBytes bs so V)[p]! = bs[p]! := by
  rw [esBytes, est_get! (by simpa [lowBytes_size] using hp), estByte,
    ite_neg (by omega), ite_neg (by omega), ite_neg (by omega), lowBytes,
    writeBytes_get! _ _ _ _ (by simp only [writeBytes_size, aieBytes_size]; exact hp),
    ite_neg (by rw [encode32_length]; omega),
    writeBytes_get! _ _ _ _ (by rw [aieBytes_size]; exact hp),
    ite_neg (by rw [encode32_length]; omega)]
  cases V.aie with
  | none => rfl
  | some x =>
    rw [aieBytes, writeBytes_get! _ _ _ _ hp,
      ite_neg (by rw [encode32_length]; omega)]

/-- A byte outside the bytes appended to the block remains available as input when it shares
the block's backing object. -/
theorem blk_get_same {p bo n0 : Nat} {d : List UInt8} (hp : p < bs.size)
    (h : p < bo + n0 ∨ bo + d.length ≤ p) :
    (blk bs bo n0 d)[p]! = bs[p]! := by
  rw [blk_get! hp, blkByte, ite_neg (by omega)]

theorem read_es_aie {x : BitVec 32} (hs : so + 652 ≤ bs.size) (hx : V.aie = some x) :
    readBytes (esBytes bs so V) (so + 16) 4 = encode 32 x := by
  have hs1 := aieBytes_size bs so V.aie
  rw [esBytes, readBytes_est_low (by omega) (by rw [lowBytes_size]; exact hs), lowBytes,
    read_write_ne (by rw [writeBytes_size]; omega) (by omega), read_write_ne (by omega) (by omega),
    hx]
  exact read_write_eq (encode32_length _) (by omega)

theorem read_es_ch (hs : so + 652 ≤ bs.size) :
    readBytes (esBytes bs so V) (so + 92) 4 = encode 32 V.ch := by
  have hs1 := aieBytes_size bs so V.aie
  rw [esBytes, readBytes_est_low (by omega) (by rw [lowBytes_size]; exact hs), lowBytes,
    read_write_ne (by rw [writeBytes_size]; omega) (by omega),
    read_write_eq (encode32_length _) (by omega)]

theorem read_es_len (hs : so + 652 ≤ bs.size) :
    readBytes (esBytes bs so V) (so + 96) 4 = encode 32 V.len := by
  have hs1 := aieBytes_size bs so V.aie
  rw [esBytes, readBytes_est_low (by omega) (by rw [lowBytes_size]; exact hs), lowBytes,
    read_write_eq (encode32_length _) (by rw [writeBytes_size]; omega)]

theorem read_es_nb (hs : so + 652 ≤ bs.size) :
    readBytes (esBytes bs so V) (so + 108) 4 = encode 32 V.nb :=
  readBytes_est_nb (by rw [lowBytes_size]; exact hs)

theorem read_es_crc (hs : so + 652 ≤ bs.size) :
    readBytes (esBytes bs so V) (so + 648) 4 = encode 32 V.crc :=
  readBytes_est_crc (by rw [lowBytes_size]; exact hs)

theorem read_es_u (hs : so + 652 ≤ bs.size) {i : Nat} (hi : i < 256) :
    (esBytes bs so V)[so + 128 + i]! = .val (if V.u i then 1 else 0) :=
  add_pair_to_block.est_u hi (by rw [lowBytes_size]; exact hs)

theorem read_es_lim (hs : so + 652 ≤ bs.size) :
    readBytes (esBytes bs so V) (so + 112) 4 = readBytes bs (so + 112) 4 := by
  have hs1 := aieBytes_size bs so V.aie
  rw [esBytes, read_est_lim (by rw [lowBytes_size]; exact hs), lowBytes,
    read_write_ne (by rw [writeBytes_size]; omega) (by rw [encode32_length]; omega),
    read_write_ne (by omega) (by rw [encode32_length]; omega)]
  cases V.aie with
  | none => rfl
  | some x => exact read_write_ne (by omega) (by rw [encode32_length]; omega)

theorem read_z_next (hs : zo + 20 ≤ bs.size) :
    readBytes (zBytes bs zo V) zo 8 = encodePtr V.next := by
  rw [zBytes, read_write_ne (by simp only [writeBytes_size]; omega) (by omega),
    read_write_ne (by simp only [writeBytes_size]; omega) (by omega),
    read_write_ne (by simp only [writeBytes_size]; omega) (by omega),
    read_write_eq (encodePtr_length _) (by omega)]

theorem read_z_avail (hs : zo + 20 ≤ bs.size) :
    readBytes (zBytes bs zo V) (zo + 8) 4 = encode 32 V.avail := by
  rw [zBytes, read_write_ne (by simp only [writeBytes_size]; omega) (by omega),
    read_write_ne (by simp only [writeBytes_size]; omega) (by omega),
    read_write_eq (encode32_length _) (by simp only [writeBytes_size]; omega)]

theorem read_z_lo (hs : zo + 20 ≤ bs.size) :
    readBytes (zBytes bs zo V) (zo + 12) 4 = encode 32 V.lo := by
  rw [zBytes, read_write_ne (by simp only [writeBytes_size]; omega) (by omega),
    read_write_eq (encode32_length _) (by simp only [writeBytes_size]; omega)]

theorem read_z_hi (hs : zo + 20 ≤ bs.size) :
    readBytes (zBytes bs zo V) (zo + 16) 4 = encode 32 V.hi := by
  rw [zBytes, read_write_eq (encode32_length _) (by simp only [writeBytes_size]; omega)]

/-- The stream's object outside the four fields is as it was. -/
theorem get_z_same {p : Nat} (hp : p < bs.size) (h : p < zo ∨ zo + 20 ≤ p) :
    (zBytes bs zo V)[p]! = bs[p]! := by
  have e8 := encodePtr_length V.next
  have e1 := encode32_length V.avail
  have e2 := encode32_length V.lo
  have e3 := encode32_length V.hi
  rw [zBytes, writeBytes_get! _ _ _ _ (by simp only [writeBytes_size]; omega), ite_neg (by omega),
    writeBytes_get! _ _ _ _ (by simp only [writeBytes_size]; omega), ite_neg (by omega),
    writeBytes_get! _ _ _ _ (by simp only [writeBytes_size]; omega), ite_neg (by omega),
    writeBytes_get! _ _ _ _ (by omega), ite_neg (by omega)]

/-! ## Writing them -/

theorem write_es_aie {x : BitVec 32} (y : BitVec 32) (hx : V.aie = some x) :
    writeBytes (esBytes bs so V) (so + 16) (encode 32 y) =
      esBytes bs so { V with aie := some y } := by
  have e := encode32_length y
  have e1 := encode32_length V.ch
  have e2 := encode32_length V.len
  rw [esBytes, write_est_low (by omega), esBytes, lowBytes, write_comm (by omega),
    write_comm (a := aieBytes bs so V.aie) (by omega), hx]
  simp only [aieBytes, lowBytes, write_over (show (encode 32 x).length = (encode 32 y).length by
    rw [encode32_length, encode32_length])]

theorem write_es_ch (y : BitVec 32) :
    writeBytes (esBytes bs so V) (so + 92) (encode 32 y) = esBytes bs so { V with ch := y } := by
  have e := encode32_length y
  have e1 := encode32_length V.ch
  have e2 := encode32_length V.len
  rw [esBytes, write_est_low (by omega), esBytes, lowBytes, write_comm (by omega),
    write_over (by omega)]
  rfl

theorem write_es_len (y : BitVec 32) :
    writeBytes (esBytes bs so V) (so + 96) (encode 32 y) = esBytes bs so { V with len := y } := by
  have e := encode32_length y
  have e2 := encode32_length V.len
  rw [esBytes, write_est_low (by omega), esBytes, lowBytes, write_over (by omega)]
  rfl

theorem write_es_nb (y : BitVec 32) :
    writeBytes (esBytes bs so V) (so + 108) (encode 32 y) = esBytes bs so { V with nb := y } :=
  write_est_nb y

theorem write_es_crc (y : BitVec 32) :
    writeBytes (esBytes bs so V) (so + 648) (encode 32 y) = esBytes bs so { V with crc := y } :=
  write_est_crc y

theorem write_es_u {i : Nat} (hi : i < 256) :
    writeBytes (esBytes bs so V) (so + 128 + i) [.val 1] =
      esBytes bs so { V with u := fun j => j == i || V.u j } :=
  write_est_u hi

theorem write_z_next (y : Ptr) :
    writeBytes (zBytes bs zo V) zo (encodePtr y) = zBytes bs zo { V with next := y } := by
  have e := encodePtr_length y
  have e0 := encodePtr_length V.next
  have e1 := encode32_length V.avail
  have e2 := encode32_length V.lo
  have e3 := encode32_length V.hi
  rw [zBytes, write_comm (by omega), write_comm (o := zo + 12) (by omega),
    write_comm (o := zo + 8) (by omega), write_over (by omega)]
  rfl

theorem write_z_avail (y : BitVec 32) :
    writeBytes (zBytes bs zo V) (zo + 8) (encode 32 y) = zBytes bs zo { V with avail := y } := by
  have e := encode32_length y
  have e1 := encode32_length V.avail
  have e2 := encode32_length V.lo
  have e3 := encode32_length V.hi
  rw [zBytes, write_comm (by omega), write_comm (o := zo + 12) (by omega), write_over (by omega)]
  rfl

theorem write_z_lo (y : BitVec 32) :
    writeBytes (zBytes bs zo V) (zo + 12) (encode 32 y) = zBytes bs zo { V with lo := y } := by
  have e := encode32_length y
  have e2 := encode32_length V.lo
  have e3 := encode32_length V.hi
  rw [zBytes, write_comm (by omega), write_over (by omega)]
  rfl

theorem write_z_hi (y : BitVec 32) :
    writeBytes (zBytes bs zo V) (zo + 16) (encode 32 y) = zBytes bs zo { V with hi := y } := by
  rw [zBytes, write_over (by rw [encode32_length, encode32_length])]
  rfl

/-- The `EState`'s object depends on its own fields only. -/
theorem esBytes_congr {V' : Vals} (h1 : V'.aie = V.aie) (h2 : V'.ch = V.ch) (h3 : V'.len = V.len)
    (h4 : V'.nb = V.nb) (h5 : V'.u = V.u) (h6 : V'.crc = V.crc) :
    esBytes bs so V' = esBytes bs so V := by
  simp only [esBytes, lowBytes, h1, h2, h3, h4, h5, h6]

/-- The stream's object depends on its own fields only. -/
theorem zBytes_congr {V' : Vals} (h1 : V'.next = V.next) (h2 : V'.avail = V.avail)
    (h3 : V'.lo = V.lo) (h4 : V'.hi = V.hi) : zBytes bs zo V' = zBytes bs zo V := by
  simp only [zBytes, h1, h2, h3, h4]

/-- `add_pair_to_block` writes three of the `EState`'s fields. -/
theorem est_es (nb : BitVec 32) (u : Nat → Bool) (crc : BitVec 32) (d : List UInt8) :
    est (esBytes bs so V) so nb u crc =
      esBytes bs so { V with nb := nb, u := u, crc := crc, d := d } := by
  rw [esBytes, est_est]
  rfl

end reads

-- From here on the views are used through the lemmas above only.
attribute [local irreducible] esBytes zBytes est blk writeBytes

/-! ## The objects of `cur` -/

section objs
variable {glob : String → Ptr} {m : Mem} {L : Lay}

theorem cur_sb (h : Wf glob m L) (V : Vals) :
    (cur m L V)[L.sb]? = some { L.os with bytes := esBytes L.os.bytes L.so V } := by
  have := lt_size_of_get? h.s_obj
  simp [cur, Array.set!, h.b_ne, h.zs_ne, this]

/-- A byte of input in the EState's object survives every state update if it is outside the
fields the loop writes. This is the byte read by `input_ops` when `next_in` aliases EState. -/
theorem cur_s_input_byte (h : Wf glob m L) (V : Vals) {p : Nat}
    (hp : p < L.os.bytes.size)
    (ha : p < L.so + 16 ∨ L.so + 20 ≤ p)
    (hc : p < L.so + 92 ∨ L.so + 100 ≤ p)
    (hn : p < L.so + 108 ∨ L.so + 112 ≤ p)
    (hu : p < L.so + 128 ∨ L.so + 384 ≤ p)
    (hr : p < L.so + 648 ∨ L.so + 652 ≤ p) :
    ∃ o, (cur m L V)[L.sb]? = some o ∧ o.bytes[p]! = L.os.bytes[p]! := by
  refine ⟨{ L.os with bytes := esBytes L.os.bytes L.so V }, cur_sb h V, ?_⟩
  exact esBytes_get_same hp ha hc hn hu hr

theorem cur_bk (h : Wf glob m L) (V : Vals) :
    (cur m L V)[L.bk]? = some { L.ob with bytes := blk L.ob.bytes L.bo L.n0 V.d } := by
  have := lt_size_of_get? h.b_obj
  simp [cur, Array.set!, h.zb_ne, this]

theorem cur_zb (h : Wf glob m L) (V : Vals) :
    (cur m L V)[L.zb]? = some { L.oz with bytes := zBytes L.oz.bytes L.zo V } := by
  have := lt_size_of_get? h.z_obj
  simp [cur, Array.set!, this]

/-- The other objects are as they were. -/
theorem cur_ne (V : Vals) {b : Nat} (h1 : b ≠ L.sb) (h2 : b ≠ L.bk) (h3 : b ≠ L.zb) :
    (cur m L V)[b]? = m[b]? := by
  simp only [cur, Array.set!, Array.getElem?_setIfInBounds_ne (Ne.symm h1),
    Array.getElem?_setIfInBounds_ne (Ne.symm h2), Array.getElem?_setIfInBounds_ne (Ne.symm h3)]

theorem cur_size (V : Vals) : (cur m L V).size = m.size := by simp [cur]

/-- Only the 256 flags of `inUse` matter. -/
theorem cur_congr_u {V : Vals} {u : Nat → Bool} (hu : ∀ i < 256, u i = V.u i) :
    cur m L { V with u := u } = cur m L V := by
  have e : esBytes L.os.bytes L.so { V with u := u } = esBytes L.os.bytes L.so V := by
    rw [esBytes, esBytes]
    exact add_pair_to_block.est_congr_u hu
  have e' := zBytes_congr (bs := L.oz.bytes) (zo := L.zo) (V := V) (V' := { V with u := u })
    rfl rfl rfl rfl
  unfold cur
  rw [e, e']

/-- Two memories of the shape `cur` with the same three objects are the same. -/
theorem eq_cur (h : Wf glob m L) {M : Mem} {V : Vals}
    (h1 : M[L.sb]? = some { L.os with bytes := esBytes L.os.bytes L.so V })
    (h2 : M[L.bk]? = some { L.ob with bytes := blk L.ob.bytes L.bo L.n0 V.d })
    (h3 : M[L.zb]? = some { L.oz with bytes := zBytes L.oz.bytes L.zo V })
    (h4 : ∀ b, b ≠ L.sb → b ≠ L.bk → b ≠ L.zb → M[b]? = m[b]?) : M = cur m L V := by
  apply Array.ext_getElem?
  intro i
  by_cases e1 : i = L.sb
  · rw [e1, h1, cur_sb h]
  by_cases e2 : i = L.bk
  · rw [e2, h2, cur_bk h]
  by_cases e3 : i = L.zb
  · rw [e3, h3, cur_zb h]
  · rw [h4 i e1 e2 e3, cur_ne V e1 e2 e3]

theorem get?_set!_ne {M : Mem} {b i : Nat} {o : Obj} (h : i ≠ b) : (M.set! b o)[i]? = M[i]? := by
  simp only [Array.set!, Array.getElem?_setIfInBounds_ne (Ne.symm h)]

theorem get?_set!_eq {M : Mem} {b : Nat} {o o' : Obj} (h : M[b]? = some o') :
    (M.set! b o)[b]? = some o := by
  simp [Array.set!, lt_size_of_get? h]

/-- A store into the `EState`. -/
theorem cur_set_sb (h : Wf glob m L) {V V' : Vals} (hd : V'.d = V.d)
    (h1 : V'.next = V.next) (h2 : V'.avail = V.avail) (h3 : V'.lo = V.lo) (h4 : V'.hi = V.hi)
    {B : Array Byte}
    (hB : B = esBytes L.os.bytes L.so V') :
    (cur m L V).set! L.sb { L.os with bytes := B } = cur m L V' := by
  subst hB
  refine eq_cur h (get?_set!_eq (cur_sb h V)) ?_ ?_ fun b h1 h2 h3 => ?_
  · rw [get?_set!_ne h.b_ne, cur_bk h, hd]
  · rw [get?_set!_ne h.zs_ne, cur_zb h, zBytes_congr h1 h2 h3 h4]
  · rw [get?_set!_ne h1, cur_ne V h1 h2 h3]

/-- A store into the stream. -/
theorem cur_set_zb (h : Wf glob m L) {V V' : Vals} (hd : V'.d = V.d)
    (h1 : V'.aie = V.aie) (h2 : V'.ch = V.ch) (h3 : V'.len = V.len) (h4 : V'.nb = V.nb)
    (h5 : V'.u = V.u) (h6 : V'.crc = V.crc) {B : Array Byte}
    (hB : B = zBytes L.oz.bytes L.zo V') :
    (cur m L V).set! L.zb { L.oz with bytes := B } = cur m L V' := by
  subst hB
  refine eq_cur h ?_ ?_ (get?_set!_eq (cur_zb h V)) fun b h1 h2 h3 => ?_
  · rw [get?_set!_ne h.zs_ne.symm, cur_sb h, esBytes_congr h1 h2 h3 h4 h5 h6]
  · rw [get?_set!_ne h.zb_ne.symm, cur_bk h, hd]
  · rw [get?_set!_ne h3, cur_ne V h1 h2 h3]

/-- A store into the block. -/
theorem cur_set_bk (h : Wf glob m L) {V : Vals} {d : List UInt8} {B : Array Byte}
    (hB : B = blk L.ob.bytes L.bo L.n0 d) :
    (cur m L V).set! L.bk { L.ob with bytes := B } = cur m L { V with d := d } := by
  subst hB
  refine eq_cur h ?_ (get?_set!_eq (cur_bk h V)) ?_ fun b h1 h2 h3 => ?_
  · rw [get?_set!_ne h.b_ne.symm, cur_sb h,
      esBytes_congr (V := V) (V' := { V with d := d }) rfl rfl rfl rfl rfl rfl]
  · rw [get?_set!_ne h.zb_ne, cur_zb h,
      zBytes_congr (V := V) (V' := { V with d := d }) rfl rfl rfl rfl]
  · rw [get?_set!_ne h2, cur_ne V h1 h2 h3]

/-- Replacing an object by one of the same kind, liveness and size leaves its stack size (it is
also in `fn/flush_RL/Proof.lean`; it belongs in `Bzip2/Bridge/Proofs/Stack.lean`). -/
theorem stackSize_set {m : Mem} {b : Nat} {o o' : Obj} (hb : m[b]? = some o)
    (hl : o'.live = o.live) (hk : o'.kind = o.kind) (hs : o'.bytes.size = o.bytes.size)
    (c : Nat) : Mem.stackSize (m.set! b o') c = Mem.stackSize m c := by
  unfold Mem.stackSize
  by_cases hbc : b = c
  · subst c
    rw [get?_set!_eq hb, hb]
    simp [hl, hk, hs]
  · rw [get?_set!_ne (Ne.symm hbc)]

/-- `cur` has the same stack objects as `m`. -/
theorem cur_same (h : Wf glob m L) (V : Vals) : Mem.Same m (cur m L V) := by
  refine ⟨by rw [cur_size], fun b => ?_⟩
  have e1 := stackSize_set (o' := { L.os with bytes := esBytes L.os.bytes L.so V }) h.s_obj
    rfl rfl (by simp) b
  have e2 := stackSize_set (m := m.set! L.sb { L.os with bytes := esBytes L.os.bytes L.so V })
    (o' := { L.ob with bytes := blk L.ob.bytes L.bo L.n0 V.d })
    ((get?_set!_ne h.b_ne).trans h.b_obj) rfl rfl (by simp) b
  have e3 := stackSize_set (m := (m.set! L.sb { L.os with bytes := esBytes L.os.bytes L.so V }).set!
      L.bk { L.ob with bytes := blk L.ob.bytes L.bo L.n0 V.d })
    (o' := { L.oz with bytes := zBytes L.oz.bytes L.zo V })
    ((get?_set!_ne h.zb_ne).trans ((get?_set!_ne h.zs_ne).trans h.z_obj)) rfl rfl (by simp) b
  exact e3.trans (e2.trans e1)

end objs

/-! ## The operations -/

section fields
variable {m : Mem} {b o : Nat} {obj : Obj}

theorem gep_nil (h : m[b]? = some obj) (hl : obj.live = true) (hs : o ≤ obj.bytes.size) :
    (gep (.mem b (o : Int)) []).run m = .ok (.mem b (o : Int), m) := by
  rw [run_gep h hl (by simp [inbounds]; omega)]
  simp

theorem gep_field (h : m[b]? = some obj) (hl : obj.live = true) (d : Nat)
    (hs : o + d ≤ obj.bytes.size) :
    (gep (.mem b (o : Int)) [(d : Int)]).run m = .ok (.mem b ((o + d : Nat) : Int), m) := by
  rw [run_gep h hl (by simp [inbounds]; omega)]
  simp

theorem load_field {al : Nat} {v : BitVec 32} (h : m[b]? = some obj) (hl : obj.live = true)
    (hs : o + 4 ≤ obj.bytes.size) (ha : o % al = 0) (hv : readBytes obj.bytes o 4 = encode 32 v) :
    (load 32 (.mem b (o : Int)) al).run m = .ok (Bits.ofBitVec v, m) :=
  run_load h hl (by omega) (by norm_num; omega) (by exact_mod_cast ha)
    (by rw [Int.toNat_natCast]; norm_num; rw [hv]; exact decode_encode32 v)

theorem loadPtr_field {al : Nat} {p : Ptr} (h : m[b]? = some obj) (hl : obj.live = true)
    (hs : o + 8 ≤ obj.bytes.size) (ha : o % al = 0) (hv : readBytes obj.bytes o 8 = encodePtr p) :
    (loadPtr (.mem b (o : Int)) al).run m = .ok (p, m) :=
  run_loadPtr h hl (by omega) (by omega) (by exact_mod_cast ha)
    (by rw [Int.toNat_natCast, hv]; exact decodePtr_encodePtr p)

theorem store_field {al : Nat} (v : BitVec 32) (h : m[b]? = some obj) (hl : obj.live = true)
    (hw : obj.writable = true) (hs : o + 4 ≤ obj.bytes.size) (ha : o % al = 0) :
    (store (Bits.ofBitVec v) (.mem b (o : Int)) al).run m =
      .ok ((), m.set! b { obj with bytes := writeBytes obj.bytes o (encode 32 v) }) := by
  rw [run_store h hl hw (by omega) (by norm_num; omega) (by exact_mod_cast ha), Int.toNat_natCast]

theorem storePtr_field {al : Nat} (p : Ptr) (h : m[b]? = some obj) (hl : obj.live = true)
    (hw : obj.writable = true) (hs : o + 8 ≤ obj.bytes.size) (ha : o % al = 0) :
    (storePtr p (.mem b (o : Int)) al).run m =
      .ok ((), m.set! b { obj with bytes := writeBytes obj.bytes o (encodePtr p) }) := by
  rw [run_storePtr h hl hw (by omega) (by omega) (by exact_mod_cast ha), Int.toNat_natCast]

end fields

/-- Every operation on a field of the `EState` or the stream, in `cur m L V`. -/
structure Ops (glob : String → Ptr) (m : Mem) (L : Lay) (V : Vals) : Prop where
  gs0 : (gep (.mem L.sb (L.so : Int)) []).run (cur m L V) = .ok (.mem L.sb (L.so : Int), cur m L V)
  gs : ∀ d : Nat, d ≤ 652 → (gep (.mem L.sb (L.so : Int)) [(d : Int)]).run (cur m L V) =
    .ok (.mem L.sb ((L.so + d : Nat) : Int), cur m L V)
  gz0 : (gep (.mem L.zb (L.zo : Int)) []).run (cur m L V) = .ok (.mem L.zb (L.zo : Int), cur m L V)
  gz : ∀ d : Nat, d ≤ 20 → (gep (.mem L.zb (L.zo : Int)) [(d : Int)]).run (cur m L V) =
    .ok (.mem L.zb ((L.zo + d : Nat) : Int), cur m L V)
  lstrm : (loadPtr (.mem L.sb (L.so : Int)) 8).run (cur m L V) =
    .ok (.mem L.zb (L.zo : Int), cur m L V)
  lblock : (loadPtr (.mem L.sb ((L.so + 64 : Nat) : Int)) 8).run (cur m L V) =
    .ok (.mem L.bk (L.bo : Int), cur m L V)
  lch : (load 32 (.mem L.sb ((L.so + 92 : Nat) : Int)) 4).run (cur m L V) =
    .ok (Bits.ofBitVec V.ch, cur m L V)
  llen : (load 32 (.mem L.sb ((L.so + 96 : Nat) : Int)) 8).run (cur m L V) =
    .ok (Bits.ofBitVec V.len, cur m L V)
  lnb : (load 32 (.mem L.sb ((L.so + 108 : Nat) : Int)) 4).run (cur m L V) =
    .ok (Bits.ofBitVec V.nb, cur m L V)
  lcrc : (load 32 (.mem L.sb ((L.so + 648 : Nat) : Int)) 8).run (cur m L V) =
    .ok (Bits.ofBitVec V.crc, cur m L V)
  lnext : (loadPtr (.mem L.zb (L.zo : Int)) 8).run (cur m L V) = .ok (V.next, cur m L V)
  lavail : (load 32 (.mem L.zb ((L.zo + 8 : Nat) : Int)) 8).run (cur m L V) =
    .ok (Bits.ofBitVec V.avail, cur m L V)
  llo : (load 32 (.mem L.zb ((L.zo + 12 : Nat) : Int)) 4).run (cur m L V) =
    .ok (Bits.ofBitVec V.lo, cur m L V)
  lhi : (load 32 (.mem L.zb ((L.zo + 16 : Nat) : Int)) 8).run (cur m L V) =
    .ok (Bits.ofBitVec V.hi, cur m L V)
  sch : ∀ w : BitVec 32, (store (Bits.ofBitVec w) (.mem L.sb ((L.so + 92 : Nat) : Int)) 4).run
    (cur m L V) = .ok ((), cur m L { V with ch := w })
  slen : ∀ w : BitVec 32, (store (Bits.ofBitVec w) (.mem L.sb ((L.so + 96 : Nat) : Int)) 8).run
    (cur m L V) = .ok ((), cur m L { V with len := w })
  snb : ∀ w : BitVec 32, (store (Bits.ofBitVec w) (.mem L.sb ((L.so + 108 : Nat) : Int)) 4).run
    (cur m L V) = .ok ((), cur m L { V with nb := w })
  scrc : ∀ w : BitVec 32, (store (Bits.ofBitVec w) (.mem L.sb ((L.so + 648 : Nat) : Int)) 8).run
    (cur m L V) = .ok ((), cur m L { V with crc := w })
  snext : ∀ w : Ptr, (storePtr w (.mem L.zb (L.zo : Int)) 8).run
    (cur m L V) = .ok ((), cur m L { V with next := w })
  savail : ∀ w : BitVec 32, (store (Bits.ofBitVec w) (.mem L.zb ((L.zo + 8 : Nat) : Int)) 8).run
    (cur m L V) = .ok ((), cur m L { V with avail := w })
  slo : ∀ w : BitVec 32, (store (Bits.ofBitVec w) (.mem L.zb ((L.zo + 12 : Nat) : Int)) 4).run
    (cur m L V) = .ok ((), cur m L { V with lo := w })
  shi : ∀ w : BitVec 32, (store (Bits.ofBitVec w) (.mem L.zb ((L.zo + 16 : Nat) : Int)) 8).run
    (cur m L V) = .ok ((), cur m L { V with hi := w })

theorem ops {glob : String → Ptr} {m : Mem} {L : Lay} (h : Wf glob m L) (V : Vals) :
    Ops glob m L V := by
  have hs := h.s_size
  have hz := h.z_size
  have ha := h.s_align
  have hb := h.z_align
  have os := cur_sb h V
  have oz := cur_zb h V
  exact
    { gs0 := gep_nil os h.s_live (by simp; omega)
      gs := fun d hd => gep_field os h.s_live d (by simp; omega)
      gz0 := gep_nil oz h.z_live (by simp; omega)
      gz := fun d hd => gep_field oz h.z_live d (by simp; omega)
      lstrm := loadPtr_field os h.s_live (by simp; omega) (by omega)
        (by rw [read_es_same hs (by omega) (by omega), h.strm_ptr])
      lblock := loadPtr_field os h.s_live (by simp; omega) (by omega)
        (by rw [read_es_same hs (by omega) (by omega), h.block_ptr])
      lch := load_field os h.s_live (by simp; omega) (by omega) (read_es_ch hs)
      llen := load_field os h.s_live (by simp; omega) (by omega) (read_es_len hs)
      lnb := load_field os h.s_live (by simp; omega) (by omega) (read_es_nb hs)
      lcrc := load_field os h.s_live (by simp; omega) (by omega) (read_es_crc hs)
      lnext := loadPtr_field oz h.z_live (by simp; omega) (by omega) (read_z_next hz)
      lavail := load_field oz h.z_live (by simp; omega) (by omega) (read_z_avail hz)
      llo := load_field oz h.z_live (by simp; omega) (by omega) (read_z_lo hz)
      lhi := load_field oz h.z_live (by simp; omega) (by omega) (read_z_hi hz)
      sch := fun w => by
        rw [store_field w os h.s_live h.s_writable (by simp; omega) (by omega)]
        exact congrArg _ (congrArg _ (cur_set_sb h (V := V)
          (V' := { V with ch := w }) rfl rfl rfl rfl rfl
          (write_es_ch w)))
      slen := fun w => by
        rw [store_field w os h.s_live h.s_writable (by simp; omega) (by omega)]
        exact congrArg _ (congrArg _ (cur_set_sb h (V := V)
          (V' := { V with len := w }) rfl rfl rfl rfl rfl
          (write_es_len w)))
      snb := fun w => by
        rw [store_field w os h.s_live h.s_writable (by simp; omega) (by omega)]
        exact congrArg _ (congrArg _ (cur_set_sb h (V := V)
          (V' := { V with nb := w }) rfl rfl rfl rfl rfl
          (write_es_nb w)))
      scrc := fun w => by
        rw [store_field w os h.s_live h.s_writable (by simp; omega) (by omega)]
        exact congrArg _ (congrArg _ (cur_set_sb h (V := V)
          (V' := { V with crc := w }) rfl rfl rfl rfl rfl
          (write_es_crc w)))
      snext := fun w => by
        rw [storePtr_field w oz h.z_live h.z_writable (by simp; omega) (by omega)]
        exact congrArg _ (congrArg _ (cur_set_zb h (V := V)
          (V' := { V with next := w }) rfl rfl rfl rfl rfl rfl rfl
          (write_z_next w)))
      savail := fun w => by
        rw [store_field w oz h.z_live h.z_writable (by simp; omega) (by omega)]
        exact congrArg _ (congrArg _ (cur_set_zb h (V := V)
          (V' := { V with avail := w }) rfl rfl rfl rfl rfl rfl rfl
          (write_z_avail w)))
      slo := fun w => by
        rw [store_field w oz h.z_live h.z_writable (by simp; omega) (by omega)]
        exact congrArg _ (congrArg _ (cur_set_zb h (V := V)
          (V' := { V with lo := w }) rfl rfl rfl rfl rfl rfl rfl
          (write_z_lo w)))
      shi := fun w => by
        rw [store_field w oz h.z_live h.z_writable (by simp; omega) (by omega)]
        exact congrArg _ (congrArg _ (cur_set_zb h (V := V)
          (V' := { V with hi := w }) rfl rfl rfl rfl rfl rfl rfl
          (write_z_hi w))) }

section more
variable {glob : String → Ptr} {m : Mem} {L : Lay}

/-- `s->avail_in_expect`, when it is one of the written fields. -/
theorem load_aie (h : Wf glob m L) {V : Vals} {x : BitVec 32} (hx : V.aie = some x) :
    (load 32 (.mem L.sb ((L.so + 16 : Nat) : Int)) 8).run (cur m L V) =
      .ok (Bits.ofBitVec x, cur m L V) := by
  have hs := h.s_size
  have ha := h.s_align
  exact load_field (cur_sb h V) h.s_live (by simp; omega) (by omega) (read_es_aie hs hx)

theorem store_aie (h : Wf glob m L) {V : Vals} {x : BitVec 32} (hx : V.aie = some x)
    (w : BitVec 32) :
    (store (Bits.ofBitVec w) (.mem L.sb ((L.so + 16 : Nat) : Int)) 8).run (cur m L V) =
      .ok ((), cur m L { V with aie := some w }) := by
  have hs := h.s_size
  have ha := h.s_align
  rw [store_field w (cur_sb h V) h.s_live h.s_writable (by simp; omega) (by omega)]
  exact congrArg _ (congrArg _ (cur_set_sb h (V := V)
          (V' := { V with aie := some w }) rfl rfl rfl rfl rfl
    (write_es_aie w hx)))

/-- `&s->inUse[i]`. -/
theorem gep_u (h : Wf glob m L) (V : Vals) (i : Nat) (hi : i < 256) :
    (gep (.mem L.sb ((L.so + 128 : Nat) : Int)) [(i : Int)]).run (cur m L V) =
      .ok (.mem L.sb ((L.so + 128 + i : Nat) : Int), cur m L V) := by
  have hs := h.s_size
  exact gep_field (cur_sb h V) h.s_live i (by simp; omega)

/-- `s->inUse[i] = True`. -/
theorem store_u (h : Wf glob m L) (V : Vals) (i : Nat) (hi : i < 256) :
    (store (Bits.ofBitVec (1 : BitVec 8)) (.mem L.sb ((L.so + 128 + i : Nat) : Int)) 1).run
        (cur m L V) = .ok ((), cur m L { V with u := fun j => j == i || V.u j }) := by
  have hs := h.s_size
  rw [run_store (cur_sb h V) h.s_live h.s_writable (by omega) (by simp; omega) (by omega),
    Int.toNat_natCast, encode8]
  exact congrArg _ (congrArg _ (cur_set_sb h (V := V)
          (V' := { V with u := fun j => j == i || V.u j }) rfl rfl rfl rfl rfl
    (write_es_u hi)))

/-- `&s->block[n]`. -/
theorem gep_blk (h : Wf glob m L) (V : Vals) (n : Nat) (hn : L.bo + n ≤ L.ob.bytes.size) :
    (gep (.mem L.bk (L.bo : Int)) [(n : Int)]).run (cur m L V) =
      .ok (.mem L.bk ((L.bo + n : Nat) : Int), cur m L V) :=
  gep_field (cur_bk h V) h.b_live n (by simpa using hn)

/-- `s->block[nblock] = x`: `x` is appended to the block. -/
theorem store_blk (h : Wf glob m L) (V : Vals) (n : Nat) (hd : V.d.length = n) (h0 : L.n0 ≤ n)
    (hn : L.bo + n < L.ob.bytes.size) (x : UInt8) :
    (store (Bits.ofBitVec x.toBitVec) (.mem L.bk ((L.bo + n : Nat) : Int)) 1).run (cur m L V) =
      .ok ((), cur m L { V with d := V.d ++ [x] }) := by
  subst hd
  rw [run_store (cur_bk h V) h.b_live h.b_writable (by omega) (by simp; omega) (by omega),
    Int.toNat_natCast, encode8]
  exact congrArg _ (congrArg _ (cur_set_bk h (write_blk x h0)))

/-- `add_pair_to_block`'s memory, from `cur`, is `cur` again. -/
theorem after_pair (h : Wf glob m L) (V : Vals) (nb : BitVec 32) (u : Nat → Bool)
    (crc : BitVec 32) (e : List UInt8) (h0 : L.n0 ≤ V.d.length) :
    ((cur m L V).set! L.sb
        { L.os with bytes := est (esBytes L.os.bytes L.so V) L.so nb u crc }).set! L.bk
      { L.ob with bytes := blk (blk L.ob.bytes L.bo L.n0 V.d) L.bo V.d.length (V.d ++ e) } =
      cur m L { V with nb := nb, u := u, crc := crc, d := V.d ++ e } :=
  (congrArg (fun M : Mem => M.set! L.bk _) (cur_set_sb h (V := V)
      (V' := { V with nb := nb, u := u, crc := crc }) rfl rfl rfl rfl rfl
      (est_es nb u crc V.d))).trans
    (cur_set_bk h (V := { V with nb := nb, u := u, crc := crc }) (blk_blk h0))

end more

end Bzip2.Bridge.Fn.copy_input_until_stop
