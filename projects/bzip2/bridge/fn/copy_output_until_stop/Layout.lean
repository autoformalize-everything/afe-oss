import fn.copy_output_until_stop.Lifted
import Bzip2.Bridge.Proofs.Ops

/-!
# `copy_output_until_stop`: the memory during a call

`copy_output_until_stop (EState* s)` (`bzlib.c:333-356`) uses these fields. The offsets are the
lifted IR's (`Lifted.lean`); the structs are `bzlib_private.h:196-266` and `bzlib.h:57-75`.

| field | offset | read | written |
|---|---|---|---|
| `s->strm` | 0 | yes | no |
| `s->zbits` | 80 | yes | no |
| `s->numZ` | 116 | yes | no |
| `s->state_out_pos` | 120 | yes | yes |
| `strm->next_out` | 24 | yes | yes |
| `strm->avail_out` | 32 | yes | yes |
| `strm->total_out_lo32` | 36 | yes | yes |
| `strm->total_out_hi32` | 40 | on a carry | on a carry |

* `Lay`: the objects and offsets, `Vals`: the values of the written fields.
* `cur m L v`: the memory `m` with the fields of `v` and `v.k` copied bytes in place, byte by byte
  (`byteAt`). The ranges may be slices of one object: `BZ2_bzWrite` points `next_out` at
  `bzf->buf`, in the same `bzFile` as the `bz_stream` (`bzlib.c:892-902`, `bzlib.c:989`).
* `Copying`: what the proof assumes of the memory when at least one byte is copied.
* The operations of the lifted code, each as a rewrite of `cur`.

The general byte lemmas at the top belong in `Bzip2/Bridge/Proofs/`.
-/

namespace Bzip2.Bridge.Fn.copy_output_until_stop

open Bzip2.Bridge

/-! ## Bytes -/

theorem writeBytes_size (a : Array Byte) (o : Nat) (bs : List Byte) :
    (writeBytes a o bs).size = a.size := by
  induction bs generalizing a o with
  | nil => rfl
  | cons b bs ih => simp [writeBytes, ih]

/-- A store, byte by byte: the bytes from `o` are `bs`, the others as they were. -/
theorem writeBytes_get! (a : Array Byte) (o : Nat) (bs : List Byte) (i : Nat) (hi : i < a.size) :
    (writeBytes a o bs)[i]! = if o ≤ i ∧ i < o + bs.length then bs[i - o]! else a[i]! := by
  induction bs generalizing a o with
  | nil => simp [writeBytes]
  | cons b bs ih =>
    simp only [writeBytes]
    rw [ih _ _ (by simpa using hi), get!_set! _ _ _ _ hi]
    simp only [List.length_cons]
    by_cases h1 : o + 1 ≤ i ∧ i < o + 1 + bs.length
    · rw [ite_pos h1, ite_pos (by omega)]
      obtain ⟨d, hd⟩ : ∃ d, i - o = d + 1 := ⟨i - o - 1, by omega⟩
      rw [hd, List.getElem!_cons_succ, show i - (o + 1) = d by omega]
    · rw [ite_neg h1]
      by_cases h2 : o = i
      · subst h2; simp
      · rw [ite_neg h2, ite_neg (by omega)]

/-- The bytes a load reads, when they are those of a list. -/
theorem readBytes_of_get! (a : Array Byte) (o : Nat) (v : List Byte) (h : o + v.length ≤ a.size)
    (hv : ∀ k < v.length, a[o + k]! = v[k]!) : readBytes a o v.length = v := by
  apply List.ext_getElem
  · simp [readBytes]; omega
  · intro i h1 h2
    simp only [readBytes, Array.toList_extract, List.extract, List.getElem_take,
      List.getElem_drop, Array.getElem_toList]
    rw [← getElem!_pos a (o + i) (by omega), hv i h2, getElem!_pos v i h2]

/-- The byte at `o + k` of an object, from what a load at `o` reads. -/
theorem get!_of_readBytes {a : Array Byte} {o n : Nat} {v : List Byte} (h : o + n ≤ a.size)
    (hv : readBytes a o n = v) (k : Nat) (hk : k < n) : a[o + k]! = v[k]! := by
  subst hv
  rw [getElem!_pos a (o + k) (by omega),
    getElem!_pos _ k (by rw [readBytes_length _ _ _ h]; exact hk)]
  simp [readBytes]

@[simp] theorem encode32_length (v : BitVec 32) : (encode 32 v).length = 4 := by
  simp [encode]

@[simp] theorem encodePtr_length (p : Ptr) : (encodePtr p).length = 8 := by
  simp [encodePtr]

theorem decode_encode32 (v : BitVec 32) : decode 32 (encode 32 v) = some v := by
  rw [encode32]
  simp only [decode, decodeNat, Option.map_some, Option.some.injEq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have := v.isLt
  omega

theorem decodePtr_encodePtr (p : Ptr) : decodePtr (encodePtr p) = some p := by
  simp [encodePtr, decodePtr, List.range_succ]

/-! ## The layout -/

/-- The byte ranges `[o, o + n)` of object `b` and `[o', o' + n')` of object `b'` share no byte. -/
def Apart (b o n b' o' n' : Nat) : Prop := b = b' → o + n ≤ o' ∨ o' + n' ≤ o

/-- The `EState` is at byte `so` of object `sb`, the `bz_stream` at byte `zo` of object `zb`,
`zbits` points at byte `co` of object `cb`, and `next_out`, as the call finds it, at byte `oo` of
object `ob`. -/
structure Lay where
  sb : Nat
  so : Nat
  os : Obj
  zb : Nat
  zo : Nat
  oz : Obj
  cb : Nat
  co : Nat
  oc : Obj
  ob : Nat
  oo : Nat
  oout : Obj

/-- How many bytes are copied so far, and the values of the fields the loop writes. -/
structure Vals where
  k : Nat
  pos : BitVec 32
  next : Ptr
  avail : BitVec 32
  lo : BitVec 32
  hi : BitVec 32

/-- The byte at offset `p` of object `b`: `x` unless the function writes there. The output is the
bytes of `zbits` from `P`, `state_out_pos` as the call finds it. -/
def byteAt (L : Lay) (P : Nat) (v : Vals) (b p : Nat) (x : Byte) : Byte :=
  if b = L.ob ∧ L.oo ≤ p ∧ p < L.oo + v.k then L.oc.bytes[L.co + P + (p - L.oo)]!
  else if b = L.sb ∧ L.so + 120 ≤ p ∧ p < L.so + 124 then (encode 32 v.pos)[p - (L.so + 120)]!
  else if b = L.zb ∧ L.zo + 24 ≤ p ∧ p < L.zo + 32 then (encodePtr v.next)[p - (L.zo + 24)]!
  else if b = L.zb ∧ L.zo + 32 ≤ p ∧ p < L.zo + 36 then (encode 32 v.avail)[p - (L.zo + 32)]!
  else if b = L.zb ∧ L.zo + 36 ≤ p ∧ p < L.zo + 40 then (encode 32 v.lo)[p - (L.zo + 36)]!
  else if b = L.zb ∧ L.zo + 40 ≤ p ∧ p < L.zo + 44 then (encode 32 v.hi)[p - (L.zo + 40)]!
  else x

/-- The bytes of object `b`, which were `a`. -/
def curBytes (L : Lay) (P : Nat) (v : Vals) (b : Nat) (a : Array Byte) : Array Byte :=
  a.mapIdx (byteAt L P v b)

/-- The memory `m` with the values `v` in place. Every object keeps its size, kind, liveness and
address. -/
def cur (m : Mem) (L : Lay) (P : Nat) (v : Vals) : Mem :=
  m.mapIdx fun b o => { o with bytes := curBytes L P v b o.bytes }

/-- What the loop's head reads (`bzlib.c:341`, `bzlib.c:344`): `strm`, `avail_out = A`,
`state_out_pos = P` and `numZ = Z`. -/
structure Head (m : Mem) (sb so : Nat) (os : Obj) (zb zo : Nat) (oz : Obj) (A P Z : Nat) :
    Prop where
  s_obj : m[sb]? = some os
  s_live : os.live = true
  s_size : so + 124 ≤ os.bytes.size
  s_align : so % 8 = 0
  z_obj : m[zb]? = some oz
  z_live : oz.live = true
  z_size : zo + 44 ≤ oz.bytes.size
  z_align : zo % 8 = 0
  strm : readBytes os.bytes so 8 = encodePtr (.mem zb zo)
  avail : readBytes oz.bytes (zo + 32) 4 = encode 32 (BitVec.ofNat 32 A)
  pos : readBytes os.bytes (so + 120) 4 = encode 32 (BitVec.ofNat 32 P)
  numZ : readBytes os.bytes (so + 116) 4 = encode 32 (BitVec.ofNat 32 Z)
  avail_lt : A < 2 ^ 32
  pos_lt : P < 2 ^ 31
  numZ_lt : Z < 2 ^ 31

/-- What copying `n` bytes needs beyond `Head` (`bzlib.c:346-352`). `T` is the 64-bit `total_out`,
whose halves the two fields hold. -/
structure Copying (m : Mem) (L : Lay) (P T n : Nat) : Prop where
  s_wr : L.os.writable = true
  z_wr : L.oz.writable = true
  zbits : readBytes L.os.bytes (L.so + 80) 8 = encodePtr (.mem L.cb L.co)
  c_obj : m[L.cb]? = some L.oc
  c_live : L.oc.live = true
  c_size : L.co + P + n ≤ L.oc.bytes.size
  next : readBytes L.oz.bytes (L.zo + 24) 8 = encodePtr (.mem L.ob L.oo)
  o_obj : m[L.ob]? = some L.oout
  o_live : L.oout.live = true
  o_wr : L.oout.writable = true
  o_size : L.oo + n ≤ L.oout.bytes.size
  lo : readBytes L.oz.bytes (L.zo + 36) 4 = encode 32 (BitVec.ofNat 32 T)
  hi : readBytes L.oz.bytes (L.zo + 40) 4 = encode 32 (BitVec.ofNat 32 (T / 2 ^ 32))
  s_z : Apart L.sb L.so 124 L.zb (L.zo + 24) 20
  o_s : Apart L.ob L.oo n L.sb L.so 124
  o_z : Apart L.ob L.oo n L.zb (L.zo + 24) 20
  c_s : Apart L.cb (L.co + P) n L.sb (L.so + 120) 4
  c_z : Apart L.cb (L.co + P) n L.zb (L.zo + 24) 20
  c_o : Apart L.cb (L.co + P) n L.ob L.oo n

/-- The values after `i` bytes: `state_out_pos` and `next_out` moved on by `i`, `avail_out` less
`i`, and the 64-bit `total_out` more by `i` (the carry of `bzlib.c:352` is the division). -/
def vals (L : Lay) (A P T i : Nat) : Vals where
  k := i
  pos := BitVec.ofNat 32 (P + i)
  next := .mem L.ob ((L.oo + i : Nat) : Int)
  avail := BitVec.ofNat 32 (A - i)
  lo := BitVec.ofNat 32 (T + i)
  hi := BitVec.ofNat 32 ((T + i) / 2 ^ 32)

/-! ## The bytes of `cur` -/

section
variable {m : Mem} {L : Lay} {P : Nat} {v : Vals}

@[simp] theorem curBytes_size (b : Nat) (a : Array Byte) : (curBytes L P v b a).size = a.size := by
  simp [curBytes]

theorem curBytes_get (b : Nat) (a : Array Byte) (p : Nat) (hp : p < a.size) :
    (curBytes L P v b a)[p]! = byteAt L P v b p a[p]! := by
  rw [getElem!_pos _ p (by simpa using hp), getElem!_pos a p hp]
  simp [curBytes]

theorem cur_obj {b : Nat} {o : Obj} (h : m[b]? = some o) :
    (cur m L P v)[b]? = some { o with bytes := curBytes L P v b o.bytes } := by
  simp [cur, h]

/-- Bytes the function does not write read as before. -/
theorem read_same {b o n : Nat} {a : Array Byte} {w : List Byte} (hs : o + n ≤ a.size)
    (hr : readBytes a o n = w)
    (h : ∀ p x, o ≤ p → p < o + n → byteAt L P v b p x = x) :
    readBytes (curBytes L P v b a) o n = w := by
  have hl : w.length = n := by rw [← hr, readBytes_length _ _ _ hs]
  subst hl
  apply readBytes_of_get! _ _ _ (by simpa using hs)
  intro k hk
  rw [curBytes_get _ _ _ (by omega), h _ _ (by omega) (by omega),
    get!_of_readBytes hs hr k hk]

/-- Bytes the function writes read as the value it wrote. -/
theorem read_new {b o : Nat} {a : Array Byte} {w : List Byte} (hs : o + w.length ≤ a.size)
    (h : ∀ p x, o ≤ p → p < o + w.length → byteAt L P v b p x = w[p - o]!) :
    readBytes (curBytes L P v b a) o w.length = w := by
  apply readBytes_of_get! _ _ _ (by simpa using hs)
  intro k hk
  rw [curBytes_get _ _ _ (by omega), h _ _ (by omega) (by omega), Nat.add_sub_cancel_left]

/-- A store that turns the values `v` into `v'`. -/
theorem store_cur {v' : Vals} {b o al : Nat} {obj : Obj} {bs : List Byte} (h : m[b]? = some obj)
    (hl : obj.live = true) (hw : obj.writable = true) (hs : o + bs.length ≤ obj.bytes.size)
    (ha : o % al = 0)
    (hb : ∀ b' p x, byteAt L P v' b' p x =
      if b' = b ∧ o ≤ p ∧ p < o + bs.length then bs[p - o]! else byteAt L P v b' p x) :
    (storeBytes bs (.mem b (o : Int)) al).run (cur m L P v) = .ok ((), cur m L P v') := by
  rw [run_storeBytes (cur_obj h) hl hw (by omega) (by simp only [curBytes_size]; exact_mod_cast hs)
    (by exact_mod_cast ha)]
  congr 2
  apply Array.ext
  · simp [cur]
  · intro i h1 h2
    have hi : i < m.size := by simpa [cur] using h2
    simp only [Array.set!, Array.getElem_setIfInBounds (by simpa using h1 : i < (cur m L P v).size)]
    by_cases e : b = i
    · subst e
      have hm : m[b] = obj := by simpa [hi] using h
      simp only [ite_true, cur, Array.getElem_mapIdx, hm]
      congr 1
      apply Array.ext
      · simp [writeBytes_size]
      · intro p p1 p2
        have hp : p < obj.bytes.size := by simpa using p2
        rw [← getElem!_pos _ p p1, ← getElem!_pos _ p p2, Int.toNat_natCast,
          writeBytes_get! _ _ _ _ (by simpa using hp), curBytes_get _ _ _ hp,
          curBytes_get _ _ _ hp, hb]
        simp
    · simp only [e, ite_false, cur, Array.getElem_mapIdx]
      congr 1
      apply Array.ext
      · simp
      · intro p p1 p2
        have hp : p < m[i].bytes.size := by simpa using p2
        rw [← getElem!_pos _ p p1, ← getElem!_pos _ p p2, curBytes_get _ _ _ hp,
          curBytes_get _ _ _ hp, hb, ite_neg (by omega)]

end

end Bzip2.Bridge.Fn.copy_output_until_stop
