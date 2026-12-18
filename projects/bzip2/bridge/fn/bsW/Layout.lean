import fn.bsW.Mem
import fn.bsW.Writer

/-!
# `bsW`: the `EState` and `zbits` in memory

`bsW (EState* s, Int32 n, UInt32 v)` (`compress.c:71-78`, with the macro `bsNEEDW`,
`compress.c:58-67`) reads and writes these fields of `*s` (`bzlib_private.h:196-266`; the offsets
are the IR's, `fn/bsW/Lifted.lean`: fields 11, 19, 24 and 25 of `%struct.EState`):

| field | offset | read | written |
|---|---|---|---|
| `UChar* zbits` | 80 | the pointer | the bytes `zbits[numZ ..]` |
| `Int32 numZ` | 116 | yes | yes |
| `UInt32 bsBuff` | 640 | yes | yes |
| `Int32 bsLive` | 644 | yes | yes |

This module describes the memory during and after the call:

* `est bs so nz bb bl`: the `EState`'s bytes `bs` (the struct at byte `so`), with `numZ`, `bsBuff`
  and `bsLive` holding `nz`, `bb` and `bl`, every other byte as in `bs`;
* `zbk bs zo n0 d`: the bytes `bs` of `zbits`'s object, `zbits` at byte `zo`, with `zbits[i]`
  holding `d[i]` for `n0 ≤ i < d.length`, every other byte as in `bs`;
* `cur`: the memory `m` with both objects so described;
* `Hyps`: what the proof assumes of the call.

Then each operation the lifted code performs on these fields is stated as a rewrite of `cur`
without side conditions (`gep_s`, `load_live`, `store_buff`, ...), as round 0's proof does
(`RECIPES.md`, step 2).
-/

namespace Bzip2.Bridge.Fn.bsW

open Bzip2.Bridge

/-! ## The views -/

/-- Byte `p` of `est`: see `est`. -/
def estByte (so : Nat) (nz bb bl : BitVec 32) (p : Nat) (b : Byte) : Byte :=
  if so + 116 ≤ p ∧ p < so + 120 then .val (nz.extractLsb' (8 * (p - (so + 116))) 8)
  else if so + 640 ≤ p ∧ p < so + 644 then .val (bb.extractLsb' (8 * (p - (so + 640))) 8)
  else if so + 644 ≤ p ∧ p < so + 648 then .val (bl.extractLsb' (8 * (p - (so + 644))) 8)
  else b

/-- The `EState`'s bytes `bs` (the struct at byte `so`) with `numZ` (bytes `so + 116 ..< so + 120`)
holding `nz`, `bsBuff` (bytes `so + 640 ..< so + 644`) holding `bb` and `bsLive` (bytes
`so + 644 ..< so + 648`) holding `bl`, little-endian; every other byte as in `bs`. -/
def est (bs : Array Byte) (so : Nat) (nz bb bl : BitVec 32) : Array Byte :=
  bs.mapIdx (estByte so nz bb bl)

/-- Byte `p` of `zbk`: see `zbk`. -/
def zbkByte (zo n0 : Nat) (d : List UInt8) (p : Nat) (b : Byte) : Byte :=
  if zo + n0 ≤ p ∧ p < zo + d.length then .val d[p - zo]!.toBitVec else b

/-- The bytes `bs` of `zbits`'s object, `zbits` starting at byte `zo`, with `zbits[i]` holding
`d[i]` for `n0 ≤ i < d.length`; every other byte as in `bs`. -/
def zbk (bs : Array Byte) (zo n0 : Nat) (d : List UInt8) : Array Byte :=
  bs.mapIdx (zbkByte zo n0 d)

section views
variable {bs : Array Byte} {so : Nat} {nz bb bl : BitVec 32}

@[simp] theorem est_size : (est bs so nz bb bl).size = bs.size := by simp [est]

theorem est_get! {p : Nat} (hp : p < bs.size) :
    (est bs so nz bb bl)[p]! = estByte so nz bb bl p bs[p]! := by
  rw [getElem!_pos _ p (by simpa using hp), getElem!_pos bs p hp]
  simp [est, Array.getElem_mapIdx]

theorem est_nz {k : Nat} (hk : k < 4) (hs : so + 648 ≤ bs.size) :
    (est bs so nz bb bl)[so + 116 + k]! = .val (nz.extractLsb' (8 * k) 8) := by
  have := hs
  rw [est_get! (by omega), estByte, ite_pos (by omega), show so + 116 + k - (so + 116) = k by omega]

theorem est_bb {k : Nat} (hk : k < 4) (hs : so + 648 ≤ bs.size) :
    (est bs so nz bb bl)[so + 640 + k]! = .val (bb.extractLsb' (8 * k) 8) := by
  have := hs
  rw [est_get! (by omega), estByte, ite_neg (by omega), ite_pos (by omega),
    show so + 640 + k - (so + 640) = k by omega]

theorem est_bl {k : Nat} (hk : k < 4) (hs : so + 648 ≤ bs.size) :
    (est bs so nz bb bl)[so + 644 + k]! = .val (bl.extractLsb' (8 * k) 8) := by
  have := hs
  rw [est_get! (by omega), estByte, ite_neg (by omega), ite_neg (by omega), ite_pos (by omega),
    show so + 644 + k - (so + 644) = k by omega]

/-- Below `numZ`, the bytes are `bs`'s. -/
theorem est_low {p : Nat} (hp : p < so + 116) : (est bs so nz bb bl)[p]! = bs[p]! := by
  by_cases hs : p < bs.size
  · rw [est_get! hs, estByte, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega)]
  · rw [getElem!_neg _ p (by simpa using hs), getElem!_neg bs p hs]

theorem readBytes_est_nz (hs : so + 648 ≤ bs.size) :
    readBytes (est bs so nz bb bl) (so + 116) 4 = encode 32 nz :=
  (readBytes_four_eq _ _ _ (by simp; omega)).mpr fun _ hk => est_nz hk hs

theorem readBytes_est_bb (hs : so + 648 ≤ bs.size) :
    readBytes (est bs so nz bb bl) (so + 640) 4 = encode 32 bb :=
  (readBytes_four_eq _ _ _ (by simp; omega)).mpr fun _ hk => est_bb hk hs

theorem readBytes_est_bl (hs : so + 648 ≤ bs.size) :
    readBytes (est bs so nz bb bl) (so + 644) 4 = encode 32 bl :=
  (readBytes_four_eq _ _ _ (by simp; omega)).mpr fun _ hk => est_bl hk hs

theorem readBytes_est_low {p n : Nat} (hp : p + n ≤ so + 116) (hs : so + 648 ≤ bs.size) :
    readBytes (est bs so nz bb bl) p n = readBytes bs p n :=
  readBytes_congr _ _ _ _ (by have := hs; simp; omega) (by omega) fun i _ => est_low (by omega)

theorem write_est_nz (v : BitVec 32) :
    writeBytes (est bs so nz bb bl) (so + 116) (encode 32 v) = est bs so v bb bl := by
  apply ext!
  · simp [writeBytes_size]
  · intro p hp
    have hp' : p < bs.size := by simpa [writeBytes_size] using hp
    rw [writeBytes_get! _ _ _ _ (by simpa using hp'), est_get! hp', est_get! hp', encode32_length]
    by_cases h1 : so + 116 ≤ p ∧ p < so + 120
    · rw [ite_pos (by omega), estByte, ite_pos h1, encode32_get! _ _ (by omega)]
    · rw [ite_neg (by omega), estByte, estByte, ite_neg h1, ite_neg h1]

theorem write_est_bb (v : BitVec 32) :
    writeBytes (est bs so nz bb bl) (so + 640) (encode 32 v) = est bs so nz v bl := by
  apply ext!
  · simp [writeBytes_size]
  · intro p hp
    have hp' : p < bs.size := by simpa [writeBytes_size] using hp
    rw [writeBytes_get! _ _ _ _ (by simpa using hp'), est_get! hp', est_get! hp', encode32_length]
    by_cases h1 : so + 640 ≤ p ∧ p < so + 644
    · rw [ite_pos (by omega), estByte, ite_neg (by omega), ite_pos h1,
        encode32_get! _ _ (by omega)]
    · rw [ite_neg (by omega), estByte, estByte, ite_neg h1, ite_neg h1]

theorem write_est_bl (v : BitVec 32) :
    writeBytes (est bs so nz bb bl) (so + 644) (encode 32 v) = est bs so nz bb v := by
  apply ext!
  · simp [writeBytes_size]
  · intro p hp
    have hp' : p < bs.size := by simpa [writeBytes_size] using hp
    rw [writeBytes_get! _ _ _ _ (by simpa using hp'), est_get! hp', est_get! hp', encode32_length]
    by_cases h1 : so + 644 ≤ p ∧ p < so + 648
    · rw [ite_pos (by omega), estByte, ite_neg (by omega), ite_neg (by omega), ite_pos h1,
        encode32_get! _ _ (by omega)]
    · rw [ite_neg (by omega), estByte, estByte, ite_neg h1, ite_neg h1]

/-- Bytes that already hold the fields: `est` changes nothing. -/
theorem est_self (hs : so + 648 ≤ bs.size) (hnz : readBytes bs (so + 116) 4 = encode 32 nz)
    (hbb : readBytes bs (so + 640) 4 = encode 32 bb)
    (hbl : readBytes bs (so + 644) 4 = encode 32 bl) : est bs so nz bb bl = bs := by
  have hnz' := (readBytes_four_eq _ _ _ (by omega)).mp hnz
  have hbb' := (readBytes_four_eq _ _ _ (by omega)).mp hbb
  have hbl' := (readBytes_four_eq _ _ _ (by omega)).mp hbl
  apply ext!
  · simp
  · intro p hp
    have hp' : p < bs.size := by simpa using hp
    rw [est_get! hp', estByte]
    by_cases h1 : so + 116 ≤ p ∧ p < so + 120
    · rw [ite_pos h1, ← hnz' (p - (so + 116)) (by omega),
        show so + 116 + (p - (so + 116)) = p by omega]
    · rw [ite_neg h1]
      by_cases h2 : so + 640 ≤ p ∧ p < so + 644
      · rw [ite_pos h2, ← hbb' (p - (so + 640)) (by omega),
          show so + 640 + (p - (so + 640)) = p by omega]
      · rw [ite_neg h2]
        by_cases h3 : so + 644 ≤ p ∧ p < so + 648
        · rw [ite_pos h3, ← hbl' (p - (so + 644)) (by omega),
            show so + 644 + (p - (so + 644)) = p by omega]
        · rw [ite_neg h3]

end views

section zbits
variable {bs : Array Byte} {zo n0 : Nat} {d : List UInt8}

@[simp] theorem zbk_size : (zbk bs zo n0 d).size = bs.size := by simp [zbk]

theorem zbk_get! {p : Nat} (hp : p < bs.size) :
    (zbk bs zo n0 d)[p]! = zbkByte zo n0 d p bs[p]! := by
  rw [getElem!_pos _ p (by simpa using hp), getElem!_pos bs p hp]
  simp [zbk, Array.getElem_mapIdx]

/-- No byte past `n0` yet: `zbk` changes nothing. -/
theorem zbk_self (h : d.length ≤ n0) : zbk bs zo n0 d = bs := by
  apply ext!
  · simp
  · intro p hp
    have hp' : p < bs.size := by simpa using hp
    rw [zbk_get! hp', zbkByte, ite_neg (by omega)]

/-- Storing the byte `x` at `zbits[d.length]` appends it to `d`. -/
theorem write_zbk (x : UInt8) (hn : n0 ≤ d.length) :
    writeBytes (zbk bs zo n0 d) (zo + d.length) [.val x.toBitVec] = zbk bs zo n0 (d ++ [x]) := by
  apply ext!
  · simp [writeBytes_size]
  · intro p hp
    have hp' : p < bs.size := by simpa [writeBytes_size] using hp
    have hl : (d ++ [x]).length = d.length + 1 := by simp
    rw [writeBytes_get! _ _ _ _ (by simpa using hp'), zbk_get! hp', zbk_get! hp']
    simp only [List.length_cons, List.length_nil]
    by_cases h1 : p = zo + d.length
    · subst h1
      rw [ite_pos (by omega), zbkByte, ite_pos (by omega), Nat.sub_self,
        show zo + d.length - zo = d.length by omega]
      simp
    · rw [ite_neg (by omega), zbkByte, zbkByte]
      by_cases h2 : zo + n0 ≤ p ∧ p < zo + d.length
      · rw [ite_pos h2, ite_pos (by omega)]
        congr 2
        rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
          List.getElem?_append_left (by omega)]
      · rw [ite_neg h2, ite_neg (by omega)]

end zbits

/-! ## What the proof assumes -/

/-- The memory `m` holds the C's bit writer `(Z, buff, live)`: for the `EState` at byte `so` of
object `sb`, `zbits` points at byte `zo` of object `zb`, `numZ` holds `Z.length`, `bsBuff` holds
`buff`, `bsLive` holds `live` (32-bit little-endian integers), and `zbits[0..numZ)` holds the
bytes `Z`. The Oracle's writer that the memory holds is then `writer Z buff live`
(`Writer.lean`): these four fields and these bytes are all it depends on. -/
structure Holds (m : Mem) (sb so zb zo : Nat) (Z : List UInt8) (buff : BitVec 32) (live : Nat) :
    Prop where
  s : ∃ os : Obj, m[sb]? = some os ∧ so + 648 ≤ os.bytes.size ∧
    readBytes os.bytes (so + 80) 8 = encodePtr (.mem zb zo) ∧
    readBytes os.bytes (so + 116) 4 = encode 32 (BitVec.ofNat 32 Z.length) ∧
    readBytes os.bytes (so + 640) 4 = encode 32 buff ∧
    readBytes os.bytes (so + 644) 4 = encode 32 (BitVec.ofNat 32 live)
  z : ∃ oz : Obj, m[zb]? = some oz ∧ zo + Z.length ≤ oz.bytes.size ∧
    ∀ i < Z.length, oz.bytes[zo + i]! = .val Z[i]!.toBitVec

/-- The preconditions of `bsW (s, n, v)`, for `s` at byte `so` of object `sb` (`os` in `m`),
`s->zbits` at byte `zo` of object `zb` (`oz` in `m`), and the C's bit writer that the `EState`
holds: the bytes `Z` in `zbits[0..numZ)`, `buff` in `bsBuff` and `live` in `bsLive`
(`writer Z buff live` is the Oracle's writer it stands for, `Writer.lean`). The callers meet each
one (the results record says how). -/
structure Hyps (m : Mem) (sb so zb zo : Nat) (os oz : Obj) (Z : List UInt8) (buff : BitVec 32)
    (live n : Nat) (v : UInt32) : Prop where
  /-- `s` points at byte `so`, a multiple of 8, of the live, writable object `os`, ... -/
  s_obj : m[sb]? = some os
  s_live : os.live = true
  s_writable : os.writable = true
  s_align : so % 8 = 0
  /-- ... which holds the struct's fields up to `bsLive`. -/
  s_size : so + 648 ≤ os.bytes.size
  /-- `zbits` points at byte `zo` of the live, writable object `oz`, not `s`'s, ... -/
  zbits_ptr : readBytes os.bytes (so + 80) 8 = encodePtr (.mem zb zo)
  z_obj : m[zb]? = some oz
  z_live : oz.live = true
  z_writable : oz.writable = true
  z_ne : zb ≠ sb
  /-- ... whose `numZ` bytes `zbits[0..numZ)` hold `Z`, ... -/
  numZ_bytes : readBytes os.bytes (so + 116) 4 = encode 32 (BitVec.ofNat 32 Z.length)
  z_bytes : ∀ i < Z.length, oz.bytes[zo + i]! = .val Z[i]!.toBitVec
  /-- ... with room for the `live / 8` bytes the call moves there; `numZ` stays below `2 ^ 31`. -/
  z_room : zo + Z.length + live / 8 ≤ oz.bytes.size
  numZ_lt : Z.length + live / 8 < 2 ^ 31
  /-- `bsBuff` holds `buff` and `bsLive` holds `live ≤ 32`, with the bits of `buff` below its top
  `live` bits zero: the writer's invariant, as `BZ2_bsInitWrite` and every `bsW` leave it. -/
  buff_bytes : readBytes os.bytes (so + 640) 4 = encode 32 buff
  live_bytes : readBytes os.bytes (so + 644) 4 = encode 32 (BitVec.ofNat 32 live)
  live_le : live ≤ 32
  buff_low : buff.toNat % 2 ^ (32 - live) = 0
  /-- The shift `32 - bsLive - n` of `compress.c:76`, after `bsNEEDW` left `bsLive % 8` live
  bits, is from 0 to 31. -/
  n_pos : 1 ≤ live % 8 + n
  n_le : live % 8 + n ≤ 32
  /-- `v` fits in `n` bits (the C or-s it in unmasked, `compress.c:76`). -/
  v_lt : v.toNat < 2 ^ n

/-- A memory that meets `Hyps` holds the writer `(Z, buff, live)`. -/
theorem Hyps.holds {m : Mem} {sb so zb zo : Nat} {os oz : Obj} {Z : List UInt8}
    {buff : BitVec 32} {live n : Nat} {v : UInt32} (h : Hyps m sb so zb zo os oz Z buff live n v) :
    Holds m sb so zb zo Z buff live :=
  ⟨⟨os, h.s_obj, h.s_size, h.zbits_ptr, h.numZ_bytes, h.buff_bytes, h.live_bytes⟩,
    ⟨oz, h.z_obj, by have := h.z_room; omega, h.z_bytes⟩⟩

/-- The memory during the call: `m` with the `EState` (struct at byte `so` of object `sb`)
holding `nz`, `bb` and `bl` in `numZ`, `bsBuff` and `bsLive` (`est`), and `zbits`'s object `zb`
holding the bytes `D`. -/
def cur (m : Mem) (sb so : Nat) (os : Obj) (zb : Nat) (oz : Obj) (nz bb bl : BitVec 32)
    (D : Array Byte) : Mem :=
  (m.set! sb { os with bytes := est os.bytes so nz bb bl }).set! zb { oz with bytes := D }

theorem lt_size_of_get? {α : Type} {a : Array α} {i : Nat} {x : α} (h : a[i]? = some x) :
    i < a.size := by
  rcases Nat.lt_or_ge i a.size with h' | h'
  · exact h'
  · simp [Array.getElem?_eq_none h'] at h

/-! ## The operations, on `cur` -/

section ops
variable {m : Mem} {sb so zb zo : Nat} {os oz : Obj} {Z : List UInt8} {buff : BitVec 32}
  {live n : Nat} {v : UInt32}

theorem cur_sb (h : Hyps m sb so zb zo os oz Z buff live n v) (nz bb bl : BitVec 32)
    (D : Array Byte) :
    (cur m sb so os zb oz nz bb bl D)[sb]? =
      some { os with bytes := est os.bytes so nz bb bl } := by
  have := lt_size_of_get? h.s_obj
  simp [cur, Array.set!, h.z_ne, this]

theorem cur_zb (h : Hyps m sb so zb zo os oz Z buff live n v) (nz bb bl : BitVec 32)
    (D : Array Byte) :
    (cur m sb so os zb oz nz bb bl D)[zb]? = some { oz with bytes := D } := by
  have := lt_size_of_get? h.z_obj
  simp [cur, Array.set!, this]

theorem cur_set_sb (h : Hyps m sb so zb zo os oz Z buff live n v) (nz bb bl : BitVec 32)
    (D : Array Byte) (o : Obj) (B : Array Byte) (ho : o = { os with bytes := B }) :
    (cur m sb so os zb oz nz bb bl D).set! sb o =
      (m.set! sb { os with bytes := B }).set! zb { oz with bytes := D } := by
  subst ho
  have hne := h.z_ne
  apply Array.ext_getElem?
  intro i
  simp only [cur, Array.set!, Array.getElem?_setIfInBounds, Array.size_setIfInBounds]
  split_ifs <;> simp_all

theorem cur_set_zb (nz bb bl : BitVec 32) (D : Array Byte) (o : Obj) (D' : Array Byte)
    (ho : o = { oz with bytes := D' }) :
    (cur m sb so os zb oz nz bb bl D).set! zb o = cur m sb so os zb oz nz bb bl D' := by
  subst ho
  simp [cur, Array.set!]

/-! ### `getelementptr` on the `EState` -/

theorem gep_s (h : Hyps m sb so zb zo os oz Z buff live n v) (d : Int) (h0 : 0 ≤ d)
    (hd : d ≤ 648) (nz bb bl : BitVec 32) (D : Array Byte) :
    (gep (.mem sb so) [d]).run (cur m sb so os zb oz nz bb bl D) =
      .ok (.mem sb (so + d), cur m sb so os zb oz nz bb bl D) := by
  have := h.s_size
  rw [run_gep (cur_sb h nz bb bl D) h.s_live (by simp [inbounds]; omega)]
  simp

/-! ### Loads and stores of the `EState`'s fields -/

/-- `s->zbits`. -/
theorem loadPtr_zbits (h : Hyps m sb so zb zo os oz Z buff live n v) (nz bb bl : BitVec 32)
    (D : Array Byte) :
    (loadPtr (.mem sb (so + 80)) 8).run (cur m sb so os zb oz nz bb bl D) =
      .ok (.mem zb zo, cur m sb so os zb oz nz bb bl D) := by
  have := h.s_size
  have := h.s_align
  apply run_loadPtr (cur_sb h nz bb bl D) h.s_live (by omega) (by simp; omega) (by omega)
  rw [show ((so : Int) + 80).toNat = so + 80 by omega, readBytes_est_low (by omega) h.s_size,
    h.zbits_ptr, decodePtr_encodePtr]

/-- `s->numZ`. -/
theorem load_numZ (h : Hyps m sb so zb zo os oz Z buff live n v) (nz bb bl : BitVec 32)
    (D : Array Byte) :
    (load 32 (.mem sb (so + 116)) 4).run (cur m sb so os zb oz nz bb bl D) =
      .ok (nz, cur m sb so os zb oz nz bb bl D) := by
  have := h.s_size
  have := h.s_align
  apply run_load (cur_sb h nz bb bl D) h.s_live (by omega) (by simp; omega) (by omega)
  rw [show ((so : Int) + 116).toNat = so + 116 by omega, readBytes_est_nz h.s_size,
    decode_encode32]

/-- `s->bsBuff`. -/
theorem load_buff (h : Hyps m sb so zb zo os oz Z buff live n v) (nz bb bl : BitVec 32)
    (D : Array Byte) :
    (load 32 (.mem sb (so + 640)) 8).run (cur m sb so os zb oz nz bb bl D) =
      .ok (bb, cur m sb so os zb oz nz bb bl D) := by
  have := h.s_size
  have := h.s_align
  apply run_load (cur_sb h nz bb bl D) h.s_live (by omega) (by simp; omega) (by omega)
  rw [show ((so : Int) + 640).toNat = so + 640 by omega, readBytes_est_bb h.s_size,
    decode_encode32]

/-- `s->bsLive`. -/
theorem load_live (h : Hyps m sb so zb zo os oz Z buff live n v) (nz bb bl : BitVec 32)
    (D : Array Byte) :
    (load 32 (.mem sb (so + 644)) 4).run (cur m sb so os zb oz nz bb bl D) =
      .ok (bl, cur m sb so os zb oz nz bb bl D) := by
  have := h.s_size
  have := h.s_align
  apply run_load (cur_sb h nz bb bl D) h.s_live (by omega) (by simp; omega) (by omega)
  rw [show ((so : Int) + 644).toNat = so + 644 by omega, readBytes_est_bl h.s_size,
    decode_encode32]

/-- `s->numZ = x`. -/
theorem store_numZ (h : Hyps m sb so zb zo os oz Z buff live n v) (nz bb bl : BitVec 32)
    (D : Array Byte) (x : BitVec 32) :
    (store (Bits.ofBitVec x) (.mem sb (so + 116)) 4).run (cur m sb so os zb oz nz bb bl D) =
      .ok ((), cur m sb so os zb oz x bb bl D) := by
  have := h.s_size
  have := h.s_align
  rw [run_store (cur_sb h nz bb bl D) h.s_live h.s_writable (by omega) (by simp; omega)
    (by omega), cur_set_sb h nz bb bl D _ (est os.bytes so x bb bl)]
  · rfl
  · simp only [show ((so : Int) + 116).toNat = so + 116 by omega, write_est_nz]

/-- `s->bsBuff = x`. -/
theorem store_buff (h : Hyps m sb so zb zo os oz Z buff live n v) (nz bb bl : BitVec 32)
    (D : Array Byte) (x : BitVec 32) :
    (store (Bits.ofBitVec x) (.mem sb (so + 640)) 8).run (cur m sb so os zb oz nz bb bl D) =
      .ok ((), cur m sb so os zb oz nz x bl D) := by
  have := h.s_size
  have := h.s_align
  rw [run_store (cur_sb h nz bb bl D) h.s_live h.s_writable (by omega) (by simp; omega)
    (by omega), cur_set_sb h nz bb bl D _ (est os.bytes so nz x bl)]
  · rfl
  · simp only [show ((so : Int) + 640).toNat = so + 640 by omega, write_est_bb]

/-- `s->bsLive = x`. -/
theorem store_live (h : Hyps m sb so zb zo os oz Z buff live n v) (nz bb bl : BitVec 32)
    (D : Array Byte) (x : BitVec 32) :
    (store (Bits.ofBitVec x) (.mem sb (so + 644)) 4).run (cur m sb so os zb oz nz bb bl D) =
      .ok ((), cur m sb so os zb oz nz bb x D) := by
  have := h.s_size
  have := h.s_align
  rw [run_store (cur_sb h nz bb bl D) h.s_live h.s_writable (by omega) (by simp; omega)
    (by omega), cur_set_sb h nz bb bl D _ (est os.bytes so nz bb x)]
  · rfl
  · simp only [show ((so : Int) + 644).toNat = so + 644 by omega, write_est_bl]

/-! ### `zbits` -/

/-- `&s->zbits[j]`, for `j ≤ numZ + live / 8`. -/
theorem gep_z (h : Hyps m sb so zb zo os oz Z buff live n v) (j : Nat)
    (hj : j ≤ Z.length + live / 8) (nz bb bl : BitVec 32) (d : List UInt8) :
    (gep (.mem zb zo) [((BitVec.ofNat 32 j).signExtend 64).toInt]).run
        (cur m sb so os zb oz nz bb bl (zbk oz.bytes zo Z.length d)) =
      .ok (.mem zb ((zo + j : Nat) : Int),
        cur m sb so os zb oz nz bb bl (zbk oz.bytes zo Z.length d)) := by
  have := h.z_room
  have := h.numZ_lt
  rw [run_gep (cur_zb h nz bb bl (zbk oz.bytes zo Z.length d)) h.z_live
    (by simp [inbounds, toInt_signExtend_ofNat32 j (by omega)]; omega)]
  simp [toInt_signExtend_ofNat32 j (by omega)]

/-- `s->zbits[d.length] = (UChar)(x >> 24)`, for `d.length < numZ + live / 8`: the top byte of
`x` is appended to `d`. -/
theorem store_z (h : Hyps m sb so zb zo os oz Z buff live n v) (d : List UInt8)
    (hd : Z.length ≤ d.length) (hd' : d.length < Z.length + live / 8) (x : BitVec 32)
    (nz bb bl : BitVec 32) :
    (store (Bits.ofBitVec ((x >>> 24).setWidth 8)) (.mem zb ((zo + d.length : Nat) : Int)) 1).run
        (cur m sb so os zb oz nz bb bl (zbk oz.bytes zo Z.length d)) =
      .ok ((), cur m sb so os zb oz nz bb bl (zbk oz.bytes zo Z.length (d ++ [topByte x]))) := by
  have := h.z_room
  rw [run_store (cur_zb h nz bb bl (zbk oz.bytes zo Z.length d)) h.z_live h.z_writable
    (by omega) (by simp; omega) (by omega),
    cur_set_zb nz bb bl _ _ (zbk oz.bytes zo Z.length (d ++ [topByte x]))]
  simp only [show ((zo + d.length : Nat) : Int).toNat = zo + d.length by omega, encode8]
  rw [← write_zbk (topByte x) hd]
  rfl

end ops

end Bzip2.Bridge.Fn.bsW
