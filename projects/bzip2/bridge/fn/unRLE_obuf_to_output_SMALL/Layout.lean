import fn.unRLE_obuf_to_output_SMALL.Mem
import Bzip2.Oracle.Stream.Decompress.Output

/-!
# `unRLE_obuf_to_output_SMALL`: the objects in memory

`unRLE_obuf_to_output_SMALL (DState* s)` (`bzlib.c:705-804`) reads and writes these fields of
`*s` (`bzlib_private.h:347-438`; the offsets are the IR's, `Lifted.lean`):

| field | offset | read | written |
|---|---|---|---|
| `bz_stream* strm` | 0 | the pointer | no |
| `UChar state_out_ch` | 12 | yes | yes |
| `Int32 state_out_len` | 16 | yes | yes |
| `Bool blockRandomised` | 20 | yes | no |
| `Int32 rNToGo` | 24 | randomised only | randomised only |
| `Int32 rTPos` | 28 | randomised only | randomised only |
| `Int32 blockSize100k` | 40 | yes | no |
| `UInt32 tPos` | 60 | yes | yes |
| `Int32 k0` | 64 | yes | yes |
| `Int32 nblock_used` | 1092 | yes | yes |
| `Int32 cftab[257]` | 1096 | by `BZ2_indexIntoF` (`BZ_GET_SMALL`, `bzlib_private.h:478`) | no |
| `UInt16* ll16` | 3160 | the pointer, and `ll16[0 .. nblock)` | no |
| `UChar* ll4` | 3168 | the pointer, and `ll4[0 .. (nblock + 1) / 2)` | no |
| `UInt32 calculatedBlockCRC` | 3184 | yes | yes |
| `Int32 save_nblock` | 64080 | yes | no |

these of `*s->strm` (`bzlib.h:57-75`): `next_out` (24, a pointer), `avail_out` (32),
`total_out_lo32` (36) and `total_out_hi32` (40), all read and written; the bytes from `next_out`
on, written; and the globals `BZ2_crc32Table` (`crctable.c:31`) and, for a randomised block,
`BZ2_rNums` (`randtable.c:26-79`), read.

This module describes the memory during the call:

* `Lay`: where the objects are;
* `put bs base fs` (`Mem.lean`): an object's bytes with fields written over them; `fastDs`,
  `randDs` and `zsF` are the fields of the `DState` (without and with the randomisation mask's)
  and of the `bz_stream`, from their values (`DSv`, `ZSv`);
* `cur m L ds zs out`: the memory `m` with the `DState`'s fields `ds`, the `bz_stream`'s fields
  `zs`, and the bytes `out` written from `next_out` as the call found it. These ranges,
  `ll16` and `ll4` can all be in the same allocation. We select the new value of each byte by
  range so a store never restores an earlier version of a neighbouring range. The stream view
  spans offsets 24 through 43, so output may occupy other bytes of the stream object. An empty
  output range permits the original `next_out` value without requiring a destination object.
* `LayOk`: what the proof assumes of the objects, apart from what the fields hold;
* `LL`: what `ll16`, `ll4` and `cftab` hold, and how they give the Oracle's `tt`: entry `i`'s
  byte is the bucket of `cftab` that `i` falls in (what `BZ2_indexIntoF` finds) and its link is
  `ll16[i] | ll4[i] << 16` (`GET_LL`,
  `bzlib_private.h:464-473`).

Then each operation the lifted code performs is stated as a rewrite of `cur` without side
conditions (`gep_s`, `load_len_r`, `store_crc_f`, ...), as round 0's proof does (`RECIPES.md`,
step 2).
-/

namespace Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL

open Bzip2.Bridge Bzip2.Oracle Bzip2.Oracle.Decompress.Block

/-- The original objects and offsets of the `DState`, `bz_stream`, `ll16`, `ll4` and global
tables.
`nextOut` is the original stream pointer value. A nonempty output range starts at byte `oo`
of object `ob` and ends just before `limit`. -/
structure Lay where
  sb : Nat
  so : Nat
  os : Obj
  zb : Nat
  zo : Nat
  oz : Obj
  nextOut : Ptr
  ob : Nat
  oo : Nat
  limit : Nat
  obuf : Obj
  lb : Nat
  lo : Nat
  oll : Obj
  qb : Nat
  qo : Nat
  oq : Obj
  cb : Nat
  co : Nat
  ocrc : Obj
  rb : Nat
  ro : Nat
  orn : Obj

/-- The values of the `DState`'s fields that the function writes. -/
structure DSv where
  ch : BitVec 8
  len : BitVec 32
  rn : BitVec 32
  rt : BitVec 32
  tpos : BitVec 32
  k0 : BitVec 32
  used : BitVec 32
  crc : BitVec 32

/-- The fields of the `DState` that the plain loop writes (`bzlib.c:670-676`): `state_out_ch`,
`state_out_len`, `tPos`, `k0`, `nblock_used`, `calculatedBlockCRC`. -/
def fastDs (d : DSv) : List (Nat × List Byte) :=
  [(12, [.val d.ch]), (16, encode 32 d.len), (60, encode 32 d.tpos), (64, encode 32 d.k0),
    (1092, encode 32 d.used), (3184, encode 32 d.crc)]

/-- The fields of the `DState` that the randomised loop writes: those of `fastDs` and the mask's
`rNToGo` and `rTPos`. -/
def randDs (d : DSv) : List (Nat × List Byte) :=
  [(12, [.val d.ch]), (16, encode 32 d.len), (24, encode 32 d.rn), (28, encode 32 d.rt),
    (60, encode 32 d.tpos), (64, encode 32 d.k0), (1092, encode 32 d.used),
    (3184, encode 32 d.crc)]

/-- The values of the `bz_stream`'s fields that the function writes. -/
structure ZSv where
  next : Ptr
  avail : BitVec 32
  lo : BitVec 32
  hi : BitVec 32

/-- The fields of the `bz_stream`: `next_out`, `avail_out`, `total_out_lo32`, `total_out_hi32`. -/
def zsF (z : ZSv) : List (Nat × List Byte) :=
  [(24, encodePtr z.next), (32, encode 32 z.avail), (36, encode 32 z.lo), (40, encode 32 z.hi)]

/-- The bytes of the output written so far. -/
def outBytes (out : List UInt8) : List Byte := out.map fun x => .val x.toBitVec

@[simp] theorem outBytes_length (out : List UInt8) : (outBytes out).length = out.length := by
  simp [outBytes]

theorem outBytes_append (out : List UInt8) (x : UInt8) :
    outBytes (out ++ [x]) = outBytes out ++ [.val x.toBitVec] := by
  simp [outBytes]

/-- The DState prefix through `save_nblock`. -/
abbrev Lay.inState (L : Lay) (b p : Nat) : Prop :=
  b = L.sb ∧ L.so ≤ p ∧ p < L.so + 64084

/-- The stream fields from `next_out` through `total_out_hi32`. -/
abbrev Lay.inStream (L : Lay) (b p : Nat) : Prop :=
  b = L.zb ∧ L.zo + 24 ≤ p ∧ p < L.zo + 44

/-- The output range, possibly empty. -/
abbrev Lay.inBuffer (L : Lay) (b p : Nat) : Prop :=
  b = L.ob ∧ L.oo ≤ p ∧ p < L.limit

/-- The first `nb` entries of `ll16`. -/
abbrev Lay.inLL16 (L : Lay) (nb b p : Nat) : Prop :=
  b = L.lb ∧ L.lo ≤ p ∧ p < L.lo + 2 * nb

/-- The bytes of `ll4` that hold the first `nb` nibbles. -/
abbrev Lay.inLL4 (L : Lay) (nb b p : Nat) : Prop :=
  b = L.qb ∧ L.qo ≤ p ∧ p < L.qo + (nb + 1) / 2

/-- No byte belongs to both ranges, including when their object numbers coincide. -/
def Apart (r s : Nat → Nat → Prop) : Prop := ∀ b p, r b p → ¬ s b p

/-- The value at object `b`, offset `p`, with original byte `x`. -/
def curByte (L : Lay) (ds zs : List (Nat × List Byte)) (out : List UInt8)
    (b p : Nat) (x : Byte) : Byte :=
  if L.inState b p then (put L.os.bytes L.so ds)[p]!
  else if L.inStream b p then (put L.oz.bytes L.zo zs)[p]!
  else if L.inBuffer b p then (writeBytes L.obuf.bytes L.oo (outBytes out))[p]!
  else x

/-- The current bytes of one object, including all the ranges it contains. -/
def curBytes (L : Lay) (ds zs : List (Nat × List Byte)) (out : List UInt8)
    (b : Nat) (a : Array Byte) : Array Byte :=
  a.mapIdx (curByte L ds zs out b)

/-- The memory during the call. The objects keep their sizes and metadata. -/
def cur (m : Mem) (L : Lay) (ds zs : List (Nat × List Byte)) (out : List UInt8) : Mem :=
  m.mapIdx fun b o => { o with bytes := curBytes L ds zs out b o.bytes }

/-- What the proof assumes of the objects (the values of the fields are in `Hyps`,
`Proof.lean`). -/
structure LayOk (glob : String → Ptr) (m : Mem) (L : Lay) : Prop where
  s_obj : m[L.sb]? = some L.os
  s_live : L.os.live = true
  s_wr : L.os.writable = true
  s_size : L.so + 64084 ≤ L.os.bytes.size
  s_align : L.so % 8 = 0
  z_obj : m[L.zb]? = some L.oz
  z_live : L.oz.live = true
  z_wr : L.oz.writable = true
  z_size : L.zo + 44 ≤ L.oz.bytes.size
  z_align : L.zo % 8 = 0
  b_ptr : L.oo < L.limit → L.nextOut = .mem L.ob L.oo
  b_obj : L.oo < L.limit → m[L.ob]? = some L.obuf
  b_live : L.oo < L.limit → L.obuf.live = true
  b_wr : L.oo < L.limit → L.obuf.writable = true
  b_size : L.oo < L.limit → L.limit ≤ L.obuf.bytes.size
  l_obj : m[L.lb]? = some L.oll
  l_live : L.oll.live = true
  l_align : L.lo % 2 = 0
  q_obj : m[L.qb]? = some L.oq
  q_live : L.oq.live = true
  c_glob : glob "BZ2_crc32Table" = .mem L.cb L.co
  c_obj : m[L.cb]? = some L.ocrc
  c_live : L.ocrc.live = true
  c_align : L.co % 4 = 0
  c_size : L.co + 1024 ≤ L.ocrc.bytes.size
  c_entries : ∀ i < 256,
    readBytes L.ocrc.bytes (L.co + 4 * i) 4 = encode 32 (Crc.table[i]!).toBitVec
  s_z : Apart L.inState L.inStream
  s_b : Apart L.inState L.inBuffer
  z_b : Apart L.inStream L.inBuffer
  c_s : L.cb ≠ L.sb
  c_z : L.cb ≠ L.zb
  c_b : L.oo < L.limit → L.cb ≠ L.ob
  strm : readBytes L.os.bytes L.so 8 = encodePtr (.mem L.zb L.zo)
  l16p : readBytes L.os.bytes (L.so + 3160) 8 = encodePtr (.mem L.lb L.lo)
  l4p : readBytes L.os.bytes (L.so + 3168) 8 = encodePtr (.mem L.qb L.qo)

/-- What the randomised loop also assumes: `BZ2_rNums` holds the Oracle's table. -/
structure RandOk (glob : String → Ptr) (m : Mem) (L : Lay) : Prop where
  r_glob : glob "BZ2_rNums" = .mem L.rb L.ro
  r_obj : m[L.rb]? = some L.orn
  r_live : L.orn.live = true
  r_align : L.ro % 4 = 0
  r_size : L.ro + 2048 ≤ L.orn.bytes.size
  r_entries : ∀ i < 512,
    readBytes L.orn.bytes (L.ro + 4 * i) 4 = encode 32 (BitVec.ofNat 32 Rand.rNums[i]!)
  r_s : L.rb ≠ L.sb
  r_z : L.rb ≠ L.zb
  r_b : L.oo < L.limit → L.rb ≠ L.ob

theorem lt_size_of_get? {α : Type} {a : Array α} {i : Nat} {x : α} (h : a[i]? = some x) :
    i < a.size := by
  rcases Nat.lt_or_ge i a.size with h' | h'
  · exact h'
  · simp [Array.getElem?_eq_none h'] at h

/-! ## The field lists -/

theorem fastDs_disj (d : DSv) : Disj (fastDs d) := by
  simp [Disj, fastDs]

theorem randDs_disj (d : DSv) : Disj (randDs d) := by
  simp [Disj, randDs]

theorem zsF_disj (z : ZSv) : Disj (zsF z) := by
  simp [Disj, zsF]

/-! ## `cur` -/

section cur
variable {glob : String → Ptr} {m : Mem} {L : Lay}

variable {ds zs : List (Nat × List Byte)} {out : List UInt8} {b : Nat} {o : Obj}

@[simp] theorem curBytes_size (L : Lay) (ds zs : List (Nat × List Byte)) (out : List UInt8)
    (b : Nat) (a : Array Byte) : (curBytes L ds zs out b a).size = a.size := by
  simp [curBytes]

theorem curBytes_get (L : Lay) (ds zs : List (Nat × List Byte)) (out : List UInt8)
    (b : Nat) (a : Array Byte) (p : Nat) (hp : p < a.size) :
    (curBytes L ds zs out b a)[p]! = curByte L ds zs out b p a[p]! := by
  rw [getElem!_pos _ p (by simpa using hp), getElem!_pos a p hp]
  simp [curBytes, Array.getElem_mapIdx]

theorem cur_obj (ho : m[b]? = some o) (L : Lay) (ds zs : List (Nat × List Byte))
    (out : List UInt8) :
    (cur m L ds zs out)[b]? = some { o with bytes := curBytes L ds zs out b o.bytes } := by
  simp only [cur, Array.getElem?_mapIdx, ho, Option.map_some]

theorem cur_read_s (h : LayOk glob m L) (ds zs : List (Nat × List Byte)) (out : List UInt8)
    (c n : Nat) (hc : c + n ≤ 64084) :
    readBytes (curBytes L ds zs out L.sb L.os.bytes) (L.so + c) n =
      readBytes (put L.os.bytes L.so ds) (L.so + c) n := by
  have := h.s_size
  apply readBytes_congr _ _ _ _ (by simp; omega) (by simp; omega)
  intro i hi
  rw [curBytes_get _ _ _ _ _ _ _ (by omega), curByte, ite_pos ⟨rfl, by omega, by omega⟩]

theorem cur_read_z (h : LayOk glob m L) (ds zs : List (Nat × List Byte)) (out : List UInt8)
    (c n : Nat) (hlo : 24 ≤ c) (hc : c + n ≤ 44) :
    readBytes (curBytes L ds zs out L.zb L.oz.bytes) (L.zo + c) n =
      readBytes (put L.oz.bytes L.zo zs) (L.zo + c) n := by
  have := h.z_size
  apply readBytes_congr _ _ _ _ (by simp; omega) (by simp; omega)
  intro i hi
  have hz : L.inStream L.zb (L.zo + c + i) := ⟨rfl, by omega, by omega⟩
  rw [curBytes_get _ _ _ _ _ _ _ (by omega), curByte, ite_neg (fun hs => h.s_z _ _ hs hz),
    ite_pos hz]

/-- Nibble `i % 2` of a byte with value `v` and defined bits `d` is defined and holds `x`:
`GET_LL4(i)` (`bzlib_private.h:464-465`) reads it. The other nibble may be undefined: for an odd
`nblock` the decoder leaves the high nibble of the last byte as `malloc` gave it
(`SET_LL4`, `bzlib_private.h:458-462`). -/
def Nibble (i : Nat) (b : Byte) (x : BitVec 8) : Prop :=
  ∃ v d : BitVec 8, b.bits = some (v, d) ∧ (d >>> (4 * (i % 2))) &&& 15 = 15 ∧
    (v >>> (4 * (i % 2))) &&& 15 = x

/-- The small-mode tables and the Oracle's `tt` (`decompress.c:532-561`): `cftab` holds the
cumulative counts `c 0 ≤ ... ≤ c 256 ≤ nb`, entry `i < nb` falls in the bucket of its byte
`tt[i] & 0xff`, and its link `tt[i] >> 8` (below `nb`) is `ll16[i] | ll4[i] << 16`. The ranges
of the first `nb` entries of `ll16` and `ll4` are disjoint from the two structures and the
output buffer. -/
structure LL (L : Lay) (tt : Array UInt32) (nb : Nat) (c : Nat → Nat) : Prop where
  l_size : L.lo + 2 * nb ≤ L.oll.bytes.size
  q_size : L.qo + (nb + 1) / 2 ≤ L.oq.bytes.size
  links : ∀ i < nb, (tt[i]! >>> 8).toNat < nb
  l_entries : ∀ i < nb, readBytes L.oll.bytes (L.lo + 2 * i) 2 =
    encode 16 ((tt[i]! >>> 8).toBitVec.setWidth 16)
  q_entries : ∀ i < nb,
    Nibble i L.oq.bytes[L.qo + i / 2]! (((tt[i]! >>> 8).toBitVec >>> 16).setWidth 8)
  c_words : ∀ j ≤ 256,
    readBytes L.os.bytes (L.so + 1096 + 4 * j) 4 = encode 32 (BitVec.ofNat 32 (c j))
  c_mono : ∀ j < 256, c j ≤ c (j + 1)
  c_top : c 256 ≤ nb
  bucket : ∀ i < nb, c (tt[i]! &&& 0xff).toNat ≤ i ∧ i < c ((tt[i]! &&& 0xff).toNat + 1)
  l_s : Apart (L.inLL16 nb) L.inState
  l_z : Apart (L.inLL16 nb) L.inStream
  l_b : Apart (L.inLL16 nb) L.inBuffer
  q_s : Apart (L.inLL4 nb) L.inState
  q_z : Apart (L.inLL4 nb) L.inStream
  q_b : Apart (L.inLL4 nb) L.inBuffer

/-- `ll16` and `ll4` whose first `nb` entries still read as at entry. Bytes outside them may have
changed. -/
def TableView (X : Mem) (L : Lay) (nb : Nat) : Prop :=
  (∃ a : Array Byte, X[L.lb]? = some { L.oll with bytes := a } ∧
    a.size = L.oll.bytes.size ∧ ∀ i < nb,
      readBytes a (L.lo + 2 * i) 2 = readBytes L.oll.bytes (L.lo + 2 * i) 2) ∧
  (∃ a : Array Byte, X[L.qb]? = some { L.oq with bytes := a } ∧
    a.size = L.oq.bytes.size ∧ ∀ i < nb, a[L.qo + i / 2]! = L.oq.bytes[L.qo + i / 2]!)

theorem cur_tb (h : LayOk glob m L) {tt : Array UInt32} {nb : Nat} {c : Nat → Nat}
    (htt : LL L tt nb c) (ds zs : List (Nat × List Byte)) (out : List UInt8) :
    TableView (cur m L ds zs out) L nb := by
  refine ⟨⟨_, cur_obj h.l_obj L ds zs out, by simp, fun i hi => ?_⟩,
    ⟨_, cur_obj h.q_obj L ds zs out, by simp, fun i hi => ?_⟩⟩
  · have := htt.l_size
    apply readBytes_congr _ _ _ _ (by simp; omega) (by omega)
    intro j hj
    have ht : L.inLL16 nb L.lb (L.lo + 2 * i + j) := ⟨rfl, by omega, by omega⟩
    rw [curBytes_get _ _ _ _ _ _ _ (by omega), curByte, ite_neg (htt.l_s _ _ ht),
      ite_neg (htt.l_z _ _ ht), ite_neg (htt.l_b _ _ ht)]
  · have := htt.q_size
    have ht : L.inLL4 nb L.qb (L.qo + i / 2) := ⟨rfl, by omega, by omega⟩
    rw [curBytes_get _ _ _ _ _ _ _ (by omega), curByte, ite_neg (htt.q_s _ _ ht),
      ite_neg (htt.q_z _ _ ht), ite_neg (htt.q_b _ _ ht)]

theorem cur_other (ds zs : List (Nat × List Byte)) (out : List UInt8) (h1 : b ≠ L.sb)
    (h2 : b ≠ L.zb) (h3 : L.oo < L.limit → b ≠ L.ob) (ho : m[b]? = some o) :
    (cur m L ds zs out)[b]? = some o := by
  have he : curBytes L ds zs out b o.bytes = o.bytes := by
    apply ext! (by simp)
    intro p hp
    rw [curBytes_get _ _ _ _ _ _ _ (by simpa using hp)]
    have hb : ¬ L.inBuffer b p := fun ⟨hi, hl, hu⟩ => h3 (by omega) hi
    simp [curByte, Lay.inState, Lay.inStream, h1, h2, hb]
  rw [cur_obj ho, he]

theorem cur_cb (h : LayOk glob m L) (ds zs : List (Nat × List Byte)) (out : List UInt8) :
    (cur m L ds zs out)[L.cb]? = some L.ocrc :=
  cur_other ds zs out h.c_s h.c_z h.c_b h.c_obj

theorem cur_rb (hr : RandOk glob m L) (ds zs : List (Nat × List Byte)) (out : List UInt8) :
    (cur m L ds zs out)[L.rb]? = some L.orn :=
  cur_other ds zs out hr.r_s hr.r_z hr.r_b hr.r_obj

/-- A change of the three views is exactly one store if its byte function is a write of
`w` at `(b, off)` and agrees with the old function everywhere else. -/
theorem cur_store (ho : m[b]? = some o) {ds' zs' : List (Nat × List Byte)}
    {out' : List UInt8} {off : Nat} {w : List Byte}
    (he : ∀ i p x, curByte L ds' zs' out' i p x =
      if i = b ∧ off ≤ p ∧ p < off + w.length then w[p - off]! else curByte L ds zs out i p x) :
    (cur m L ds zs out).set! b
      { o with bytes := writeBytes (curBytes L ds zs out b o.bytes) off w } =
        cur m L ds' zs' out' := by
  apply Array.ext_getElem?
  intro i
  by_cases hi : i = b
  · subst i
    have hb : b < (cur m L ds zs out).size := by simpa [cur] using lt_size_of_get? ho
    rw [Array.set!, Array.getElem?_setIfInBounds_self_of_lt hb, cur_obj ho]
    have hw : writeBytes (curBytes L ds zs out b o.bytes) off w =
        curBytes L ds' zs' out' b o.bytes := by
      apply ext! (by simp [writeBytes_size])
      intro p hp
      have hp' : p < o.bytes.size := by simpa [writeBytes_size] using hp
      rw [writeBytes_get! _ _ _ _ (by simpa using hp'), curBytes_get _ _ _ _ _ _ p hp',
        curBytes_get _ _ _ _ _ _ p hp', he]
      simp only [true_and, eq_self]
    rw [hw]
  · have eq : curByte L ds' zs' out' i = curByte L ds zs out i := by
      funext p x
      rw [he, ite_neg (fun h => hi h.1)]
    rw [Array.set!, Array.getElem?_setIfInBounds_ne (Ne.symm hi)]
    simp only [cur, Array.getElem?_mapIdx, curBytes, eq]

theorem cur_set_sb (h : LayOk glob m L) {ds' : List (Nat × List Byte)}
    {off : Nat} {w : List Byte} (hlo : L.so ≤ off) (hhi : off + w.length ≤ L.so + 64084)
    (he : writeBytes (put L.os.bytes L.so ds) off w = put L.os.bytes L.so ds') :
    (cur m L ds zs out).set! L.sb
      { L.os with bytes := writeBytes (curBytes L ds zs out L.sb L.os.bytes) off w } =
        cur m L ds' zs out := by
  apply cur_store h.s_obj
  intro i p x
  by_cases hs : L.inState i p
  · have ⟨hi, _, hp⟩ := hs
    have := h.s_size
    rw [curByte, ite_pos hs, ← he, writeBytes_get! _ _ _ _ (by simp; omega),
      curByte, ite_pos hs]
    simp only [and_iff_right hi]
  · rw [ite_neg (fun h => hs ⟨h.1, by omega, by omega⟩)]
    simp only [curByte, ite_neg hs]

theorem cur_set_zb (h : LayOk glob m L) {zs' : List (Nat × List Byte)}
    {off : Nat} {w : List Byte} (hlo : L.zo + 24 ≤ off) (hhi : off + w.length ≤ L.zo + 44)
    (he : writeBytes (put L.oz.bytes L.zo zs) off w = put L.oz.bytes L.zo zs') :
    (cur m L ds zs out).set! L.zb
      { L.oz with bytes := writeBytes (curBytes L ds zs out L.zb L.oz.bytes) off w } =
        cur m L ds zs' out := by
  apply cur_store h.z_obj
  intro i p x
  by_cases hz : L.inStream i p
  · have ⟨hi, _, hp⟩ := hz
    have := h.z_size
    have hs := fun hs => h.s_z i p hs hz
    rw [curByte, ite_neg hs, ite_pos hz, ← he, writeBytes_get! _ _ _ _ (by simp; omega),
      curByte, ite_neg hs, ite_pos hz]
    simp only [and_iff_right hi]
  · rw [ite_neg (fun h => hz ⟨h.1, by omega, by omega⟩)]
    simp only [curByte, ite_neg hz]

theorem cur_set_ob (h : LayOk glob m L) {out' : List UInt8} {off : Nat} {w : List Byte}
    (hbuf : L.oo < L.limit) (hlo : L.oo ≤ off) (hhi : off + w.length ≤ L.limit)
    (he : writeBytes (writeBytes L.obuf.bytes L.oo (outBytes out)) off w =
      writeBytes L.obuf.bytes L.oo (outBytes out')) :
    (cur m L ds zs out).set! L.ob
      { L.obuf with bytes := writeBytes (curBytes L ds zs out L.ob L.obuf.bytes) off w } =
        cur m L ds zs out' := by
  apply cur_store (h.b_obj hbuf)
  intro i p x
  by_cases hb : L.inBuffer i p
  · have ⟨hi, _, hp⟩ := hb
    have := h.b_size hbuf
    have hs := fun hs => h.s_b i p hs hb
    have hz := fun hz => h.z_b i p hz hb
    rw [curByte, ite_neg hs, ite_neg hz, ite_pos hb, ← he,
      writeBytes_get! _ _ _ _ (by rw [writeBytes_size]; omega), curByte, ite_neg hs,
      ite_neg hz, ite_pos hb]
    simp only [and_iff_right hi]
  · rw [ite_neg (fun h => hb ⟨h.1, by omega, by omega⟩)]
    simp only [curByte, ite_neg hb]

end cur

/-! ## The operations, on `cur` -/

section ops
variable {glob : String → Ptr} {m : Mem} {L : Lay}

/-! ### The `DState` -/

theorem gep_s (h : LayOk glob m L) (d : Int) (h0 : 0 ≤ d) (hd : d ≤ 64084)
    (ds zs : List (Nat × List Byte)) (out : List UInt8) :
    (gep (.mem L.sb (L.so : Int)) [d]).run (cur m L ds zs out) =
      .ok (.mem L.sb (L.so + d), cur m L ds zs out) := by
  have := h.s_size
  rw [run_gep (cur_obj h.s_obj L ds zs out) h.s_live (by simp [inbounds]; omega)]
  simp

theorem gep_s0 (h : LayOk glob m L) (ds zs : List (Nat × List Byte)) (out : List UInt8) :
    (gep (.mem L.sb (L.so : Int)) []).run (cur m L ds zs out) =
      .ok (.mem L.sb (L.so : Int), cur m L ds zs out) := by
  have := h.s_size
  rw [run_gep (cur_obj h.s_obj L ds zs out) h.s_live (by simp [inbounds]; omega)]
  simp

/-- A 32-bit field of the `DState` among `ds`. -/
theorem load_s32 (h : LayOk glob m L) {ds : List (Nat × List Byte)} (hd : Disj ds) {c : Nat}
    {v : BitVec 32} (hm : (c, encode 32 v) ∈ ds) (hc : c + 4 ≤ 64084) {a : Nat}
    (ha : (L.so + c) % a = 0) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (load 32 (.mem L.sb ((L.so : Int) + (c : Int))) a).run (cur m L ds zs out) =
      .ok (v, cur m L ds zs out) := by
  have := h.s_size
  apply run_load (cur_obj h.s_obj L ds zs out) h.s_live (by omega) (by simp; omega)
    (by exact_mod_cast ha)
  have e := readBytes_put_field L.os.bytes L.so ds hd c (encode 32 v) hm (by simp; omega)
  rw [encode32_length] at e
  rw [show ((L.so : Int) + (c : Int)).toNat = L.so + c by omega, show (32 / 8 : Nat) = 4 from rfl,
    cur_read_s h ds zs out c 4 hc, e, decode_encode32]

/-- A 32-bit field of the `DState` that `ds` does not cover. -/
theorem load_s32_ro (h : LayOk glob m L) {ds : List (Nat × List Byte)} {c : Nat}
    (hout : ∀ f ∈ ds, f.1 + f.2.length ≤ c ∨ c + 4 ≤ f.1) (hc : c + 4 ≤ 64084) {a : Nat}
    (ha : (L.so + c) % a = 0) {v : BitVec 32}
    (hv : readBytes L.os.bytes (L.so + c) 4 = encode 32 v) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (load 32 (.mem L.sb ((L.so : Int) + (c : Int))) a).run (cur m L ds zs out) =
      .ok (v, cur m L ds zs out) := by
  have := h.s_size
  apply run_load (cur_obj h.s_obj L ds zs out) h.s_live (by omega) (by simp; omega)
    (by exact_mod_cast ha)
  rw [show ((L.so : Int) + (c : Int)).toNat = L.so + c by omega, show (32 / 8 : Nat) = 4 from rfl,
    cur_read_s h ds zs out c 4 hc,
    readBytes_put_out _ _ _ _ _ hout (by omega), hv, decode_encode32]

/-- An 8-bit field of the `DState` among `ds`. -/
theorem load_s8 (h : LayOk glob m L) {ds : List (Nat × List Byte)} (hd : Disj ds) {c : Nat}
    {v : BitVec 8} (hm : (c, [Byte.val v]) ∈ ds) (hc : c + 1 ≤ 64084) {a : Nat}
    (ha : (L.so + c) % a = 0) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (load 8 (.mem L.sb ((L.so : Int) + (c : Int))) a).run (cur m L ds zs out) =
      .ok (v, cur m L ds zs out) := by
  have := h.s_size
  apply run_load (cur_obj h.s_obj L ds zs out) h.s_live (by omega) (by simp; omega)
    (by exact_mod_cast ha)
  have e := readBytes_put_field L.os.bytes L.so ds hd c [Byte.val v] hm (by simp; omega)
  rw [show ((L.so : Int) + (c : Int)).toNat = L.so + c by omega, show (8 / 8 : Nat) = 1 from rfl,
    cur_read_s h ds zs out c 1 hc]
  rw [show (1 : Nat) = [Byte.val v].length from rfl, e, decode8_val]

/-- `loadByte` (an `i8` load that is only copied) of an 8-bit field of the `DState`. -/
theorem loadByte_s8 (h : LayOk glob m L) {ds : List (Nat × List Byte)} (hd : Disj ds) {c : Nat}
    {v : BitVec 8} (hm : (c, [Byte.val v]) ∈ ds) (hc : c + 1 ≤ 64084) {a : Nat}
    (ha : (L.so + c) % a = 0) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (loadByte (.mem L.sb ((L.so : Int) + (c : Int))) a).run (cur m L ds zs out) =
      .ok (.val v, cur m L ds zs out) := by
  have := h.s_size
  apply run_loadByte (cur_obj h.s_obj L ds zs out) h.s_live (by omega) (by simp; omega)
    (by exact_mod_cast ha)
  have e := readBytes_put_field L.os.bytes L.so ds hd c [Byte.val v] hm (by simp; omega)
  rw [show ((L.so : Int) + (c : Int)).toNat = L.so + c by omega,
    cur_read_s h ds zs out c 1 hc]
  rw [show (1 : Nat) = [Byte.val v].length from rfl, e]

/-- An 8-bit field of the `DState` that `ds` does not cover. -/
theorem load_s8_ro (h : LayOk glob m L) {ds : List (Nat × List Byte)} {c : Nat}
    (hout : ∀ f ∈ ds, f.1 + f.2.length ≤ c ∨ c + 1 ≤ f.1) (hc : c + 1 ≤ 64084) {a : Nat}
    (ha : (L.so + c) % a = 0) {v : BitVec 8}
    (hv : readBytes L.os.bytes (L.so + c) 1 = [.val v]) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (load 8 (.mem L.sb ((L.so : Int) + (c : Int))) a).run (cur m L ds zs out) =
      .ok (v, cur m L ds zs out) := by
  have := h.s_size
  apply run_load (cur_obj h.s_obj L ds zs out) h.s_live (by omega) (by simp; omega)
    (by exact_mod_cast ha)
  rw [show ((L.so : Int) + (c : Int)).toNat = L.so + c by omega, show (8 / 8 : Nat) = 1 from rfl,
    cur_read_s h ds zs out c 1 hc,
    readBytes_put_out _ _ _ _ _ hout (by omega), hv, decode8_val]

/-- A pointer field of the `DState` that `ds` does not cover. -/
theorem loadPtr_s_ro (h : LayOk glob m L) {ds : List (Nat × List Byte)} {c : Nat}
    (hout : ∀ f ∈ ds, f.1 + f.2.length ≤ c ∨ c + 8 ≤ f.1) (hc : c + 8 ≤ 64084)
    (ha : (L.so + c) % 8 = 0) {p : Ptr}
    (hv : readBytes L.os.bytes (L.so + c) 8 = encodePtr p) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (loadPtr (.mem L.sb ((L.so : Int) + (c : Int))) 8).run (cur m L ds zs out) =
      .ok (p, cur m L ds zs out) := by
  have := h.s_size
  apply run_loadPtr (cur_obj h.s_obj L ds zs out) h.s_live (by omega) (by simp; omega) (by omega)
  rw [show ((L.so : Int) + (c : Int)).toNat = L.so + c by omega,
    cur_read_s h ds zs out c 8 hc,
    readBytes_put_out _ _ _ _ _ hout (by omega), hv, decodePtr_encodePtr]

/-- A store to a field of the `DState` among `ds`. -/
theorem storeBytes_s (h : LayOk glob m L) {ds : List (Nat × List Byte)} (hd : Disj ds) {c : Nat}
    {v w : List Byte} (hm : (c, v) ∈ ds) (hl : v.length = w.length)
    (hall : ∀ f ∈ ds, f.1 = c → f.2.length = w.length) (hc : c + w.length ≤ 64084) {a : Nat}
    (ha : (L.so + c) % a = 0) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (storeBytes w (.mem L.sb ((L.so : Int) + (c : Int))) a).run (cur m L ds zs out) =
      .ok ((), cur m L (setField ds c w) zs out) := by
  have := h.s_size
  rw [run_storeBytes (cur_obj h.s_obj L ds zs out) h.s_live h.s_wr (by omega) (by simp; omega)
    (by exact_mod_cast ha)]
  congr 2
  rw [show ((L.so : Int) + (c : Int)).toNat = L.so + c by omega]
  apply cur_set_sb h (by omega) (by omega)
  exact writeBytes_put _ _ _ hd c v w hm hl hall

/-! ### The `bz_stream` -/

theorem gep_z (h : LayOk glob m L) (d : Int) (h0 : 0 ≤ d) (hd : d ≤ 44)
    (ds zs : List (Nat × List Byte)) (out : List UInt8) :
    (gep (.mem L.zb (L.zo : Int)) [d]).run (cur m L ds zs out) =
      .ok (.mem L.zb (L.zo + d), cur m L ds zs out) := by
  have := h.z_size
  rw [run_gep (cur_obj h.z_obj L ds zs out) h.z_live (by simp [inbounds]; omega)]
  simp

theorem load_z32 (h : LayOk glob m L) {zs : List (Nat × List Byte)} (hd : Disj zs) {c : Nat}
    {v : BitVec 32} (hm : (c, encode 32 v) ∈ zs) (hlo : 24 ≤ c) (hc : c + 4 ≤ 44) {a : Nat}
    (ha : (L.zo + c) % a = 0) (ds : List (Nat × List Byte)) (out : List UInt8) :
    (load 32 (.mem L.zb ((L.zo : Int) + (c : Int))) a).run (cur m L ds zs out) =
      .ok (v, cur m L ds zs out) := by
  have := h.z_size
  apply run_load (cur_obj h.z_obj L ds zs out) h.z_live (by omega) (by simp; omega)
    (by exact_mod_cast ha)
  have e := readBytes_put_field L.oz.bytes L.zo zs hd c (encode 32 v) hm (by simp; omega)
  rw [encode32_length] at e
  rw [show ((L.zo : Int) + (c : Int)).toNat = L.zo + c by omega, show (32 / 8 : Nat) = 4 from rfl,
    cur_read_z h ds zs out c 4 hlo hc, e, decode_encode32]

theorem loadPtr_z (h : LayOk glob m L) {zs : List (Nat × List Byte)} (hd : Disj zs) {c : Nat}
    {p : Ptr} (hm : (c, encodePtr p) ∈ zs) (hlo : 24 ≤ c) (hc : c + 8 ≤ 44)
    (ha : (L.zo + c) % 8 = 0) (ds : List (Nat × List Byte)) (out : List UInt8) :
    (loadPtr (.mem L.zb ((L.zo : Int) + (c : Int))) 8).run (cur m L ds zs out) =
      .ok (p, cur m L ds zs out) := by
  have := h.z_size
  apply run_loadPtr (cur_obj h.z_obj L ds zs out) h.z_live (by omega) (by simp; omega) (by omega)
  have e := readBytes_put_field L.oz.bytes L.zo zs hd c (encodePtr p) hm (by simp; omega)
  rw [encodePtr_length] at e
  rw [show ((L.zo : Int) + (c : Int)).toNat = L.zo + c by omega,
    cur_read_z h ds zs out c 8 hlo hc, e, decodePtr_encodePtr]

theorem storeBytes_z (h : LayOk glob m L) {zs : List (Nat × List Byte)} (hd : Disj zs) {c : Nat}
    {v w : List Byte} (hm : (c, v) ∈ zs) (hl : v.length = w.length)
    (hall : ∀ f ∈ zs, f.1 = c → f.2.length = w.length) (hlo : 24 ≤ c)
    (hc : c + w.length ≤ 44) {a : Nat} (ha : (L.zo + c) % a = 0)
    (ds : List (Nat × List Byte)) (out : List UInt8) :
    (storeBytes w (.mem L.zb ((L.zo : Int) + (c : Int))) a).run (cur m L ds zs out) =
      .ok ((), cur m L ds (setField zs c w) out) := by
  have := h.z_size
  rw [run_storeBytes (cur_obj h.z_obj L ds zs out) h.z_live h.z_wr (by omega) (by simp; omega)
    (by exact_mod_cast ha)]
  congr 2
  rw [show ((L.zo : Int) + (c : Int)).toNat = L.zo + c by omega]
  apply cur_set_zb h (by omega) (by omega)
  exact writeBytes_put _ _ _ hd c v w hm hl hall

/-! ### The output -/

/-- The original `next_out` after reporting `n` bytes. -/
def np (L : Lay) (n : Nat) : Ptr :=
  if n = 0 then L.nextOut else .mem L.ob ((L.oo + n : Nat) : Int)

theorem np_of_buffer (h : LayOk glob m L) (hb : L.oo < L.limit) (n : Nat) :
    np L n = .mem L.ob ((L.oo + n : Nat) : Int) := by
  cases n <;> simp [np, h.b_ptr hb]

/-- `next_out + 1` (`bzlib.c:550`, `bzlib.c:618`, `bzlib.c:628`). -/
theorem gep_out (h : LayOk glob m L) (n : Nat) (hn : L.oo + n + 1 ≤ L.limit)
    (ds zs : List (Nat × List Byte)) (out : List UInt8) :
    (gep (np L n) [1]).run (cur m L ds zs out) =
      .ok (np L (n + 1), cur m L ds zs out) := by
  have hb : L.oo < L.limit := by omega
  have := h.b_size hb
  rw [np_of_buffer h hb, np_of_buffer h hb,
    run_gep (cur_obj (h.b_obj hb) L ds zs out) (h.b_live hb) (by simp [inbounds]; omega)]
  simp
  omega

/-- Append `x` to the output (`bzlib.c:547`, `bzlib.c:615`, `bzlib.c:626`). -/
theorem store_out (h : LayOk glob m L) (out : List UInt8)
    (hn : L.oo + out.length < L.limit) (x : UInt8) (ds zs : List (Nat × List Byte)) :
    (store (Bits.ofBitVec x.toBitVec) (np L out.length) 1).run (cur m L ds zs out) =
      .ok ((), cur m L ds zs (out ++ [x])) := by
  have hb : L.oo < L.limit := by omega
  have := h.b_size hb
  rw [np_of_buffer h hb, run_store (cur_obj (h.b_obj hb) L ds zs out) (h.b_live hb) (h.b_wr hb)
    (by omega) (by simp; omega) (by omega)]
  congr 2
  apply cur_set_ob h hb (by omega) (by rw [encode8, List.length_singleton]; omega)
  rw [show ((L.oo + out.length : Nat) : Int).toNat = L.oo + (outBytes out).length by
      simp only [outBytes_length]; omega,
    encode8, outBytes_append, writeBytes_append]

/-! ### `ll16` and `ll4` -/

theorem decode_encode16 (v : BitVec 16) : decode 16 (encode 16 v) = some v := by
  have e : encode 16 v = [.val (v.extractLsb' 0 8), .val (v.extractLsb' 8 8)] := by
    simp [encode, List.range_succ]
  rw [e]
  simp only [decode, decodeNat, Option.map_some, Option.some.injEq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have := v.isLt
  omega

/-- `&ll16[t]`. -/
theorem gep_ll16 (h : LayOk glob m L) {nb : Nat} (t : Nat) (ht : L.lo + 2 * t ≤ L.oll.bytes.size)
    (ht32 : t < 2 ^ 32) (X : Mem) (hX : TableView X L nb) :
    (gep (.mem L.lb (L.lo : Int)) [((BitVec.ofNat 32 t).setWidth 64).toInt * 2]).run X =
      .ok (.mem L.lb ((L.lo + 2 * t : Nat) : Int), X) := by
  obtain ⟨⟨a, ha, hs, _⟩, _⟩ := hX
  rw [run_gep ha h.l_live (by simp [inbounds, hs, toInt_setWidth64_ofNat32 t ht32]; omega)]
  simp [toInt_setWidth64_ofNat32 t ht32]
  omega

/-- `ll16[t]`. -/
theorem load_ll16 (h : LayOk glob m L) {nb : Nat} (t : Nat) (hi : t < nb)
    (ht : L.lo + 2 * t + 2 ≤ L.oll.bytes.size)
    (v : BitVec 16) (hv : readBytes L.oll.bytes (L.lo + 2 * t) 2 = encode 16 v) (X : Mem)
    (hX : TableView X L nb) :
    (load 16 (.mem L.lb ((L.lo + 2 * t : Nat) : Int)) 2).run X = .ok (v, X) := by
  have := h.l_align
  obtain ⟨⟨a, ha, hs, he⟩, _⟩ := hX
  apply run_load ha h.l_live (by omega) (by simp [hs]; omega) (by omega)
  rw [show ((L.lo + 2 * t : Nat) : Int).toNat = L.lo + 2 * t by omega,
    show (16 / 8 : Nat) = 2 from rfl, he t hi, hv, decode_encode16]

/-- `&ll4[t >> 1]`. -/
theorem gep_ll4 (h : LayOk glob m L) {nb : Nat} (t : Nat) (ht : L.qo + t / 2 < L.oq.bytes.size)
    (ht32 : t < 2 ^ 32) (X : Mem) (hX : TableView X L nb) :
    (gep (.mem L.qb (L.qo : Int)) [((BitVec.ofNat 32 (t / 2)).setWidth 64).toInt]).run X =
      .ok (.mem L.qb ((L.qo + t / 2 : Nat) : Int), X) := by
  obtain ⟨_, ⟨a, ha, hs, _⟩⟩ := hX
  rw [run_gep ha h.q_live
    (by simp [inbounds, hs, toInt_setWidth64_ofNat32 (t / 2) (by omega)]; omega)]
  simp [toInt_setWidth64_ofNat32 (t / 2) (by omega)]

/-- `ll4[t >> 1]`: the byte as it is, its undefined bits included. -/
theorem load_ll4 (h : LayOk glob m L) {nb : Nat} (t : Nat) (hi : t < nb)
    (ht : L.qo + t / 2 < L.oq.bytes.size) {v d : BitVec 8}
    (hv : (L.oq.bytes[L.qo + t / 2]!).bits = some (v, d)) (X : Mem) (hX : TableView X L nb) :
    ∃ tag, (load 8 (.mem L.qb ((L.qo + t / 2 : Nat) : Int)) 1).run X =
      .ok (⟨v, d, tag⟩, X) := by
  obtain ⟨_, ⟨a, ha, hs, he⟩⟩ := hX
  have hr : readBytes a (L.qo + t / 2) 1 = [L.oq.bytes[L.qo + t / 2]!] := by
    rw [readBytes_eq _ _ _ (by omega), ← he t hi]
    simp
  refine ⟨addressTag [L.oq.bytes[L.qo + t / 2]!], ?_⟩
  unfold load
  rw [run_bind, run_access ha h.q_live (by omega) (by simp [hs]; omega) (by omega)]
  simp only [show ((L.qo + t / 2 : Nat) : Int).toNat = L.qo + t / 2 by omega,
    show (8 / 8 : Nat) = 1 from rfl, hr, asInteger, Bits.decode, decodeNat2, hv]
  simp only [Nat.mul_zero, Nat.add_zero, Option.map_some, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]
  rfl
/-! ### `BZ2_crc32Table` -/

/-- `&BZ2_crc32Table[i]`. -/
theorem gep_table (h : LayOk glob m L) (v : BitVec 32) (hv : v.toNat < 256) (X : Mem)
    (hX : X[L.cb]? = some L.ocrc) :
    (gep (glob "BZ2_crc32Table") [(v.setWidth 64).toInt * 4]).run X =
      .ok (.mem L.cb ((L.co + 4 * v.toNat : Nat) : Int), X) := by
  have := h.c_size
  have hi : (v.setWidth 64).toInt = (v.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega)]
    split <;> omega
  rw [h.c_glob, run_gep hX h.c_live (by simp [inbounds, hi]; omega)]
  simp [hi]
  omega

/-- `BZ2_crc32Table[i]`: the Oracle's table entry. -/
theorem load_table (h : LayOk glob m L) (i : Nat) (hi : i < 256) (X : Mem)
    (hX : X[L.cb]? = some L.ocrc) :
    (load 32 (.mem L.cb ((L.co + 4 * i : Nat) : Int)) 4).run X =
      .ok ((Crc.table[i]!).toBitVec, X) := by
  have := h.c_size
  have := h.c_align
  apply run_load hX h.c_live (by omega) (by simp; omega) (by omega)
  rw [show ((L.co + 4 * i : Nat) : Int).toNat = L.co + 4 * i by omega,
    show (32 / 8 : Nat) = 4 from rfl, h.c_entries i hi, decode_encode32]

/-! ### `BZ2_rNums` -/

/-- `&BZ2_rNums[t]`. -/
theorem gep_rnums (hr : RandOk glob m L) (t : Nat) (ht : t < 512) (X : Mem)
    (hX : X[L.rb]? = some L.orn) :
    (gep (glob "BZ2_rNums") [((BitVec.ofNat 32 t).signExtend 64).toInt * 4]).run X =
      .ok (.mem L.rb ((L.ro + 4 * t : Nat) : Int), X) := by
  have := hr.r_size
  rw [hr.r_glob, run_gep hX hr.r_live
    (by simp [inbounds, toInt_signExtend_ofNat32 t (by omega)]; omega)]
  simp [toInt_signExtend_ofNat32 t (by omega)]
  omega

/-- `BZ2_rNums[t]`: the Oracle's entry. -/
theorem load_rnums (hr : RandOk glob m L) (t : Nat) (ht : t < 512) (X : Mem)
    (hX : X[L.rb]? = some L.orn) :
    (load 32 (.mem L.rb ((L.ro + 4 * t : Nat) : Int)) 4).run X =
      .ok (BitVec.ofNat 32 Rand.rNums[t]!, X) := by
  have := hr.r_size
  have := hr.r_align
  apply run_load hX hr.r_live (by omega) (by simp; omega) (by omega)
  rw [show ((L.ro + 4 * t : Nat) : Int).toNat = L.ro + 4 * t by omega,
    show (32 / 8 : Nat) = 4 from rfl, hr.r_entries t ht, decode_encode32]

end ops

end Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL
