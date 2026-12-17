import fn.unRLE_obuf_to_output_FAST.Mem
import Bzip2.Oracle.Stream.Decompress.Output

/-!
# `unRLE_obuf_to_output_FAST`: the objects in memory

`unRLE_obuf_to_output_FAST (DState* s)` (`bzlib.c:535-682`) reads and writes these fields of
`*s` (`bzlib_private.h:347-440`; the offsets are the IR's, `Lifted.lean`):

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
| `UInt32* tt` | 3152 | the pointer, and `tt[0 .. nblock)` | the same pointer back (`bzlib.c:675`) |
| `UInt32 calculatedBlockCRC` | 3184 | yes | yes |
| `Int32 save_nblock` | 64080 | yes | no |

these of `*s->strm` (`bzlib.h:43-60`): `next_out` (24, a pointer), `avail_out` (32),
`total_out_lo32` (36) and `total_out_hi32` (40), all read and written; the bytes from `next_out`
on, written; and the globals `BZ2_crc32Table` (`crctable.c`) and, for a randomised block,
`BZ2_rNums` (`randtable.c`), read.

This module describes the memory during the call:

* `Lay`: where the objects are;
* `put bs base fs` (`Mem.lean`): an object's bytes with fields written over them; `fastDs`,
  `randDs` and `zsF` are the fields of the `DState` (without and with the randomisation mask's)
  and of the `bz_stream`, from their values (`DSv`, `ZSv`);
* `cur m L ds zs out`: the memory `m` with the `DState`'s fields `ds`, the `bz_stream`'s fields
  `zs`, and the bytes `out` written from `next_out` as the call found it;
* `LayOk`: what the proof assumes of the objects, apart from what the fields hold.

Then each operation the lifted code performs is stated as a rewrite of `cur` without side
conditions (`gep_s`, `load_len_r`, `store_crc_f`, ...), as round 0's proof does (`RECIPES.md`,
step 2).
-/

namespace Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST

open Bzip2.Bridge Bzip2.Oracle Bzip2.Oracle.Decompress.Block

/-- Where the objects the function touches are: the `DState` (object `sb`, from byte `so`), the
`bz_stream`, the output buffer (`next_out` is byte `oo` of object `ob` at the call), `tt`, and the
globals `BZ2_crc32Table` and `BZ2_rNums`; each with the object memory holds at the call. -/
structure Lay where
  sb : Nat
  so : Nat
  os : Obj
  zb : Nat
  zo : Nat
  oz : Obj
  ob : Nat
  oo : Nat
  obuf : Obj
  tb : Nat
  tof : Nat
  ott : Obj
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

/-- The memory during the call: `m` with the `DState`'s fields `ds`, the `bz_stream`'s fields
`zs`, and the bytes `out` from `next_out` as the call found it. -/
def cur (m : Mem) (L : Lay) (ds zs : List (Nat × List Byte)) (out : List UInt8) : Mem :=
  ((m.set! L.sb { L.os with bytes := put L.os.bytes L.so ds }).set! L.zb
    { L.oz with bytes := put L.oz.bytes L.zo zs }).set! L.ob
    { L.obuf with bytes := writeBytes L.obuf.bytes L.oo (outBytes out) }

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
  b_obj : m[L.ob]? = some L.obuf
  b_live : L.obuf.live = true
  b_wr : L.obuf.writable = true
  t_obj : m[L.tb]? = some L.ott
  t_live : L.ott.live = true
  t_align : L.tof % 4 = 0
  c_glob : glob "BZ2_crc32Table" = .mem L.cb L.co
  c_obj : m[L.cb]? = some L.ocrc
  c_live : L.ocrc.live = true
  c_align : L.co % 4 = 0
  c_size : L.co + 1024 ≤ L.ocrc.bytes.size
  c_entries : ∀ i < 256,
    readBytes L.ocrc.bytes (L.co + 4 * i) 4 = encode 32 (Crc.table[i]!).toBitVec
  s_z : L.sb ≠ L.zb
  s_b : L.sb ≠ L.ob
  z_b : L.zb ≠ L.ob
  t_s : L.tb ≠ L.sb
  t_z : L.tb ≠ L.zb
  t_b : L.tb ≠ L.ob
  c_s : L.cb ≠ L.sb
  c_z : L.cb ≠ L.zb
  c_b : L.cb ≠ L.ob
  strm : readBytes L.os.bytes L.so 8 = encodePtr (.mem L.zb L.zo)
  ttp : readBytes L.os.bytes (L.so + 3152) 8 = encodePtr (.mem L.tb L.tof)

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
  r_b : L.rb ≠ L.ob

theorem lt_size_of_get? {α : Type} {a : Array α} {i : Nat} {x : α} (h : a[i]? = some x) :
    i < a.size := by
  rcases Nat.lt_or_ge i a.size with h' | h'
  · exact h'
  · simp [Array.getElem?_eq_none h'] at h

theorem set!_self {m : Mem} {b : Nat} {o : Obj} (h : m[b]? = some o) : m.set! b o = m := by
  have hlt := lt_size_of_get? h
  have : m[b] = o := by simpa [hlt] using h
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.set!]
    by_cases hi : b = i
    · subst hi; simp [this]
    · exact Array.getElem_setIfInBounds_ne _ hi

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

theorem cur_sb (h : LayOk glob m L) (ds zs : List (Nat × List Byte)) (out : List UInt8) :
    (cur m L ds zs out)[L.sb]? = some { L.os with bytes := put L.os.bytes L.so ds } := by
  have := lt_size_of_get? h.s_obj
  simp only [cur, Array.set!, Array.getElem?_setIfInBounds_ne (Ne.symm h.s_b),
    Array.getElem?_setIfInBounds_ne (Ne.symm h.s_z)]
  rw [Array.getElem?_setIfInBounds_self_of_lt this]

theorem cur_zb (h : LayOk glob m L) (ds zs : List (Nat × List Byte)) (out : List UInt8) :
    (cur m L ds zs out)[L.zb]? = some { L.oz with bytes := put L.oz.bytes L.zo zs } := by
  have := lt_size_of_get? h.z_obj
  simp only [cur, Array.set!, Array.getElem?_setIfInBounds_ne (Ne.symm h.z_b)]
  rw [Array.getElem?_setIfInBounds_self_of_lt (by simpa using this)]

theorem cur_ob (h : LayOk glob m L) (ds zs : List (Nat × List Byte)) (out : List UInt8) :
    (cur m L ds zs out)[L.ob]? =
      some { L.obuf with bytes := writeBytes L.obuf.bytes L.oo (outBytes out) } := by
  have := lt_size_of_get? h.b_obj
  simp only [cur, Array.set!]
  rw [Array.getElem?_setIfInBounds_self_of_lt (by simpa using this)]

/-- The other objects are as in `m`. -/
theorem cur_other (ds zs : List (Nat × List Byte)) (out : List UInt8) {b : Nat} (h1 : b ≠ L.sb)
    (h2 : b ≠ L.zb) (h3 : b ≠ L.ob) : (cur m L ds zs out)[b]? = m[b]? := by
  simp only [cur, Array.set!, Array.getElem?_setIfInBounds_ne (Ne.symm h1),
    Array.getElem?_setIfInBounds_ne (Ne.symm h2), Array.getElem?_setIfInBounds_ne (Ne.symm h3)]

theorem cur_tb (h : LayOk glob m L) (ds zs : List (Nat × List Byte)) (out : List UInt8) :
    (cur m L ds zs out)[L.tb]? = some L.ott := by
  rw [cur_other ds zs out h.t_s h.t_z h.t_b, h.t_obj]

theorem cur_cb (h : LayOk glob m L) (ds zs : List (Nat × List Byte)) (out : List UInt8) :
    (cur m L ds zs out)[L.cb]? = some L.ocrc := by
  rw [cur_other ds zs out h.c_s h.c_z h.c_b, h.c_obj]

theorem cur_rb (hr : RandOk glob m L) (ds zs : List (Nat × List Byte)) (out : List UInt8) :
    (cur m L ds zs out)[L.rb]? = some L.orn := by
  rw [cur_other ds zs out hr.r_s hr.r_z hr.r_b, hr.r_obj]

theorem cur_set_sb (h : LayOk glob m L) (ds ds' zs : List (Nat × List Byte)) (out : List UInt8)
    (B : Array Byte) (hB : B = put L.os.bytes L.so ds') :
    (cur m L ds zs out).set! L.sb
        { { L.os with bytes := put L.os.bytes L.so ds } with bytes := B } =
      cur m L ds' zs out := by
  subst hB
  have hsz := lt_size_of_get? h.s_obj
  apply Array.ext_getElem?
  intro i
  simp only [cur, Array.set!, Array.getElem?_setIfInBounds, Array.size_setIfInBounds]
  have := h.s_z
  have := h.s_b
  split_ifs <;> simp_all

theorem cur_set_zb (h : LayOk glob m L) (ds zs zs' : List (Nat × List Byte)) (out : List UInt8)
    (B : Array Byte) (hB : B = put L.oz.bytes L.zo zs') :
    (cur m L ds zs out).set! L.zb
        { { L.oz with bytes := put L.oz.bytes L.zo zs } with bytes := B } =
      cur m L ds zs' out := by
  subst hB
  apply Array.ext_getElem?
  intro i
  simp only [cur, Array.set!, Array.getElem?_setIfInBounds, Array.size_setIfInBounds]
  have := h.z_b
  split_ifs <;> simp_all

theorem cur_set_ob (ds zs : List (Nat × List Byte)) (out out' : List UInt8) (B : Array Byte)
    (hB : B = writeBytes L.obuf.bytes L.oo (outBytes out')) :
    (cur m L ds zs out).set! L.ob
        { { L.obuf with bytes := writeBytes L.obuf.bytes L.oo (outBytes out) } with bytes := B } =
      cur m L ds zs out' := by
  subst hB
  simp [cur, Array.set!]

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
  rw [run_gep (cur_sb h ds zs out) h.s_live (by simp [inbounds]; omega)]
  simp

theorem gep_s0 (h : LayOk glob m L) (ds zs : List (Nat × List Byte)) (out : List UInt8) :
    (gep (.mem L.sb (L.so : Int)) []).run (cur m L ds zs out) =
      .ok (.mem L.sb (L.so : Int), cur m L ds zs out) := by
  have := h.s_size
  rw [run_gep (cur_sb h ds zs out) h.s_live (by simp [inbounds]; omega)]
  simp

/-- A 32-bit field of the `DState` among `ds`. -/
theorem load_s32 (h : LayOk glob m L) {ds : List (Nat × List Byte)} (hd : Disj ds) {c : Nat}
    {v : BitVec 32} (hm : (c, encode 32 v) ∈ ds) (hc : c + 4 ≤ 64084) {a : Nat}
    (ha : (L.so + c) % a = 0) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (load 32 (.mem L.sb ((L.so : Int) + (c : Int))) a).run (cur m L ds zs out) =
      .ok (v, cur m L ds zs out) := by
  have := h.s_size
  apply run_load (cur_sb h ds zs out) h.s_live (by omega) (by simp; omega) (by exact_mod_cast ha)
  have e := readBytes_put_field L.os.bytes L.so ds hd c (encode 32 v) hm (by simp; omega)
  rw [encode32_length] at e
  rw [show ((L.so : Int) + (c : Int)).toNat = L.so + c by omega, show (32 / 8 : Nat) = 4 from rfl,
    e, decode_encode32]

/-- A 32-bit field of the `DState` that `ds` does not cover. -/
theorem load_s32_ro (h : LayOk glob m L) {ds : List (Nat × List Byte)} {c : Nat}
    (hout : ∀ f ∈ ds, f.1 + f.2.length ≤ c ∨ c + 4 ≤ f.1) (hc : c + 4 ≤ 64084) {a : Nat}
    (ha : (L.so + c) % a = 0) {v : BitVec 32}
    (hv : readBytes L.os.bytes (L.so + c) 4 = encode 32 v) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (load 32 (.mem L.sb ((L.so : Int) + (c : Int))) a).run (cur m L ds zs out) =
      .ok (v, cur m L ds zs out) := by
  have := h.s_size
  apply run_load (cur_sb h ds zs out) h.s_live (by omega) (by simp; omega) (by exact_mod_cast ha)
  rw [show ((L.so : Int) + (c : Int)).toNat = L.so + c by omega, show (32 / 8 : Nat) = 4 from rfl,
    readBytes_put_out _ _ _ _ _ hout (by omega), hv, decode_encode32]

/-- An 8-bit field of the `DState` among `ds`. -/
theorem load_s8 (h : LayOk glob m L) {ds : List (Nat × List Byte)} (hd : Disj ds) {c : Nat}
    {v : BitVec 8} (hm : (c, [Byte.val v]) ∈ ds) (hc : c + 1 ≤ 64084) {a : Nat}
    (ha : (L.so + c) % a = 0) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (load 8 (.mem L.sb ((L.so : Int) + (c : Int))) a).run (cur m L ds zs out) =
      .ok (v, cur m L ds zs out) := by
  have := h.s_size
  apply run_load (cur_sb h ds zs out) h.s_live (by omega) (by simp; omega) (by exact_mod_cast ha)
  have e := readBytes_put_field L.os.bytes L.so ds hd c [Byte.val v] hm (by simp; omega)
  rw [show ((L.so : Int) + (c : Int)).toNat = L.so + c by omega, show (8 / 8 : Nat) = 1 from rfl]
  rw [show (1 : Nat) = [Byte.val v].length from rfl, e, decode8_val]

/-- An 8-bit field of the `DState` that `ds` does not cover. -/
theorem load_s8_ro (h : LayOk glob m L) {ds : List (Nat × List Byte)} {c : Nat}
    (hout : ∀ f ∈ ds, f.1 + f.2.length ≤ c ∨ c + 1 ≤ f.1) (hc : c + 1 ≤ 64084) {a : Nat}
    (ha : (L.so + c) % a = 0) {v : BitVec 8}
    (hv : readBytes L.os.bytes (L.so + c) 1 = [.val v]) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (load 8 (.mem L.sb ((L.so : Int) + (c : Int))) a).run (cur m L ds zs out) =
      .ok (v, cur m L ds zs out) := by
  have := h.s_size
  apply run_load (cur_sb h ds zs out) h.s_live (by omega) (by simp; omega) (by exact_mod_cast ha)
  rw [show ((L.so : Int) + (c : Int)).toNat = L.so + c by omega, show (8 / 8 : Nat) = 1 from rfl,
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
  apply run_loadPtr (cur_sb h ds zs out) h.s_live (by omega) (by simp; omega) (by omega)
  rw [show ((L.so : Int) + (c : Int)).toNat = L.so + c by omega,
    readBytes_put_out _ _ _ _ _ hout (by omega), hv, decodePtr_encodePtr]

/-- A store to a field of the `DState` among `ds`. -/
theorem storeBytes_s (h : LayOk glob m L) {ds : List (Nat × List Byte)} (hd : Disj ds) {c : Nat}
    {v w : List Byte} (hm : (c, v) ∈ ds) (hl : v.length = w.length)
    (hall : ∀ f ∈ ds, f.1 = c → f.2.length = w.length) (hc : c + w.length ≤ 64084) {a : Nat}
    (ha : (L.so + c) % a = 0) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (storeBytes w (.mem L.sb ((L.so : Int) + (c : Int))) a).run (cur m L ds zs out) =
      .ok ((), cur m L (setField ds c w) zs out) := by
  have := h.s_size
  rw [run_storeBytes (cur_sb h ds zs out) h.s_live h.s_wr (by omega) (by simp; omega)
    (by exact_mod_cast ha)]
  congr 2
  apply cur_set_sb h
  rw [show ((L.so : Int) + (c : Int)).toNat = L.so + c by omega]
  exact writeBytes_put _ _ _ hd c v w hm hl hall

/-- The pointer `tt` stored back where it was read from (`bzlib.c:675`): nothing changes. -/
theorem storePtr_tt (h : LayOk glob m L) {ds : List (Nat × List Byte)}
    (hout : ∀ f ∈ ds, f.1 + f.2.length ≤ 3152 ∨ 3160 ≤ f.1) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (storePtr (.mem L.tb L.tof) (.mem L.sb ((L.so : Int) + 3152)) 8).run (cur m L ds zs out) =
      .ok ((), cur m L ds zs out) := by
  have := h.s_size
  have := h.s_align
  rw [run_storePtr (cur_sb h ds zs out) h.s_live h.s_wr (by omega) (by simp; omega) (by omega)]
  congr 2
  apply cur_set_sb h
  rw [show ((L.so : Int) + 3152).toNat = L.so + 3152 by omega]
  apply ext!
  · simp [writeBytes_size]
  · intro p hp
    have hp' : p < L.os.bytes.size := by simpa [writeBytes_size] using hp
    rw [writeBytes_get! _ _ _ _ (by simpa using hp')]
    split_ifs with h1
    · -- the pointer's bytes are those already there
      have e := readBytes_put_out L.os.bytes L.so ds 3152 8 (by simpa using hout) (by omega)
      rw [h.ttp] at e
      have := congrArg (fun l => l[p - (L.so + 3152)]!) e
      rw [← this, readBytes_eq _ _ _ (by simp; omega)]
      simp only [encodePtr_length] at h1
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
      simp only [Option.map_some, Option.getD_some]
      rw [show L.so + 3152 + (p - (L.so + 3152)) = p by omega]
    · rfl

/-! ### The `bz_stream` -/

theorem gep_z (h : LayOk glob m L) (d : Int) (h0 : 0 ≤ d) (hd : d ≤ 44)
    (ds zs : List (Nat × List Byte)) (out : List UInt8) :
    (gep (.mem L.zb (L.zo : Int)) [d]).run (cur m L ds zs out) =
      .ok (.mem L.zb (L.zo + d), cur m L ds zs out) := by
  have := h.z_size
  rw [run_gep (cur_zb h ds zs out) h.z_live (by simp [inbounds]; omega)]
  simp

theorem load_z32 (h : LayOk glob m L) {zs : List (Nat × List Byte)} (hd : Disj zs) {c : Nat}
    {v : BitVec 32} (hm : (c, encode 32 v) ∈ zs) (hc : c + 4 ≤ 44) {a : Nat}
    (ha : (L.zo + c) % a = 0) (ds : List (Nat × List Byte)) (out : List UInt8) :
    (load 32 (.mem L.zb ((L.zo : Int) + (c : Int))) a).run (cur m L ds zs out) =
      .ok (v, cur m L ds zs out) := by
  have := h.z_size
  apply run_load (cur_zb h ds zs out) h.z_live (by omega) (by simp; omega) (by exact_mod_cast ha)
  have e := readBytes_put_field L.oz.bytes L.zo zs hd c (encode 32 v) hm (by simp; omega)
  rw [encode32_length] at e
  rw [show ((L.zo : Int) + (c : Int)).toNat = L.zo + c by omega, show (32 / 8 : Nat) = 4 from rfl,
    e, decode_encode32]

theorem loadPtr_z (h : LayOk glob m L) {zs : List (Nat × List Byte)} (hd : Disj zs) {c : Nat}
    {p : Ptr} (hm : (c, encodePtr p) ∈ zs) (hc : c + 8 ≤ 44) (ha : (L.zo + c) % 8 = 0)
    (ds : List (Nat × List Byte)) (out : List UInt8) :
    (loadPtr (.mem L.zb ((L.zo : Int) + (c : Int))) 8).run (cur m L ds zs out) =
      .ok (p, cur m L ds zs out) := by
  have := h.z_size
  apply run_loadPtr (cur_zb h ds zs out) h.z_live (by omega) (by simp; omega) (by omega)
  have e := readBytes_put_field L.oz.bytes L.zo zs hd c (encodePtr p) hm (by simp; omega)
  rw [encodePtr_length] at e
  rw [show ((L.zo : Int) + (c : Int)).toNat = L.zo + c by omega, e, decodePtr_encodePtr]

theorem storeBytes_z (h : LayOk glob m L) {zs : List (Nat × List Byte)} (hd : Disj zs) {c : Nat}
    {v w : List Byte} (hm : (c, v) ∈ zs) (hl : v.length = w.length)
    (hall : ∀ f ∈ zs, f.1 = c → f.2.length = w.length) (hc : c + w.length ≤ 44) {a : Nat}
    (ha : (L.zo + c) % a = 0) (ds : List (Nat × List Byte)) (out : List UInt8) :
    (storeBytes w (.mem L.zb ((L.zo : Int) + (c : Int))) a).run (cur m L ds zs out) =
      .ok ((), cur m L ds (setField zs c w) out) := by
  have := h.z_size
  rw [run_storeBytes (cur_zb h ds zs out) h.z_live h.z_wr (by omega) (by simp; omega)
    (by exact_mod_cast ha)]
  congr 2
  apply cur_set_zb h
  rw [show ((L.zo : Int) + (c : Int)).toNat = L.zo + c by omega]
  exact writeBytes_put _ _ _ hd c v w hm hl hall

/-! ### The output -/

/-- `next_out + 1` (`bzlib.c:550`, `618`, `628`). -/
theorem gep_out (h : LayOk glob m L) (n : Nat) (hn : L.oo + n + 1 ≤ L.obuf.bytes.size)
    (ds zs : List (Nat × List Byte)) (out : List UInt8) :
    (gep (.mem L.ob ((L.oo + n : Nat) : Int)) [1]).run (cur m L ds zs out) =
      .ok (.mem L.ob ((L.oo + (n + 1) : Nat) : Int), cur m L ds zs out) := by
  rw [run_gep (cur_ob h ds zs out) h.b_live (by simp [inbounds, writeBytes_size]; omega)]
  simp
  omega

/-- `*next_out = x` (`bzlib.c:547`, `615`, `626`): `x` is appended to the output. -/
theorem store_out (h : LayOk glob m L) (out : List UInt8)
    (hn : L.oo + out.length < L.obuf.bytes.size) (x : UInt8) (ds zs : List (Nat × List Byte)) :
    (store x.toBitVec (.mem L.ob ((L.oo + out.length : Nat) : Int)) 1).run (cur m L ds zs out) =
      .ok ((), cur m L ds zs (out ++ [x])) := by
  rw [run_store (cur_ob h ds zs out) h.b_live h.b_wr (by omega)
    (by simp [writeBytes_size]; omega) (by omega)]
  congr 2
  apply cur_set_ob
  rw [show ((L.oo + out.length : Nat) : Int).toNat = L.oo + (outBytes out).length by
      simp only [outBytes_length]; omega,
    encode8, outBytes_append, writeBytes_append]

/-! ### `tt` -/

/-- `&tt[t]`. -/
theorem gep_tt (h : LayOk glob m L) (t : Nat) (ht : L.tof + 4 * t ≤ L.ott.bytes.size)
    (ht32 : t < 2 ^ 32) (X : Mem) (hX : X[L.tb]? = some L.ott) :
    (gep (.mem L.tb (L.tof : Int)) [((BitVec.ofNat 32 t).setWidth 64).toInt * 4]).run X =
      .ok (.mem L.tb ((L.tof + 4 * t : Nat) : Int), X) := by
  rw [run_gep hX h.t_live (by simp [inbounds, toInt_setWidth64_ofNat32 t ht32]; omega)]
  simp [toInt_setWidth64_ofNat32 t ht32]
  omega

/-- `tt[t]`. -/
theorem load_tt (h : LayOk glob m L) (t : Nat) (ht : L.tof + 4 * t + 4 ≤ L.ott.bytes.size)
    (v : BitVec 32) (hv : readBytes L.ott.bytes (L.tof + 4 * t) 4 = encode 32 v) (X : Mem)
    (hX : X[L.tb]? = some L.ott) :
    (load 32 (.mem L.tb ((L.tof + 4 * t : Nat) : Int)) 4).run X = .ok (v, X) := by
  have := h.t_align
  apply run_load hX h.t_live (by omega) (by simp; omega) (by omega)
  rw [show ((L.tof + 4 * t : Nat) : Int).toNat = L.tof + 4 * t by omega,
    show (32 / 8 : Nat) = 4 from rfl, hv, decode_encode32]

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

end Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST
