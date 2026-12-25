import fn.unRLE_obuf_to_output_SMALL.Layout

/-!
# `unRLE_obuf_to_output_SMALL`: each field access, as a rewrite of `cur`

`Layout.lean`'s lemmas (`load_s32`, `storeBytes_s`, ...) instantiated at each field the lifted
code accesses, with the alignment it uses, for the plain loop's fields (`fastDs`, suffix `_f`),
the randomised loop's (`randDs`, suffix `_r`) and the `bz_stream`'s (`zsF`). They have no side
conditions but `LayOk` (and, for the fields that are only read, what the field holds), so that
`simp only` can step through a block with them.
-/

namespace Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL

open Bzip2.Bridge

section
variable {glob : String → Ptr} {m : Mem} {L : Lay}

/-! ## The plain loop's fields -/

theorem load_ch_f (h : LayOk glob m L) (d : DSv) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (load 8 (.mem L.sb ((L.so : Int) + 12)) 4).run (cur m L (fastDs d) zs out) =
      .ok (d.ch, cur m L (fastDs d) zs out) := by
  have := h.s_align
  exact load_s8 h (fastDs_disj d) (c := 12) (by simp [fastDs]) (by norm_num) (by omega) zs out

theorem load_len_f (h : LayOk glob m L) (d : DSv) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (load 32 (.mem L.sb ((L.so : Int) + 16)) 8).run (cur m L (fastDs d) zs out) =
      .ok (d.len, cur m L (fastDs d) zs out) := by
  have := h.s_align
  exact load_s32 h (fastDs_disj d) (c := 16) (by simp [fastDs]) (by norm_num) (by omega) zs out

theorem load_tpos_f (h : LayOk glob m L) (d : DSv) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (load 32 (.mem L.sb ((L.so : Int) + 60)) 4).run (cur m L (fastDs d) zs out) =
      .ok (d.tpos, cur m L (fastDs d) zs out) := by
  have := h.s_align
  exact load_s32 h (fastDs_disj d) (c := 60) (by simp [fastDs]) (by norm_num) (by omega) zs out

theorem load_k0_f (h : LayOk glob m L) (d : DSv) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (load 32 (.mem L.sb ((L.so : Int) + 64)) 8).run (cur m L (fastDs d) zs out) =
      .ok (d.k0, cur m L (fastDs d) zs out) := by
  have := h.s_align
  exact load_s32 h (fastDs_disj d) (c := 64) (by simp [fastDs]) (by norm_num) (by omega) zs out

theorem load_used_f (h : LayOk glob m L) (d : DSv) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (load 32 (.mem L.sb ((L.so : Int) + 1092)) 4).run (cur m L (fastDs d) zs out) =
      .ok (d.used, cur m L (fastDs d) zs out) := by
  have := h.s_align
  exact load_s32 h (fastDs_disj d) (c := 1092) (by simp [fastDs]) (by norm_num) (by omega) zs out

theorem load_crc_f (h : LayOk glob m L) (d : DSv) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (load 32 (.mem L.sb ((L.so : Int) + 3184)) 8).run (cur m L (fastDs d) zs out) =
      .ok (d.crc, cur m L (fastDs d) zs out) := by
  have := h.s_align
  exact load_s32 h (fastDs_disj d) (c := 3184) (by simp [fastDs]) (by norm_num) (by omega) zs out

theorem store_ch_f (h : LayOk glob m L) (d : DSv) (v : BitVec 8) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (store (Bits.ofBitVec v) (.mem L.sb ((L.so : Int) + 12)) 4).run (cur m L (fastDs d) zs out) =
      .ok ((), cur m L (fastDs { d with ch := v }) zs out) := by
  have := h.s_align
  have e := storeBytes_s h (fastDs_disj d) (c := 12) (v := [.val d.ch]) (w := encode 8 v)
    (by simp [fastDs]) (by simp [encode]) (by simp [fastDs, encode]) (by simp [encode])
    (a := 4) (by omega) zs out
  rw [show setField (fastDs d) 12 (encode 8 v) = fastDs { d with ch := v } by
    simp [setField, fastDs, encode8]] at e
  unfold store
  rw [bytes_ofBitVec]
  exact e

theorem store_len_f (h : LayOk glob m L) (d : DSv) (v : BitVec 32) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (store (Bits.ofBitVec v) (.mem L.sb ((L.so : Int) + 16)) 8).run (cur m L (fastDs d) zs out) =
      .ok ((), cur m L (fastDs { d with len := v }) zs out) := by
  have := h.s_align
  have e := storeBytes_s h (fastDs_disj d) (c := 16) (v := encode 32 d.len) (w := encode 32 v)
    (by simp [fastDs]) (by simp) (by simp [fastDs]) (by simp) (a := 8) (by omega) zs out
  rw [show setField (fastDs d) 16 (encode 32 v) = fastDs { d with len := v } by
    simp [setField, fastDs]] at e
  unfold store
  rw [bytes_ofBitVec]
  exact e

theorem store_tpos_f (h : LayOk glob m L) (d : DSv) (v : BitVec 32) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (store (Bits.ofBitVec v) (.mem L.sb ((L.so : Int) + 60)) 4).run (cur m L (fastDs d) zs out) =
      .ok ((), cur m L (fastDs { d with tpos := v }) zs out) := by
  have := h.s_align
  have e := storeBytes_s h (fastDs_disj d) (c := 60) (v := encode 32 d.tpos) (w := encode 32 v)
    (by simp [fastDs]) (by simp) (by simp [fastDs]) (by simp) (a := 4) (by omega) zs out
  rw [show setField (fastDs d) 60 (encode 32 v) = fastDs { d with tpos := v } by
    simp [setField, fastDs]] at e
  unfold store
  rw [bytes_ofBitVec]
  exact e

theorem store_k0_f (h : LayOk glob m L) (d : DSv) (v : BitVec 32) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (store (Bits.ofBitVec v) (.mem L.sb ((L.so : Int) + 64)) 8).run (cur m L (fastDs d) zs out) =
      .ok ((), cur m L (fastDs { d with k0 := v }) zs out) := by
  have := h.s_align
  have e := storeBytes_s h (fastDs_disj d) (c := 64) (v := encode 32 d.k0) (w := encode 32 v)
    (by simp [fastDs]) (by simp) (by simp [fastDs]) (by simp) (a := 8) (by omega) zs out
  rw [show setField (fastDs d) 64 (encode 32 v) = fastDs { d with k0 := v } by
    simp [setField, fastDs]] at e
  unfold store
  rw [bytes_ofBitVec]
  exact e

theorem store_used_f (h : LayOk glob m L) (d : DSv) (v : BitVec 32) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (store (Bits.ofBitVec v) (.mem L.sb ((L.so : Int) + 1092)) 4).run (cur m L (fastDs d) zs out) =
      .ok ((), cur m L (fastDs { d with used := v }) zs out) := by
  have := h.s_align
  have e := storeBytes_s h (fastDs_disj d) (c := 1092) (v := encode 32 d.used) (w := encode 32 v)
    (by simp [fastDs]) (by simp) (by simp [fastDs]) (by simp) (a := 4) (by omega) zs out
  rw [show setField (fastDs d) 1092 (encode 32 v) = fastDs { d with used := v } by
    simp [setField, fastDs]] at e
  unfold store
  rw [bytes_ofBitVec]
  exact e

theorem store_crc_f (h : LayOk glob m L) (d : DSv) (v : BitVec 32) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (store (Bits.ofBitVec v) (.mem L.sb ((L.so : Int) + 3184)) 8).run (cur m L (fastDs d) zs out) =
      .ok ((), cur m L (fastDs { d with crc := v }) zs out) := by
  have := h.s_align
  have e := storeBytes_s h (fastDs_disj d) (c := 3184) (v := encode 32 d.crc) (w := encode 32 v)
    (by simp [fastDs]) (by simp) (by simp [fastDs]) (by simp) (a := 8) (by omega) zs out
  rw [show setField (fastDs d) 3184 (encode 32 v) = fastDs { d with crc := v } by
    simp [setField, fastDs]] at e
  unfold store
  rw [bytes_ofBitVec]
  exact e

/-! ## The randomised loop's fields -/

theorem load_ch_r (h : LayOk glob m L) (d : DSv) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (load 8 (.mem L.sb ((L.so : Int) + 12)) 4).run (cur m L (randDs d) zs out) =
      .ok (d.ch, cur m L (randDs d) zs out) := by
  have := h.s_align
  exact load_s8 h (randDs_disj d) (c := 12) (by simp [randDs]) (by norm_num) (by omega) zs out

theorem loadByte_ch_r (h : LayOk glob m L) (d : DSv) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (loadByte (.mem L.sb ((L.so : Int) + 12)) 4).run (cur m L (randDs d) zs out) =
      .ok (.val d.ch, cur m L (randDs d) zs out) := by
  have := h.s_align
  exact loadByte_s8 h (randDs_disj d) (c := 12) (by simp [randDs]) (by norm_num) (by omega) zs
    out

theorem load_len_r (h : LayOk glob m L) (d : DSv) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (load 32 (.mem L.sb ((L.so : Int) + 16)) 8).run (cur m L (randDs d) zs out) =
      .ok (d.len, cur m L (randDs d) zs out) := by
  have := h.s_align
  exact load_s32 h (randDs_disj d) (c := 16) (by simp [randDs]) (by norm_num) (by omega) zs out

theorem load_rn_r (h : LayOk glob m L) (d : DSv) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (load 32 (.mem L.sb ((L.so : Int) + 24)) 8).run (cur m L (randDs d) zs out) =
      .ok (d.rn, cur m L (randDs d) zs out) := by
  have := h.s_align
  exact load_s32 h (randDs_disj d) (c := 24) (by simp [randDs]) (by norm_num) (by omega) zs out

theorem load_rt_r (h : LayOk glob m L) (d : DSv) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (load 32 (.mem L.sb ((L.so : Int) + 28)) 4).run (cur m L (randDs d) zs out) =
      .ok (d.rt, cur m L (randDs d) zs out) := by
  have := h.s_align
  exact load_s32 h (randDs_disj d) (c := 28) (by simp [randDs]) (by norm_num) (by omega) zs out

theorem load_tpos_r (h : LayOk glob m L) (d : DSv) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (load 32 (.mem L.sb ((L.so : Int) + 60)) 4).run (cur m L (randDs d) zs out) =
      .ok (d.tpos, cur m L (randDs d) zs out) := by
  have := h.s_align
  exact load_s32 h (randDs_disj d) (c := 60) (by simp [randDs]) (by norm_num) (by omega) zs out

theorem load_k0_r (h : LayOk glob m L) (d : DSv) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (load 32 (.mem L.sb ((L.so : Int) + 64)) 8).run (cur m L (randDs d) zs out) =
      .ok (d.k0, cur m L (randDs d) zs out) := by
  have := h.s_align
  exact load_s32 h (randDs_disj d) (c := 64) (by simp [randDs]) (by norm_num) (by omega) zs out

theorem load_used_r (h : LayOk glob m L) (d : DSv) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (load 32 (.mem L.sb ((L.so : Int) + 1092)) 4).run (cur m L (randDs d) zs out) =
      .ok (d.used, cur m L (randDs d) zs out) := by
  have := h.s_align
  exact load_s32 h (randDs_disj d) (c := 1092) (by simp [randDs]) (by norm_num) (by omega) zs out

theorem load_crc_r (h : LayOk glob m L) (d : DSv) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (load 32 (.mem L.sb ((L.so : Int) + 3184)) 8).run (cur m L (randDs d) zs out) =
      .ok (d.crc, cur m L (randDs d) zs out) := by
  have := h.s_align
  exact load_s32 h (randDs_disj d) (c := 3184) (by simp [randDs]) (by norm_num) (by omega) zs out

theorem store_ch_r (h : LayOk glob m L) (d : DSv) (v : BitVec 8) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (store (Bits.ofBitVec v) (.mem L.sb ((L.so : Int) + 12)) 4).run (cur m L (randDs d) zs out) =
      .ok ((), cur m L (randDs { d with ch := v }) zs out) := by
  have := h.s_align
  have e := storeBytes_s h (randDs_disj d) (c := 12) (v := [.val d.ch]) (w := encode 8 v)
    (by simp [randDs]) (by simp [encode]) (by simp [randDs, encode]) (by simp [encode])
    (a := 4) (by omega) zs out
  rw [show setField (randDs d) 12 (encode 8 v) = randDs { d with ch := v } by
    simp [setField, randDs, encode8]] at e
  unfold store
  rw [bytes_ofBitVec]
  exact e

theorem store_len_r (h : LayOk glob m L) (d : DSv) (v : BitVec 32) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (store (Bits.ofBitVec v) (.mem L.sb ((L.so : Int) + 16)) 8).run (cur m L (randDs d) zs out) =
      .ok ((), cur m L (randDs { d with len := v }) zs out) := by
  have := h.s_align
  have e := storeBytes_s h (randDs_disj d) (c := 16) (v := encode 32 d.len) (w := encode 32 v)
    (by simp [randDs]) (by simp) (by simp [randDs]) (by simp) (a := 8) (by omega) zs out
  rw [show setField (randDs d) 16 (encode 32 v) = randDs { d with len := v } by
    simp [setField, randDs]] at e
  unfold store
  rw [bytes_ofBitVec]
  exact e

theorem store_rn_r (h : LayOk glob m L) (d : DSv) (v : BitVec 32) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (store (Bits.ofBitVec v) (.mem L.sb ((L.so : Int) + 24)) 8).run (cur m L (randDs d) zs out) =
      .ok ((), cur m L (randDs { d with rn := v }) zs out) := by
  have := h.s_align
  have e := storeBytes_s h (randDs_disj d) (c := 24) (v := encode 32 d.rn) (w := encode 32 v)
    (by simp [randDs]) (by simp) (by simp [randDs]) (by simp) (a := 8) (by omega) zs out
  rw [show setField (randDs d) 24 (encode 32 v) = randDs { d with rn := v } by
    simp [setField, randDs]] at e
  unfold store
  rw [bytes_ofBitVec]
  exact e

theorem store_rt_r (h : LayOk glob m L) (d : DSv) (v : BitVec 32) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (store (Bits.ofBitVec v) (.mem L.sb ((L.so : Int) + 28)) 4).run (cur m L (randDs d) zs out) =
      .ok ((), cur m L (randDs { d with rt := v }) zs out) := by
  have := h.s_align
  have e := storeBytes_s h (randDs_disj d) (c := 28) (v := encode 32 d.rt) (w := encode 32 v)
    (by simp [randDs]) (by simp) (by simp [randDs]) (by simp) (a := 4) (by omega) zs out
  rw [show setField (randDs d) 28 (encode 32 v) = randDs { d with rt := v } by
    simp [setField, randDs]] at e
  unfold store
  rw [bytes_ofBitVec]
  exact e

theorem store_tpos_r (h : LayOk glob m L) (d : DSv) (v : BitVec 32) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (store (Bits.ofBitVec v) (.mem L.sb ((L.so : Int) + 60)) 4).run (cur m L (randDs d) zs out) =
      .ok ((), cur m L (randDs { d with tpos := v }) zs out) := by
  have := h.s_align
  have e := storeBytes_s h (randDs_disj d) (c := 60) (v := encode 32 d.tpos) (w := encode 32 v)
    (by simp [randDs]) (by simp) (by simp [randDs]) (by simp) (a := 4) (by omega) zs out
  rw [show setField (randDs d) 60 (encode 32 v) = randDs { d with tpos := v } by
    simp [setField, randDs]] at e
  unfold store
  rw [bytes_ofBitVec]
  exact e

theorem store_k0_r (h : LayOk glob m L) (d : DSv) (v : BitVec 32) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (store (Bits.ofBitVec v) (.mem L.sb ((L.so : Int) + 64)) 8).run (cur m L (randDs d) zs out) =
      .ok ((), cur m L (randDs { d with k0 := v }) zs out) := by
  have := h.s_align
  have e := storeBytes_s h (randDs_disj d) (c := 64) (v := encode 32 d.k0) (w := encode 32 v)
    (by simp [randDs]) (by simp) (by simp [randDs]) (by simp) (a := 8) (by omega) zs out
  rw [show setField (randDs d) 64 (encode 32 v) = randDs { d with k0 := v } by
    simp [setField, randDs]] at e
  unfold store
  rw [bytes_ofBitVec]
  exact e

theorem store_used_r (h : LayOk glob m L) (d : DSv) (v : BitVec 32) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (store (Bits.ofBitVec v) (.mem L.sb ((L.so : Int) + 1092)) 4).run (cur m L (randDs d) zs out) =
      .ok ((), cur m L (randDs { d with used := v }) zs out) := by
  have := h.s_align
  have e := storeBytes_s h (randDs_disj d) (c := 1092) (v := encode 32 d.used) (w := encode 32 v)
    (by simp [randDs]) (by simp) (by simp [randDs]) (by simp) (a := 4) (by omega) zs out
  rw [show setField (randDs d) 1092 (encode 32 v) = randDs { d with used := v } by
    simp [setField, randDs]] at e
  unfold store
  rw [bytes_ofBitVec]
  exact e

theorem store_crc_r (h : LayOk glob m L) (d : DSv) (v : BitVec 32) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (store (Bits.ofBitVec v) (.mem L.sb ((L.so : Int) + 3184)) 8).run (cur m L (randDs d) zs out) =
      .ok ((), cur m L (randDs { d with crc := v }) zs out) := by
  have := h.s_align
  have e := storeBytes_s h (randDs_disj d) (c := 3184) (v := encode 32 d.crc) (w := encode 32 v)
    (by simp [randDs]) (by simp) (by simp [randDs]) (by simp) (a := 8) (by omega) zs out
  rw [show setField (randDs d) 3184 (encode 32 v) = randDs { d with crc := v } by
    simp [setField, randDs]] at e
  unfold store
  rw [bytes_ofBitVec]
  exact e

/-! ## The fields that are only read, in both loops -/

/-- The fields of either list leave `[c, c + n)` alone. -/
def Clear (ds : List (Nat × List Byte)) (c n : Nat) : Prop :=
  ∀ f ∈ ds, f.1 + f.2.length ≤ c ∨ c + n ≤ f.1

theorem clear_fast (d : DSv) : Clear (fastDs d) 0 8 ∧ Clear (fastDs d) 20 1 ∧
    Clear (fastDs d) 40 4 ∧ Clear (fastDs d) 3160 8 ∧ Clear (fastDs d) 64080 4 := by
  simp [Clear, fastDs]

theorem clear_rand (d : DSv) : Clear (randDs d) 0 8 ∧ Clear (randDs d) 20 1 ∧
    Clear (randDs d) 40 4 ∧ Clear (randDs d) 3160 8 ∧ Clear (randDs d) 64080 4 := by
  simp [Clear, randDs]

/-- `s->strm`. -/
theorem loadPtr_strm (h : LayOk glob m L) {ds : List (Nat × List Byte)} (hc : Clear ds 0 8)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (loadPtr (.mem L.sb (L.so : Int)) 8).run (cur m L ds zs out) =
      .ok (.mem L.zb L.zo, cur m L ds zs out) := by
  have := h.s_align
  have e := loadPtr_s_ro h (c := 0) hc (by norm_num) (by omega) (p := .mem L.zb L.zo)
    (by simpa using h.strm) zs out
  simpa using e

theorem clear_fast' (d : DSv) : Clear (fastDs d) 3168 8 ∧ Clear (fastDs d) 1096 1028 := by
  simp [Clear, fastDs]

theorem clear_rand' (d : DSv) : Clear (randDs d) 3168 8 ∧ Clear (randDs d) 1096 1028 := by
  simp [Clear, randDs]

/-- `s->ll16`. -/
theorem loadPtr_ll16 (h : LayOk glob m L) {ds : List (Nat × List Byte)} (hc : Clear ds 3160 8)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (loadPtr (.mem L.sb ((L.so : Int) + 3160)) 8).run (cur m L ds zs out) =
      .ok (.mem L.lb L.lo, cur m L ds zs out) := by
  have := h.s_align
  exact loadPtr_s_ro h (c := 3160) hc (by norm_num) (by omega) h.l16p zs out

/-- `s->ll4`. -/
theorem loadPtr_ll4 (h : LayOk glob m L) {ds : List (Nat × List Byte)} (hc : Clear ds 3168 8)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (loadPtr (.mem L.sb ((L.so : Int) + 3168)) 8).run (cur m L ds zs out) =
      .ok (.mem L.qb L.qo, cur m L ds zs out) := by
  have := h.s_align
  exact loadPtr_s_ro h (c := 3168) hc (by norm_num) (by omega) h.l4p zs out

/-- `s->blockRandomised`. -/
theorem load_rnd (h : LayOk glob m L) {ds : List (Nat × List Byte)} (hc : Clear ds 20 1)
    {v : BitVec 8} (hv : readBytes L.os.bytes (L.so + 20) 1 = [.val v])
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (load 8 (.mem L.sb ((L.so : Int) + 20)) 4).run (cur m L ds zs out) =
      .ok (v, cur m L ds zs out) := by
  have := h.s_align
  exact load_s8_ro h (c := 20) hc (by norm_num) (by omega) hv zs out

/-- `s->blockSize100k`. -/
theorem load_bs (h : LayOk glob m L) {ds : List (Nat × List Byte)} (hc : Clear ds 40 4)
    {v : BitVec 32} (hv : readBytes L.os.bytes (L.so + 40) 4 = encode 32 v)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (load 32 (.mem L.sb ((L.so : Int) + 40)) 8).run (cur m L ds zs out) =
      .ok (v, cur m L ds zs out) := by
  have := h.s_align
  exact load_s32_ro h (c := 40) hc (by norm_num) (by omega) hv zs out

/-- `s->save_nblock`. -/
theorem load_nb (h : LayOk glob m L) {ds : List (Nat × List Byte)} (hc : Clear ds 64080 4)
    {v : BitVec 32} (hv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 v)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (load 32 (.mem L.sb ((L.so : Int) + 64080)) 8).run (cur m L ds zs out) =
      .ok (v, cur m L ds zs out) := by
  have := h.s_align
  exact load_s32_ro h (c := 64080) hc (by norm_num) (by omega) hv zs out

/-! ## The `bz_stream`'s fields -/

theorem loadPtr_next (h : LayOk glob m L) (z : ZSv) (ds : List (Nat × List Byte))
    (out : List UInt8) :
    (loadPtr (.mem L.zb ((L.zo : Int) + 24)) 8).run (cur m L ds (zsF z) out) =
      .ok (z.next, cur m L ds (zsF z) out) := by
  have := h.z_align
  exact loadPtr_z h (zsF_disj z) (c := 24) (by simp [zsF]) (by decide) (by decide)
    (by omega) ds out

theorem load_avail (h : LayOk glob m L) (z : ZSv) (ds : List (Nat × List Byte))
    (out : List UInt8) :
    (load 32 (.mem L.zb ((L.zo : Int) + 32)) 8).run (cur m L ds (zsF z) out) =
      .ok (z.avail, cur m L ds (zsF z) out) := by
  have := h.z_align
  exact load_z32 h (zsF_disj z) (c := 32) (by simp [zsF]) (by decide) (by decide)
    (by omega) ds out

theorem load_lo (h : LayOk glob m L) (z : ZSv) (ds : List (Nat × List Byte)) (out : List UInt8) :
    (load 32 (.mem L.zb ((L.zo : Int) + 36)) 4).run (cur m L ds (zsF z) out) =
      .ok (z.lo, cur m L ds (zsF z) out) := by
  have := h.z_align
  exact load_z32 h (zsF_disj z) (c := 36) (by simp [zsF]) (by decide) (by decide)
    (by omega) ds out

theorem load_hi (h : LayOk glob m L) (z : ZSv) (ds : List (Nat × List Byte)) (out : List UInt8) :
    (load 32 (.mem L.zb ((L.zo : Int) + 40)) 8).run (cur m L ds (zsF z) out) =
      .ok (z.hi, cur m L ds (zsF z) out) := by
  have := h.z_align
  exact load_z32 h (zsF_disj z) (c := 40) (by simp [zsF]) (by decide) (by decide)
    (by omega) ds out

theorem storePtr_next (h : LayOk glob m L) (z : ZSv) (p : Ptr) (ds : List (Nat × List Byte))
    (out : List UInt8) :
    (storePtr p (.mem L.zb ((L.zo : Int) + 24)) 8).run (cur m L ds (zsF z) out) =
      .ok ((), cur m L ds (zsF { z with next := p }) out) := by
  have := h.z_align
  have e := storeBytes_z h (zsF_disj z) (c := 24) (v := encodePtr z.next) (w := encodePtr p)
    (by simp [zsF]) (by simp) (by simp [zsF]) (by decide) (by simp) (a := 8) (by omega) ds out
  rw [show setField (zsF z) 24 (encodePtr p) = zsF { z with next := p } by
    simp [setField, zsF]] at e
  exact e

theorem store_avail (h : LayOk glob m L) (z : ZSv) (v : BitVec 32) (ds : List (Nat × List Byte))
    (out : List UInt8) :
    (store (Bits.ofBitVec v) (.mem L.zb ((L.zo : Int) + 32)) 8).run (cur m L ds (zsF z) out) =
      .ok ((), cur m L ds (zsF { z with avail := v }) out) := by
  have := h.z_align
  have e := storeBytes_z h (zsF_disj z) (c := 32) (v := encode 32 z.avail) (w := encode 32 v)
    (by simp [zsF]) (by simp) (by simp [zsF]) (by decide) (by simp) (a := 8) (by omega) ds out
  rw [show setField (zsF z) 32 (encode 32 v) = zsF { z with avail := v } by
    simp [setField, zsF]] at e
  unfold store
  rw [bytes_ofBitVec]
  exact e

theorem store_lo (h : LayOk glob m L) (z : ZSv) (v : BitVec 32) (ds : List (Nat × List Byte))
    (out : List UInt8) :
    (store (Bits.ofBitVec v) (.mem L.zb ((L.zo : Int) + 36)) 4).run (cur m L ds (zsF z) out) =
      .ok ((), cur m L ds (zsF { z with lo := v }) out) := by
  have := h.z_align
  have e := storeBytes_z h (zsF_disj z) (c := 36) (v := encode 32 z.lo) (w := encode 32 v)
    (by simp [zsF]) (by simp) (by simp [zsF]) (by decide) (by simp) (a := 4) (by omega) ds out
  rw [show setField (zsF z) 36 (encode 32 v) = zsF { z with lo := v } by
    simp [setField, zsF]] at e
  unfold store
  rw [bytes_ofBitVec]
  exact e

theorem store_hi (h : LayOk glob m L) (z : ZSv) (v : BitVec 32) (ds : List (Nat × List Byte))
    (out : List UInt8) :
    (store (Bits.ofBitVec v) (.mem L.zb ((L.zo : Int) + 40)) 8).run (cur m L ds (zsF z) out) =
      .ok ((), cur m L ds (zsF { z with hi := v }) out) := by
  have := h.z_align
  have e := storeBytes_z h (zsF_disj z) (c := 40) (v := encode 32 z.hi) (w := encode 32 v)
    (by simp [zsF]) (by simp) (by simp [zsF]) (by decide) (by simp) (a := 8) (by omega) ds out
  rw [show setField (zsF z) 40 (encode 32 v) = zsF { z with hi := v } by
    simp [setField, zsF]] at e
  unfold store
  rw [bytes_ofBitVec]
  exact e

end

end Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL
