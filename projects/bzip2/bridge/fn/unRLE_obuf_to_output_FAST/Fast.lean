import fn.unRLE_obuf_to_output_FAST.Lifted
import fn.unRLE_obuf_to_output_FAST.Fields

/-!
# `unRLE_obuf_to_output_FAST`: the plain loop against `fastLoop`

The branch for a block that is not randomised (`bzlib.c:589-681`): `bb461` loads the registers
(`bzlib.c:592-606`), the loop `bb489`-`bb606` (`bzlib.c:608-661`) writes only the output bytes,
and `bb615`-`bb637` save the registers and advance `total_out` (`bzlib.c:663-681`).

* Each block is a lemma (`bb498_run`, `bb536_run`, ...) about one `step`, at the values the
  proof gives its registers; the reads of `tt` give the Oracle's `Walk.next`.
* `lab e r` is the label of `fastLoop`'s entry `e` with the registers `r` (`.top` is `bb489`,
  `.oneLeft` is `bb511`, `.newRun` is `bb525`); `exitL r` is `return_notr` (`bb615`).
* `fast_loop`: by induction on `fastLoop`'s fuel, from `lab e r` the lifted run either returns
  `1` with the bytes `fastLoop` wrote (corrupt, `bzlib.c:633-634`) or reaches
  `exitL` with `fastLoop`'s registers, within `3 * avail + 20 * μ e r` blocks.

The CRC lemmas `idx_lt`, `idx_eq` and `crc_step` follow those in the proof of `add_pair_to_block`
(`fn/add_pair_to_block/Proof.lean`), which a function's directory may not import.
-/

namespace Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST

open Bzip2.Bridge Bzip2.Oracle Bzip2.Oracle.Decompress.Block Bzip2.Oracle.Stream.Decompress.Output

/-! ## Values -/

/-- The table index of `BZ_UPDATE_CRC` (`bzlib_private.h:170-171`) is below 256. -/
theorem idx_lt (x : UInt32) (c : UInt8) :
    ((x.toBitVec >>> 24) ^^^ c.toBitVec.setWidth 32).toNat < 256 := by
  rw [BitVec.toNat_xor, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth]
  have hx := x.toBitVec.isLt
  have hc := c.toBitVec.isLt
  apply Nat.xor_lt_two_pow (n := 8)
  · rw [Nat.shiftRight_eq_div_pow]; simp at hx ⊢; omega
  · simp at hc ⊢; omega

/-- The Oracle's index (`Crc.updateByte`, masked with `0xff`) is the C's. -/
theorem idx_eq (x : UInt32) (c : UInt8) :
    ((x >>> 24) ^^^ c.toUInt32).toNat &&& 0xff =
      ((x.toBitVec >>> 24) ^^^ c.toBitVec.setWidth 32).toNat := by
  have hl := idx_lt x c
  rw [show (0xff : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have : ((x >>> 24) ^^^ c.toUInt32).toNat =
      ((x.toBitVec >>> 24) ^^^ c.toBitVec.setWidth 32).toNat := by
    rw [UInt32.toNat, UInt32.toBitVec_xor, UInt32.toBitVec_shiftRight, UInt8.toBitVec_toUInt32]
    have h24 : ((24 : UInt32).toBitVec % 32) = 24#32 := by decide
    rw [h24, BitVec.ushiftRight_eq']
    rfl
  rw [this, Nat.mod_eq_of_lt hl]

/-- One `BZ_UPDATE_CRC` as the lifted code computes it is the Oracle's `Crc.updateByte`. -/
theorem crc_step (x : UInt32) (c : UInt8) :
    (x.toBitVec <<< 8) ^^^
        (Crc.table[((x.toBitVec >>> 24) ^^^ c.toBitVec.setWidth 32).toNat]!).toBitVec =
      (Crc.updateByte x c).toBitVec := by
  unfold Crc.updateByte
  rw [UInt32.toBitVec_xor, UInt32.toBitVec_shiftLeft, idx_eq]
  have h8 : ((8 : UInt32).toBitVec % 32) = 8#32 := by decide
  rw [h8, BitVec.shiftLeft_eq']
  rfl

/-- The byte of a `tt` entry (`bzlib_private.h:448`, `bzlib_private.h:455`), as the
Oracle reads it (`Walk.next`). -/
theorem byte_of_entry (e : UInt32) :
    (e.toBitVec &&& 255).setWidth 8 = ((e &&& 0xff).toUInt8).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, UInt8.toNat_toBitVec, UInt32.toNat_toUInt8,
    UInt32.toNat_and]
  rfl

/-- The link of a `tt` entry (`bzlib_private.h:449`, `bzlib_private.h:456`). -/
theorem link_of_entry (e : UInt32) : e.toBitVec >>> 8 = BitVec.ofNat 32 (e >>> 8).toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, UInt32.toNat_shiftRight]
  simp only [UInt32.toNat_toBitVec]
  rw [show UInt32.toNat 8 % 32 = 8 from rfl]
  have h1 : e.toNat >>> 8 < 2 ^ 32 := by
    have := e.toNat_lt
    rw [Nat.shiftRight_eq_div_pow]; omega
  rw [Nat.mod_eq_of_lt h1]

theorem byte_ne (a b : UInt8) :
    (BitVec.ofNat 32 a.toNat != BitVec.ofNat 32 b.toNat) = (a != b) := by
  rw [ofNat32_bne a.toNat b.toNat (by have := a.toNat_lt; omega) (by have := b.toNat_lt; omega)]
  by_cases h : a = b
  · subst h; simp
  · have : a.toNat ≠ b.toNat := fun e => h (UInt8.toNat_inj.mp e)
    simp [h, this]

section fast
variable {E : Env} {m : Mem} {L : Lay}

theorem run_jump {n : Nat} {l l' : Label} {X X' : Mem}
    (h : (step E l).run X = .ok (.jump l', X')) :
    (Step.run (step E) (n + 1) l).run X = (Step.run (step E) n l').run X' := by
  rw [run_step_succ, h]

theorem run_ret {n : Nat} {l : Label} {X X' : Mem} {v : BitVec 8}
    (h : (step E l).run X = .ok (.ret v, X')) :
    (Step.run (step E) (n + 1) l).run X = .ok (v, X') := by
  rw [run_step_succ, h]

/-- The memory during the plain loop: the call's, with the bytes `out` written. -/
def XF (m : Mem) (L : Lay) (d0 : DSv) (z0 : ZSv) (out : ByteArray) : Mem :=
  cur m L (fastDs d0) (zsF z0) out.data.toList

theorem gep_np (h : LayOk E.glob m L) (d0 : DSv) (z0 : ZSv) (out : ByteArray) (n : Nat)
    (hn : L.oo + n + 1 ≤ L.limit) :
    (gep (np L n) [1]).run (XF m L d0 z0 out) = .ok (np L (n + 1), XF m L d0 z0 out) :=
  gep_out h n hn _ _ _

theorem store_np (h : LayOk E.glob m L) (d0 : DSv) (z0 : ZSv) (out : ByteArray)
    (hn : L.oo + out.size < L.limit) (x : UInt8) :
    (store (Bits.ofBitVec x.toBitVec) (np L out.size) 1).run (XF m L d0 z0 out) =
      .ok ((), XF m L d0 z0 (out.push x)) := by
  have e := store_out h out.data.toList (by simpa using hn) x (fastDs d0) (zsF z0)
  simp only [Array.length_toList, ByteArray.size_data] at e
  unfold XF
  rw [ByteArray.data_push, Array.toList_push]
  exact e

theorem bb489_pos (tp : BitVec 32) (p : Ptr) (k0 used len : BitVec 32) (ch : BitVec 8)
    (crc av : BitVec 32) (arg tt : Ptr) (A bs nb1 : BitVec 32) (X : Mem)
    (hl : BitVec.slt 0 len = true) :
    (step E (.bb489 tp p k0 used len ch crc av arg tt A bs nb1)).run X =
      .ok (.jump (.bb492 p len crc av arg tt A bs nb1 tp k0 used ch), X) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb489]; simp only [hl, ↓reduceIte]; rfl

theorem bb489_zero (tp : BitVec 32) (p : Ptr) (k0 used : BitVec 32) (ch : BitVec 8)
    (crc av : BitVec 32) (arg tt : Ptr) (A bs nb1 : BitVec 32) (X : Mem) :
    (step E (.bb489 tp p k0 used (0 : BitVec 32) ch crc av arg tt A bs nb1)).run X =
      .ok (.jump (.bb525 tp p k0 used ch crc av arg tt A bs nb1), X) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb489]
  simp only [show BitVec.slt (0 : BitVec 32) 0 = false by decide, Bool.false_eq_true,
    ↓reduceIte]
  rfl

theorem bb492_exit (p : Ptr) (len crc : BitVec 32) (arg tt : Ptr) (A bs nb1 tp k0 used : BitVec 32)
    (ch : BitVec 8) (X : Mem) :
    (step E (.bb492 p len crc (0 : BitVec 32) arg tt A bs nb1 tp k0 used ch)).run X =
      .ok (.jump (.bb615 tp p k0 used len ch crc (0 : BitVec 32) arg tt A), X) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb492, show ((0 : BitVec 32) == 0) = true by decide, ↓reduceIte]; rfl

theorem bb492_go (p : Ptr) (len crc av : BitVec 32) (arg tt : Ptr)
    (A bs nb1 tp k0 used : BitVec 32) (ch : BitVec 8) (X : Mem) (hav : av ≠ 0) :
    (step E (.bb492 p len crc av arg tt A bs nb1 tp k0 used ch)).run X =
      .ok (.jump (.bb495 arg tt A bs nb1 tp k0 used ch p len crc av), X) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb492, show (av == 0) = false by simpa using hav, Bool.false_eq_true,
    ↓reduceIte]
  rfl

theorem bb495_one (arg tt : Ptr) (A bs nb1 tp k0 used : BitVec 32) (ch : BitVec 8) (p : Ptr)
    (crc av : BitVec 32) (X : Mem) :
    (step E (.bb495 arg tt A bs nb1 tp k0 used ch p (1 : BitVec 32) crc av)).run X =
      .ok (.jump (.bb511 tp p k0 used ch crc av arg tt A bs nb1), X) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb495, show ((1 : BitVec 32) == 1) = true by decide, ↓reduceIte]; rfl

theorem bb495_go (arg tt : Ptr) (A bs nb1 tp k0 used : BitVec 32) (ch : BitVec 8) (p : Ptr)
    (len crc av : BitVec 32) (X : Mem) (hl : len ≠ 1) :
    (step E (.bb495 arg tt A bs nb1 tp k0 used ch p len crc av)).run X =
      .ok (.jump (.bb498 arg tt A bs nb1 tp k0 used ch p len crc av), X) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb495, show (len == 1) = false by simpa using hl, Bool.false_eq_true,
    ↓reduceIte]
  rfl

/-- One byte of the run (`bzlib.c:615-619`). -/
theorem bb498_run (h : LayOk E.glob m L) (d0 : DSv) (z0 : ZSv) (arg tt : Ptr)
    (A bs nb1 tp k0 used : BitVec 32) (ch : UInt8) (out : ByteArray) (len avail : Nat)
    (crc : UInt32) (hl1 : 1 ≤ len) (hl : len < 2 ^ 31) (hav : 1 ≤ avail)
    (hroom : L.oo + out.size + 1 ≤ L.limit) :
    (step E (.bb498 arg tt A bs nb1 tp k0 used ch.toBitVec (np L out.size) (BitVec.ofNat 32 len)
        crc.toBitVec (BitVec.ofNat 32 avail))).run (XF m L d0 z0 out) =
      .ok (.jump (.bb492 (np L (out.size + 1)) (BitVec.ofNat 32 (len - 1))
        (Crc.updateByte crc ch).toBitVec (BitVec.ofNat 32 (avail - 1)) arg tt A bs nb1 tp k0
        used ch.toBitVec), XF m L d0 z0 (out.push ch)) := by
  have hc : (XF m L d0 z0 (out.push ch))[L.cb]? = some L.ocrc := cur_cb h _ _ _
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb498, run_bind, store_np h d0 z0 out (by omega) ch,
    run_shl (show (8 : BitVec 32).toNat < 32 by decide),
    run_lshr (show (24 : BitVec 32).toNat < 32 by decide),
    show (8 : BitVec 32).toNat = 8 from rfl, show (24 : BitVec 32).toNat = 24 from rfl,
    gep_table h _ (idx_lt crc ch) _ hc, load_table h _ (idx_lt crc ch) _ hc, crc_step,
    run_add_nsw (by rw [saddOverflow_minus_one len hl1 hl]; simp), ofNat_sub_one32 len hl1,
    gep_np h d0 z0 (out.push ch) out.size hroom, run_add, ofNat_sub_one32 avail hav, run_pure]


theorem bb511_run (tp : BitVec 32) (p : Ptr) (k0 used : BitVec 32) (ch : BitVec 8)
    (crc av : BitVec 32) (arg tt : Ptr) (A bs nb1 : BitVec 32) (X : Mem) :
    (step E (.bb511 tp p k0 used ch crc av arg tt A bs nb1)).run X =
      .ok (.jump (if av == 0 then .bb615 tp p k0 used 1 ch crc av arg tt A
        else .bb514 arg tt A bs nb1 tp p k0 used ch crc av), X) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb511]; split <;> rfl

/-- The last byte of a run (`bzlib.c:626-629`). -/
theorem bb514_run (h : LayOk E.glob m L) (d0 : DSv) (z0 : ZSv) (arg tt : Ptr)
    (A bs nb1 tp k0 used : BitVec 32) (ch : UInt8) (out : ByteArray) (avail : Nat)
    (crc : UInt32) (hav : 1 ≤ avail) (hroom : L.oo + out.size + 1 ≤ L.limit) :
    (step E (.bb514 arg tt A bs nb1 tp (np L out.size) k0 used ch.toBitVec crc.toBitVec
        (BitVec.ofNat 32 avail))).run (XF m L d0 z0 out) =
      .ok (.jump (.bb525 tp (np L (out.size + 1)) k0 used ch.toBitVec
        (Crc.updateByte crc ch).toBitVec (BitVec.ofNat 32 (avail - 1)) arg tt A bs nb1),
        XF m L d0 z0 (out.push ch)) := by
  have hc : (XF m L d0 z0 (out.push ch))[L.cb]? = some L.ocrc := cur_cb h _ _ _
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb514, run_bind, store_np h d0 z0 out (by omega) ch,
    run_shl (show (8 : BitVec 32).toNat < 32 by decide),
    run_lshr (show (24 : BitVec 32).toNat < 32 by decide),
    show (8 : BitVec 32).toNat = 8 from rfl, show (24 : BitVec 32).toNat = 24 from rfl,
    gep_table h _ (idx_lt crc ch) _ hc, load_table h _ (idx_lt crc ch) _ hc, crc_step,
    gep_np h d0 z0 (out.push ch) out.size hroom, run_add, ofNat_sub_one32 avail hav, run_pure]

theorem bb525_run (tp : BitVec 32) (p : Ptr) (k0 used : BitVec 32) (ch : BitVec 8)
    (crc av : BitVec 32) (arg tt : Ptr) (A bs nb1 : BitVec 32) (X : Mem) :
    (step E (.bb525 tp p k0 used ch crc av arg tt A bs nb1)).run X =
      .ok (.jump (if BitVec.slt nb1 used then .bb652 (1 : BitVec 8)
        else .bb528 arg tt A bs nb1 tp p k0 used ch crc av), X) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb525]; split <;> rfl

theorem bb652_run (v : BitVec 8) (X : Mem) : (step E (.bb652 v)).run X = .ok (.ret v, X) := rfl

theorem bb528_run (arg tt : Ptr) (A bs nb1 tp : BitVec 32) (p : Ptr) (k0 used : BitVec 32)
    (ch : BitVec 8) (crc av : BitVec 32) (X : Mem) :
    (step E (.bb528 arg tt A bs nb1 tp p k0 used ch crc av)).run X =
      .ok (.jump (if used == nb1 then .bb615 tp p k0 used (0 : BitVec 32) ch crc av arg tt A
        else .bb531 arg tt A bs nb1 tp p k0 used crc av), X) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb528]; split <;> rfl

/-- `100000 * blockSize100k` (`bzlib_private.h:453`). -/
theorem mul_bs (bs : Nat) :
    (100000 : BitVec 32) * BitVec.ofNat 32 bs = BitVec.ofNat 32 (100000 * bs) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, Nat.mul_mod]

/-- The bound check of `BZ_GET_FAST_C` (`bzlib_private.h:453`) passes. -/
theorem ule_bs (bs t : Nat) (hbs : bs ≤ 9) (ht : t < 100000 * bs) :
    BitVec.ule (100000 * BitVec.ofNat 32 bs) (BitVec.ofNat 32 t) = false := by
  rw [mul_bs, ule_ofNat32 _ _ (by omega) (by omega)]
  simp
  omega

theorem bb531_run (arg tt : Ptr) (A bs nb1 tp : BitVec 32) (p : Ptr) (k0 used crc av : BitVec 32)
    (X : Mem) (hb : BitVec.ule (100000 * bs) tp = false) :
    (step E (.bb531 arg tt A bs nb1 tp p k0 used crc av)).run X =
      .ok (.jump (.bb536 arg tt A bs nb1 tp p k0 used crc av (k0.setWidth 8)), X) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb531, run_bind, run_mul, hb, Bool.false_eq_true, ↓reduceIte, run_pure]

/-- The first step of a new run (`bzlib.c:641-643`). -/
theorem bb536_run (h : LayOk E.glob m L) {tt : Array UInt32} {nb : Nat} (htt : TT L tt nb)
    (hnb : nb < 2 ^ 31) (t : Nat) (ht : t < nb) (u : Nat) (hu : u + 1 < 2 ^ 31) (k0 : UInt8)
    (arg : Ptr) (A bs nb1 : BitVec 32) (p : Ptr) (crc av : BitVec 32) (ch : BitVec 8) (X : Mem)
    (hX : TableView X L nb) :
    (step E (.bb536 arg (.mem L.tb L.tof) A bs nb1 (BitVec.ofNat 32 t) p
        (BitVec.ofNat 32 k0.toNat) (BitVec.ofNat 32 u) crc av ch)).run X =
      .ok (.jump (if (tt[t]! &&& 0xff).toUInt8 != k0 then
          .bb546 arg (.mem L.tb L.tof) A bs nb1 p crc av ch ((tt[t]! &&& 0xff).toUInt8).toBitVec
            (BitVec.ofNat 32 (tt[t]! >>> 8).toNat) (BitVec.ofNat 32 (u + 1))
        else .bb548 arg (.mem L.tb L.tof) A bs nb1 p (BitVec.ofNat 32 k0.toNat) crc av ch
            (BitVec.ofNat 32 (tt[t]! >>> 8).toNat) (BitVec.ofNat 32 (u + 1))), X) := by
  have hs := htt.size
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb536, run_bind, gep_tt h t (by omega) (by omega) X hX,
    load_tt h t ht (by omega) _ (htt.entries t ht) X hX, byte_of_entry,
    run_lshr (show (8 : BitVec 32).toNat < 32 by decide), show (8 : BitVec 32).toNat = 8 from rfl,
    link_of_entry,
    run_add_nsw (a := BitVec.ofNat 32 u) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 u 1 hu]; simp),
    ofNat_add_one32, setWidth32_byte, byte_ne]
  split <;> rfl

theorem bb546_run (arg tt : Ptr) (A bs nb1 : BitVec 32) (p : Ptr) (crc av : BitVec 32)
    (ch : BitVec 8) (b : UInt8) (tp u : BitVec 32) (X : Mem) :
    (step E (.bb546 arg tt A bs nb1 p crc av ch b.toBitVec tp u)).run X =
      .ok (.jump (.bb511 tp p (BitVec.ofNat 32 b.toNat) u ch crc av arg tt A bs nb1), X) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb546, setWidth32_byte]; rfl

theorem bb548_run (arg tt : Ptr) (A bs nb1 : BitVec 32) (p : Ptr) (k0 crc av : BitVec 32)
    (ch : BitVec 8) (tp u : BitVec 32) (X : Mem) :
    (step E (.bb548 arg tt A bs nb1 p k0 crc av ch tp u)).run X =
      .ok (.jump (if u == nb1 then .bb511 tp p k0 u ch crc av arg tt A bs nb1
        else .bb551 arg tt A bs nb1 p k0 crc av ch tp u), X) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb548]; split <;> rfl

theorem bb551_run (arg tt : Ptr) (A bs nb1 : BitVec 32) (p : Ptr) (k0 crc av : BitVec 32)
    (ch : BitVec 8) (tp u : BitVec 32) (X : Mem) (hb : BitVec.ule (100000 * bs) tp = false) :
    (step E (.bb551 arg tt A bs nb1 p k0 crc av ch tp u)).run X =
      .ok (.jump (.bb555 arg tt A bs nb1 p k0 crc av ch tp u), X) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb551, run_bind, run_mul, hb, Bool.false_eq_true, ↓reduceIte, run_pure]

/-- The second step (`bzlib.c:648-650`). -/
theorem bb555_run (h : LayOk E.glob m L) {tt : Array UInt32} {nb : Nat} (htt : TT L tt nb)
    (hnb : nb < 2 ^ 31) (t : Nat) (ht : t < nb) (u : Nat) (hu : u + 1 < 2 ^ 31)
    (arg : Ptr) (A bs nb1 : BitVec 32) (p : Ptr) (k0 crc av : BitVec 32) (ch : BitVec 8) (X : Mem)
    (hX : TableView X L nb) :
    (step E (.bb555 arg (.mem L.tb L.tof) A bs nb1 p k0 crc av ch (BitVec.ofNat 32 t)
        (BitVec.ofNat 32 u))).run X =
      .ok (.jump (if BitVec.ofNat 32 (u + 1) == nb1 then
          .bb489 (BitVec.ofNat 32 (tt[t]! >>> 8).toNat) p k0 (BitVec.ofNat 32 (u + 1)) 2 ch crc av
            arg (.mem L.tb L.tof) A bs nb1
        else .bb565 arg (.mem L.tb L.tof) A bs nb1 p k0 crc av ch
            ((tt[t]! &&& 0xff).toUInt8).toBitVec (BitVec.ofNat 32 (tt[t]! >>> 8).toNat)
            (BitVec.ofNat 32 (u + 1))), X) := by
  have hs := htt.size
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb555, run_bind, gep_tt h t (by omega) (by omega) X hX,
    load_tt h t ht (by omega) _ (htt.entries t ht) X hX, byte_of_entry,
    run_lshr (show (8 : BitVec 32).toNat < 32 by decide), show (8 : BitVec 32).toNat = 8 from rfl,
    link_of_entry,
    run_add_nsw (a := BitVec.ofNat 32 u) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 u 1 hu]; simp),
    ofNat_add_one32]
  split <;> rfl

theorem bb565_run (arg tt : Ptr) (A bs nb1 : BitVec 32) (p : Ptr) (k0 : UInt8) (crc av : BitVec 32)
    (ch : BitVec 8) (b : UInt8) (tp u : BitVec 32) (X : Mem) :
    (step E (.bb565 arg tt A bs nb1 p (BitVec.ofNat 32 k0.toNat) crc av ch b.toBitVec tp u)).run X =
      .ok (.jump (if b != k0 then .bb568 arg tt A bs nb1 p crc av ch b.toBitVec tp u
        else .bb570 arg tt A bs nb1 p (BitVec.ofNat 32 k0.toNat) crc av ch tp u), X) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb565, setWidth32_byte, byte_ne]; split <;> rfl

theorem bb568_run (arg tt : Ptr) (A bs nb1 : BitVec 32) (p : Ptr) (crc av : BitVec 32)
    (ch : BitVec 8) (b : UInt8) (tp u : BitVec 32) (X : Mem) :
    (step E (.bb568 arg tt A bs nb1 p crc av ch b.toBitVec tp u)).run X =
      .ok (.jump (.bb489 tp p (BitVec.ofNat 32 b.toNat) u 2 ch crc av arg tt A bs nb1), X) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb568, setWidth32_byte]; rfl

theorem bb570_run (arg tt : Ptr) (A bs nb1 : BitVec 32) (p : Ptr) (k0 crc av : BitVec 32)
    (ch : BitVec 8) (tp u : BitVec 32) (X : Mem) (hb : BitVec.ule (100000 * bs) tp = false) :
    (step E (.bb570 arg tt A bs nb1 p k0 crc av ch tp u)).run X =
      .ok (.jump (.bb574 arg tt A bs nb1 p k0 crc av ch tp u), X) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb570, run_bind, run_mul, hb, Bool.false_eq_true, ↓reduceIte, run_pure]

/-- The third step (`bzlib.c:653-655`). -/
theorem bb574_run (h : LayOk E.glob m L) {tt : Array UInt32} {nb : Nat} (htt : TT L tt nb)
    (hnb : nb < 2 ^ 31) (t : Nat) (ht : t < nb) (u : Nat) (hu : u + 1 < 2 ^ 31)
    (arg : Ptr) (A bs nb1 : BitVec 32) (p : Ptr) (k0 crc av : BitVec 32) (ch : BitVec 8) (X : Mem)
    (hX : TableView X L nb) :
    (step E (.bb574 arg (.mem L.tb L.tof) A bs nb1 p k0 crc av ch (BitVec.ofNat 32 t)
        (BitVec.ofNat 32 u))).run X =
      .ok (.jump (if BitVec.ofNat 32 (u + 1) == nb1 then
          .bb489 (BitVec.ofNat 32 (tt[t]! >>> 8).toNat) p k0 (BitVec.ofNat 32 (u + 1)) 3 ch crc av
            arg (.mem L.tb L.tof) A bs nb1
        else .bb584 arg (.mem L.tb L.tof) A bs nb1 p k0 crc av ch
            ((tt[t]! &&& 0xff).toUInt8).toBitVec (BitVec.ofNat 32 (tt[t]! >>> 8).toNat)
            (BitVec.ofNat 32 (u + 1))), X) := by
  have hs := htt.size
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb574, run_bind, gep_tt h t (by omega) (by omega) X hX,
    load_tt h t ht (by omega) _ (htt.entries t ht) X hX, byte_of_entry,
    run_lshr (show (8 : BitVec 32).toNat < 32 by decide), show (8 : BitVec 32).toNat = 8 from rfl,
    link_of_entry,
    run_add_nsw (a := BitVec.ofNat 32 u) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 u 1 hu]; simp),
    ofNat_add_one32]
  split <;> rfl

theorem bb584_run (arg tt : Ptr) (A bs nb1 : BitVec 32) (p : Ptr) (k0 : UInt8) (crc av : BitVec 32)
    (ch : BitVec 8) (b : UInt8) (tp u : BitVec 32) (X : Mem) :
    (step E (.bb584 arg tt A bs nb1 p (BitVec.ofNat 32 k0.toNat) crc av ch b.toBitVec tp u)).run X =
      .ok (.jump (if b != k0 then .bb587 arg tt A bs nb1 p crc av ch b.toBitVec tp u
        else .bb589 arg tt A bs nb1 p crc av ch tp u), X) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb584, setWidth32_byte, byte_ne]; split <;> rfl

theorem bb587_run (arg tt : Ptr) (A bs nb1 : BitVec 32) (p : Ptr) (crc av : BitVec 32)
    (ch : BitVec 8) (b : UInt8) (tp u : BitVec 32) (X : Mem) :
    (step E (.bb587 arg tt A bs nb1 p crc av ch b.toBitVec tp u)).run X =
      .ok (.jump (.bb489 tp p (BitVec.ofNat 32 b.toNat) u 3 ch crc av arg tt A bs nb1), X) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb587, setWidth32_byte]; rfl

theorem bb589_run (arg tt : Ptr) (A bs nb1 : BitVec 32) (p : Ptr) (crc av : BitVec 32)
    (ch : BitVec 8) (tp u : BitVec 32) (X : Mem) (hb : BitVec.ule (100000 * bs) tp = false) :
    (step E (.bb589 arg tt A bs nb1 p crc av ch tp u)).run X =
      .ok (.jump (.bb593 arg tt A bs nb1 p crc av ch tp u), X) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb589, run_bind, run_mul, hb, Bool.false_eq_true, ↓reduceIte, run_pure]

/-- The count byte (`bzlib.c:658-659`). -/
theorem bb593_run (h : LayOk E.glob m L) {tt : Array UInt32} {nb : Nat} (htt : TT L tt nb)
    (hnb : nb < 2 ^ 31) (t : Nat) (ht : t < nb) (u : Nat) (hu : u + 1 < 2 ^ 31) (bs : Nat)
    (hbs : bs ≤ 9) (hnbs : nb ≤ 100000 * bs)
    (arg : Ptr) (A nb1 : BitVec 32) (p : Ptr) (crc av : BitVec 32) (ch : BitVec 8) (X : Mem)
    (hX : TableView X L nb) :
    (step E (.bb593 arg (.mem L.tb L.tof) A (BitVec.ofNat 32 bs) nb1 p crc av ch
        (BitVec.ofNat 32 t) (BitVec.ofNat 32 u))).run X =
      .ok (.jump (.bb606 arg (.mem L.tb L.tof) A (BitVec.ofNat 32 bs) nb1 p crc av ch
        (BitVec.ofNat 32 (tt[t]! >>> 8).toNat) (BitVec.ofNat 32 (u + 1))
        (BitVec.ofNat 32 ((tt[t]! &&& 0xff).toUInt8.toNat + 4))), X) := by
  have hs := htt.size
  have hl := htt.links t ht
  have hb8 := ((tt[t]! &&& 0xff).toUInt8).toNat_lt
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb593, run_bind, gep_tt h t (by omega) (by omega) X hX,
    load_tt h t ht (by omega) _ (htt.entries t ht) X hX, byte_of_entry,
    run_lshr (show (8 : BitVec 32).toNat < 32 by decide), show (8 : BitVec 32).toNat = 8 from rfl,
    link_of_entry,
    run_add_nsw (a := BitVec.ofNat 32 u) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 u 1 hu]; simp),
    ofNat_add_one32, setWidth32_byte,
    run_add_nsw (a := BitVec.ofNat 32 (tt[t]! &&& 0xff).toUInt8.toNat) (b := BitVec.ofNat 32 4)
      (by rw [saddOverflow_ofNat32 _ 4 (by omega)]; simp),
    show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl, ofNat_add32, run_mul,
    ule_bs bs (tt[t]! >>> 8).toNat hbs (by omega), Bool.false_eq_true, ↓reduceIte, run_pure]

/-- The byte after the count (`bzlib.c:660`). -/
theorem bb606_run (h : LayOk E.glob m L) {tt : Array UInt32} {nb : Nat} (htt : TT L tt nb)
    (hnb : nb < 2 ^ 31) (t : Nat) (ht : t < nb) (u : Nat) (hu : u + 1 < 2 ^ 31)
    (arg : Ptr) (A bs nb1 : BitVec 32) (p : Ptr) (crc av : BitVec 32) (ch : BitVec 8)
    (len : BitVec 32) (X : Mem) (hX : TableView X L nb) :
    (step E (.bb606 arg (.mem L.tb L.tof) A bs nb1 p crc av ch (BitVec.ofNat 32 t)
        (BitVec.ofNat 32 u) len)).run X =
      .ok (.jump (.bb489 (BitVec.ofNat 32 (tt[t]! >>> 8).toNat) p
        (BitVec.ofNat 32 (tt[t]! &&& 0xff).toUInt8.toNat) (BitVec.ofNat 32 (u + 1)) len ch crc av
        arg (.mem L.tb L.tof) A bs nb1), X) := by
  have hs := htt.size
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb606, run_bind, gep_tt h t (by omega) (by omega) X hX,
    load_tt h t ht (by omega) _ (htt.entries t ht) X hX, byte_of_entry,
    run_lshr (show (8 : BitVec 32).toNat < 32 by decide), show (8 : BitVec 32).toNat = 8 from rfl,
    link_of_entry,
    run_add_nsw (a := BitVec.ofNat 32 u) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 u 1 hu]; simp),
    ofNat_add_one32, setWidth32_byte, run_pure]


theorem ofNat32_ne (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hab : a ≠ b) :
    BitVec.ofNat 32 a ≠ BitVec.ofNat 32 b := by
  intro e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact hab this

theorem bv_beq (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a == BitVec.ofNat 32 b) = (a == b) := by
  rw [ofNat32_beq a b ha hb]
  by_cases e : a = b <;> simp [e]

theorem emit_succ (out : ByteArray) (crc : UInt32) (ch : UInt8) (n : Nat) :
    emit out crc ch (n + 1) = emit (out.push ch) (Crc.updateByte crc ch) ch n := rfl

theorem emit_size (out : ByteArray) (crc : UInt32) (ch : UInt8) (n : Nat) :
    (emit out crc ch n).1.size = out.size + n := by
  induction n generalizing out crc with
  | zero => rfl
  | succ n ih => rw [emit_succ, ih, ByteArray.size_push]; omega

/-- The loop of `bzlib.c:612-620`: `n` bytes of the run, three blocks each. -/
theorem write_loop (h : LayOk E.glob m L) (d0 : DSv) (z0 : ZSv) (arg tt : Ptr)
    (A bs nb1 tp k0 used : BitVec 32) (ch : UInt8) :
    ∀ n (out : ByteArray) (crc : UInt32) (len avail : Nat), n + 1 ≤ len → len < 2 ^ 31 →
      n ≤ avail → avail < 2 ^ 32 → L.oo + out.size + avail ≤ L.limit → ∀ fuel,
      (Step.run (step E) (fuel + 3 * n) (.bb492 (np L out.size) (BitVec.ofNat 32 len)
          crc.toBitVec (BitVec.ofNat 32 avail) arg tt A bs nb1 tp k0 used ch.toBitVec)).run
          (XF m L d0 z0 out) =
        (Step.run (step E) fuel (.bb492 (np L (emit out crc ch n).1.size)
          (BitVec.ofNat 32 (len - n)) (emit out crc ch n).2.toBitVec
          (BitVec.ofNat 32 (avail - n)) arg tt A bs nb1 tp k0 used ch.toBitVec)).run
          (XF m L d0 z0 (emit out crc ch n).1) := by
  intro n
  induction n with
  | zero => intro out crc len avail _ _ _ _ _ fuel; rfl
  | succ n ih =>
    intro out crc len avail h1 h2 h3 h4 h5 fuel
    have hav : BitVec.ofNat 32 avail ≠ 0 := by
      rw [zero32]; exact ofNat32_ne _ _ h4 (by omega) (by omega)
    have hl : BitVec.ofNat 32 len ≠ 1 := by
      rw [one32]; exact ofNat32_ne _ _ (by omega) (by omega) (by omega)
    rw [show fuel + 3 * (n + 1) = fuel + 3 * n + 2 + 1 by ring,
      run_jump (bb492_go _ _ _ _ _ _ _ _ _ _ _ _ _ _ hav),
      run_jump (bb495_go _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl),
      run_jump (bb498_run h d0 z0 arg tt A bs nb1 tp k0 used ch out len avail crc (by omega) h2
        (by omega) (by omega)),
      show out.size + 1 = (out.push ch).size from ByteArray.size_push.symm,
      ih (out.push ch) (Crc.updateByte crc ch) (len - 1) (avail - 1) (by omega) (by omega)
        (by omega) (by omega) (by rw [ByteArray.size_push]; omega) fuel,
      emit_succ, show len - 1 - n = len - (n + 1) by omega,
      show avail - 1 - n = avail - (n + 1) by omega]

/-! ### The loop, against `fastLoop` -/

/-- The label of each of `fastLoop`'s entries, with the registers `r`. -/
def lab (L : Lay) (A bs nb : Nat) : Entry → Regs → Label
  | .top, r => .bb489 (BitVec.ofNat 32 r.walk.tPos) (np L r.out.size)
      (BitVec.ofNat 32 r.k0.toNat) (BitVec.ofNat 32 r.walk.used) (BitVec.ofNat 32 r.len)
      r.ch.toBitVec r.crc.toBitVec (BitVec.ofNat 32 r.avail) (.mem L.sb L.so) (.mem L.tb L.tof)
      (BitVec.ofNat 32 A) (BitVec.ofNat 32 bs) (BitVec.ofNat 32 (nb + 1))
  | .oneLeft, r => .bb511 (BitVec.ofNat 32 r.walk.tPos) (np L r.out.size)
      (BitVec.ofNat 32 r.k0.toNat) (BitVec.ofNat 32 r.walk.used) r.ch.toBitVec r.crc.toBitVec
      (BitVec.ofNat 32 r.avail) (.mem L.sb L.so) (.mem L.tb L.tof) (BitVec.ofNat 32 A)
      (BitVec.ofNat 32 bs) (BitVec.ofNat 32 (nb + 1))
  | .newRun, r => .bb525 (BitVec.ofNat 32 r.walk.tPos) (np L r.out.size)
      (BitVec.ofNat 32 r.k0.toNat) (BitVec.ofNat 32 r.walk.used) r.ch.toBitVec r.crc.toBitVec
      (BitVec.ofNat 32 r.avail) (.mem L.sb L.so) (.mem L.tb L.tof) (BitVec.ofNat 32 A)
      (BitVec.ofNat 32 bs) (BitVec.ofNat 32 (nb + 1))

/-- `return_notr` (`bzlib.c:663`), with the registers `r`. -/
def exitL (L : Lay) (A : Nat) (r : Regs) : Label :=
  .bb615 (BitVec.ofNat 32 r.walk.tPos) (np L r.out.size) (BitVec.ofNat 32 r.k0.toNat)
    (BitVec.ofNat 32 r.walk.used) (BitVec.ofNat 32 r.len) r.ch.toBitVec r.crc.toBitVec
    (BitVec.ofNat 32 r.avail) (.mem L.sb L.so) (.mem L.tb L.tof) (BitVec.ofNat 32 A)

/-- What decreases from one entry of `fastLoop` to the next. -/
def μ (nb : Nat) : Entry → Regs → Nat
  | .newRun, r => 3 * (nb + 1 - r.walk.used) + 1
  | .oneLeft, r => 3 * (nb + 1 - r.walk.used) + 2
  | .top, r => 3 * (nb + 1 - r.walk.used) + 3

/-- What holds of the registers at each entry. -/
structure Inv (nb A : Nat) (r : Regs) : Prop where
  tpos : r.walk.tPos < nb
  used : r.walk.used ≤ nb + 2
  len : r.len < 2 ^ 31
  avail : r.out.size + r.avail = A

/-- The lifted loop does what `fastLoop` does, from entry `e` with registers `r`. -/
def Good (E : Env) (m : Mem) (L : Lay) (d0 : DSv) (z0 : ZSv) (tt : Array UInt32)
    (nb A bs F : Nat) (e : Entry) (r : Regs) : Prop :=
  Inv nb A (fastLoop tt nb F e r).1 ∧ ∃ k, k ≤ 3 * r.avail + 20 * μ nb e r ∧ ∀ fuel,
    (Step.run (step E) (fuel + k) (lab L A bs nb e r)).run (XF m L d0 z0 r.out) =
      if (fastLoop tt nb F e r).2 then .ok ((1 : BitVec 8), XF m L d0 z0 (fastLoop tt nb F e r).1.out)
      else (Step.run (step E) fuel (exitL L A (fastLoop tt nb F e r).1)).run
        (XF m L d0 z0 (fastLoop tt nb F e r).1.out)

theorem good_step {d0 : DSv} {z0 : ZSv} {tt : Array UInt32} {nb A bs F : Nat} {e e' : Entry}
    {r r' : Regs} (k1 : Nat) (hO : fastLoop tt nb (F + 1) e r = fastLoop tt nb F e' r')
    (hk : k1 + 3 * r'.avail + 20 * μ nb e' r' ≤ 3 * r.avail + 20 * μ nb e r)
    (hrun : ∀ fuel, (Step.run (step E) (fuel + k1) (lab L A bs nb e r)).run (XF m L d0 z0 r.out) =
      (Step.run (step E) fuel (lab L A bs nb e' r')).run (XF m L d0 z0 r'.out))
    (hg : Good E m L d0 z0 tt nb A bs F e' r') : Good E m L d0 z0 tt nb A bs (F + 1) e r := by
  obtain ⟨hinv, k, hk', hr⟩ := hg
  refine ⟨hO ▸ hinv, k1 + k, by omega, fun fuel => ?_⟩
  rw [show fuel + (k1 + k) = fuel + k + k1 by ring, hrun, hr, hO]

theorem good_exit {d0 : DSv} {z0 : ZSv} {tt : Array UInt32} {nb A bs F : Nat} {e : Entry}
    {r r' : Regs} (k1 : Nat) (hO : fastLoop tt nb (F + 1) e r = (r', false)) (hI : Inv nb A r')
    (hk : k1 ≤ 3 * r.avail + 20 * μ nb e r)
    (hrun : ∀ fuel, (Step.run (step E) (fuel + k1) (lab L A bs nb e r)).run (XF m L d0 z0 r.out) =
      (Step.run (step E) fuel (exitL L A r')).run (XF m L d0 z0 r'.out)) :
    Good E m L d0 z0 tt nb A bs (F + 1) e r := by
  refine ⟨by rw [hO]; exact hI, k1, hk, fun fuel => ?_⟩
  rw [hrun, hO]
  rfl

theorem good_corrupt {d0 : DSv} {z0 : ZSv} {tt : Array UInt32} {nb A bs F : Nat} {e : Entry}
    {r : Regs} (k1 : Nat) (hO : fastLoop tt nb (F + 1) e r = (r, true)) (hI : Inv nb A r)
    (hk : k1 ≤ 3 * r.avail + 20 * μ nb e r)
    (hrun : ∀ fuel, (Step.run (step E) (fuel + k1) (lab L A bs nb e r)).run (XF m L d0 z0 r.out) =
      .ok ((1 : BitVec 8), XF m L d0 z0 r.out)) :
    Good E m L d0 z0 tt nb A bs (F + 1) e r := by
  refine ⟨by rw [hO]; exact hI, k1, hk, fun fuel => ?_⟩
  rw [hrun, hO]
  rfl


theorem next_plain (tt : Array UInt32) (w : Walk) :
    w.next tt false = ((tt[w.tPos]! &&& 0xff).toUInt8,
      { tPos := (tt[w.tPos]! >>> 8).toNat, used := w.used + 1, rand := w.rand }) := rfl

theorem inv_of {nb A len t u avail : Nat} {ch k0 : UInt8} {rd : Rand.State} {crc : UInt32}
    {out : ByteArray} (ht : t < nb) (hu : u ≤ nb + 2) (hl : len < 2 ^ 31)
    (ha : out.size + avail = A) : Inv nb A ⟨len, ch, k0, ⟨t, u, rd⟩, crc, avail, out⟩ :=
  ⟨ht, hu, hl, ha⟩

theorem write_eq (r : Regs) (n : Nat) :
    r.write n = ⟨r.len - n, r.ch, r.k0, r.walk, (emit r.out r.crc r.ch n).2, r.avail - n,
      (emit r.out r.crc r.ch n).1⟩ := rfl

section loop
variable {tt : Array UInt32} {nb A bs : Nat}

/-- `fastLoop`'s `.top` (`bzlib.c:612-620`). -/
theorem top_good (h : LayOk E.glob m L) (d0 : DSv) (z0 : ZSv)
    (hroom : L.oo + A ≤ L.limit) (hA : A < 2 ^ 32) (F : Nat) (r : Regs)
    (hI : Inv nb A r) (hμ : μ nb .top r ≤ F + 1)
    (ih : ∀ e r, Inv nb A r → μ nb e r ≤ F → Good E m L d0 z0 tt nb A bs F e r) :
    Good E m L d0 z0 tt nb A bs (F + 1) .top r := by
  rcases r with ⟨len, ch, k0, w, crc, avail, out⟩
  have hlen : len < 2 ^ 31 := hI.len
  have hav : out.size + avail = A := hI.avail
  by_cases h0 : len = 0
  · subst h0
    refine good_step 1 (e' := .newRun) (r' := ⟨0, ch, k0, w, crc, avail, out⟩) ?_ ?_ ?_
      (ih _ _ hI ?_)
    · simp only [fastLoop, show ¬ (0 : Nat) > 0 by omega, ↓reduceIte]
    · simp only [μ]; omega
    · intro fuel
      simp only [lab]
      rw [← zero32, run_jump (bb489_zero _ _ _ _ _ _ _ _ _ _ _ _ _)]
    · simp only [μ] at hμ ⊢; omega
  · obtain ⟨n, hn⟩ : ∃ n, n = min (len - 1) avail := ⟨_, rfl⟩
    have hO : fastLoop tt nb (F + 1) .top ⟨len, ch, k0, w, crc, avail, out⟩ =
        if avail - n == 0 then
          (⟨len - n, ch, k0, w, (emit out crc ch n).2, avail - n, (emit out crc ch n).1⟩, false)
        else fastLoop tt nb F .oneLeft
          ⟨len - n, ch, k0, w, (emit out crc ch n).2, avail - n, (emit out crc ch n).1⟩ := by
      simp only [fastLoop, show len > 0 by omega, ↓reduceIte, write_eq, ← hn]
    have hslt : BitVec.slt 0 (BitVec.ofNat 32 len) = true := by
      rw [zero32, slt_ofNat32 0 len (by norm_num) hlen]; simp; omega
    have hI1 : Inv nb A ⟨len - n, ch, k0, w, (emit out crc ch n).2, avail - n,
        (emit out crc ch n).1⟩ :=
      ⟨hI.tpos, hI.used, by simp only; omega, by simp only [emit_size]; omega⟩
    have hrun : ∀ fuel, (Step.run (step E) (fuel + 1 + 3 * n + 1)
        (lab L A bs nb .top ⟨len, ch, k0, w, crc, avail, out⟩)).run (XF m L d0 z0 out) =
        (Step.run (step E) (fuel + 1) (.bb492 (np L (emit out crc ch n).1.size)
          (BitVec.ofNat 32 (len - n)) (emit out crc ch n).2.toBitVec
          (BitVec.ofNat 32 (avail - n)) (.mem L.sb L.so) (.mem L.tb L.tof) (BitVec.ofNat 32 A)
          (BitVec.ofNat 32 bs) (BitVec.ofNat 32 (nb + 1)) (BitVec.ofNat 32 w.tPos)
          (BitVec.ofNat 32 k0.toNat) (BitVec.ofNat 32 w.used) ch.toBitVec)).run
          (XF m L d0 z0 (emit out crc ch n).1) := by
      intro fuel
      simp only [lab]
      rw [run_jump (bb489_pos _ _ _ _ _ _ _ _ _ _ _ _ _ _ hslt)]
      exact write_loop h d0 z0 _ _ _ _ _ _ _ _ ch n out crc len avail (by omega) hlen
        (by omega) (by omega) (by omega) (fuel + 1)
    by_cases hz : avail - n = 0
    · refine good_exit (3 * n + 2) (r' := ⟨len - n, ch, k0, w, (emit out crc ch n).2, avail - n,
        (emit out crc ch n).1⟩) (by rw [hO, hz]; rfl) hI1 (by simp only [μ]; omega) ?_
      intro fuel
      rw [show fuel + (3 * n + 2) = fuel + 1 + 3 * n + 1 by ring, hrun]
      simp only [exitL]
      rw [hz, ← zero32, run_jump (bb492_exit _ _ _ _ _ _ _ _ _ _ _ _ _)]
    · have hn1 : n = len - 1 := by omega
      have hav1 : BitVec.ofNat 32 (avail - n) ≠ 0 := by
        rw [zero32]; exact ofNat32_ne _ _ (by omega) (by omega) hz
      refine good_step (3 * n + 3) (e' := .oneLeft) (r' := ⟨len - n, ch, k0, w,
        (emit out crc ch n).2, avail - n, (emit out crc ch n).1⟩)
        (by rw [hO]; simp only [hz, beq_iff_eq, ↓reduceIte]) ?_ ?_ (ih _ _ hI1 ?_)
      · simp only [μ]; omega
      · intro fuel
        rw [show fuel + (3 * n + 3) = fuel + 1 + 1 + 3 * n + 1 by ring, hrun,
          run_jump (bb492_go _ _ _ _ _ _ _ _ _ _ _ _ _ _ hav1)]
        simp only [lab]
        rw [show len - n = 1 by omega, ← one32, run_jump (bb495_one _ _ _ _ _ _ _ _ _ _ _ _ _)]
      · simp only [μ] at hμ ⊢; omega

/-- `fastLoop`'s `.oneLeft` (`bzlib.c:621-630`). -/
theorem oneLeft_good (h : LayOk E.glob m L) (d0 : DSv) (z0 : ZSv)
    (hroom : L.oo + A ≤ L.limit) (hA : A < 2 ^ 32) (F : Nat) (r : Regs)
    (hI : Inv nb A r) (hμ : μ nb .oneLeft r ≤ F + 1)
    (ih : ∀ e r, Inv nb A r → μ nb e r ≤ F → Good E m L d0 z0 tt nb A bs F e r) :
    Good E m L d0 z0 tt nb A bs (F + 1) .oneLeft r := by
  rcases r with ⟨len, ch, k0, w, crc, avail, out⟩
  have hav : out.size + avail = A := hI.avail
  by_cases hz : avail = 0
  · subst hz
    refine good_exit 1 (r' := ⟨1, ch, k0, w, crc, 0, out⟩)
      (by simp only [fastLoop, beq_self_eq_true, ↓reduceIte])
      ⟨hI.tpos, hI.used, by norm_num, hav⟩
      (by simp only [μ]; omega) ?_
    intro fuel
    simp only [lab, exitL]
    rw [run_jump (bb511_run _ _ _ _ _ _ _ _ _ _ _ _ _)]
    simp only [show (BitVec.ofNat 32 0 == 0) = true by decide, ↓reduceIte]
    rfl
  · have hz' : (BitVec.ofNat 32 avail == 0) = false := by
      rw [zero32, ofNat32_beq _ _ (by omega) (by norm_num)]; simp; omega
    refine good_step 2 (e' := .newRun) (r' := ⟨len, ch, k0, w, Crc.updateByte crc ch, avail - 1,
      out.push ch⟩) ?_ ?_ ?_ (ih _ _ ⟨hI.tpos, hI.used, hI.len, ?_⟩ ?_)
    · simp only [fastLoop, show (avail == 0) = false by simp; omega, Bool.false_eq_true,
        ↓reduceIte]
      rfl
    · simp only [μ]; omega
    · intro fuel
      simp only [lab]
      rw [run_jump (bb511_run _ _ _ _ _ _ _ _ _ _ _ _ _)]
      simp only [hz', Bool.false_eq_true, ↓reduceIte]
      rw [run_jump (bb514_run h d0 z0 _ _ _ _ _ _ _ _ ch out avail crc (by omega) (by omega)),
        ByteArray.size_push]
    · simp only [ByteArray.size_push]; omega
    · simp only [μ] at hμ ⊢; omega

/-- `fastLoop`'s `.newRun` (`bzlib.c:632-660`). -/
theorem newRun_good (h : LayOk E.glob m L) (d0 : DSv) (z0 : ZSv) (htt : TT L tt nb)
    (hnb : nb + 8 < 2 ^ 31) (hbs : bs ≤ 9) (hnbs : nb ≤ 100000 * bs) (F : Nat) (r : Regs)
    (hI : Inv nb A r) (hμ : μ nb .newRun r ≤ F + 1)
    (ih : ∀ e r, Inv nb A r → μ nb e r ≤ F → Good E m L d0 z0 tt nb A bs F e r) :
    Good E m L d0 z0 tt nb A bs (F + 1) .newRun r := by
  rcases r with ⟨len, ch, k0, ⟨t0, u0, rd⟩, crc, avail, out⟩
  have ht0 : t0 < nb := hI.tpos
  have hu2 : u0 ≤ nb + 2 := hI.used
  have hlen : len < 2 ^ 31 := hI.len
  have hav : out.size + avail = A := hI.avail
  have hX : TableView (XF m L d0 z0 out) L nb := cur_tb h htt _ _ _
  by_cases hc : u0 > nb + 1
  · refine good_corrupt 2 (by simp only [fastLoop, hc, ↓reduceIte]) hI
      (by simp only [μ]; omega) ?_
    intro fuel
    have hslt : BitVec.slt (BitVec.ofNat 32 (nb + 1)) (BitVec.ofNat 32 u0) = true := by
      rw [slt_ofNat32 _ _ (by omega) (by omega)]; simp; omega
    simp only [lab]
    rw [run_jump (bb525_run _ _ _ _ _ _ _ _ _ _ _ _ _)]
    simp only [hslt, ↓reduceIte]
    rw [run_ret (bb652_run _ _)]
  have hslt : BitVec.slt (BitVec.ofNat 32 (nb + 1)) (BitVec.ofNat 32 u0) = false := by
    rw [slt_ofNat32 _ _ (by omega) (by omega)]; simp; omega
  by_cases he : u0 = nb + 1
  · subst he
    refine good_exit 2 (r' := ⟨0, ch, k0, ⟨t0, nb + 1, rd⟩, crc, avail, out⟩)
      (by simp only [fastLoop, hc, beq_self_eq_true, ↓reduceIte])
      ⟨ht0, by omega, by norm_num, hav⟩
      (by simp only [μ]; omega) ?_
    intro fuel
    simp only [lab, exitL]
    rw [run_jump (bb525_run _ _ _ _ _ _ _ _ _ _ _ _ _)]
    simp only [hslt, Bool.false_eq_true, ↓reduceIte]
    rw [run_jump (bb528_run _ _ _ _ _ _ _ _ _ _ _ _ _)]
    simp only [beq_self_eq_true, ↓reduceIte]
    rfl
  have hbeq : (BitVec.ofNat 32 u0 == BitVec.ofNat 32 (nb + 1)) = false := by
    rw [ofNat32_beq _ _ (by omega) (by omega)]; simp; omega
  -- `bzlib.c:640-643`: the blocks up to the first read
  have pre : ∀ fuel, (Step.run (step E) (fuel + 3)
      (lab L A bs nb .newRun ⟨len, ch, k0, ⟨t0, u0, rd⟩, crc, avail, out⟩)).run
        (XF m L d0 z0 out) =
      (Step.run (step E) fuel (.bb536 (.mem L.sb L.so) (.mem L.tb L.tof) (BitVec.ofNat 32 A)
        (BitVec.ofNat 32 bs) (BitVec.ofNat 32 (nb + 1)) (BitVec.ofNat 32 t0) (np L out.size)
        (BitVec.ofNat 32 k0.toNat) (BitVec.ofNat 32 u0) crc.toBitVec (BitVec.ofNat 32 avail)
        k0.toBitVec)).run (XF m L d0 z0 out) := by
    intro fuel
    simp only [lab]
    rw [run_jump (bb525_run _ _ _ _ _ _ _ _ _ _ _ _ _)]
    simp only [hslt, Bool.false_eq_true, ↓reduceIte]
    rw [run_jump (bb528_run _ _ _ _ _ _ _ _ _ _ _ _ _)]
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [run_jump (bb531_run _ _ _ _ _ _ _ _ _ _ _ _ (ule_bs bs t0 hbs (by omega))),
      setWidth8_byte]
  have hcO : (u0 == nb + 1) = false := by simp; omega
  have hs := htt.size
  have hl0 := htt.links t0 ht0
  have q1 : (BitVec.ofNat 32 (u0 + 1) == BitVec.ofNat 32 (nb + 1)) = (u0 + 1 == nb + 1) :=
    bv_beq _ _ (by omega) (by omega)
  have s1 := bb536_run h htt (by omega) t0 ht0 u0 (by omega) k0 (.mem L.sb L.so) (BitVec.ofNat 32 A)
    (BitVec.ofNat 32 bs) (BitVec.ofNat 32 (nb + 1)) (np L out.size) crc.toBitVec
    (BitVec.ofNat 32 avail) k0.toBitVec (XF m L d0 z0 out) hX
  by_cases c1 : ((tt[t0]! &&& 0xff).toUInt8 != k0) = true
  · refine good_step 5 (e' := .oneLeft) (r' := ⟨len, k0, (tt[t0]! &&& 0xff).toUInt8,
      ⟨(tt[t0]! >>> 8).toNat, u0 + 1, rd⟩, crc, avail, out⟩) ?_ ?_ ?_
      (ih _ _ (inv_of hl0 (by omega) hlen hav) ?_)
    · simp only [fastLoop, next_plain, hc, hcO, c1, Bool.false_eq_true, ↓reduceIte]
    · simp only [μ]; omega
    · intro fuel
      rw [show fuel + 5 = fuel + 1 + 1 + 3 by ring, pre, run_jump s1]
      simp only [c1, ↓reduceIte]
      rw [run_jump (bb546_run _ _ _ _ _ _ _ _ _ _ _ _ _)]
      rfl
    · simp only [μ] at hμ ⊢; omega
  by_cases c2 : (u0 + 1 == nb + 1) = true
  · refine good_step 5 (e' := .oneLeft) (r' := ⟨len, k0, k0,
      ⟨(tt[t0]! >>> 8).toNat, u0 + 1, rd⟩, crc, avail, out⟩) ?_ ?_ ?_
      (ih _ _ (inv_of hl0 (by omega) hlen hav) ?_)
    · simp only [fastLoop, next_plain, hc, hcO, c1, c2, Bool.false_eq_true, ↓reduceIte]
    · simp only [μ]; omega
    · intro fuel
      rw [show fuel + 5 = fuel + 1 + 1 + 3 by ring, pre, run_jump s1]
      simp only [c1, Bool.false_eq_true, ↓reduceIte]
      rw [run_jump (bb548_run _ _ _ _ _ _ _ _ _ _ _ _ _)]
      simp only [q1, c2, ↓reduceIte]
      rfl
    · simp only [μ] at hμ ⊢; omega
  have hu1 : u0 + 1 ≤ nb := by simp at c2; omega
  have ht1 := htt.links _ hl0
  have q2 : (BitVec.ofNat 32 (u0 + 1 + 1) == BitVec.ofNat 32 (nb + 1)) = (u0 + 1 + 1 == nb + 1) :=
    bv_beq _ _ (by omega) (by omega)
  have s2 := bb555_run h htt (by omega) _ hl0 (u0 + 1) (by omega) (.mem L.sb L.so)
    (BitVec.ofNat 32 A) (BitVec.ofNat 32 bs) (BitVec.ofNat 32 (nb + 1)) (np L out.size)
    (BitVec.ofNat 32 k0.toNat) crc.toBitVec (BitVec.ofNat 32 avail) k0.toBitVec (XF m L d0 z0 out)
    hX
  have pre2 : ∀ fuel, (Step.run (step E) (fuel + 3 + 4)
      (lab L A bs nb .newRun ⟨len, ch, k0, ⟨t0, u0, rd⟩, crc, avail, out⟩)).run
        (XF m L d0 z0 out) =
      (Step.run (step E) fuel (if (BitVec.ofNat 32 (u0 + 1 + 1) == BitVec.ofNat 32 (nb + 1))
        then .bb489 (BitVec.ofNat 32 (tt[(tt[t0]! >>> 8).toNat]! >>> 8).toNat) (np L out.size)
          (BitVec.ofNat 32 k0.toNat) (BitVec.ofNat 32 (u0 + 1 + 1)) 2 k0.toBitVec crc.toBitVec
          (BitVec.ofNat 32 avail) (.mem L.sb L.so) (.mem L.tb L.tof) (BitVec.ofNat 32 A)
          (BitVec.ofNat 32 bs) (BitVec.ofNat 32 (nb + 1))
        else .bb565 (.mem L.sb L.so) (.mem L.tb L.tof) (BitVec.ofNat 32 A) (BitVec.ofNat 32 bs)
          (BitVec.ofNat 32 (nb + 1)) (np L out.size) (BitVec.ofNat 32 k0.toNat) crc.toBitVec
          (BitVec.ofNat 32 avail) k0.toBitVec
          ((tt[(tt[t0]! >>> 8).toNat]! &&& 0xff).toUInt8).toBitVec
          (BitVec.ofNat 32 (tt[(tt[t0]! >>> 8).toNat]! >>> 8).toNat)
          (BitVec.ofNat 32 (u0 + 1 + 1)))).run (XF m L d0 z0 out) := by
    intro fuel
    rw [show fuel + 3 + 4 = fuel + 1 + 1 + 1 + 1 + 3 by ring, pre, run_jump s1]
    simp only [c1, Bool.false_eq_true, ↓reduceIte]
    rw [run_jump (bb548_run _ _ _ _ _ _ _ _ _ _ _ _ _)]
    simp only [q1, c2, Bool.false_eq_true, ↓reduceIte]
    rw [run_jump (bb551_run _ _ _ _ _ _ _ _ _ _ _ _ _ (ule_bs bs _ hbs (by omega))),
      run_jump s2]
  by_cases c3 : (u0 + 1 + 1 == nb + 1) = true
  · refine good_step 7 (e' := .top) (r' := ⟨2, k0, k0,
      ⟨(tt[(tt[t0]! >>> 8).toNat]! >>> 8).toNat, u0 + 1 + 1, rd⟩, crc, avail, out⟩) ?_ ?_ ?_
      (ih _ _ (inv_of ht1 (by omega) (by norm_num) hav) ?_)
    · simp only [fastLoop, next_plain, hc, hcO, c1, c2, c3, Bool.false_eq_true, ↓reduceIte]
    · simp only [μ]; omega
    · intro fuel
      rw [show fuel + 7 = fuel + 3 + 4 by ring, pre2]
      simp only [q2, c3, ↓reduceIte]
      rfl
    · simp only [μ] at hμ ⊢; omega
  by_cases c4 : ((tt[(tt[t0]! >>> 8).toNat]! &&& 0xff).toUInt8 != k0) = true
  · refine good_step 9 (e' := .top) (r' := ⟨2, k0, (tt[(tt[t0]! >>> 8).toNat]! &&& 0xff).toUInt8,
      ⟨(tt[(tt[t0]! >>> 8).toNat]! >>> 8).toNat, u0 + 1 + 1, rd⟩, crc, avail, out⟩) ?_ ?_ ?_
      (ih _ _ (inv_of ht1 (by omega) (by norm_num) hav) ?_)
    · simp only [fastLoop, next_plain, hc, hcO, c1, c2, c3, c4, Bool.false_eq_true, ↓reduceIte]
    · simp only [μ]; omega
    · intro fuel
      rw [show fuel + 9 = fuel + 1 + 1 + 3 + 4 by ring, pre2]
      simp only [q2, c3, Bool.false_eq_true, ↓reduceIte]
      rw [run_jump (bb565_run _ _ _ _ _ _ _ _ _ _ _ _ _ _)]
      simp only [c4, ↓reduceIte]
      rw [run_jump (bb568_run _ _ _ _ _ _ _ _ _ _ _ _ _)]
      rfl
    · simp only [μ] at hμ ⊢; omega
  have hu2' : u0 + 1 + 1 ≤ nb := by simp at c3; omega
  have ht2 := htt.links _ ht1
  have q3 : (BitVec.ofNat 32 (u0 + 1 + 1 + 1) == BitVec.ofNat 32 (nb + 1)) =
      (u0 + 1 + 1 + 1 == nb + 1) := bv_beq _ _ (by omega) (by omega)
  have s3 := bb574_run h htt (by omega) _ ht1 (u0 + 1 + 1) (by omega) (.mem L.sb L.so)
    (BitVec.ofNat 32 A) (BitVec.ofNat 32 bs) (BitVec.ofNat 32 (nb + 1)) (np L out.size)
    (BitVec.ofNat 32 k0.toNat) crc.toBitVec (BitVec.ofNat 32 avail) k0.toBitVec (XF m L d0 z0 out)
    hX
  have pre3 : ∀ fuel, (Step.run (step E) (fuel + 3 + 4 + 3)
      (lab L A bs nb .newRun ⟨len, ch, k0, ⟨t0, u0, rd⟩, crc, avail, out⟩)).run
        (XF m L d0 z0 out) =
      (Step.run (step E) fuel (if (BitVec.ofNat 32 (u0 + 1 + 1 + 1) ==
          BitVec.ofNat 32 (nb + 1))
        then .bb489 (BitVec.ofNat 32 (tt[(tt[(tt[t0]! >>> 8).toNat]! >>> 8).toNat]! >>> 8).toNat)
          (np L out.size) (BitVec.ofNat 32 k0.toNat) (BitVec.ofNat 32 (u0 + 1 + 1 + 1)) 3
          k0.toBitVec crc.toBitVec (BitVec.ofNat 32 avail) (.mem L.sb L.so) (.mem L.tb L.tof)
          (BitVec.ofNat 32 A) (BitVec.ofNat 32 bs) (BitVec.ofNat 32 (nb + 1))
        else .bb584 (.mem L.sb L.so) (.mem L.tb L.tof) (BitVec.ofNat 32 A) (BitVec.ofNat 32 bs)
          (BitVec.ofNat 32 (nb + 1)) (np L out.size) (BitVec.ofNat 32 k0.toNat) crc.toBitVec
          (BitVec.ofNat 32 avail) k0.toBitVec
          ((tt[(tt[(tt[t0]! >>> 8).toNat]! >>> 8).toNat]! &&& 0xff).toUInt8).toBitVec
          (BitVec.ofNat 32 (tt[(tt[(tt[t0]! >>> 8).toNat]! >>> 8).toNat]! >>> 8).toNat)
          (BitVec.ofNat 32 (u0 + 1 + 1 + 1)))).run (XF m L d0 z0 out) := by
    intro fuel
    rw [show fuel + 3 + 4 + 3 = fuel + 1 + 1 + 1 + 3 + 4 by ring, pre2]
    simp only [q2, c3, Bool.false_eq_true, ↓reduceIte]
    rw [run_jump (bb565_run _ _ _ _ _ _ _ _ _ _ _ _ _ _)]
    simp only [c4, Bool.false_eq_true, ↓reduceIte]
    rw [run_jump (bb570_run _ _ _ _ _ _ _ _ _ _ _ _ _ (ule_bs bs _ hbs (by omega))),
      run_jump s3]
  by_cases c5 : (u0 + 1 + 1 + 1 == nb + 1) = true
  · refine good_step 10 (e' := .top) (r' := ⟨3, k0, k0,
      ⟨(tt[(tt[(tt[t0]! >>> 8).toNat]! >>> 8).toNat]! >>> 8).toNat, u0 + 1 + 1 + 1, rd⟩, crc,
      avail, out⟩) ?_ ?_ ?_ (ih _ _ (inv_of ht2 (by omega) (by norm_num) hav) ?_)
    · simp only [fastLoop, next_plain, hc, hcO, c1, c2, c3, c4, c5, Bool.false_eq_true,
        ↓reduceIte]
    · simp only [μ]; omega
    · intro fuel
      rw [show fuel + 10 = fuel + 3 + 4 + 3 by ring, pre3]
      simp only [q3, c5, ↓reduceIte]
      rfl
    · simp only [μ] at hμ ⊢; omega
  by_cases c6 : ((tt[(tt[(tt[t0]! >>> 8).toNat]! >>> 8).toNat]! &&& 0xff).toUInt8 != k0) = true
  · refine good_step 12 (e' := .top) (r' := ⟨3, k0,
      (tt[(tt[(tt[t0]! >>> 8).toNat]! >>> 8).toNat]! &&& 0xff).toUInt8,
      ⟨(tt[(tt[(tt[t0]! >>> 8).toNat]! >>> 8).toNat]! >>> 8).toNat, u0 + 1 + 1 + 1, rd⟩, crc,
      avail, out⟩) ?_ ?_ ?_ (ih _ _ (inv_of ht2 (by omega) (by norm_num) hav) ?_)
    · simp only [fastLoop, next_plain, hc, hcO, c1, c2, c3, c4, c5, c6, Bool.false_eq_true,
        ↓reduceIte]
    · simp only [μ]; omega
    · intro fuel
      rw [show fuel + 12 = fuel + 1 + 1 + 3 + 4 + 3 by ring, pre3]
      simp only [q3, c5, Bool.false_eq_true, ↓reduceIte]
      rw [run_jump (bb584_run _ _ _ _ _ _ _ _ _ _ _ _ _ _)]
      simp only [c6, ↓reduceIte]
      rw [run_jump (bb587_run _ _ _ _ _ _ _ _ _ _ _ _ _)]
      rfl
    · simp only [μ] at hμ ⊢; omega
  have hu3 : u0 + 1 + 1 + 1 ≤ nb := by simp at c5; omega
  have ht3 := htt.links _ ht2
  have ht4 := htt.links _ ht3
  refine good_step 14 (e' := .top) (r' :=
    ⟨(tt[(tt[(tt[(tt[t0]! >>> 8).toNat]! >>> 8).toNat]! >>> 8).toNat]!
        &&& 0xff).toUInt8.toNat + 4,
      k0, (tt[(tt[(tt[(tt[(tt[t0]! >>> 8).toNat]! >>> 8).toNat]! >>> 8).toNat]! >>> 8).toNat]!
        &&& 0xff).toUInt8,
      ⟨(tt[(tt[(tt[(tt[(tt[t0]! >>> 8).toNat]! >>> 8).toNat]! >>> 8).toNat]! >>> 8).toNat]!
        >>> 8).toNat, u0 + 1 + 1 + 1 + 1 + 1, rd⟩, crc, avail, out⟩) ?_ ?_ ?_
    (ih _ _ (inv_of ht4 (by omega)
      (by have := (tt[(tt[(tt[(tt[t0]! >>> 8).toNat]! >>> 8).toNat]! >>> 8).toNat]!
        &&& 0xff).toUInt8.toNat_lt; omega) hav) ?_)
  · simp only [fastLoop, next_plain, hc, hcO, c1, c2, c3, c4, c5, c6, Bool.false_eq_true,
      ↓reduceIte]
  · simp only [μ]; omega
  · intro fuel
    rw [show fuel + 14 = fuel + 1 + 1 + 1 + 1 + 3 + 4 + 3 by ring, pre3]
    simp only [q3, c5, Bool.false_eq_true, ↓reduceIte]
    rw [run_jump (bb584_run _ _ _ _ _ _ _ _ _ _ _ _ _ _)]
    simp only [c6, Bool.false_eq_true, ↓reduceIte]
    rw [run_jump (bb589_run _ _ _ _ _ _ _ _ _ _ _ _ (ule_bs bs _ hbs (by omega))),
      run_jump (bb593_run h htt (by omega) _ ht2 (u0 + 1 + 1 + 1) (by omega) bs hbs hnbs
        _ _ _ _ _ _ _ _ hX),
      run_jump (bb606_run h htt (by omega) _ ht3 (u0 + 1 + 1 + 1 + 1) (by omega)
        _ _ _ _ _ _ _ _ _ _ hX)]
    rfl
  · simp only [μ] at hμ ⊢; omega

/-- The plain loop (`bzlib.c:608-661`) does what `fastLoop` does. -/
theorem fast_loop (h : LayOk E.glob m L) (d0 : DSv) (z0 : ZSv) (htt : TT L tt nb)
    (hnb : nb + 8 < 2 ^ 31) (hbs : bs ≤ 9) (hnbs : nb ≤ 100000 * bs)
    (hroom : L.oo + A ≤ L.limit) (hA : A < 2 ^ 32) :
    ∀ F e r, Inv nb A r → μ nb e r ≤ F → Good E m L d0 z0 tt nb A bs F e r := by
  intro F
  induction F with
  | zero => intro e r _ hμ; cases e <;> simp [μ] at hμ
  | succ F ih =>
    intro e r hI hμ
    cases e with
    | top => exact top_good h d0 z0 hroom hA F r hI hμ ih
    | oneLeft => exact oneLeft_good h d0 z0 hroom hA F r hI hμ ih
    | newRun => exact newRun_good h d0 z0 htt hnb hbs hnbs F r hI hμ ih

end loop

/-! ### Into and out of the loop -/

theorem loadPtr_strm_f (h : LayOk E.glob m L) (d : DSv) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (loadPtr (.mem L.sb (L.so : Int)) 8).run (cur m L (fastDs d) zs out) =
      .ok (.mem L.zb L.zo, cur m L (fastDs d) zs out) :=
  loadPtr_strm h (clear_fast d).1 zs out

/-- `bzlib.c:592-606`: the loop's registers, from the state. -/
theorem bb461_run (h : LayOk E.glob m L) (d0 : DSv) (z0 : ZSv) (bs nb : BitVec 32)
    (hbs : readBytes L.os.bytes (L.so + 40) 4 = encode 32 bs)
    (hnb : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 nb)
    (hov : BitVec.saddOverflow nb 1 = false) :
    (step E (.bb461 (.mem L.sb L.so))).run (cur m L (fastDs d0) (zsF z0) []) =
      .ok (.jump (.bb489 d0.tpos z0.next d0.k0 d0.used d0.len d0.ch d0.crc z0.avail
        (.mem L.sb L.so) (.mem L.tb L.tof) z0.avail bs (nb + 1 : BitVec 32)),
        cur m L (fastDs d0) (zsF z0) []) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb461, run_bind, gep_s h 3184 (by norm_num) (by norm_num), load_crc_f h,
    gep_s h 12 (by norm_num) (by norm_num), load_ch_f h, gep_s h 16 (by norm_num) (by norm_num),
    load_len_f h, gep_s h 1092 (by norm_num) (by norm_num), load_used_f h,
    gep_s h 64 (by norm_num) (by norm_num), load_k0_f h,
    gep_s h 3152 (by norm_num) (by norm_num), loadPtr_tt h (clear_fast d0).2.2.2.1,
    gep_s h 60 (by norm_num) (by norm_num), load_tpos_f h, gep_s0 h, loadPtr_strm_f h,
    gep_z h 24 (by norm_num) (by norm_num), loadPtr_next h,
    gep_z h 32 (by norm_num) (by norm_num), load_avail h,
    gep_s h 40 (by norm_num) (by norm_num), load_bs h (clear_fast d0).2.2.1 hbs,
    gep_s h 64080 (by norm_num) (by norm_num), load_nb h (clear_fast d0).2.2.2.2 hnb,
    run_add_nsw (a := nb) (b := 1) (by rw [hov]; simp), run_pure]

/-- `return_notr` (`bzlib.c:663-681`): the registers saved, `total_out` advanced. -/
theorem exit_run (h : LayOk E.glob m L) (d0 : DSv) (z0 : ZSv) (out : List UInt8)
    (tp : BitVec 32) (p : Ptr) (k0 used len : BitVec 32) (ch : BitVec 8) (crc av A : BitVec 32)
    (fuel : Nat) :
    (Step.run (step E) (fuel + 4) (.bb615 tp p k0 used len ch crc av (.mem L.sb L.so)
        (.mem L.tb L.tof) A)).run (cur m L (fastDs d0) (zsF z0) out) =
      .ok ((0 : BitVec 8), cur m L (fastDs ⟨ch, len, d0.rn, d0.rt, tp, k0, used, crc⟩)
        (zsF ⟨p, av, z0.lo + (A - av),
          if BitVec.ult (z0.lo + (A - av)) z0.lo then z0.hi + 1 else z0.hi⟩) out) := by
  by_cases hc : BitVec.ult (z0.lo + (A - av)) z0.lo = true
  · rw [run_step_succ]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb615, run_bind, gep_s0 h, loadPtr_strm_f h,
      gep_z h 36 (by norm_num) (by norm_num), load_lo h, run_sub, run_add, store_lo h, hc,
      ↓reduceIte, run_pure]
    rw [run_step_succ]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb631, run_bind, gep_s0 h, loadPtr_strm_f h,
      gep_z h 40 (by norm_num) (by norm_num), load_hi h, run_add, store_hi h, run_pure]
    rw [run_step_succ]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb637, run_bind, gep_s h 3184 (by norm_num) (by norm_num), store_crc_f h,
      gep_s h 12 (by norm_num) (by norm_num), store_ch_f h, gep_s h 16 (by norm_num) (by norm_num),
      store_len_f h, gep_s h 1092 (by norm_num) (by norm_num), store_used_f h,
      gep_s h 64 (by norm_num) (by norm_num), store_k0_f h,
      gep_s h 3152 (by norm_num) (by norm_num), storePtr_tt h (clear_fast _).2.2.2.1,
      gep_s h 60 (by norm_num) (by norm_num), store_tpos_f h, gep_s0 h, loadPtr_strm_f h,
      gep_z h 24 (by norm_num) (by norm_num), storePtr_next h,
      gep_z h 32 (by norm_num) (by norm_num), store_avail h, run_pure]
    rw [run_step_succ]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb652, run_pure]
  · rw [run_step_succ]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb615, run_bind, gep_s0 h, loadPtr_strm_f h,
      gep_z h 36 (by norm_num) (by norm_num), load_lo h, run_sub, run_add, store_lo h, hc,
      Bool.false_eq_true, ↓reduceIte, run_pure]
    rw [run_step_succ]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb637, run_bind, gep_s h 3184 (by norm_num) (by norm_num), store_crc_f h,
      gep_s h 12 (by norm_num) (by norm_num), store_ch_f h, gep_s h 16 (by norm_num) (by norm_num),
      store_len_f h, gep_s h 1092 (by norm_num) (by norm_num), store_used_f h,
      gep_s h 64 (by norm_num) (by norm_num), store_k0_f h,
      gep_s h 3152 (by norm_num) (by norm_num), storePtr_tt h (clear_fast _).2.2.2.1,
      gep_s h 60 (by norm_num) (by norm_num), store_tpos_f h, gep_s0 h, loadPtr_strm_f h,
      gep_z h 24 (by norm_num) (by norm_num), storePtr_next h,
      gep_z h 32 (by norm_num) (by norm_num), store_avail h, run_pure]
    rw [run_step_succ]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb652, run_pure]

end fast

end Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST
