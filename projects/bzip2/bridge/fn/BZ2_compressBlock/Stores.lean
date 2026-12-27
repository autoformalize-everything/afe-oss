import fn.BZ2_compressBlock.Trailer
import fn.BZ2_compressBlock.Zbits
import fn.BZ2_bsInitWrite.Spec

/-! # The stores of `BZ2_compressBlock` into the state

The CRC updates (`compress.c:606-608`), up to the call of `BZ2_blockSort`, as one step of the
state relation: `crcs s` is the Oracle's state with the block's CRC finalised and the combined CRC
updated.
-/

namespace Bzip2.Bridge.Fn.BZ2_compressBlock

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Compress (State)
open Bzip2.Oracle.BitIO (BitWriter)
open Bzip2.Proofs.Compress.Writer (WF view)

/-- The state with the block's CRC slot holding `c` and the combined CRC updated
(`compress.c:606-608`). -/
def crcs (s : State) (c : UInt32) : State :=
  { s with combinedCRC := combined s, rl := { s.rl with crc := c } }

theorem Inv.crcs {s : State} (h : Inv s) (c : UInt32) : Inv (crcs s c) where
  level := h.level
  factor := h.factor
  number := h.number
  expect := h.expect
  size := h.size
  run := h.run
  len := h.len
  flags := h.flags
  used := h.used
  wf := h.wf
  pending := h.pending
  first := h.first
  pos := h.pos
  input := h.input

theorem crcs_self {s : State} (hn : s.rl.block.size = 0) : crcs s s.rl.crc = s := by
  have : combined s = s.combinedCRC := by unfold combined; rw [ite_neg (by omega)]
  unfold crcs
  rw [this]

/-- Writing the state's object leaves the relation, given what its new bytes hold. -/
theorem Rep.setState {glob : String → Ptr} {L : Layout} {s s' : State} {m : Mem} {os ob : Obj}
    (r : Rep glob L s m os ob) (hl : s'.level = s.level) (hi : s'.outputting = false)
    {a : Array Byte} (hs : a.size = os.bytes.size) (f : Fixed L s' a)
    (nb : readBytes a (L.state.offset + 108) 4 = encode 32 (BitVec.ofNat 32 s'.rl.block.size))
    (x : Input L s' a ob.bytes) :
    Rep glob L s' (m.set! L.state.block { os with bytes := a }) { os with bytes := a } ob := by
  have hb := bsW.lt_size_of_get? r.state
  have keep (i : Nat) (hne : i ≠ L.state.block) :
      (m.set! L.state.block { os with bytes := a })[i]? = m[i]? := by
    simp only [Array.set!, Array.getElem?_setIfInBounds_ne (Ne.symm hne)]
  refine {
    apart := r.apart
    others := ?_
    state := by simp [Array.set!, hb]
    block := (keep _ r.apart.arrays).trans r.block
    sroom := ⟨r.sroom.live, r.sroom.writable, r.sroom.aligned, by rw [hs]; exact r.sroom.fits⟩
    broom := by rw [hl]; exact r.broom
    fixed := f
    nblock := nb
    contents := ?_ }
  · rw [hl]
    exact r.others.frame r.apart (fun i h1 _ => keep i h1)
  · simp only [Contents, hi, Bool.false_eq_true, ↓reduceIte]
    exact x

/-- The fixed fields after writes to `zbits`, `numZ`, the bit buffer and the two CRCs. -/
theorem Fixed.stores {L : Layout} {s : State} {a a' : Array Byte} (h : Fixed L s a) (c : UInt32)
    (keep : ∀ d n : Nat, d + n ≤ 668 →
      (d + n ≤ 80 ∨ (88 ≤ d ∧ d + n ≤ 108) ∨ (112 ≤ d ∧ d + n ≤ 116) ∨
        (120 ≤ d ∧ d + n ≤ 128) ∨ 656 ≤ d) →
      readBytes a' (L.state.offset + d) n = readBytes a (L.state.offset + d) n)
    (hc : readBytes a' (L.state.offset + 652) 4 = encode 32 (BZ2_compressBlock.combined s).toBitVec) :
    Fixed L (crcs s c) a' where
  back := (keep 0 8 (by decide) (by decide)).trans h.back
  mode := (keep 8 4 (by decide) (by decide)).trans h.mode
  state := (keep 12 4 (by decide) (by decide)).trans h.state
  expect := fun he => (keep 16 4 (by decide) (by decide)).trans (h.expect he)
  arr1 := (keep 24 8 (by decide) (by decide)).trans h.arr1
  arr2 := (keep 32 8 (by decide) (by decide)).trans h.arr2
  ftab := (keep 40 8 (by decide) (by decide)).trans h.ftab
  ptr := (keep 56 8 (by decide) (by decide)).trans h.ptr
  block := (keep 64 8 (by decide) (by decide)).trans h.block
  mtfv := (keep 72 8 (by decide) (by decide)).trans h.mtfv
  factor := (keep 88 4 (by decide) (by decide)).trans h.factor
  ch := (keep 92 4 (by decide) (by decide)).trans h.ch
  len := (keep 96 4 (by decide) (by decide)).trans h.len
  limit := (keep 112 4 (by decide) (by decide)).trans h.limit
  pos := (keep 120 4 (by decide) (by decide)).trans h.pos
  combined := hc
  verbosity := (keep 656 4 (by decide) (by decide)).trans h.verbosity
  number := (keep 660 4 (by decide) (by decide)).trans h.number
  level := (keep 664 4 (by decide) (by decide)).trans h.level

/-- The combined CRC as the C computes it (`compress.c:607-608`). -/
theorem combine_bits (c b : UInt32) :
    ((c.toBitVec <<< (1 : Nat)) ||| (c.toBitVec >>> (31 : Nat))) ^^^ b.toBitVec =
      (Bzip2.Oracle.Crc.combine c b).toBitVec := by
  unfold Bzip2.Oracle.Crc.combine
  simp only [UInt32.toBitVec_xor, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt32.toBitVec_shiftRight]
  rfl

theorem finalise_bits (c : UInt32) :
    c.toBitVec ^^^ BitVec.ofInt 32 (-1) = (Bzip2.Oracle.Crc.finalise c).toBitVec := by
  unfold Bzip2.Oracle.Crc.finalise
  rw [UInt32.toBitVec_not, show BitVec.ofInt 32 (-1) = BitVec.allOnes 32 by decide,
    BitVec.xor_allOnes]

/-- A read of four bytes the store wrote. -/
theorem read_store (a : Array Byte) (o : Nat) (v : BitVec 32) (h : o + 4 ≤ a.size) :
    readBytes (writeBytes a o (encode 32 v)) o 4 = encode 32 v := by
  rw [bsW.readBytes_four_eq _ _ _ (by rw [bsW.writeBytes_size]; exact h)]
  intro k hk
  rw [bsW.writeBytes_get! _ _ _ _ (by omega), bsW.encode32_length, ite_pos (by omega),
    Nat.add_sub_cancel_left, bsW.encode32_get! _ _ hk]

/-- A read apart from a store. -/
theorem read_apart (a : Array Byte) (o : Nat) (bs : List Byte) (p n : Nat) (h : p + n ≤ a.size)
    (hd : p + n ≤ o ∨ o + bs.length ≤ p) : readBytes (writeBytes a o bs) p n = readBytes a p n := by
  apply bsW.readBytes_congr _ _ _ _ (by rw [bsW.writeBytes_size]; exact h) h
  intro i hi
  rw [bsW.writeBytes_get! _ _ _ _ (by omega), ite_neg (by omega)]

/-- A byte apart from a store. -/
theorem get_apart (a : Array Byte) (o : Nat) (bs : List Byte) (p : Nat)
    (hd : p < o ∨ o + bs.length ≤ p) : (writeBytes a o bs)[p]! = a[p]! := by
  by_cases h : p < a.size
  · rw [bsW.writeBytes_get! _ _ _ _ h, ite_neg (by omega)]
  · rw [getElem!_neg _ p (by rw [bsW.writeBytes_size]; exact h), getElem!_neg _ p h]

section
variable {E : Env} {L : Layout} {s : State} {m : Mem} {os ob : Obj}

/-- The state's bytes after the three stores of `bb4`. -/
def crcBytes (L : Layout) (s : State) (a : Array Byte) : Array Byte :=
  let c := (Bzip2.Oracle.Crc.finalise s.rl.crc).toBitVec
  let r := (s.combinedCRC.toBitVec <<< (1 : Nat)) ||| (s.combinedCRC.toBitVec >>> (31 : Nat))
  writeBytes (writeBytes (writeBytes a (L.state.offset + 648) (encode 32 c))
    (L.state.offset + 652) (encode 32 r)) (L.state.offset + 652) (encode 32 (r ^^^ c))

theorem crcBytes_size (L : Layout) (s : State) (a : Array Byte) :
    (crcBytes L s a).size = a.size := by simp [crcBytes, bsW.writeBytes_size]

/-- The state relation after the CRC updates (`compress.c:606-608`). -/
theorem rep_crcs (r : Rep E.glob L s m os ob) (hi : s.outputting = false)
    (hn : 0 < s.rl.block.size) :
    Rep E.glob L (crcs s (Bzip2.Oracle.Crc.finalise s.rl.crc))
      (m.set! L.state.block { os with bytes := crcBytes L s os.bytes })
      { os with bytes := crcBytes L s os.bytes } ob := by
  have hf := r.sroom.fits
  have x := r.input hi
  have l4 (v : BitVec 32) : (encode 32 v).length = 4 := bsW.encode32_length v
  have keep (d n : Nat) (hn : d + n ≤ 668) (hd : d + n ≤ 648 ∨ 656 ≤ d) :
      readBytes (crcBytes L s os.bytes) (L.state.offset + d) n =
        readBytes os.bytes (L.state.offset + d) n := by
    unfold crcBytes
    dsimp only
    rw [read_apart _ _ _ _ _ (by simp only [bsW.writeBytes_size]; omega) (by rw [l4]; omega),
      read_apart _ _ _ _ _ (by simp only [bsW.writeBytes_size]; omega) (by rw [l4]; omega),
      read_apart _ _ _ _ _ (by omega) (by rw [l4]; omega)]
  have hc : combined s = Bzip2.Oracle.Crc.combine s.combinedCRC
      (Bzip2.Oracle.Crc.finalise s.rl.crc) := by
    unfold combined
    rw [ite_pos hn]
    rfl
  have f : Fixed L s os.bytes := r.fixed
  refine r.setState (s' := crcs s (Bzip2.Oracle.Crc.finalise s.rl.crc)) rfl hi
    (crcBytes_size _ _ _) (f.stores _ (fun d n h1 h2 =>
    keep d n h1 (by omega)) ?_) ((keep 108 4 (by decide) (by decide)).trans r.nblock)
    ⟨(keep 116 4 (by decide) (by decide)).trans x.numZ, ?_, ?_, x.data, ?_⟩
  · unfold crcBytes
    dsimp only
    rw [read_store _ _ _ (by simp only [bsW.writeBytes_size]; omega), combine_bits, ← hc]
  · unfold crcBytes
    dsimp only
    rw [read_apart _ _ _ _ _ (by simp only [bsW.writeBytes_size]; omega) (by rw [l4]; omega),
      read_apart _ _ _ _ _ (by simp only [bsW.writeBytes_size]; omega) (by rw [l4]; omega),
      read_store _ _ _ (by omega)]
    rfl
  · intro i hi'
    unfold crcBytes
    dsimp only
    rw [get_apart _ _ _ _ (by rw [l4]; omega), get_apart _ _ _ _ (by rw [l4]; omega),
      get_apart _ _ _ _ (by rw [l4]; omega)]
    exact x.flags i hi'
  · intro hno
    obtain ⟨buf, l, hb, hw⟩ := x.bits hno
    exact ⟨buf, l, ⟨(keep 640 4 (by decide) (by decide)).trans hb.buff_bytes,
      (keep 644 4 (by decide) (by decide)).trans hb.live_bytes, hb.bound, hb.low⟩, hw⟩

/-- The store of a 32-bit field of the state. -/
theorem field_store (hs : m[L.state.block]? = some os) (hr : Region L.state 8 55768 os)
    (d al : Nat) (hd : d + 4 ≤ 55768) (ha : al ∣ 8) (ha' : al ∣ d) (v : BitVec 32) :
    (store (Bits.ofBitVec v) (.mem L.state.block (L.state.offset + d : Nat)) al).run m =
      .ok ((), m.set! L.state.block { os with bytes :=
        (writeBytes os.bytes (L.state.offset + d) (encode 32 v)) }) := by
  have := hr.fits
  have h8 := hr.aligned
  have hal : ((L.state.offset + d : Nat) : Int) % (al : Nat) = 0 := by
    have : al ∣ L.state.offset + d :=
      (Nat.dvd_add_right (ha.trans (Nat.dvd_of_mod_eq_zero h8))).mpr ha'
    exact_mod_cast Nat.mod_eq_zero_of_dvd this
  rw [run_store hs hr.live hr.writable (by omega) (by omega) hal, Int.toNat_natCast]

/-- From `l` in `m` the run gets to `l'` in `m'` within `n` blocks, with any fuel on top. -/
def Reach (E : Env) (n : Nat) (l : Label) (m : Mem) (l' : Label) (m' : Mem) : Prop :=
  ∃ k ≤ n, ∀ fuel, (Step.run (step E) (fuel + k) l).run m = (Step.run (step E) fuel l').run m'

theorem Reach.trans {n n' : Nat} {l l1 l2 : Label} {m1 m2 : Mem} (h : Reach E n l m l1 m1)
    (h' : Reach E n' l1 m1 l2 m2) : Reach E (n + n') l m l2 m2 := by
  obtain ⟨k, hk, e⟩ := h
  obtain ⟨k', hk', e'⟩ := h'
  exact ⟨k' + k, by omega, fun fuel => by rw [← Nat.add_assoc, e, e']⟩

theorem Reach.step {l l' : Label} {m' : Mem}
    (h : (BZ2_compressBlock.step E l).run m = .ok (.jump l', m')) : Reach E 1 l m l' m' :=
  ⟨1, le_rfl, fun fuel => by rw [run_step_succ, h]⟩

/-- The memory with the state's object holding the bytes `a`. -/
def withState (m : Mem) (L : Layout) (os : Obj) (a : Array Byte) : Mem :=
  m.set! L.state.block { os with bytes := a }

theorem withState_ops (hs : m[L.state.block]? = some os) (hr : Region L.state 8 55768 os)
    {a : Array Byte} (ha : a.size = os.bytes.size) (d al : Nat) (d' : Int) (hd' : d' = d)
    (hd : d + 4 ≤ 55768) (h8 : al ∣ 8) (hal : al ∣ d) :
    (gep L.state.ptr [d']).run (withState m L os a) =
        .ok (.mem L.state.block (L.state.offset + d : Nat), withState m L os a) ∧
      (∀ v, readBytes a (L.state.offset + d) 4 = encode 32 v →
        (load 32 (.mem L.state.block (L.state.offset + d : Nat)) al).run (withState m L os a) =
          .ok (Bits.ofBitVec v, withState m L os a)) ∧
      ∀ v, (store (Bits.ofBitVec v) (.mem L.state.block (L.state.offset + d : Nat)) al).run
          (withState m L os a) =
        .ok ((), withState m L os (writeBytes a (L.state.offset + d) (encode 32 v))) := by
  subst hd'
  have hb := bsW.lt_size_of_get? hs
  have h1 : (withState m L os a)[L.state.block]? = some { os with bytes := a } := by
    simp [withState, Array.set!, hb]
  have h2 : Region L.state 8 55768 { os with bytes := a } :=
    ⟨hr.live, hr.writable, hr.aligned, by rw [ha]; exact hr.fits⟩
  refine ⟨field_gep h1 h2 d (by omega), fun v hv => field_load h1 h2 d al hd h8 hal hv,
    fun v => ?_⟩
  rw [field_store h1 h2 d al hd h8 hal v]
  simp [withState, Array.set!]

theorem withState_self (hs : m[L.state.block]? = some os) : withState m L os os.bytes = m :=
  bsW.set!_self hs

/-- The block `bb4`: the CRC updates and the test of `blockNo` (`compress.c:606-609`). -/
theorem run_bb4 (hs : m[L.state.block]? = some os) (hr : Region L.state 8 55768 os)
    (hcrc : readBytes os.bytes (L.state.offset + 648) 4 = encode 32 s.rl.crc.toBitVec)
    (hcom : readBytes os.bytes (L.state.offset + 652) 4 = encode 32 s.combinedCRC.toBitVec)
    (hno : readBytes os.bytes (L.state.offset + 660) 4 = encode 32 (BitVec.ofNat 32 s.blockNo))
    (h : Inv s) (v : Bits 8) :
    (bb4 E L.state.ptr v).run m =
      .ok (if s.blockNo = 1 then .jump (.bb27 L.state.ptr v) else .jump (.bb25 L.state.ptr v),
        withState m L os (crcBytes L s os.bytes)) := by
  have hf := hr.fits
  have l4 (v : BitVec 32) : (encode 32 v).length = 4 := bsW.encode32_length v
  have ec : crcBytes L s os.bytes = writeBytes (writeBytes (writeBytes os.bytes
      (L.state.offset + 648) (encode 32 (Bzip2.Oracle.Crc.finalise s.rl.crc).toBitVec))
      (L.state.offset + 652) (encode 32 ((s.combinedCRC.toBitVec <<< (1 : Nat)) |||
        (s.combinedCRC.toBitVec >>> (31 : Nat)))))
      (L.state.offset + 652) (encode 32 (((s.combinedCRC.toBitVec <<< (1 : Nat)) |||
        (s.combinedCRC.toBitVec >>> (31 : Nat))) ^^^
          (Bzip2.Oracle.Crc.finalise s.rl.crc).toBitVec)) := by unfold crcBytes; rfl
  obtain ⟨c, hc⟩ : ∃ c, c = (Bzip2.Oracle.Crc.finalise s.rl.crc).toBitVec := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (s.combinedCRC.toBitVec <<< (1 : Nat)) |||
    (s.combinedCRC.toBitVec >>> (31 : Nat)) := ⟨_, rfl⟩
  rw [← hc, ← hq] at ec
  obtain ⟨a1, e1⟩ : ∃ a, a = writeBytes os.bytes (L.state.offset + 648) (encode 32 c) := ⟨_, rfl⟩
  obtain ⟨a2, e2⟩ : ∃ a, a = writeBytes a1 (L.state.offset + 652) (encode 32 q) := ⟨_, rfl⟩
  have s1 : a1.size = os.bytes.size := by rw [e1, bsW.writeBytes_size]
  have s2 : a2.size = os.bytes.size := by rw [e2, bsW.writeBytes_size, s1]
  have s3 : (crcBytes L s os.bytes).size = os.bytes.size := crcBytes_size _ _ _
  have c1 : readBytes a1 (L.state.offset + 652) 4 = encode 32 s.combinedCRC.toBitVec := by
    rw [e1, read_apart _ _ _ _ _ (by omega) (by rw [l4]; omega), hcom]
  have c2 : readBytes a2 (L.state.offset + 648) 4 = encode 32 c := by
    rw [e2, read_apart _ _ _ _ _ (by omega) (by rw [l4]; omega), e1,
      read_store _ _ _ (by omega)]
  have c3 : readBytes a2 (L.state.offset + 652) 4 = encode 32 q := by
    rw [e2, read_store _ _ _ (by omega)]
  have c4 : readBytes (crcBytes L s os.bytes) (L.state.offset + 660) 4 =
      encode 32 (BitVec.ofNat 32 s.blockNo) := by
    rw [ec, read_apart _ _ _ _ _ (by simp only [bsW.writeBytes_size]; omega) (by rw [l4]; omega),
      read_apart _ _ _ _ _ (by simp only [bsW.writeBytes_size]; omega) (by rw [l4]; omega),
      read_apart _ _ _ _ _ (by omega) (by rw [l4]; omega), hno]
  rw [← e1, ← e2] at ec
  obtain ⟨g0, l0, w0⟩ := withState_ops hs hr rfl 648 8 648 rfl (by decide) (by decide) (by decide)
  obtain ⟨g1, l1, w1⟩ := withState_ops hs hr s1 652 4 652 rfl (by decide) (by decide) (by decide)
  obtain ⟨g2, l2, -⟩ := withState_ops hs hr s2 648 8 648 rfl (by decide) (by decide) (by decide)
  obtain ⟨g3, l3, w3⟩ := withState_ops hs hr s2 652 4 652 rfl (by decide) (by decide) (by decide)
  obtain ⟨g4, l5, -⟩ := withState_ops hs hr s3 660 4 660 rfl (by decide) (by decide) (by decide)
  have l0 := l0 _ hcrc
  have w0 := w0 c
  have l1 := l1 _ c1
  have w1 := w1 q
  have l2 := l2 _ c2
  have l3 := l3 _ c3
  have w3 := w3 (q ^^^ c)
  have l5 := l5 _ c4
  rw [withState_self hs] at g0 l0 w0
  rw [← e1] at w0
  rw [← e2] at w1
  rw [← ec] at w3
  have shl1 (M : Mem) : (shl false false (Bits.ofBitVec s.combinedCRC.toBitVec)
      (Bits.ofBitVec (1 : BitVec 32))).run M =
      .ok (Bits.ofBitVec (s.combinedCRC.toBitVec <<< (1 : Nat)), M) := run_shl (by decide)
  have shr1 (M : Mem) : (lshr (Bits.ofBitVec s.combinedCRC.toBitVec)
      (Bits.ofBitVec (31 : BitVec 32))).run M =
      .ok (Bits.ofBitVec (s.combinedCRC.toBitVec >>> (31 : Nat)), M) := run_lshr (by decide)
  have hbn : BitVec.slt (1 : BitVec 32) (BitVec.ofNat 32 s.blockNo) = decide (1 < s.blockNo) := by
    have := h.number.2
    rw [show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      BZ2_hbCreateDecodeTables.slt_ofNat32 1 s.blockNo (by omega) (by omega)]
  clear ec e1 e2
  simp only [bb4, run_bind, g0, l0, Bits.xor_ofBitVec, finalise_bits, ← hc, w0, g1, l1, shl1, shr1,
    Bits.or_ofBitVec, ← hq, w1, g2, l2, g3, l3, w3, g4, l5, Bits.slt_ofBitVec, Bits.run_branch,
    hbn]
  have := h.number.1
  by_cases hb1 : s.blockNo = 1
  · rw [ite_pos hb1, show decide (1 < s.blockNo) = false by simp; omega]
    rfl
  · rw [ite_neg hb1, show decide (1 < s.blockNo) = true by simp; omega]
    rfl

/-- **From `compress.c:606` to the call of `BZ2_blockSort`**: the CRCs are updated and nothing
else changes (`numZ` is 0 already). -/
theorem run_crcs (r : Rep E.glob L s m os ob) (h : Inv s) (hi : s.outputting = false)
    (hn : 0 < s.rl.block.size) (hq : L.verbosity.toInt < 2) (v : Bits 8) :
    Reach E 3 (.bb4 L.state.ptr v) m (.bb42 L.state.ptr v)
      (withState m L os (crcBytes L s os.bytes)) := by
  have r' : Rep E.glob L (crcs s (Bzip2.Oracle.Crc.finalise s.rl.crc))
    (withState m L os (crcBytes L s os.bytes)) _ ob := rep_crcs r hi hn
  have e := run_bb4 (E := E) r.state r.sroom (r.input hi).crc r.fixed.combined r.fixed.number h v
  by_cases hb1 : s.blockNo = 1
  · rw [ite_pos hb1] at e
    have e1 : Reach E 1 (.bb4 L.state.ptr v) m (.bb27 L.state.ptr v)
      (withState m L os (crcBytes L s os.bytes)) := Reach.step e
    exact e1.trans (n' := 2) ⟨1, by decide, fun fuel => quiet_to_blockSort r' hq v fuel⟩
  · rw [ite_neg hb1] at e
    have e1 : Reach E 1 (.bb4 L.state.ptr v) m (.bb25 L.state.ptr v)
      (withState m L os (crcBytes L s os.bytes)) := Reach.step e
    exact e1.trans (n' := 2) ⟨2, by decide, fun fuel => later_block_input_to_sort r' hi hq v fuel⟩

end

end Bzip2.Bridge.Fn.BZ2_compressBlock
