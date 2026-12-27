import fn.BZ2_compressBlock.Sort
import fn.generateMTFValues.Spec

/-! # The calls before `sendMTFValues`

The block's magic, CRC, randomisation bit and BWT pointer (`compress.c:632-650`, `run_intro`), and
the call of `generateMTFValues` (`compress.c:651`, `mtf_call`): the symbols it leaves are the
Oracle's for the block's last column, `blockSyms s`.
-/

namespace Bzip2.Bridge.Fn.BZ2_compressBlock

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (decode_encode32)
open Bzip2.Oracle.Stream.Compress (State)
open Bzip2.Oracle.Compress
open Bzip2.Oracle.BitIO (BitWriter)
open Bzip2.Proofs.Compress.Writer (WF view)
open mainSort (Words Cell)

section
variable {E : Env} {L : Layout} {s : State} {m : Mem} {w : BitWriter}

theorem At.size {k : Nat} (a : At E L s m w k) :
    ∀ o, m[L.state.block]? = some o → L.state.offset + 55768 ≤ o.bytes.size := by
  obtain ⟨-, os, ob, Z, buff, live, r, -⟩ := a
  intro o ho
  rw [r.state] at ho
  cases ho
  exact r.sroom.fits

theorem At.apart {k : Nat} (a : At E L s m w k) : Apart L := by
  obtain ⟨-, os, ob, Z, buff, live, r, -⟩ := a
  exact r.apart

theorem Sorted.wrote {m' : Mem} {k : Nat} (h : Sorted L s m) (a : At E L s m w k)
    (hw : Wrote L s m m') : Sorted L s m' :=
  h.kept hw.kept a.apart.all.1.symm a.apart.all.2.2.1 fun o ho => by have := a.size o ho; omega

/-- **The calls of `compress.c:632-650`.** -/
theorem run_intro {k : Nat} (a : At E L s m w k) (h : Inv s) (hs : Sorted L s m)
    (hp : view (writeIntro s w) <+: view (closingWriter s false))
    (hc : bsPutUChar.Spec E (E.call "bsPutUChar")) (hu : PutUInt32 E (E.call "bsPutUInt32"))
    (hb : bsW.Spec E (E.call "bsW")) (v : Bits 8) :
    ∃ m', At E L s m' (writeIntro s w) 24 ∧ Sorted L s m' ∧ Wrote L s m m' ∧
      ∀ m1 m2, (E.call "generateMTFValues" [.ptr L.state.ptr]).run m' = .ok (.void, m1) →
        (E.call "sendMTFValues" [.ptr L.state.ptr]).run m1 = .ok (.void, m2) →
        (bb64 E L.state.ptr v).run m = .ok (.jump (.bb69 L.state.ptr v), m2) := by
  have wf := a.wf
  have w6 := (Bzip2.Proofs.Compress.Writer.writes_writeBytes
    #[0x31, 0x41, 0x59, 0x26, 0x53, 0x59] _ wf).1
  have w7 := (Bzip2.Proofs.Compress.Writer.writes_writeUInt32 s.rl.toBlock.crc _ w6).1
  have w8 := (Bzip2.Proofs.Compress.Writer.writes_writeBit false _ w7).1
  have p8 := (prefix_bits w8 (n := 24) (by decide)
    (ExactBwt.bwt s.rl.block s.workFactor).2.toUInt32).trans hp
  have p7 := (prefix_bits w7 (n := 1) (by decide) 0).trans p8
  have p6 := (prefix_uint w6 s.rl.toBlock.crc).trans p7
  obtain ⟨m1, m2, m3, m4, m5, m6, r1, r2, r3, r4, r5, r6, a6, k6⟩ :=
    put6 hc a h 0x31 0x41 0x59 0x26 0x53 0x59 p6
  have s6 := hs.wrote a k6
  obtain ⟨m7, r7, a7, k7⟩ := putUInt32_call hu a6 h s.rl.toBlock.crc p7
  have s7 := s6.wrote a6 k7
  obtain ⟨m8, r8, a8, k8⟩ := bsW_call hb a7 h (n := 1) (v := 0) p7 (by decide) (by decide)
    (by decide)
  have s8 := s7.wrote a7 k8
  obtain ⟨os8, ob8, op8, e1, -, -, -, -, ho, hlt, -⟩ := id s8
  have hn := h.blockSize
  have hlev := h.level
  have hv : (ExactBwt.bwt s.rl.block s.workFactor).2.toUInt32.toBitVec =
      BitVec.ofNat 32 (ExactBwt.bwt s.rl.block s.workFactor).2 := rfl
  have hv24 : (ExactBwt.bwt s.rl.block s.workFactor).2.toUInt32.toNat < 2 ^ 24 := by
    have : (ExactBwt.bwt s.rl.block s.workFactor).2.toUInt32.toNat =
      (ExactBwt.bwt s.rl.block s.workFactor).2 % 2 ^ 32 := rfl
    omega
  obtain ⟨m9, r9, a9, k9⟩ := bsW_call hb a8 h (n := 24)
    (v := (ExactBwt.bwt s.rl.block s.workFactor).2.toUInt32) p8 (by decide) (by decide) hv24
  refine ⟨m9, a9, s8.wrote a8 k9, ((k6.trans k7).trans k8).trans k9, fun m10 m11 r10 r11 => ?_⟩
  have reg {m' : Mem} {w' : BitWriter} {k' : Nat} (a' : At E L s m' w' k') {o : Obj}
      (ho : m'[L.state.block]? = some o) : Region L.state 8 55768 o := by
    obtain ⟨-, os, ob, Z, buff, live, r, -⟩ := a'
    rw [r.state] at ho
    cases ho
    exact r.sroom
  obtain ⟨os6, ob6, op6, f1, -, -, hcrc, -⟩ := s6
  have g6 : (gep L.state.ptr [648]).run m6 = _ := field_gep f1 (reg a6 f1) 648 (by decide)
  have l6 := field_load f1 (reg a6 f1) 648 8 (by decide) (by decide) (by decide) hcrc
  have g8 : (gep L.state.ptr [48]).run m8 = _ := field_gep e1 (reg a8 e1) 48 (by decide)
  have l8 : (load 32 (.mem L.state.block (L.state.offset + 48 : Nat)) 8).run m8 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (ExactBwt.bwt s.rl.block s.workFactor).2), m8) := by
    have rg := reg a8 e1
    have h1 := rg.fits
    have h2 := rg.aligned
    apply run_load e1 rg.live (by omega) (by simp; omega) (by omega)
    rw [Int.toNat_natCast]
    exact ho
  simp only [bsPutUChar.callArgs] at r1 r2 r3 r4 r5 r6
  simp only [bsW.callArgs] at r8 r9
  unfold bb64
  simp only [run_bind]
  erw [r1]; dsimp only
  erw [r2]; dsimp only
  erw [r3]; dsimp only
  erw [r4]; dsimp only
  erw [r5]; dsimp only
  erw [r6]; dsimp only
  erw [g6]; dsimp only
  erw [l6]; dsimp only
  erw [r7]; dsimp only
  erw [r8]; dsimp only
  erw [g8]; dsimp only
  erw [l8]; dsimp only
  erw [r9]; dsimp only
  erw [r10]; dsimp only
  erw [r11]
  rfl

end

/-! ## `generateMTFValues` -/

section
variable {E : Env} {L : Layout} {s : State} {m : Mem} {w : BitWriter}

/-- What the call of `generateMTFValues` leaves for `sendMTFValues`: the bytes `B` of the state
and `P` of `arr1`, with every other object as before. -/
structure Coded (L : Layout) (s : State) (m m' : Mem) : Prop where
  /-- The state: the bytes the call does not write are as they were, and `nMTF`, `nInUse` and
  `mtfFreq` are the Oracle's. -/
  state : ∀ o, m[L.state.block]? = some o → ∃ B : Array Byte,
    m'[L.state.block]? = some { o with bytes := B } ∧ B.size = o.bytes.size ∧
    (∀ i, i < L.state.offset + 668 → ¬ (L.state.offset + 124 ≤ i ∧ i < L.state.offset + 128) →
      ¬ (L.state.offset + 384 ≤ i ∧ i < L.state.offset + 640) → B[i]! = o.bytes[i]!) ∧
    readBytes B (L.state.offset + 668) 4 = encode 32 (BitVec.ofNat 32 (blockSyms s).syms.size) ∧
    readBytes B (L.state.offset + 124) 4 = encode 32 (BitVec.ofNat 32 (blockSyms s).nInUse) ∧
    ∀ x < (blockSyms s).nInUse + 2, readBytes B (L.state.offset + 672 + 4 * x) 4 =
      encode 32 (BitVec.ofNat 32 (((blockSyms s).syms.toList.map UInt16.toNat).count x))
  /-- Every byte of the state outside `nInUse`, the entries of `unseqToSeq` in use, `nMTF` and the
  used entries of `mtfFreq` is as it was, and those entries are the Oracle's map. -/
  rest : ∀ o o', m[L.state.block]? = some o → m'[L.state.block]? = some o' →
    (∀ i, ¬ stateWrites L s i → o'.bytes[i]! = o.bytes[i]!) ∧
    ∀ x < 256, s.rl.inUse[x]! = true →
      o'.bytes[L.state.offset + 384 + x]! = .val ((Mtf.makeMaps s.rl.inUse).1[x]!).toBitVec
  /-- `arr1` holds the symbols. -/
  arr1 : ∀ o, m[L.arr1.block]? = some o → ∃ P : Array Byte,
    m'[L.arr1.block]? = some { o with bytes := P } ∧ P.size = o.bytes.size ∧
    ∀ i < (blockSyms s).syms.size, readBytes P (L.arr1.offset + 2 * i) 2 =
      encode 16 ((blockSyms s).syms[i]!).toBitVec
  /-- Behind the symbols, `arr1` is as it was. -/
  order : ∀ o o', m[L.arr1.block]? = some o → m'[L.arr1.block]? = some o' →
    ∀ i, L.arr1.offset + 2 * (blockSyms s).syms.size ≤ i → o'.bytes[i]! = o.bytes[i]!
  other : ∀ b < m.size, b ≠ L.state.block → b ≠ L.arr1.block → m'[b]? = m[b]?
  same : Mem.Same m m'
  /-- `yy`, the only object added, is dead. -/
  grown : Grown m m'
  /-- The facts about the symbols. -/
  pos : 1 ≤ (blockSyms s).syms.size
  le : (blockSyms s).syms.size ≤ s.rl.block.size + 1
  lt : ∀ x ∈ (blockSyms s).syms.toList, x.toNat < (blockSyms s).nInUse + 2
  used : (blockSyms s).nInUse = (Mtf.makeMaps s.rl.inUse).2

/-- The call's objects and values. -/
def ctx (E : Env) (L : Layout) (s : State) (m : Mem) (os op ob : Obj) (p : Array Nat) :
    generateMTFValues.Ctx where
  m := m
  sb := L.state.block
  so := L.state.offset
  pb := L.arr1.block
  po := L.arr1.offset
  bb := L.arr2.block
  bo := L.arr2.offset
  n := s.rl.block.size
  oS := os
  oP := op
  oB := ob
  u i := if s.rl.inUse[i]! then 1 else 0
  ptrv i := p[i]!
  blk j := (s.rl.block.get! j).toBitVec
  a := E.stackPlace m 256

theorem flags_eq (h : Inv s) :
    makeMaps_e.inUseOf (fun i => if s.rl.inUse[i]! then 1 else 0) = s.rl.inUse := by
  apply Array.ext
  · simp [makeMaps_e.inUseOf, h.flags]
  · intro i h1 h2
    have hi : i < 256 := by simpa [makeMaps_e.inUseOf] using h1
    simp only [makeMaps_e.inUseOf, Array.getElem_ofFn]
    rw [getElem!_pos _ i h2]
    cases s.rl.inUse[i] <;> rfl

/-- **The call of `generateMTFValues`** (`compress.c:651`). -/
theorem mtf_call {k : Nat} (a : At E L s m w k) (h : Inv s) (hn : 0 < s.rl.block.size)
    (hs : Sorted L s m) (ha1 : L.arr1.offset = 0) (hpl : E.stackPlace m 256 + 256 < 2 ^ 64)
    (hg : generateMTFValues.Spec E (E.call "generateMTFValues")) :
    ∃ m', (E.call "generateMTFValues" [.ptr L.state.ptr]).run m = .ok (.void, m') ∧
      Coded L s m m' := by
  have ap := a.apart
  obtain ⟨hroom, os, ob, Z, buff, live, r, -⟩ := a
  obtain ⟨os', ob', op, e1, e2, e3, -, fl, -, -, d, p, p1, p2, p3⟩ := hs
  rw [r.state] at e1; cases e1
  rw [r.block] at e2; cases e2
  obtain ⟨op', e3', rp⟩ := r.others.arr1
  rw [e3] at e3'; cases e3'
  obtain ⟨n1, -, n3, -⟩ := ap.all
  have hbs := h.blockSize
  have hlev := h.level
  have hsf := r.sroom.fits
  have hbf := r.broom.fits
  have hpf := rp.fits
  have hsa := r.sroom.aligned
  unfold capacity at hbf
  have f : Fixed L { s with combinedCRC := combined s } os.bytes := r.fixed
  have hpl' : p.size = s.rl.block.size := by simpa using p2.length_eq
  have hpv : ∀ i < s.rl.block.size, p[i]! < s.rl.block.size := by
    intro i hi
    rw [getElem!_pos p i (by omega)]
    exact List.mem_range.1 (p2.mem_iff.1 (Array.mem_toList_iff.2 (Array.getElem_mem _)))
  have at32 {X : Array Byte} {q n : Nat} (hq : q + 4 ≤ X.size)
      (hr : readBytes X q 4 = encode 32 (BitVec.ofNat 32 n)) : generateMTFValues.At32 X q n :=
    (bsW.readBytes_four_eq _ _ _ hq).mp hr
  have hyp : generateMTFValues.Hyps E (ctx E L s m os op ob p) := {
    sobj := r.state, slive := r.sroom.live, swrit := r.sroom.writable, salign := hsa
    ssize := by show L.state.offset + 1704 ≤ os.bytes.size; omega
    inUse := fl
    fptr := f.ptr, fblock := f.block, fmtfv := f.mtfv
    fnblock := at32 (by show L.state.offset + 108 + 4 ≤ os.bytes.size; omega) r.nblock
    nlt := by show s.rl.block.size + 2 < 2 ^ 31; omega
    pobj := e3, plive := rp.live, pwrit := rp.writable, palign := rp.aligned
    psize := by show L.arr1.offset + 4 * s.rl.block.size ≤ op.bytes.size; omega
    psize2 := by show L.arr1.offset + 2 * (s.rl.block.size + 1) ≤ op.bytes.size; omega
    fptrv := fun i hi => by
      have hi' : i < s.rl.block.size := hi
      refine at32 (by show L.arr1.offset + 4 * i + 4 ≤ op.bytes.size; omega) ?_
      have c := p1.2 i (by omega)
      unfold Cell at c
      rw [show 0 + 32 / 8 * i = 0 + 4 * i by omega] at c
      show readBytes op.bytes (L.arr1.offset + 4 * i) 4 = encode 32 (BitVec.ofNat 32 p[i]!)
      rw [ha1]
      exact c
    ptrv_le := fun i hi => (hpv i hi).le
    bobj := r.block, blive := r.broom.live
    bsize := by show L.arr2.offset + s.rl.block.size ≤ ob.bytes.size; omega
    fblk := d
    blk_used := fun j hj => by
      have hj' : j < s.rl.block.size := hj
      have hm : s.rl.block.get! j ∈ s.rl.block.data.toList := by
        rw [Bzip2.Proofs.Bwt.Forward.get!_eq_getElem_toList _ _ (by simpa using hj')]
        exact List.getElem_mem _
      have := (h.used _).mpr hm
      show (if s.rl.inUse[(s.rl.block.get! j).toBitVec.toNat]! then (1 : BitVec 8) else 0) ≠ 0
      rw [show (s.rl.block.get! j).toBitVec.toNat = (s.rl.block.get! j).toNat from rfl, this]
      decide
    sp := n1, sbb := ap.arrays.symm, pbb := n3
    addr := rfl
    fits := hpl }
  obtain ⟨y, m', hrun, hv, post⟩ := hg _ m (by unfold StackRoom at *; omega) ⟨_, rfl, rfl, hyp⟩
  subst hv
  obtain ⟨Y, P, B, rfl, -, hP, hB, hnu, -, hpos, hle, hlt⟩ := post _ rfl rfl hyp
  -- the Oracle's symbols are those of the block's last column
  have hcol : generateMTFValues.bwtOf (ctx E L s m os op ob p) =
      (ExactBwt.bwt s.rl.block s.workFactor).1 := by
    apply ByteArray.ext
    apply Array.ext_getElem?
    intro i
    have hsz : (ExactBwt.bwt s.rl.block s.workFactor).1.data.size = s.rl.block.size :=
      column_size _ _
    by_cases hi : i < s.rl.block.size
    · rw [p3 i hi]
      have e : (generateMTFValues.bwtOf (ctx E L s m os op ob p)).data[i]? =
          some (s.rl.block.get! (generateMTFValues.jOf (ctx E L s m os op ob p) i)) := by
        have : i < (ctx E L s m os op ob p).n := hi
        simp only [generateMTFValues.bwtOf, List.getElem?_toArray, List.getElem?_map,
          List.getElem?_range this, Option.map_some]
        rfl
      rw [e]
      congr 2
      have := hpv i hi
      show (if p[i]! = 0 then s.rl.block.size - 1 else p[i]! - 1) = _
      split
      · rename_i h0
        rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      · rw [show p[i]! + s.rl.block.size - 1 = p[i]! - 1 + s.rl.block.size by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Array.getElem?_eq_none (by
        have : (generateMTFValues.bwtOf (ctx E L s m os op ob p)).data.size =
          s.rl.block.size := by simp [generateMTFValues.bwtOf, ctx]
        omega), Array.getElem?_eq_none (by omega)]
  have hfl : makeMaps_e.inUseOf (ctx E L s m os op ob p).u = s.rl.inUse := flags_eq h
  have hsyms : generateMTFValues.symsOf (ctx E L s m os op ob p) =
      (blockSyms s).syms.toList.map UInt16.toNat := by
    unfold generateMTFValues.symsOf blockSyms
    rw [hcol, hfl]
  have hN : generateMTFValues.N (ctx E L s m os op ob p) = (blockSyms s).nInUse := by
    have := (generateMTFValues.generateMtf_eq _ _ (generateMTFValues.inUse_bwtOf hyp)).2.2
    rw [hcol, hfl] at this
    unfold blockSyms
    rw [this]
    show (Mtf.makeMaps (makeMaps_e.inUseOf (ctx E L s m os op ob p).u)).2 = _
    rw [hfl]
  have hN' : (blockSyms s).nInUse = (Mtf.makeMaps s.rl.inUse).2 := by
    rw [← hN]
    show (Mtf.makeMaps (makeMaps_e.inUseOf (ctx E L s m os op ob p).u)).2 = _
    rw [hfl]
  have hN256 : (blockSyms s).nInUse ≤ 256 := by
    rw [hN', (Bzip2.Proofs.Rle.MtfEncode.makeMaps_eq _).1]
    exact Bzip2.Proofs.Rle.MtfEncode.length_usedOf_le _
  have hlen : (generateMTFValues.symsOf (ctx E L s m os op ob p)).length =
      (blockSyms s).syms.size := by rw [hsyms]; simp
  have ltS := bsW.lt_size_of_get? r.state
  have ltP := bsW.lt_size_of_get? e3
  have get (b : Nat) (hb : b < m.size) :
      (killStack (ctx E L s m os op ob p).m.size (generateMTFValues.memA (ctx E L s m os op ob p)
        Y P B))[b]? = if b = L.arr1.block then some { op with bytes := P }
          else if b = L.state.block then some { os with bytes := B } else m[b]? := by
    rw [show (ctx E L s m os op ob p).m.size = m.size from rfl,
      fallbackSort.killStack_get? m.size _ b hb, generateMTFValues.memA_get? hyp]
    show (if b = L.arr1.block then _ else if b = L.state.block then _ else
      if b = m.size then _ else m[b]?) = _
    rw [ite_neg (show ¬ b = m.size by omega)]
    rfl
  have hBs : B.size = os.bytes.size := hB.1
  have hPs : P.size = op.bytes.size := hP.1
  have r4 {q n : Nat} (hq : q + 4 ≤ B.size) (ha : generateMTFValues.At32 B q n) :
      readBytes B q 4 = encode 32 (BitVec.ofNat 32 n) :=
    (bsW.readBytes_four_eq _ _ _ hq).mpr ha
  refine ⟨_, hrun, ?_⟩
  exact {
    state := fun o ho => by
      rw [r.state] at ho; cases ho
      refine ⟨B, by rw [get _ ltS, ite_neg n1, ite_pos rfl], hBs, fun i h1 h2 h3 => ?_, ?_, ?_, ?_⟩
      · rw [hB.2.1 i (by omega) (Or.inl h1)]
        exact generateMTFValues.Bm_other _ i (show i < os.bytes.size by omega) h2 h3
      · rw [← hlen]
        exact r4 (by omega) hB.2.2.1
      · rw [← hN]
        exact r4 (by omega) hnu
      · intro x hx
        rw [← hsyms]
        exact r4 (by omega) (hB.2.2.2 x (by rw [hN]; exact hx))
    rest := fun o o' ho ho' => by
      rw [r.state] at ho; cases ho
      rw [get _ ltS, ite_neg n1, ite_pos rfl] at ho'; cases ho'
      dsimp only
      have get' (i : Nat) (hi : i < os.bytes.size) := generateMTFValues.bytesOf_get os.bytes
        L.state.offset (makeMaps_e.inUseOf (ctx E L s m os op ob p).u)
        (generateMTFValues.R (ctx E L s m os op ob p)) 256 i hi
      refine ⟨fun i hi => ?_, fun x hx hu => ?_⟩
      · simp only [stateWrites, InField, not_or] at hi
        obtain ⟨-, -, -, h4, h5, -, h7, -⟩ := hi
        by_cases hb : i < os.bytes.size
        · rw [hB.2.1 i (by omega) (by
            rw [hN]
            show i < L.state.offset + 668 ∨ L.state.offset + 672 + 4 * _ ≤ i
            omega)]
          refine (get' i hb).trans ?_
          rw [ite_neg (by omega), ite_neg]
          rintro ⟨g1, g2, g3⟩
          rw [hfl] at g3
          exact h5 ⟨i - (L.state.offset + 384), by omega, g3, by omega⟩
        · rw [getElem!_neg _ i (by omega), getElem!_neg _ i hb]
      · rw [hB.2.1 _ (by omega) (Or.inl (by
          show L.state.offset + 384 + x < L.state.offset + 668
          omega))]
        rw [show (Mtf.makeMaps s.rl.inUse).1 = (generateMTFValues.R (ctx E L s m os op ob p)).1 by
          show _ = (Mtf.makeMaps (makeMaps_e.inUseOf (ctx E L s m os op ob p).u)).1
          rw [hfl]]
        exact generateMTFValues.Bm_unseq _ (by
          show L.state.offset + 1704 ≤ os.bytes.size
          omega) x hx (by rw [hfl]; exact hu)
    order := fun o o' ho ho' i hi => by
      rw [e3] at ho; cases ho
      rw [get _ ltP, ite_pos rfl] at ho'; cases ho'
      dsimp only
      by_cases hb : i < P.size
      · exact hP.2.1 i hb (Or.inr (by rw [hlen]; exact hi))
      · rw [getElem!_neg _ i hb, getElem!_neg _ i (by rw [← hPs]; exact hb)]
    arr1 := fun o ho => by
      rw [e3] at ho; cases ho
      refine ⟨P, by rw [get _ ltP, ite_pos rfl], hPs, fun i hi => ?_⟩
      have hb := hP.2.2 i (by rw [hlen]; exact hi)
      have hi' : i < (generateMTFValues.symsOf (ctx E L s m os op ob p)).length := by
        rw [hlen]; exact hi
      have hle' : (blockSyms s).syms.size ≤ s.rl.block.size + 1 := by rw [← hlen]; exact hle
      have ev : (generateMTFValues.symsOf (ctx E L s m os op ob p))[i]! =
          ((blockSyms s).syms[i]!).toNat := by
        rw [getElem!_pos _ i hi', getElem!_pos _ i hi]
        simp only [hsyms, List.getElem_map, Array.getElem_toList]
      rw [ev] at hb
      have eb : BitVec.ofNat 16 ((blockSyms s).syms[i]!).toNat =
          ((blockSyms s).syms[i]!).toBitVec := by
        rw [show ((blockSyms s).syms[i]!).toNat = ((blockSyms s).syms[i]!).toBitVec.toNat from rfl,
          BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [eb] at hb
      have h0 : P[L.arr1.offset + 2 * i]! = _ := hb 0 (by omega)
      have h1 : P[L.arr1.offset + 2 * i + 1]! = _ := hb 1 (by omega)
      rw [bsW.readBytes_eq _ _ _ (by omega)]
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
        List.map_nil, Nat.add_zero, h0, h1]
      rfl
    other := fun b hb h1 h2 => by rw [get b hb, ite_neg h2, ite_neg h1]
    same := by
      refine same_of_bytes ?_ (fun b o ho => ?_) (fun b hb => ?_)
      · simp only [killStack, Array.size_mapIdx, generateMTFValues.memA_size]
        show m.size ≤ m.size + 1
        omega
      · have hb := bsW.lt_size_of_get? ho
        rw [get b hb]
        by_cases h1 : b = L.arr1.block
        · subst h1
          rw [e3] at ho; cases ho
          exact ⟨P, by rw [ite_pos rfl], hPs⟩
        · by_cases h2 : b = L.state.block
          · subst h2
            rw [r.state] at ho; cases ho
            exact ⟨B, by rw [ite_neg h1, ite_pos rfl], hBs⟩
          · exact ⟨o.bytes, by rw [ite_neg h1, ite_neg h2, ho], rfl⟩
      · rw [Mem.stackSize_killStack, ite_neg (show ¬ b < (ctx E L s m os op ob p).m.size from
          Nat.not_lt.mpr hb)]
    grown := by
      refine ⟨fun b o ho => ?_, fun b o hb ho => ?_⟩
      · have hb := bsW.lt_size_of_get? ho
        rw [get b hb]
        by_cases h1 : b = L.arr1.block
        · subst h1
          rw [e3] at ho; cases ho
          exact ⟨P, by rw [ite_pos rfl], hPs⟩
        · by_cases h2 : b = L.state.block
          · subst h2
            rw [r.state] at ho; cases ho
            exact ⟨B, by rw [ite_neg h1, ite_pos rfl], hBs⟩
          · exact ⟨o.bytes, by rw [ite_neg h1, ite_neg h2, ho], rfl⟩
      · have lt := bsW.lt_size_of_get? ho
        simp only [killStack, Array.size_mapIdx, generateMTFValues.memA_size] at lt
        obtain rfl : b = m.size := by
          have : b < m.size + 1 := lt
          omega
        unfold killStack at ho
        rw [Array.getElem?_mapIdx, show m.size = (ctx E L s m os op ob p).m.size from rfl,
          generateMTFValues.memA_y hyp] at ho
        simp only [Option.map_some, Option.some.injEq] at ho
        rw [← ho]
        simp [generateMTFValues.yobj]
    pos := by rw [← hlen]; exact hpos
    le := by rw [← hlen]; exact hle
    lt := fun x hx => by
      have := hlt x.toNat (by rw [hsyms]; exact List.mem_map.mpr ⟨x, hx, rfl⟩)
      rwa [hN] at this
    used := hN' }

end

end Bzip2.Bridge.Fn.BZ2_compressBlock
