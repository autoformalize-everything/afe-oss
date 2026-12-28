import fn.BZ2_bzWriteClose64.Compress

/-! # A finishing pass, from the compressor call to the test of BZ_STREAM_END

The arithmetic for the buffer length is shared with BZ2_bzWrite/Blocks.lean.
The status of BZ2_bzCompress is live across the I/O here.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzWriteClose64

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib)
open Bzip2.Oracle.Stdio (File Writer)
open BZ2_bzDecompressInit (Region write)
open BZ2_bzWriteOpen (WriteRep gep_handle gep_handle_nil store_handle storePtr_handle)
open BZ2_bzCompressInit (field)
open BZ2_compressBlock (Layout)
open unRLE_obuf_to_output_SMALL (decode_encode32)
open BZ2_bzWrite (armed load_field loadPtr_field Callees block_object stream_mem Wrote
  fwrite_closed fwrite_empty fwrite_le rep_call)

variable {E : Env} {Lb : Lib} {n : Nat} {L : Layout} {w : Writer} {F : File} {f : Ptr} {m m' : Mem}

/-- `avail_out`, `next_out` and the call of `BZ2_bzCompress` (`bzlib.c:1050-1053`). -/
theorem goes_compress (r : Region m ⟨n, 0⟩ 5104) (arg p q s t : Ptr) {v : BitVec 32}
    (h : (E.call "BZ2_bzCompress" [.ptr (.mem n 5016), .int 32 (2 : BitVec 32)]).run (armed n m) =
      .ok (.int 32 (Bits.ofBitVec v), m')) :
    Goes E 1 (.bb62 arg (0 : BitVec 32) p q s t (.mem n 0)) m
      (if v = 3 ∨ v = 4 then .bb82 arg (0 : BitVec 32) p q s t (.mem n 0) v
       else .bb74 arg (.mem n 0) (Bits.ofBitVec v)) m' := by
  refine Goes.one ?_
  have r1 := r.after_write ⟨n, 0⟩ 5048 (encode 32 (5000 : BitVec 32))
  unfold armed at h
  simp only [step, bb62]
  rw [run_bind, gep_handle r (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind, gep_handle r (by decide) (by decide) (by decide)]
  dsimp only
  rw [show (5016 : Int) + 32 = 5048 from rfl, run_bind,
    store_handle r _ (by decide) (by decide) (by decide)]
  dsimp only [Int.toNat]
  generalize write m ⟨n, 0⟩ 5048 (encode 32 (5000 : BitVec 32)) = m1 at r1 h ⊢
  have r2 := r1.after_write ⟨n, 0⟩ 5040 (encodePtr (.mem n 8))
  rw [run_bind, gep_handle r1 (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind]
  have g : (gep (.mem n 8) []).run m1 = .ok (.mem n 8, m1) := by
    obtain ⟨-, x, hx, hl, -, hz⟩ := r1
    simp only at hz
    simpa using run_gep (o := 8) (ds := []) hx hl (by simp [inbounds]; omega)
  rw [g]
  dsimp only
  rw [run_bind, gep_handle r1 (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind, gep_handle r1 (by decide) (by decide) (by decide)]
  dsimp only
  rw [show (5016 : Int) + 24 = 5040 from rfl, run_bind,
    storePtr_handle r1 _ (by decide) (by decide) (by decide)]
  dsimp only [Int.toNat]
  generalize write m1 ⟨n, 0⟩ 5040 (encodePtr (.mem n 8)) = m2 at r2 h ⊢
  rw [run_bind, gep_handle r2 (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind, run_bind, h]
  dsimp only
  rw [Val.run_asInt]
  simp only [Bits.run_switch, run_bind, beq_iff_eq]
  by_cases h3 : v = 3 <;> by_cases h4 : v = 4 <;> simp only [h3, h4, or_true, true_or,
    false_or, ↓reduceIte, run_pure]
  rfl

/-- `if (avail_out < BZ_MAX_UNUSED)` (`bzlib.c:1056`). -/
theorem goes_full (r : Region m ⟨n, 0⟩ 5104) (arg p q s t : Ptr) (v : Bits 32)
    {k : Nat} (hk : k ≤ 5000)
    (h : field m ⟨n, 0⟩ 5048 4 = some (encode 32 (BitVec.ofNat 32 (5000 - k)))) :
    Goes E 1 (.bb82 arg (0 : BitVec 32) p q s t (.mem n 0) v) m
      (if k = 0
       then .bb114 arg (0 : BitVec 32) p q s t (.mem n 0) v
       else .bb87 arg (0 : BitVec 32) p q s t (.mem n 0) v) m := by
  refine Goes.one ?_
  simp only [step, bb82]
  rw [run_bind, gep_handle r (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind, gep_handle r (by decide) (by decide) (by decide)]
  dsimp only
  rw [run_bind, show (5016 : Int) + 32 = ((5048 : Nat) : Int) from rfl,
    load_field (by decide) r h (decode_encode32 _) (by decide) (by decide) (by decide)]
  have e : (BitVec.ofNat 32 (5000 - k)).ult (5000 : BitVec 32) = decide (k ≠ 0) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat, decide_eq_decide]
    omega
  simp only [bits_simp, run_bind, Bits.run_branch, e]
  by_cases h0 : k = 0 <;> simp [h0] <;> rfl

/-- `fwrite` of the `k` bytes in `buf` (`bzlib.c:1057-1060`). -/
theorem goes_fwrite (r : Region m ⟨n, 0⟩ 5104) (hf : field m ⟨n, 0⟩ 0 8 = some (encodePtr f))
    (arg p q s t : Ptr) (v : Bits 32) {k k' : Nat} (hk : k ≤ 5000) (hk' : k' ≤ 5000)
    (h : field m ⟨n, 0⟩ 5048 4 = some (encode 32 (BitVec.ofNat 32 (5000 - k))))
    (hw : (callExt E "fwrite" [.ptr (.mem n 8), .int 64 (1 : BitVec 64),
      .int 64 (BitVec.ofNat 64 k), .ptr f]).run m = .ok (.int 64 (BitVec.ofNat 64 k'), m')) :
    Goes E 1 (.bb87 arg (0 : BitVec 32) p q s t (.mem n 0) v) m
      (if k' = k
       then .bb100 arg (0 : BitVec 32) p q s t (.mem n 0) v else .bb105 arg (.mem n 0)) m' := by
  refine Goes.one ?_
  have e1 : (5000 : BitVec 32) - BitVec.ofNat 32 (5000 - k) = BitVec.ofNat 32 k := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat]
    omega
  have e2 : (BitVec.ofNat 32 k).signExtend 64 = BitVec.ofNat 64 k := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false
      (by
        rw [BitVec.msb_eq_decide]
        simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]
        omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  simp only [step, bb87]
  rw [run_bind, gep_handle r (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind, gep_handle r (by decide) (by decide) (by decide)]
  dsimp only
  rw [run_bind, show (5016 : Int) + 32 = ((5048 : Nat) : Int) from rfl,
    load_field (by decide) r h (decode_encode32 _) (by decide) (by decide) (by decide)]
  dsimp only
  rw [run_bind, run_sub (by simp) (by simp)]
  dsimp only
  rw [run_bind, gep_handle r (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind]
  have g : (gep (.mem n 8) []).run m = .ok (.mem n 8, m) := by
    obtain ⟨-, x, hx, hl, -, hz⟩ := r
    simp only at hz
    simpa using run_gep (o := 8) (ds := []) hx hl (by simp [inbounds]; omega)
  rw [g]
  dsimp only
  rw [run_bind, gep_handle_nil r]
  dsimp only
  rw [run_bind, show (0 : Int) = ((0 : Nat) : Int) from rfl,
    loadPtr_field r hf (by decide) (by decide)]
  dsimp only
  rw [e1]
  simp only [bits_simp, e2]
  rw [run_bind, run_bind, hw]
  dsimp only
  rw [Val.run_asInt]
  simp only [bits_simp, run_bind, Bits.run_branch]
  have e3 : (BitVec.ofNat 32 k != (BitVec.ofNat 64 k').setWidth 32) = decide (k' ≠ k) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, ne_eq, ne_eq, not_iff_not,
      ← BitVec.toNat_inj]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  simp only [e3]
  by_cases h0 : k' = k <;> simp [h0] <;> rfl

/-- `ferror` after it (`bzlib.c:1060`). -/
theorem goes_ferror' (r : Region m ⟨n, 0⟩ 5104) (hf : field m ⟨n, 0⟩ 0 8 = some (encodePtr f))
    {v : BitVec 32} (h : (callExt E "ferror" [.ptr f]).run m = .ok (.int 32 (Bits.ofBitVec v), m'))
    (arg p q s t : Ptr) (status : Bits 32) :
    Goes E 1 (.bb100 arg (0 : BitVec 32) p q s t (.mem n 0) status) m
      (if v = 0
       then .bb114 arg (0 : BitVec 32) p q s t (.mem n 0) status
       else .bb105 arg (.mem n 0)) m' := by
  refine Goes.one ?_
  simp only [step, bb100]
  rw [run_bind, gep_handle_nil r]
  dsimp only
  rw [run_bind, show (0 : Int) = ((0 : Nat) : Int) from rfl,
    loadPtr_field r hf (by decide) (by decide)]
  dsimp only
  rw [run_bind, run_bind, h]
  dsimp only
  rw [Val.run_asInt]
  simp only [bits_simp, run_bind, Bits.run_branch]
  by_cases h0 : v = 0
  · subst h0; rfl
  · have : (v != 0) = true := bne_iff_ne.mpr h0
    simp only [this, h0, ↓reduceIte, run_pure]

theorem fwrite_call (hc : Callees E Lb) (r : WriteRep E Lb L f (mid w F) w m) {out : ByteArray}
    (hz : out.size ≤ 5000)
    (hb : ∀ o, m[L.stream.block]? = some o → ∀ i < out.size,
      o.bytes[8 + i]! = .val (out.data.toList[i]!).toBitVec) :
    ∃ m', (callExt E "fwrite" [.ptr (.mem L.stream.block 8), .int 64 (1 : BitVec 64),
        .int 64 (BitVec.ofNat 64 out.size), .ptr f]).run m =
        .ok (.int 64 (BitVec.ofNat 64 (F.fwrite out).1), m') ∧
      Lb.Holds .write f (F.fwrite out).2 m' ∧ Lb.Step .none m m' ∧
        Lb.Others f m m' := by
  obtain ⟨-, x, hx, hl, -, hs⟩ := r.fields.region
  simp only at hs
  have hn : (BitVec.ofNat 64 out.size).toNat = out.size := by
    simp only [BitVec.toNat_ofNat]; omega
  have open' : F.closed = false := r.isOpen
  obtain ⟨m', call, holds, st, others⟩ := hc.fwrite f F L.stream.block 8 x
    (BitVec.ofNat 64 out.size) out m r.file open'
    ⟨hx, hl, by rw [hn]; omega, fun i _ _ => r.apart _ (block_object (stream_mem L)) i⟩
    hn.symm (fun i hi => by
      rw [Stdio.length_bytesOf] at hi
      have := hb x hx i hi
      rw [getElem!_pos x.bytes _ (by omega)] at this
      rw [Array.getElem?_eq_getElem (by omega), this]
      have hi' : i < out.data.toList.length := by simpa using hi
      simp only [Option.bind_some, Byte.bits, Stdio.bytesOf,
        List.getElem_map, getElem!_pos out.data.toList i hi'])
  exact ⟨m', call, holds, st, others⟩

theorem status_test (arg p q s t : Ptr) (v : BitVec 32) :
    Goes E 1 (.bb114 arg (0 : BitVec 32) p q s t (.mem n 0) v) m
      (if v = 4 then .bb119 arg (0 : BitVec 32) p q s t (.mem n 0)
       else .bb62 arg (0 : BitVec 32) p q s t (.mem n 0)) m := by
  refine Goes.one ?_
  simp only [step, bb114, bits_simp, run_bind, Bits.run_branch, beq_iff_eq]
  split <;> rfl

/-- Write the buffer if nonempty. On a short write the C does not call ferror. -/
theorem emit (hc : Callees E Lb) (r : WriteRep E Lb L f (mid w F) w m)
    (ok : F.ferror = false) {out : ByteArray}
    (hz : out.size ≤ 5000)
    (room : field m ⟨L.stream.block, 0⟩ 5048 4 =
      some (encode 32 (BitVec.ofNat 32 (5000 - out.size))))
    (hb : ∀ o, m[L.stream.block]? = some o → ∀ i < out.size,
      o.bytes[8 + i]! = .val (out.data.toList[i]!).toBitVec)
    (arg p q s t : Ptr) (v : Bits 32) :
    let fail := (F.fwrite out).1 != out.size || (F.fwrite out).2.ferror
    ∃ m', Lb.Step .none m m' ∧ Lb.Others f m m' ∧
      Lb.Holds .write f (F.fwrite out).2 m' ∧
      (fail = false → Wrote E f L.stream.block m m') ∧
      Goes E 3 (.bb82 arg (0 : BitVec 32) p q s t (.mem L.stream.block 0) v) m
        (if fail then .bb105 arg (.mem L.stream.block 0)
         else .bb114 arg (0 : BitVec 32) p q s t (.mem L.stream.block 0) v) m' := by
  have g := goes_full (E := E) r.fields.region arg p q s t v hz room
  dsimp only
  by_cases z : out.size = 0
  · rw [ite_eq_left z] at g
    rw [fwrite_empty F z, z]
    rw [z] at room
    have st : Lb.Step .none m m :=
      ⟨BZ2_bzWrite.rep_ready hc.toFramed r, le_rfl,
       fun _ _ o ho _ => ⟨o, ho, .refl o, fun _ => rfl⟩, fun _ _ h => .inl h,
       .refl m, fun _ _ h => h⟩
    simp only [bne_self_eq_false, ok, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact ⟨m, st, fun _ _ _ _ h => h, r.file, fun _ => .nothing room, g.mono (by decide)⟩
  rw [ite_eq_right z] at g
  obtain ⟨m1, call, holds, st, oth⟩ := fwrite_call hc r hz hb
  have g1 := goes_fwrite r.fields.region r.fields.handle arg p q s t v hz
    ((fwrite_le _ _).trans hz) room call
  by_cases eq : (F.fwrite out).1 = out.size
  swap
  · rw [ite_eq_right eq] at g1
    rw [bne_iff_ne.mpr eq, Bool.true_or, ite_eq_left rfl]
    exact ⟨m1, st, oth, holds, fun h => by contradiction, (g.trans g1).mono (by decide)⟩
  rw [ite_eq_left eq] at g1
  rw [eq] at call ⊢
  have ho := (fwrite_closed F out).trans r.isOpen
  have r1 := rep_call r st holds ho
  obtain ⟨a, m2, test, iff, hf, st', oth'⟩ := hc.ferror .write f _ m1 holds ho
  have g2 := goes_ferror' r1.fields.region r1.fields.handle test arg p q s t v
  refine ⟨m2, st.trans_none st', oth.trans oth', hf, ?_, ?_⟩
  · intro good
    have ha : a = 0 := by
      by_contra ne
      rw [iff.mp ne, Bool.or_true] at good
      contradiction
    rw [ha] at test
    exact .bytes (Nat.pos_of_ne_zero z) hz room call test
  · simp only [bne_self_eq_false, Bool.false_or, ← iff, ne_eq, ite_not]
    exact (g.trans g1).trans g2

end Bzip2.Bridge.Fn.BZ2_bzWriteClose64
