import fn.BZ2_compressBlock.Payload
import fn.BZ2_compressBlock.Trailer

/-! # `BZ2_compressBlock` against the Oracle's `closeBlock`

`BZ2_compressBlock_partial_close`: from a memory that represents the compressor's state `s` with its
block open (`Rep`, `Inv`), the function returns and selected fields agree with the Oracle's
`Stream.Compress.Block.closeBlock` for `s` (`Leaves`), for both values of `is_last_block`,
an empty block and the first block included. The callees are assumed to meet their `Spec`s, and
`bsPutUInt32`, which has none, `PutUInt32` (`Writes.lean`; proved of the lifted function in
`putUInt32_entry`).
-/

namespace Bzip2.Bridge.Fn.BZ2_compressBlock

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Compress (State)
open Bzip2.Oracle.Stream.Compress.Block (closeBlock)
open Bzip2.Proofs.Compress.Writer (view)

theorem Kept.reshaped {L : Layout} {s : State} {m m' : Mem} (h : Kept L s m m') : Reshaped m m' :=
  ⟨h.size, h.old⟩

/-- The specifications of the eight callees. -/
structure Callees (E : Env) : Prop where
  sort : BZ2_blockSort.Spec E (E.call "BZ2_blockSort")
  init : BZ2_bsInitWrite.Spec E (E.call "BZ2_bsInitWrite")
  putUChar : bsPutUChar.Spec E (E.call "bsPutUChar")
  putUInt32 : PutUInt32 E (E.call "bsPutUInt32")
  bits : bsW.Spec E (E.call "bsW")
  mtf : generateMTFValues.Spec E (E.call "generateMTFValues")
  send : sendMTFValues.Spec E (E.call "sendMTFValues")
  finish : bsFinishWrite.Spec E (E.call "bsFinishWrite")

section
variable {E : Env} {L : Layout} {s : State} {m : Mem} {os ob : Obj}

/-- The header comes first in what the block writes. -/
theorem head_prefix (h : Inv s) : view (head s) <+: view (closingWriter s false) := by
  have hw : Bzip2.Proofs.Compress.Writer.WF (head s) := by
    unfold head
    split
    · exact (Bzip2.Proofs.Compress.Writer.writes_writeBytes _ _ h.wf).1
    · exact h.wf
  show view (head s) <+: view (body s).1
  by_cases hn : 0 < s.rl.block.size
  · rw [body_full hn, writeBlock_eq]
    exact (intro_prefix s hw).trans (payload_prefix h (intro_bitLen s hw).1)
  · rw [body_empty (by omega)]

/-- The empty block (`compress.c:604`, `630`): only the header, if any, is written. -/
theorem run_empty (c : Callees E) (r : Rep E.glob L s m os ob) (h : Inv s)
    (hi : s.outputting = false) (hs : StackRoom E m 5312) (hn : s.rl.block.size = 0)
    (v : Bits 8) :
    ∃ m', Reach E 3 (.bb43 L.state.ptr v) m (.bb69 L.state.ptr v) m' ∧
      At E L s m' (body s).1 (body s).2 ∧ Kept L s m m' := by
  have r' : Rep E.glob L (crcs s s.rl.crc) m os ob := by rw [crcs_self hn]; exact r
  obtain ⟨m1, e1, a1, k1⟩ := run_head r' h hi hs c.init c.putUChar (head_prefix h) v
  refine ⟨m1, e1.trans (n' := 1) ⟨1, le_rfl, fun fuel => ?_⟩, ?_, k1⟩
  · obtain ⟨-, o1, b1, Z, buff, live, r1, -⟩ := a1
    rw [payload_split r1 h v fuel, ite_pos hn]
  · rw [body_empty hn]
    exact a1

/-- A block with data (`compress.c:604-653`). -/
theorem run_full (c : Callees E) (r : Rep E.glob L s m os ob) (h : Inv s)
    (hi : s.outputting = false) (hs : StackRoom E m 5312) (g : Caller E L m)
    (hn : 0 < s.rl.block.size) (v : Bits 8) :
    ∃ m', Reach E 8 (.bb4 L.state.ptr v) m (.bb69 L.state.ptr v) m' ∧
      At E L s m' (body s).1 (body s).2 ∧ Frame L m m' := by
  have ap := r.apart.all
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := ap
  have e1 := run_crcs r h hi hn g.quiet v
  have r1 : Rep E.glob L (crcs s (Bzip2.Oracle.Crc.finalise s.rl.crc))
    (withState m L os (crcBytes L s os.bytes)) _ ob := rep_crcs r hi hn
  obtain ⟨m1, em1⟩ : ∃ m1, m1 = withState m L os (crcBytes L s os.bytes) := ⟨_, rfl⟩
  rw [← em1] at e1 r1
  have ltS := bsW.lt_size_of_get? r.state
  have o1 : ∀ b, b ≠ L.state.block → m1[b]? = m[b]? := fun b hb => by
    simp only [em1, withState, Array.set!, Array.getElem?_setIfInBounds_ne (Ne.symm hb)]
  have s1 : m1[L.state.block]? = some { os with bytes := crcBytes L s os.bytes } := by
    simp [em1, withState, Array.set!, ltS]
  have z1 : m1.size = m.size := by simp [em1, withState]
  have old1 : Reshaped m m1 := by
    refine ⟨z1, fun b o ho => ?_⟩
    by_cases hb : b = L.state.block
    · subst hb
      rw [r.state] at ho
      cases ho
      exact ⟨_, s1, crcBytes_size L s os.bytes⟩
    · exact ⟨o.bytes, (o1 b hb).trans ho, rfl⟩
  have same1 : Mem.Same m m1 := same_of_bytes z1.ge old1.2 fun b hb =>
    Mem.stackSize_of_ge (by rw [z1]; exact hb)
  have hs1 := hs.of_same same1
  obtain ⟨m2, c2, e2, ⟨os2, ob2, r2⟩, t2, f2⟩ := run_sort r1 h hi hn hs1 g o1 c.sort v
  have hs2 := hs1.of_same f2.same
  obtain ⟨m3, e3, a3, k3⟩ := run_head r2 h hi hs2 c.init c.putUChar (head_prefix h) v
  have t3 := t2.kept k3 n1.symm n3 (fun o ho => by
    rw [r2.state] at ho
    cases ho
    have := r2.sroom.fits
    omega)
  obtain ⟨m4, e4, a4, o4, q4⟩ := run_payload a3 h hn t3 g.arr1_0 g.quiet
    (fun m' k => g.place m1 m2 m' old1 c2 (k3.trans k.kept).reshaped)
    c.putUChar c.putUInt32 c.bits c.mtf c.send v
  have e34 : Reach E 1 (.bb60 L.state.ptr v) m3 (.bb64 L.state.ptr v) m3 := by
    obtain ⟨-, o3, b3, Z, buff, live, r3, -⟩ := a3
    exact ⟨1, le_rfl, fun fuel => by
      rw [payload_split r3 h v fuel, ite_neg (show ¬ s.rl.block.size = 0 by omega)]⟩
  refine ⟨m4, (((e1.trans e2).trans e3).trans e34).trans (Reach.step e4), a4, ?_⟩
  have z2 := f2.same.1
  have z3 := k3.size
  exact {
    other := fun b hb h1 h2 h3 h4 => by
      rw [o4 b (by omega) h1 h2 h3, k3.other b h1 h3, f2.other b (by omega) h1 h2 h3 h4, o1 b h1]
    same := ((same1.trans f2.same).trans k3.same).trans q4
    clean := by
      obtain ⟨oh, h1, -⟩ := r2.others.ftab
      have lt := bsW.lt_size_of_get? h1
      intro o ho
      rw [o4 _ (by omega) n2.symm n5.symm n4.symm, k3.other _ n2.symm n4.symm] at ho
      exact f2.clean o ho }

/-- **Selected fields of `BZ2_compressBlock` agree with `closeBlock`.** This partial
postcondition does not describe all scratch writes or the final block's buffer fields. -/
theorem BZ2_compressBlock_partial_close (E : Env)
    (hsort : BZ2_blockSort.Spec E (E.call "BZ2_blockSort"))
    (hinit : BZ2_bsInitWrite.Spec E (E.call "BZ2_bsInitWrite"))
    (hputc : bsPutUChar.Spec E (E.call "bsPutUChar"))
    (hputu : PutUInt32 E (E.call "bsPutUInt32"))
    (hbsw : bsW.Spec E (E.call "bsW"))
    (hmtf : generateMTFValues.Spec E (E.call "generateMTFValues"))
    (hsend : sendMTFValues.Spec E (E.call "sendMTFValues"))
    (hfin : bsFinishWrite.Spec E (E.call "bsFinishWrite")) (L : Layout) (s : State) (m : Mem)
    (os ob : Obj) (r : Rep E.glob L s m os ob) (h : Inv s) (hi : s.outputting = false)
    (hs : StackRoom E m 5312) (g : Caller E L m) (v : BitVec 8) :
    ∃ k ≤ 13, ∃ m',
      (∃ os' ob', Leaves E.glob L s (v != 0) (closeBlock s.level s.workFactor s.blockNo
        s.combinedCRC s.bits s.rl (v != 0)) m' os' ob') ∧ Frame L m m' ∧
      ∀ fuel, (lifted E (fuel + k) L.state.ptr (Bits.ofBitVec v)).run m = .ok ((), m') := by
  have c : Callees E := ⟨hsort, hinit, hputc, hputu, hbsw, hmtf, hsend, hfin⟩
  have key : ∃ m1, (∃ k ≤ 9, ∀ fuel, (lifted E (fuel + k) L.state.ptr (Bits.ofBitVec v)).run m =
        (Step.run (step E) fuel (.bb69 L.state.ptr (Bits.ofBitVec v))).run m1) ∧
      At E L s m1 (body s).1 (body s).2 ∧ Frame L m m1 := by
    by_cases hn : s.rl.block.size = 0
    · obtain ⟨m1, ⟨k, hk, e⟩, a, kp⟩ := run_empty c r h hi hs hn (Bits.ofBitVec v)
      refine ⟨m1, ⟨k + 1, by omega, fun fuel => ?_⟩, a, ?_⟩
      · rw [← Nat.add_assoc, entry_split r h, ite_pos hn, e]
      · obtain ⟨-, n2, -, n4, -⟩ := r.apart.all
        exact ⟨fun b _ h1 _ h3 _ => kp.other b h1 h3, kp.same, fun o ho => by
          rw [kp.other _ n2.symm n4.symm] at ho
          exact g.clean o ho⟩
    · obtain ⟨m1, ⟨k, hk, e⟩, a, f⟩ := run_full c r h hi hs g (by omega) (Bits.ofBitVec v)
      refine ⟨m1, ⟨k + 1, by omega, fun fuel => ?_⟩, a, f⟩
      rw [← Nat.add_assoc, entry_split r h, ite_neg hn, e]
  obtain ⟨m1, ⟨k, hk, e⟩, a, f⟩ := key
  obtain ⟨m2, w, cl, e2⟩ := run_end g.quiet h c.putUChar c.putUInt32 c.finish a v
  obtain ⟨-, n2, -, n4, -⟩ := r.apart.all
  refine ⟨4 + k, by omega, m2, cl, ⟨fun b hb h1 h2 h3 h4 => ?_, f.same.trans w.same,
    fun o ho => ?_⟩, fun fuel => ?_⟩
  · rw [w.other b h1 h3, f.other b hb h1 h2 h3 h4]
  · rw [w.other _ n2.symm n4.symm] at ho
    exact f.clean o ho
  · rw [← Nat.add_assoc, e, e2]

/-- **No UB, and termination** (L1). -/
theorem BZ2_compressBlock_safe (E : Env)
    (hsort : BZ2_blockSort.Spec E (E.call "BZ2_blockSort"))
    (hinit : BZ2_bsInitWrite.Spec E (E.call "BZ2_bsInitWrite"))
    (hputc : bsPutUChar.Spec E (E.call "bsPutUChar"))
    (hputu : PutUInt32 E (E.call "bsPutUInt32"))
    (hbsw : bsW.Spec E (E.call "bsW"))
    (hmtf : generateMTFValues.Spec E (E.call "generateMTFValues"))
    (hsend : sendMTFValues.Spec E (E.call "sendMTFValues"))
    (hfin : bsFinishWrite.Spec E (E.call "bsFinishWrite")) (L : Layout) (s : State) (m : Mem)
    (os ob : Obj) (r : Rep E.glob L s m os ob) (h : Inv s) (hi : s.outputting = false)
    (hs : StackRoom E m 5312) (g : Caller E L m) (v : BitVec 8) :
    ∃ k, ∀ fuel, ∃ m', (lifted E (fuel + k) L.state.ptr (Bits.ofBitVec v)).run m =
      .ok ((), m') := by
  obtain ⟨k, -, m', -, -, e⟩ := BZ2_compressBlock_partial_close E hsort hinit hputc hputu hbsw hmtf hsend
    hfin L s m os ob r h hi hs g v
  exact ⟨k, fun fuel => ⟨m', e fuel⟩⟩

end

end Bzip2.Bridge.Fn.BZ2_compressBlock
