import fn.BZ2_bzRead.Finish

/-!
# `BZ2_bzRead`: the loop (`bzlib.c:1187-1217`)

* `pass_run`: one pass from the invariant. The call returns with the Oracle's answer, or the
  invariant holds again, with room left in the output and a smaller `Left`.
* `loop_run`: the loop, by induction on the Oracle's fuel, which is at least `Left`. So the
  Oracle's loop never runs out of fuel, and the C's loop ends.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzRead

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Region Contract)
open Bzip2.Oracle (Stream.Decompress.step Stream.Status)
open Bzip2.Oracle.Stdio (File Code Handle ReadState maxUnused refill readLoop)
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg Bytes enc32_length encodePtr_length)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (OState)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (errPtr errBytes codeBits ErrOk ReadIn CloseIn Unread)

section
variable {E : Env} {L : Lib} {m0 : Mem} {a : Args} {h0 : Handle} {s0 : OState}
  {σ : ReadState} {m : Mem}

/-- The label of the loop's head, and of the return. -/
abbrev head (a : Args) : Label := .bb51 (errPtr a.err) (Bits.ofBitVec a.len) (.mem a.hb 0)

theorem status_zero {st : Stream.Status} : BitVec.ofInt 32 st.code = 0 ↔ st = .ok := by
  cases st <;> decide

theorem status_four {st : Stream.Status} : BitVec.ofInt 32 st.code = 4 ↔ st = .streamEnd := by
  cases st <;> decide

/-- `avail_out` is 0 exactly if the output is full. -/
theorem room_zero {len n : Nat} (h : n ≤ len) (h32 : len < 2 ^ 32) :
    (BitVec.ofNat 32 (len - n) == 0) = decide (n = len) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
  simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.zero_mod]
  omega

/-- **One pass.** -/
theorem pass_run (F : Fixed E L m0 a h0 s0)
    (heap : ∀ m1 db, Reached E a m0 m1 → InHeader a.hb db m1 → Mallocs E db m1 a.alloc)
    (I : Inv L m0 a h0 s0 σ m) (R : ∀ m1, Refill E a.f a.hb m m1 → Reached E a m0 m1)
    (lt : σ.out.size < a.len.toNat) :
    (∃ σ' r m', (∀ fuel, readLoop a.len.toNat (fuel + 1) σ = σ') ∧
      Goes E 16 (head a) m (.bb171 r) m' ∧ Post L m0 a (answer h0 σ') r m') ∨
    ∃ σ' m', (∀ fuel, readLoop a.len.toNat (fuel + 1) σ = readLoop a.len.toNat fuel σ') ∧
      Goes E 11 (head a) m (head a) m' ∧ Inv L m0 a h0 s0 σ' m' ∧
      (∀ m1, Refill E a.f a.hb m' m1 → Reached E a m0 m1) ∧
      σ'.out.size < a.len.toNat ∧ Left σ' < Left σ := by
  have len32 := a.len.isLt
  rcases refill_run F I (Bits.ofBitVec a.len) with ⟨σ1, m1, -, I1, o1, g1⟩ |
    ⟨u, F1, m1, err, rf, I1, R1, g1⟩
  · refine Or.inl ⟨_, _, _, fun fuel => o1 _ fuel, g1.mono (by omega), ?_⟩
    exact finish F I1.toRest I1.handle.close (fun _ => I1.handle) .ioError _
      (fun c => by rcases c with c | c <;> cases c) rfl
  -- the decompressor
  obtain ⟨m2, c2, ends, -, R2, C2, L2⟩ := decompress_run F I1 fun db => heap m1 db (R m1 R1)
  obtain ⟨r1, hf1, own1⟩ := I1.reg
  have eσ : called a.len.toNat { σ with file := F1, unused := u } u F1 =
    called a.len.toNat σ u F1 := rfl
  change Rest L m0 a h0 s0 (called a.len.toNat σ u F1) m2 at R2
  change CloseIn L a.hb a.f (a.mine' m0) (held h0 (called a.len.toNat σ u F1) .ok) m2 at C2
  change (∀ status, (called a.len.toNat σ u F1).state.stage ≠ .halted status) →
    ReadIn L a.hb a.f a.verbosity (a.mine' m0) (held h0 (called a.len.toNat σ u F1) .ok) m2 at L2
  have hst : (called a.len.toNat σ u F1).code = .stream (Stream.Decompress.step σ.state u
    (a.len.toNat - σ.out.size) σ.alloc).1.status := rfl
  change StepEnds σ.state u (a.len.toNat - σ.out.size) σ.alloc (Stream.Decompress.step σ.state u
    (a.len.toNat - σ.out.size) σ.alloc) at ends
  change (E.call "BZ2_bzDecompress" [.ptr (.mem a.hb ((5016 : Nat) : Int))]).run m1 =
    .ok (.int 32 (Bits.ofBitVec (BitVec.ofInt 32 (Stream.Decompress.step σ.state u
      (a.len.toNat - σ.out.size) σ.alloc).1.status.code)), m2) at c2
  have g2 := goes_decompress r1 (errPtr a.err) (Bits.ofBitVec a.len) c2
  obtain ⟨r2, hf2, own2⟩ := CloseIn.reg C2
  have ok2 := err_step F.pre R2.step
  by_cases s1 : (Stream.Decompress.step σ.state u (a.len.toNat - σ.out.size)
      σ.alloc).1.status = .ok
  swap
  · have o := fun fuel => readLoop_ended (len := a.len.toNat) (fuel := fuel) err rf s1
    have n0 : ¬ (BitVec.ofInt 32 (Stream.Decompress.step σ.state u (a.len.toNat - σ.out.size)
        σ.alloc).1.status.code == 0) = true := by
      rw [beq_iff_eq, status_zero]; exact s1
    rw [ite_eq_right n0] at g2
    by_cases s2 : (Stream.Decompress.step σ.state u (a.len.toNat - σ.out.size)
        σ.alloc).1.status = .streamEnd
    · -- `BZ_STREAM_END`
      rw [ite_eq_left (by rw [beq_iff_eq, status_four]; exact s2)] at g2
      have g3 := goes_exit (E := E) ok2 r2 (codeBits .streamEnd)
        (l := .bb145 (errPtr a.err) (Bits.ofBitVec a.len) (.mem a.hb 0))
        (t := .bb147 (errPtr a.err) (Bits.ofBitVec a.len) (.mem a.hb 0))
        (l1 := .bb148 (Bits.ofBitVec a.len) (.mem a.hb 0))
        (t1 := .bb150 (Bits.ofBitVec a.len) (.mem a.hb 0))
        (l2 := .bb152 (Bits.ofBitVec a.len) (.mem a.hb 0)) rfl rfl rfl rfl
      have B := setBoth_frame m2 a.err a.hb (codeBits .streamEnd)
      have av : At (setBoth m2 a.err a.hb (codeBits .streamEnd)) a.hb 5048 (encode 32
          (BitVec.ofNat 32 (a.len.toNat - (called a.len.toNat σ u F1).out.size))) :=
        B.at_ R2.availOut fun k k1 k2 w => by
          rw [enc32_length] at k2
          rcases w with w | ⟨-, w1, w2⟩
          · exact (err_apart F.pre w).2.2 (F.mine_hb k)
          · omega
      have g4 := goes_ended (E := E) (B.reg r2) av a.len
      have live := ends.live (Or.inr s2)
      have fin := finish F R2 C2 L2 .streamEnd (Bits.ofBitVec (a.len - BitVec.ofNat 32
        (a.len.toNat - (called a.len.toNat σ u F1).out.size))) (fun _ => live) (by
          congr 1
          have := R2.outLe
          rw [ite_eq_left (by decide)]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          omega)
      refine Or.inl ⟨_, _, _, o, ((g1.trans g2).trans (g3.trans g4)).mono (by omega), ?_⟩
      have e : { called a.len.toNat σ u F1 with code := .streamEnd } =
          called a.len.toNat σ u F1 := by
        unfold called
        dsimp only
        rw [s2]
        rfl
      rw [e] at fin
      exact fin
    · -- an error
      rw [ite_eq_right (by rw [beq_iff_eq, status_four]; exact s2)] at g2
      have g3 := goes_exit (E := E) ok2 r2 (codeBits (called a.len.toNat σ u F1).code)
        (l := .bb109 (errPtr a.err) (.mem a.hb 0)
          (Bits.ofBitVec (codeBits (called a.len.toNat σ u F1).code)))
        (t := .bb111 (errPtr a.err) (.mem a.hb 0)
          (Bits.ofBitVec (codeBits (called a.len.toNat σ u F1).code)))
        (l1 := .bb112 (.mem a.hb 0) (Bits.ofBitVec (codeBits (called a.len.toNat σ u F1).code)))
        (t1 := .bb114 (.mem a.hb 0) (Bits.ofBitVec (codeBits (called a.len.toNat σ u F1).code)))
        (l2 := .bb171 (Bits.ofBitVec 0)) rfl rfl rfl rfl
      have no : ¬ ((called a.len.toNat σ u F1).code = .ok ∨
          (called a.len.toNat σ u F1).code = .streamEnd) := by
        rw [hst]
        rintro (c | c)
        · exact s1 (Code.stream.inj c)
        · exact s2 (Code.stream.inj c)
      refine Or.inl ⟨_, _, _, o, ((g1.trans g2).trans g3).mono (by omega), ?_⟩
      exact finish F R2 C2 L2 (called a.len.toNat σ u F1).code _ (fun c => absurd c no) (by
        rw [ite_eq_right (by rw [delivers]; exact no)]
        rfl)
  -- `BZ_OK`
  have live := ends.live (Or.inl s1)
  have code0 : BitVec.ofInt 32 (Stream.Decompress.step σ.state u (a.len.toNat - σ.out.size)
    σ.alloc).1.status.code = 0 := status_zero.mpr s1
  rw [code0] at g2 c2
  rw [ite_eq_left (by decide)] at g2
  have I2 : Inv L m0 a h0 s0 (called a.len.toNat σ u F1) m2 :=
    { toRest := R2
      handle := L2 live
      header := fun h1 h2 => by
        obtain ⟨h3, h4, h5⟩ := ends.header h1 h2
        exact h5.trans (I1.header h3 h4) }
  obtain ⟨file2, open2⟩ := I2.file
  obtain ⟨v3, m3, c3, e3, file3, S3, O3⟩ := F.feof L F.hc.feof a.f F1
    m2 (StackRoom.of_same (by have := F.room; unfold StackRoom at this ⊢; omega) I2.step.stack)
    file2 open2
  have I3 : Inv L m0 a h0 s0 { called a.len.toNat σ u F1 with file := F1.atEof.2 } m3 :=
    I2.quiet F S3 O3 file3 (atEof_same _)
  obtain ⟨r3, hf3, own3⟩ := I3.reg
  obtain ⟨off, n, u1, u2, -, -, hav, -⟩ := I3.unread
  have ho := I3.availOut
  have m5 : maxUnused = 5000 := rfl
  have g3 := goes_feof' r2 hf2 r3 hav ho (errPtr a.err) (Bits.ofBitVec a.len) c3
  have ole : (called a.len.toNat σ u F1).out.size ≤ a.len.toNat := I3.outLe
  have oz := room_zero ole len32
  have uz : (BitVec.ofNat 32 (called a.len.toNat σ u F1).unused.size == 0) =
      (called a.len.toNat σ u F1).unused.isEmpty := by
    have u1' : off + (called a.len.toNat σ u F1).unused.size ≤ n := u1
    rw [Bool.eq_iff_iff, beq_iff_eq, isEmpty_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
    simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.zero_mod]
    omega
  have vz : (v3 != 0) = F1.atEof.1 := by
    rw [e3]
    cases F1.atEof.1 <;> rfl
  have cond : (v3 != 0 && BitVec.ofNat 32 (called a.len.toNat σ u F1).unused.size == 0 &&
      BitVec.ofNat 32 (a.len.toNat - (called a.len.toNat σ u F1).out.size) != 0) =
      (F1.atEof.1 && (called a.len.toNat σ u F1).unused.isEmpty &&
        decide ((called a.len.toNat σ u F1).out.size < a.len.toNat)) := by
    rw [vz, uz, bne, oz]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  have ok3 := err_step F.pre I3.step
  dsimp only at g3
  rw [cond] at g3
  by_cases sh : (F1.atEof.1 && (called a.len.toNat σ u F1).unused.isEmpty &&
      decide ((called a.len.toNat σ u F1).out.size < a.len.toNat)) = true
  · -- the input ends too soon
    rw [ite_eq_left sh] at g3
    have g4 := goes_exit (E := E) ok3 r3 (codeBits .unexpectedEof)
      (l := .bb135 (errPtr a.err) (.mem a.hb 0)) (t := .bb137 (errPtr a.err) (.mem a.hb 0))
      (l1 := .bb138 (.mem a.hb 0)) (t1 := .bb140 (.mem a.hb 0)) (l2 := .bb171 (Bits.ofBitVec 0))
      rfl rfl rfl rfl
    refine Or.inl ⟨_, _, _, fun fuel => readLoop_short err rf s1 sh,
      (((g1.trans g2).trans g3).trans g4).mono (by omega), ?_⟩
    exact finish F I3.toRest I3.handle.close (fun _ => I3.handle) .unexpectedEof _
      (fun c => by rcases c with c | c <;> cases c) rfl
  have sh' := Bool.eq_false_iff.mpr sh
  rw [ite_eq_right sh] at g3
  have o := fun fuel => readLoop_ok (len := a.len.toNat) (fuel := fuel) err rf s1 sh'
  have g4 := goes_full (E := E) r3 ho (errPtr a.err) (Bits.ofBitVec a.len)
  dsimp only at g4
  rw [oz] at g4
  by_cases full : (called a.len.toNat σ u F1).out.size = a.len.toNat
  · -- the output is full
    rw [ite_eq_left (by simpa using full)] at g4
    have g5 := goes_exit (E := E) ok3 r3 (codeBits .ok)
      (l := .bb162 (errPtr a.err) (Bits.ofBitVec a.len) (.mem a.hb 0))
      (t := .bb164 (errPtr a.err) (Bits.ofBitVec a.len) (.mem a.hb 0))
      (l1 := .bb165 (Bits.ofBitVec a.len) (.mem a.hb 0))
      (t1 := .bb167 (Bits.ofBitVec a.len) (.mem a.hb 0))
      (l2 := .bb171 (Bits.phi (Bits.ofBitVec a.len))) rfl rfl rfl rfl
    refine Or.inl ⟨_, _, _, fun fuel => (o fuel).trans (ite_eq_left full),
      ((((g1.trans g2).trans g3).trans g4).trans g5).mono (by omega), ?_⟩
    have fin := finish F I3.toRest I3.handle.close (fun _ => I3.handle) .ok
      (Bits.phi (Bits.ofBitVec a.len)) (fun _ => live) (by
        rw [ite_eq_left (by decide), Bits.phi_ofBitVec]
        congr 1
        show a.len = BitVec.ofNat 32 (called a.len.toNat σ u F1).out.size
        rw [full, BitVec.ofNat_toNat, BitVec.setWidth_eq])
    have e : ({ called a.len.toNat σ u F1 with file := F1.atEof.2, code := .ok } : ReadState) =
        { called a.len.toNat σ u F1 with file := F1.atEof.2 } := by
      unfold called
      dsimp only
      rw [s1]
      rfl
    rw [e] at fin
    exact fin
  · -- round again
    rw [ite_eq_right (by simpa using full)] at g4
    refine Or.inr ⟨_, _, fun fuel => (o fuel).trans (ite_eq_right full),
      (((g1.trans g2).trans g3).trans g4).mono (by omega), I3, fun m4 R4 => .next (R m1 R1)
        (.mk c2 c3 (fun r0 => ?_) ho fun z => ?_) R4, ?_, ?_⟩
    · intro av
      have z := BZ2_bzDecompress.at_enc32_inj' hav av
      rw [← beq_iff_eq, uz] at z
      rw [z, decide_eq_true (by omega), Bool.and_true, Bool.and_true, ← vz] at sh'
      exact r0 (by simpa using sh')
    · rw [← beq_iff_eq, oz, decide_eq_true_eq] at z
      exact full z
    · show (called a.len.toNat σ u F1).out.size < _
      omega
    · have used : (called a.len.toNat σ u F1).unused.isEmpty = true := by
        have osz : (called a.len.toNat σ u F1).out.size = σ.out.size + (Stream.Decompress.step
          σ.state u (a.len.toNat - σ.out.size) σ.alloc).1.produced.size :=
          ByteArray.size_append
        have con := (ends.progress s1).resolve_right (by omega)
        rw [isEmpty_iff]
        show (u.extract (Stream.Decompress.step σ.state u (a.len.toNat - σ.out.size)
          σ.alloc).1.consumed u.size).size = 0
        rw [ByteArray.size_extract]
        omega
      refine left_next rf used rfl ?_
      have lt' : (called a.len.toNat σ u F1).out.size < a.len.toNat := by omega
      simpa [used, lt'] using sh'

/-- **The loop**: within 11 blocks for each unit of the Oracle's fuel, and 16 for the pass that
returns. -/
theorem loop_run (F : Fixed E L m0 a h0 s0)
    (heap : ∀ m1 db, Reached E a m0 m1 → InHeader a.hb db m1 → Mallocs E db m1 a.alloc) :
    ∀ (fuel : Nat) (σ : ReadState) (m : Mem),
    Left σ ≤ fuel → Inv L m0 a h0 s0 σ m →
    (∀ m1, Refill E a.f a.hb m m1 → Reached E a m0 m1) → σ.out.size < a.len.toNat →
    ∃ r m', Goes E (11 * fuel + 16) (head a) m (.bb171 r) m' ∧
      Post L m0 a (answer h0 (readLoop a.len.toNat fuel σ)) r m' := by
  intro fuel
  induction fuel with
  | zero =>
    intro σ m h
    unfold Left at h
    split at h <;> omega
  | succ fuel ih =>
    intro σ m h I R lt
    rcases pass_run F heap I R lt with ⟨σ', r, m', o, g, P⟩ | ⟨σ', m1, o, g, I', R', lt', less⟩
    · exact ⟨r, m', g.mono (by omega), by rw [o]; exact P⟩
    · obtain ⟨r, m', g', P⟩ := ih σ' m1 (by omega) I' R' lt'
      exact ⟨r, m', (g.trans g').mono (by omega), by rw [o]; exact P⟩

end

end Bzip2.Bridge.Fn.BZ2_bzRead
